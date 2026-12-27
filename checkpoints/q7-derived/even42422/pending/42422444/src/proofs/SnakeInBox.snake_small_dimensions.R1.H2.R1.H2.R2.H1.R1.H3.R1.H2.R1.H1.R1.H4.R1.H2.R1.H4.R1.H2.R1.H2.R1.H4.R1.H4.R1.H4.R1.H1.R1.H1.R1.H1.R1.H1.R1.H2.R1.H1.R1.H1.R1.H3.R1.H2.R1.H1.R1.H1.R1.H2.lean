import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s26138 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918839882200645643) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 864785690750533676) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 9372062994310682837068) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023651) (lf 7969669056758351577100) (lf 2023651) (lf 2023651))) (node (node (lf 1400971) (lf 12482723864) (lf 1400971) (lf 1400971)) (node (lf 12550824099) (lf 1144019866924613684) (lf 12550824099) (lf 12550824099)) (node (lf 5973385241) (lf 1103509461182251016) (lf 5973385241) (lf 5973385241)) (node (lf 69826908110942) (lf 7969786155846221561878) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 46732801122323) (lf 7527046286976412385308) (lf 46732801122323) (lf 46732801122323)) (node (lf 532542) (lf 981896874993221686) (lf 532542) (lf 532542)) (node (lf 17248821457) (lf 134702523777060) (lf 17248821457) (lf 17248821457)) (node (lf 3178801) (lf 909831590682116158) (lf 3178801) (lf 3178801))) (node (node (lf 14832345229) (lf 123157785346106) (lf 14832345229) (lf 14832345229)) (node (lf 44535120437257) (lf 8486484164185122619456) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076801099) (lf 138001460740158) (lf 61030076801099) (lf 61030076801099)) (lf 13422911560))) (node (node (node (lf 1597579) (lf 981896874993221643) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 7527172396562072010796) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 1144042956669141076) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 7969786150348663422988) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046280383705464964) (lf 1116987273641295896) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1531963) (lf 119852807913524) (lf 1531963) (lf 1531963)) (node (lf 136904298930377) (lf 1130517865075179532) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249018049) (lf 7453250302382673575962) (lf 17249018049) (lf 17249018049))) (node (node (lf 10604437650) (lf 9150449837458353291292) (lf 10604437650) (lf 10604437650)) (node (lf 5570650179) (lf 1053962166686400566) (lf 5570650179) (lf 5570650179)) (node (lf 15772442787) (lf 134702523793446) (lf 15772442787) (lf 15772442787)) (node (lf 3342667) (lf 1071975470918910040) (lf 3342667) (lf 3342667))) (node (node (lf 12953313437) (lf 126457259802696) (lf 12953313437) (lf 12953313437)) (node (lf 14564270217) (lf 8265060189303468556360) (lf 14564270217) (lf 14564270217)) (node (lf 9224444023324234301610) (lf 1103509466014089296) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 864785690750451723))) (node (node (node (lf 9463472261) (lf 1026940571136852058) (lf 9463472261) (lf 9463472261)) (node (lf 6936768500368374268044) (lf 8265123224305089069100) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229322191048) (lf 9150612004428334268512) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 136905775456473) (lf 8781623033578455236620) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1187857) (lf 109956800512024) (lf 1187857) (lf 1187857)) (node (lf 9224218816401005428890) (lf 1144037459110920244) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126020867820241050) (lf 1103509461987557396) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3195149) (lf 828759099465662500) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897477251082) (lf 126455380754476) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55530505183301) (lf 8633941019886220738618) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616163) (lf 1130511270018580522) (lf 61029942616163) (lf 61029942616163)) (lf 85771235328024)) (node (node (lf 3422904355) (lf 17046683732) (lf 3422904355) (lf 3422904355)) (node (lf 58829979607107) (lf 9371927884122838220872) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324271) (lf 7969759126551875895304) (lf 69826438324271) (lf 69826438324271)) (lf 119856096297012))) (node (node (node (lf 9739988966106397196292) (lf 1053967666459263076) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1450033) (lf 112155286749236) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 1103472077786349576) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056413) (lf 936849887495585812) (lf 2056413) (lf 2056413))) (node (node (lf 14027202705) (lf 1026940568519524376) (lf 14027202705) (lf 14027202705)) (node (lf 96111964126363120197550110) (lf 918839882200645686) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8523620447) (lf 1130493676758532122) (lf 8523620447) (lf 8523620447)) (node (lf 3293463) (lf 1044936279760633894) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 17046683700) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026932878649893058) (lf 9371846814931498893376) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8121032807) (lf 1130522265537675312) (lf 8121032807) (lf 8121032807)) (lf 85771235524636)) (node (node (lf 10773132750418740527108) (lf 128658296356966) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8634058123378647646346) (lf 1144026463994544204) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7382827088) (lf 5534689831825006821388) (lf 7382827088) (lf 7382827088)) (lf 128652189450294)))) (node (node (node (node (lf 286727) (lf 981890277923356683) (lf 286727) (lf 286727)) (node (lf 90068884532267569981440010) (lf 981879282806997036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8117504253868195217548) (lf 1117012562409111636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056403) (lf 7010456379322219577356) (lf 2056403) (lf 2056403))) (node (node (lf 42334217805837) (lf 688152) (lf 42334217805837) (lf 42334217805837)) (node (lf 29140413874196) (lf 1008916274136809524) (lf 29140413874196) (lf 29140413874196)) (node (lf 8120901705) (lf 1103463281961631756) (lf 8120901705) (lf 8120901705)) (node (lf 141304358953151) (lf 972878684648833046) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 46732801187861) (lf 864776894657495068) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691389105) (lf 1053954470104891446) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 1130514568150859812) (lf 7181475939) (lf 7181475939)) (node (lf 3211583) (lf 1071961177267748926) (lf 3211583) (lf 3211583))) (node (node (lf 2080595991) (lf 112163071557696) (lf 2080595991) (lf 2080595991)) (node (lf 57730333810761) (lf 8634085138372831739968) (lf 57730333810761) (lf 57730333810761)) (node (lf 60480320978986) (lf 1103500669115629636) (lf 60480320978986) (lf 60480320978986)) (lf 14630469643))) (node (node (node (lf 873787397950750852) (lf 1026932874555457612) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 24741830492172) (lf 9150485875051465343020) (lf 24741830492172) (lf 24741830492172)) (node (lf 16040714443) (lf 8634085152666482901082) (lf 16040714443) (lf 16040714443)) (node (lf 974951) (lf 101164465766412) (lf 974951) (lf 974951))) (node (node (lf 253963) (lf 128649974415384) (lf 253963) (lf 253963)) (node (lf 34088820293674) (lf 128649974677556) (lf 34088820293674) (lf 34088820293674)) (node (lf 16644776136) (lf 1130534357749841932) (lf 16644776136) (lf 16644776136)) (node (lf 3187075) (lf 7674638252865355120666) (lf 3187075) (lf 3187075))) (node (node (lf 10604437650) (lf 1144000075715477532) (lf 10604437650) (lf 10604437650)) (node (lf 14161584323) (lf 1117015860944044086) (lf 14161584323) (lf 14161584323)) (node (lf 57181383442500) (lf 1130514568285077542) (lf 57181383442500) (lf 57181383442500)) (node (lf 3342673) (lf 7969930296323065118788) (lf 3342673) (lf 3342673))) (node (node (lf 15100780689) (lf 123158993305676) (lf 15100780689) (lf 15100780689)) (node (lf 128107668906181) (lf 9150503904843137646664) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726093) (lf 1103509466550960216) (lf 15906726093) (lf 15906726093)) (lf 981879282806915083))) (node (node (node (lf 10000375941) (lf 1117012562409111563) (lf 10000375941) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 9371927868729675431980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229187940496) (lf 9150639026026098540640) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136904835801273) (lf 7969669061156398088212) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3288473609) (lf 1117002666804314136) (lf 3288473609) (lf 3288473609)) (node (lf 12685107357) (lf 1117019159478976564) (lf 12685107357) (lf 12685107357)) (node (lf 15101305051) (lf 1130488178931875862) (lf 15101305051) (lf 15101305051)) (node (lf 3326221) (lf 972878685588357156) (lf 3326221) (lf 3326221))) (node (node (lf 120407194837147) (lf 442420) (lf 120407194837147) (lf 120407194837147)) (node (lf 46734412128261) (lf 8633995063081749282874) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040927463) (lf 138000118562858) (lf 16040927463) (lf 16040927463)) (lf 94567328481304)) (node (node (lf 12013838499) (lf 128657491050586) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 9371954905720602493000) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773485263) (lf 936849886690279432) (lf 140203773485263) (lf 140203773485263)) (lf 139646432870407))) (node (node (node (lf 9740205143287027277830) (lf 1144042956669141003) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3288702993) (lf 128649974431796) (lf 3288702993) (lf 3288702993)) (node (lf 46734747664404) (lf 1103478674856214536) (lf 46734747664404) (lf 46734747664404)) (node (lf 2105565) (lf 1071957876316946452) (lf 2105565) (lf 2105565))) (node (node (lf 1812127763) (lf 1117015860944044056) (lf 1812127763) (lf 1812127763)) (node (lf 106115691405471) (lf 1053947873035026486) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825364451407) (lf 1130507970409906202) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277083) (lf 855777393997496362) (lf 3277083) (lf 3277083))) (node (node (lf 15944663597068) (lf 13690830902) (lf 15944663597068) (lf 15944663597068)) (node (lf 1026932878649892996) (lf 8412634137495366893632) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047258185) (lf 1130534360165761072) (lf 7047258185) (lf 7047258185)) (lf 1026906486276390940)) (node (node (lf 94569074278532) (lf 139653681234026) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921869) (lf 8634058123372137234508) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 6272559594774731063308) (lf 974947) (lf 974947)) (lf 918836587893719098)))) (node (node (node (node (lf 548899) (lf 1053947873035026443) (lf 548899) (lf 548899)) (node (lf 837764100167843978) (lf 1144008871808253996) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854109071898083468) (lf 1053965465221333076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1728691) (lf 8559982881516640485388) (lf 1728691) (lf 1728691))) (node (node (lf 95118293082253) (lf 15435874328) (lf 95118293082253) (lf 95118293082253)) (node (lf 65425170161687) (lf 1144024264971190324) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526963769429) (lf 1130493675819008012) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445881521099734106302) (lf 7969849206241004863510) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 85771907383428) (lf 1144000075715215388) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559225) (lf 123151745450038) (lf 12953559225) (lf 12953559225)) (node (lf 7181459491) (lf 137999715909668) (lf 7181459491) (lf 7181459491)) (node (lf 3178821) (lf 1044942878038360132) (lf 3178821) (lf 3178821))) (node (node (lf 6375596055) (lf 125357211287616) (lf 6375596055) (lf 6375596055)) (node (lf 14027399365) (lf 8634112159970596012096) (lf 14027399365) (lf 14027399365)) (node (lf 131407546245291) (lf 1130534361507938372) (lf 131407546245291) (lf 131407546245291)) (lf 15704612970))) (node (node (node (lf 2483101701) (lf 123151745449991) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577771) (lf 8633995055385167888428) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750395977) (lf 9150612001129799385178) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130791) (lf 7674701295563557027852) (lf 16712130791) (lf 16712130791))) (node (node (lf 81605370723245044590002182) (lf 5637586968) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105016045559963) (lf 1026940568519524404) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909840411) (lf 1130500273425743892) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 7674728324857902694426) (lf 3318163) (lf 3318163))) (node (node (lf 48929945329673) (lf 11543167020) (lf 48929945329673) (lf 48929945329673)) (node (lf 1859779) (lf 1117018059967332406) (lf 1859779) (lf 1859779)) (node (lf 128108474425541) (lf 1103509463195516966) (lf 128108474425541) (lf 128108474425541)) (node (lf 3228009) (lf 1071971067906211920) (lf 3228009) (lf 3228009))) (node (node (lf 123155906789520) (lf 136353133035596) (lf 123155906789520) (lf 123155906789520)) (node (lf 119311039013001) (lf 1026930672914825288) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906480301) (lf 1103512766159634536) (lf 15906480301) (lf 15906480301)) (lf 1053936877918584843))) (node (node (node (lf 13221666949) (lf 1026943869671735392) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 9371954890327439704108) (lf 4228259887) (lf 4228259887)) (node (lf 5704933443) (lf 9371999957110039068772) (lf 5704933443) (lf 5704933443)) (node (lf 9187586568371679461560) (lf 7969732111551181389844) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1187981) (lf 1144026463994478616) (lf 1187981) (lf 1187981)) (node (lf 864795044787617948) (lf 1144050653250650164) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15101304989) (lf 1130500273559961622) (lf 15101304989) (lf 15101304989)) (node (lf 3260687) (lf 828755801064947750) (lf 3260687) (lf 3260687))) (node (node (lf 120409073901723) (lf 13690830900) (lf 120409073901723) (lf 120409073901723)) (node (lf 97926681115941660810297348) (lf 8265123232001670463546) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911075) (lf 134702523875376) (lf 16040911075) (lf 16040911075)) (lf 105562444922904)) (node (node (lf 12013887651) (lf 126458870415456) (lf 12013887651) (lf 12013887651)) (node (lf 129206375243971) (lf 9150639012831959007304) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407344877774) (lf 1071957875511640072) (lf 131407344877774) (lf 131407344877774)) (lf 105557411676171))) (node (node (node (lf 13422952585) (lf 864776894657298456) (lf 13422952585) (lf 13422952585)) (node (lf 12886352044) (lf 900825483422728244) (lf 12886352044) (lf 12886352044)) (node (lf 6376022039) (lf 1103489669972656136) (lf 6376022039) (lf 6376022039)) (node (lf 2007229) (lf 1071938082557378580) (lf 2007229) (lf 2007229))) (node (node (lf 14161191059) (lf 94568469331996) (lf 14161191059) (lf 14161191059)) (node (lf 105565935583390) (lf 981894675969933366) (lf 105565935583390) (lf 105565935583390)) (node (lf 53332690018385) (lf 1130522264061280282) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162407) (lf 972878686393663536) (lf 3162407) (lf 3162407))) (node (node (lf 14832345243) (lf 15301640246) (lf 14832345243) (lf 14832345243)) (node (lf 13826064578) (lf 9371864829330008408128) (lf 13826064578) (lf 13826064578)) (node (lf 128108608659657) (lf 134704671424600) (lf 128108608659657) (lf 128108608659657)) (lf 11543863340)) (node (node (lf 10846928735012479320070) (lf 94563637559340) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 43985633099788) (lf 9150593979034708475980) (lf 43985633099788) (lf 43985633099788)) (node (lf 811059) (lf 7231790286609372577804) (lf 811059) (lf 811059)) (lf 981886982677020730)))) (node (node (node (node (lf 1335429) (lf 1026930672914726919) (lf 1335429) (lf 1335429)) (node (lf 1053944578863022218) (lf 9371783753541599313964) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7449747535) (lf 1144039658134208596) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 7453232280287582666764) (lf 2023543) (lf 2023543))) (node (node (lf 112710479093893) (lf 94561490010136) (lf 112710479093893) (lf 112710479093893)) (node (lf 16644571321) (lf 1035940071326974004) (lf 16644571321) (lf 16644571321)) (node (lf 66526963769417) (lf 1130500272888872972) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249067257) (lf 8560262110191096102934) (lf 17249067257) (lf 17249067257))) (node (node (lf 10470203524) (lf 1035913683047727132) (lf 10470203524) (lf 10470203524)) (node (lf 17248559281) (lf 139646433132598) (lf 17248559281) (lf 17248559281)) (node (lf 15369789603) (lf 1103475378334548006) (lf 15369789603) (lf 15369789603)) (node (lf 3342661) (lf 114361558089808) (lf 3342661) (lf 3342661))) (node (node (lf 1564831) (lf 139650862661696) (lf 1564831) (lf 1564831)) (node (lf 14564335817) (lf 9371999937318829768768) (lf 14564335817) (lf 14564335817)) (node (lf 131407411765419) (lf 1103509465611436106) (lf 131407411765419) (lf 131407411765419)) (lf 17046790270))) (node (node (node (lf 4630618117) (lf 136347495596043) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577765) (lf 1008900880974118956) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553310987325458780586000) (lf 9371981937213971415130) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121139304) (lf 8560199054298754662412) (lf 8121139304) (lf 8121139304))) (node (node (lf 1302667) (lf 139646432886808) (lf 1302667) (lf 1302667)) (node (lf 102816351084699) (lf 1144034160575987764) (lf 102816351084699) (lf 102816351084699)) (node (lf 51683154018330) (lf 1130514567077117972) (lf 51683154018330) (lf 51683154018330)) (node (lf 3260681) (lf 8560226083593100328986) (lf 3260681) (lf 3260681))) (node (node (lf 50031738724379) (lf 11543412780) (lf 50031738724379) (lf 50031738724379)) (node (lf 42336097181763) (lf 1144042956669141046) (lf 42336097181763) (lf 42336097181763)) (node (lf 9003056068993060733092) (lf 1103478677137915946) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3252619)) (node (node (lf 1335331) (lf 15301640276) (lf 1335331) (lf 1335331)) (node (lf 50033081294923) (lf 1144024264971288648) (lf 50033081294923) (lf 50033081294923)) (node (lf 8523735147) (lf 828744803935240200) (lf 8523735147) (lf 8523735147)) (lf 112159514787892))) (node (node (node (lf 319495) (lf 1117015860944044043) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 9371999926323713490988) (lf 7449468971) (lf 7449468971)) (node (lf 6107586579) (lf 1130480481410842632) (lf 6107586579) (lf 6107586579)) (node (lf 2056411) (lf 828759098391920660) (lf 2056411) (lf 2056411))) (node (node (lf 11879456905) (lf 128649974677528) (lf 11879456905) (lf 11879456905)) (node (lf 69823350956087) (lf 981886979388424246) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690034767) (lf 1130522263792844822) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277077) (lf 909828290939273254) (lf 3277077) (lf 3277077))) (node (node (lf 8043618172539944263818) (lf 15301640244) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 125907840344261) (lf 7527172407557188288576) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 1130514568956166192) (lf 1908841) (lf 1908841)) (lf 125353654517784)) (node (node (lf 55528894275619) (lf 126459138850916) (lf 55528894275619) (lf 55528894275619)) (node (lf 129207314768067) (lf 1008918473160163404) (lf 129207314768067) (lf 129207314768067)) (node (lf 7449944145) (lf 7969930263337716285448) (lf 7449944145) (lf 7449944145)) (lf 5637586955))) (node (node (node (lf 352267) (lf 1144000075715018776) (lf 352267) (lf 352267)) (node (lf 3691421747) (lf 1008911876090232884) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 1130517864806744072) (lf 1777753) (lf 1777753)) (node (lf 9445858999802391134396) (lf 7969732112650693017622) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 12013756563) (lf 125354795368476) (lf 12013756563) (lf 12013756563)) (node (lf 139650796044446) (lf 1053952271081603126) (lf 139650796044446) (lf 139650796044446)) (node (lf 15101305049) (lf 1130494776941264932) (lf 15101305049) (lf 15101305049)) (node (lf 3309863) (lf 855780692532379696) (lf 3309863) (lf 3309863))) (node (node (lf 10537312397) (lf 17046683702) (lf 10537312397) (lf 10537312397)) (node (lf 15436726466) (lf 1053947873035190336) (lf 15436726466) (lf 15436726466)) (node (lf 128108541542600) (lf 1130511271360757822) (lf 128108541542600) (lf 128108541542600)) (lf 1138742)) (node (node (lf 1368226) (lf 1035922479140732972) (lf 1368226) (lf 1368226)) (node (lf 112713566560397) (lf 9150621000632472748108) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 666609716973174796) (lf 2007267) (lf 2007267)) (lf 1053944576715079738))))) (node (node (node (node (node (lf 155653) (lf 105558753935371) (lf 155653) (lf 155653)) (node (lf 58827831877675) (lf 900814488306368556) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793800333) (lf 1008926169741606996) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023635) (lf 6125012663782550487052) (lf 2023635) (lf 2023635))) (node (node (lf 1663115) (lf 12885426200) (lf 1663115) (lf 1663115)) (node (lf 12550824083) (lf 918844280247222324) (lf 12550824083) (lf 12550824083)) (node (lf 6510288969) (lf 1130531058946473992) (lf 6510288969) (lf 6510288969)) (node (lf 69826908110910) (lf 855785094336987158) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 29139004497941) (lf 774704903452196892) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362584112) (lf 1008918473160097846) (lf 4362584112) (lf 4362584112)) (node (lf 1153045214430691536) (lf 138001058660388) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3211569) (lf 972881985465417790) (lf 3211569) (lf 3211569))) (node (node (lf 121506572181645) (lf 126456320278586) (lf 121506572181645) (lf 121506572181645)) (node (lf 57730333745221) (lf 8634058116775067467840) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030076801067) (lf 1130531062570352702) (lf 61030076801067) (lf 61030076801067)) (lf 13690830859))) (node (node (node (lf 1335443) (lf 981896878281670732) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 900814489111822380) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712335) (lf 1144050653250650196) (lf 1712335) (lf 1712335)) (node (lf 8523800679) (lf 792710506539778060) (lf 8523800679) (lf 8523800679))) (node (node (lf 7527046286980976582794) (lf 3624304664) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638576115739) (lf 123151745450036) (lf 34638576115739) (lf 34638576115739)) (node (lf 136354476007624) (lf 137998105296908) (lf 136354476007624) (lf 136354476007624)) (node (lf 17248821441) (lf 7674611231267590848538) (lf 17248821441) (lf 17248821441))) (node (node (lf 10604437650) (lf 1026906483659014172) (lf 10604437650) (lf 10604437650)) (node (lf 6644392003) (lf 1117012562409111606) (lf 6644392003) (lf 6644392003)) (node (lf 8634112179769926238370) (lf 138001058676774) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178833) (lf 127555697705054) (lf 3178833) (lf 3178833))) (node (node (lf 15100797085) (lf 136352864600136) (lf 15100797085) (lf 15100797085)) (node (lf 15638012041) (lf 8412634141893413404744) (lf 15638012041) (lf 15638012041)) (node (lf 9224435015574619766954) (lf 1103512764549021776) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 918828887084204043))) (node (node (node (lf 10000343173) (lf 1053962166686400523) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486564) (lf 8486484153190006341676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 941365585509941392) (lf 9371972933313251541088) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303956185305) (lf 1044912086343991308) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1140957193) (lf 981894675969933336) (lf 1140957193) (lf 1140957193)) (node (lf 9224227823600260169882) (lf 1035953265466703924) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126020867820175514) (lf 1130531059751780372) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3244301) (lf 7969786163542802956324) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897410068490) (lf 128654404042796) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 42336097181701) (lf 8486403096093294919738) (lf 42336097181701) (lf 42336097181701)) (node (lf 61029942616103) (lf 1130514568553513002) (lf 61029942616103) (lf 61029942616103)) (lf 196615)) (node (node (lf 6644129827) (lf 123159932829786) (lf 6644129827) (lf 6644129827)) (node (lf 99739700883462732043010058) (lf 8486511190180933402696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110621361574202983892762670) (lf 828759097586614280) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 123154631229492))) (node (node (node (lf 79791760533807327459983364) (lf 1144039658134208523) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4362477615) (lf 5637586996) (lf 4362477615) (lf 4362477615)) (node (lf 48933972254741) (lf 1130493675550572552) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056381) (lf 972878684514615316) (lf 2056381) (lf 2056381))) (node (node (lf 1204243) (lf 1144034160575987736) (lf 1204243) (lf 1204243)) (node (lf 96114251527134608856825886) (lf 105558753935414) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825498701903) (lf 1130494776270176282) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162395) (lf 1071957877524906022) (lf 3162395) (lf 3162395))) (node (node (lf 15944663597068) (lf 12482723894) (lf 15944663597068) (lf 15944663597068)) (node (lf 918844288368394372) (lf 918839882737614912) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274569) (lf 138000521216048) (lf 7047274569) (lf 7047274569)) (lf 85767544340491)) (node (node (lf 10773348923200854310916) (lf 136354877866086) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634058124478159274122) (lf 8265123241897275113548) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7382827056) (lf 5682263784414951669772) (lf 7382827056) (lf 7382827056)) (lf 139646432886795)))) (node (node (node (node (lf 286731) (lf 1008911876090232843) (lf 286731) (lf 286731)) (node (lf 102815948431523) (lf 1008900880973873196) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707800064226900869260) (lf 1144034160575987796) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056371) (lf 7453178237092054122508) (lf 2056371) (lf 2056371))) (node (node (lf 80999653353768227677749252) (lf 14630469656) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3557064724) (lf 1026930672914726964) (lf 3557064724) (lf 3557064724)) (node (lf 5973286937) (lf 1130484879725854732) (lf 5973286937) (lf 5973286937)) (node (lf 141304358887615) (lf 101165136855062) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 46732801122309) (lf 1026906483658752028) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953575609) (lf 1117004865827602486) (lf 12953575609) (lf 12953575609)) (node (lf 6778806339) (lf 1103496268921569316) (lf 6778806339) (lf 6778806339)) (node (lf 3244351) (lf 936856486981271620) (lf 3244351) (lf 3244351))) (node (node (lf 4228112411) (lf 12885590080) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852041) (lf 9371954901322555981888) (lf 48933703852041) (lf 48933703852041)) (node (lf 60480320782378) (lf 138001863393348) (lf 60480320782378) (lf 60480320782378)) (lf 14630871130))) (node (node (node (lf 1089541) (lf 1053954470104891403) (lf 1089541) (lf 1089541)) (node (lf 26391299260428) (lf 9371846803936382615596) (lf 26391299260428) (lf 26391299260428)) (node (lf 1958095) (lf 9150593986731289870426) (lf 1958095) (lf 1958095)) (node (lf 7986798647) (lf 1044936278015803404) (lf 7986798647) (lf 7986798647))) (node (node (lf 385035) (lf 136347495333912) (lf 385035) (lf 385035)) (node (lf 34088820293658) (lf 136347495596084) (lf 34088820293658) (lf 34088820293658)) (node (lf 136354476007624) (lf 1130494775867523092) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195139) (lf 792718203121172506) (lf 3195139) (lf 3195139))) (node (node (lf 13745439023113) (lf 9150611967044938924060) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235326147) (lf 1144037459110920246) (lf 15235326147) (lf 15235326147)) (node (lf 57181383442468) (lf 1103496269055787046) (lf 57181383442468) (lf 57181383442468)) (node (lf 3277145) (lf 8560226106682844512324) (lf 3277145) (lf 3277145))) (node (node (lf 15101075613) (lf 125358016593996) (lf 15101075613) (lf 15101075613)) (node (lf 119310502109321) (lf 9371864833728054919240) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726061) (lf 1130534362850115672) (lf 15906726061) (lf 15906726061)) (lf 1008900880973791243))) (node (node (node (lf 11074117765) (lf 1144034160575987723) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488437388) (lf 8486511174787770613804) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 9371999954911015813216) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812360920) (lf 828747003763834900) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5435957257) (lf 112155823800344) (lf 5435957257) (lf 5435957257)) (node (lf 12953559213) (lf 1144040757645852724) (lf 12953559213) (lf 12953559213)) (node (lf 14832853197) (lf 1130493676490096662) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 101166076379172) (lf 3162383) (lf 3162383))) (node (node (lf 102814874558611) (lf 12482723892) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042021381) (lf 981886979388637242) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407277777063) (lf 1103509463463952426) (lf 131407277777063) (lf 131407277777063)) (lf 9328558104)) (node (node (lf 11476983971) (lf 136354072559706) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 8634103157169387765832) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773452495) (lf 972878683709308936) (lf 140203773452495) (lf 140203773452495)) (lf 139646432870411))) (node (node (node (lf 9664798852) (lf 10469212184) (lf 9664798852) (lf 9664798852)) (node (lf 11215908654132681342992) (lf 136347495350324) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48384216432660) (lf 1130500272620437512) (lf 48384216432660) (lf 48384216432660)) (node (lf 2105533) (lf 7453367392674450538516) (lf 2105533) (lf 2105533))) (node (node (lf 10134659219) (lf 1144037459110920216) (lf 10134659219) (lf 10134659219)) (node (lf 140200686117051) (lf 1144019866924613686) (lf 140200686117051) (lf 140200686117051)) (node (lf 8523604047) (lf 1130511268944838682) (lf 8523604047) (lf 8523604047)) (node (lf 3326235) (lf 8781505956480817807402) (lf 3326235) (lf 3326235))) (node (node (lf 10537361557) (lf 688182) (lf 10537361557) (lf 10537361557)) (node (lf 13893181635) (lf 8486421113790339317824) (lf 13893181635) (lf 13893181635)) (node (lf 8121032777) (lf 138001461477438) (lf 8121032777) (lf 8121032777)) (lf 1053928081825431563)) (node (node (lf 125355869642914) (lf 94561624293420) (lf 125355869642914) (lf 125355869642914)) (node (lf 42336231399437) (lf 9150566957436944203852) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 6493920523659648335884) (lf 974931) (lf 974931)) (lf 102260219002891)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144019866924613643) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053936882281627786) (lf 7527109346167288709164) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1695823) (lf 1117015860944044116) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 8781343810401557757964) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112710479126669) (lf 15704342552) (lf 112710479126669) (lf 112710479126669)) (node (lf 531458844581576726) (lf 112155823800372) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 53332287332377) (lf 1130494775330652172) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153061709118619838) (lf 7969876227838769135638) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10470203538) (lf 837755296490635292) (lf 10470203538) (lf 10470203538)) (node (lf 12953559217) (lf 126450682986550) (lf 12953559217) (lf 12953559217)) (node (lf 15504023779) (lf 1103509463061299236) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 1071964475802632260) (lf 3195205) (lf 3195205))) (node (node (lf 6375858207) (lf 126456722931776) (lf 6375858207) (lf 6375858207)) (node (lf 14564270277) (lf 9150620994035402981440) (lf 14564270277) (lf 14564270277)) (node (lf 130307900137643) (lf 1130517869235929162) (lf 130307900137643) (lf 130307900137643)) (lf 16643981323))) (node (node (node (lf 4630585349) (lf 123151745449995) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 9150503889449974857772) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448841) (lf 9371972930014716657754) (lf 5436448841) (lf 5436448841)) (node (lf 17114783975) (lf 7453367388276404027404) (lf 17114783975) (lf 17114783975))) (node (node (lf 1187979) (lf 119852807667736) (lf 1187979) (lf 1187979)) (node (lf 105015911276715) (lf 1035947767908483124) (lf 105015911276715) (lf 105015911276715)) (node (lf 50033349713947) (lf 134702523645972) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 7674755346455666966554) (lf 3178761) (lf 3178761))) (node (node (lf 48380189523988) (lf 102266124582956) (lf 48380189523988) (lf 48380189523988)) (node (lf 14161633475) (lf 1144039658134208566) (lf 14161633475) (lf 14161633475)) (node (lf 128108474179749) (lf 1130531060959739942) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309929) (lf 1071975465952723032) (lf 3309929) (lf 3309929))) (node (node (lf 123158188507292) (lf 139651667968076) (lf 123158188507292) (lf 123158188507292)) (node (lf 128107668906121) (lf 1035937872303784008) (lf 128107668906121) (lf 128107668906121)) (node (lf 1067481769849749676) (lf 5460866824533992112136) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 1144008871808172043))) (node (node (node (lf 13221798021) (lf 1053965465221333003) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 9371972904725949218860) (lf 7449485359) (lf 7449485359)) (node (lf 5704933395) (lf 9372063007504822370404) (lf 5704933395) (lf 5704933395)) (node (lf 9445854496202495295672) (lf 828753600833699860) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 11879456909) (lf 123151745450008) (lf 11879456909) (lf 11879456909)) (node (lf 1564735) (lf 864793387331960886) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 1130507970141470742) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 828759099599880230) (lf 3293455) (lf 3293455))) (node (node (lf 120409073868947) (lf 688180) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926681115943860034904068) (lf 8634058113476532584506) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16577847527) (lf 1130507971886301232) (lf 16577847527) (lf 16577847527)) (lf 5637341195)) (node (node (lf 15235113123) (lf 128657893703776) (lf 15235113123) (lf 15235113123)) (node (lf 129207314784459) (lf 9371999941716876279880) (lf 129207314784459) (lf 129207314784459)) (node (lf 139654017663182) (lf 7674728314962298044424) (lf 139654017663182) (lf 139654017663182)) (lf 109955995058183))) (node (node (node (lf 1138699) (lf 1026906483658555416) (lf 1138699) (lf 1138699)) (node (lf 11879678096) (lf 918839882200645684) (lf 11879678096) (lf 11879678096)) (node (lf 7986733079) (lf 1130511267736879112) (lf 7986733079) (lf 7986733079)) (node (lf 1941725) (lf 7453178242589612261398) (lf 1941725) (lf 1941725))) (node (node (lf 10403111059) (lf 10469408796) (lf 10403111059) (lf 10403111059)) (node (lf 139650863194298) (lf 1008916274136809526) (lf 139650863194298) (lf 139650863194298)) (node (lf 53332622901328) (lf 137999044821018) (lf 53332622901328) (lf 53332622901328)) (node (lf 3211559) (lf 1044936280431722544) (lf 3211559) (lf 3211559))) (node (node (lf 86322065875085) (lf 15435874358) (lf 86322065875085) (lf 86322065875085)) (node (lf 126457663258818) (lf 981890277923520576) (lf 126457663258818) (lf 126457663258818)) (node (lf 136904835915977) (lf 16845832286) (lf 136904835915977) (lf 136904835915977)) (lf 425995)) (node (node (lf 10847144907794593103878) (lf 981879282806980652) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336164282380) (lf 9371954907919625748556) (lf 42336164282380) (lf 42336164282380)) (node (lf 679987) (lf 7453151215494289850380) (lf 679987) (lf 679987)) (lf 1026922976333217803)))) (node (node (node (node (lf 1597573) (lf 1026930672914726923) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 7527136367765052981292) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 1053968763756265556) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 7453250294686092181516) (lf 8523817079) (lf 8523817079))) (node (node (lf 112711552966797) (lf 900814488306286616) (lf 112711552966797) (lf 112711552966797)) (node (lf 2031801) (lf 1053954470104891444) (lf 2031801) (lf 2031801)) (node (lf 53332287234073) (lf 1130507969470382092) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249067233) (lf 1071939182069006358) (lf 17249067233) (lf 17249067233))) (node (node (lf 1237015) (lf 1116978477548355612) (lf 1237015) (lf 1237015)) (node (lf 9445602264933595545776) (lf 1008926169741606966) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15772475619) (lf 1130496976098770982) (lf 15772475619) (lf 15772475619)) (node (lf 3162443) (lf 1044949475108126800) (lf 3162443) (lf 3162443))) (node (node (lf 10671579287) (lf 112163608428616) (lf 10671579287) (lf 10671579287)) (node (lf 15638077641) (lf 9372062987713613070400) (lf 15638077641) (lf 15638077641)) (node (lf 129207851638955) (lf 1130531063375659082) (lf 129207851638955) (lf 129207851638955)) (lf 94561490010123))) (node (node (node (lf 2483200005) (lf 139646433132555) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577741) (lf 1053936877918912556) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573325) (lf 9150639022727563657306) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121139288) (lf 8781559983183671934988) (lf 8121139288) (lf 8121139288))) (node (node (lf 1695883) (lf 1053944574500093976) (lf 1695883) (lf 1695883)) (node (lf 9224227824150620029098) (lf 1035951066443415604) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 50033282596890) (lf 1103496267847827476) (lf 50033282596890) (lf 50033282596890)) (node (lf 3293449) (lf 8781587012478017601562) (lf 3293449) (lf 3293449))) (node (node (lf 50031738740763) (lf 119858310889516) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412128323) (lf 1144050653250650166) (lf 46734412128323) (lf 46734412128323)) (node (lf 9003074083391570215076) (lf 1130500274902138922) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3187075)) (node (node (lf 2617548835) (lf 15435874388) (lf 2617548835) (lf 2617548835)) (node (lf 50032947060803) (lf 8265123239698251857992) (lf 50032947060803) (lf 50032947060803)) (node (lf 8523735143) (lf 7969669054559328321544) (lf 8523735143) (lf 8523735143)) (lf 5637570571))) (node (node (node (lf 1122313) (lf 1144037459110920203) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 9372062976718496792620) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 1130484879457419272) (lf 14698569923) (lf 14698569923)) (node (lf 2056379) (lf 855785094202769428) (lf 2056379) (lf 2056379))) (node (node (lf 14026940553) (lf 136347495596056) (lf 14026940553) (lf 14026940553)) (node (lf 34638576148527) (lf 1053944574500094006) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701915) (lf 137998776385558) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162391) (lf 936849888703545382) (lf 3162391) (lf 3162391))) (node (node (lf 8043618171440365453450) (lf 15435874356) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 112713432342661) (lf 900825484228100160) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274597) (lf 1103496269726875696) (lf 7047274597) (lf 7047274597)) (lf 10469212171)) (node (node (lf 29140078338053) (lf 128658162139236) (lf 29140078338053) (lf 29140078338053)) (node (lf 8043708269824413548682) (lf 1035940071327039564) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449944113) (lf 8560226073697495678984) (lf 7449944113) (lf 7449944113)) (lf 9328820278))) (node (node (node (lf 614411) (lf 11543085080) (lf 614411) (lf 614411)) (node (lf 3959857203) (lf 1035933474257109044) (lf 3959857203) (lf 3959857203)) (node (lf 6510288981) (lf 1103500665089097736) (lf 6510288981) (lf 6510288981)) (node (lf 69826975227999) (lf 828753600967917590) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14161240211) (lf 126454307012636) (lf 14161240211) (lf 14161240211)) (node (lf 1581121) (lf 1117002666804314166) (lf 1581121) (lf 1581121)) (node (lf 15101305041) (lf 1130496975964553252) (lf 15101305041) (lf 15101305041)) (node (lf 3162411) (lf 8781587024572645507120) (lf 3162411) (lf 3162411))) (node (node (lf 12684861589) (lf 105565599039546) (lf 12684861589) (lf 12684861589)) (node (lf 1646665) (lf 1144019866924777536) (lf 1646665) (lf 1646665)) (node (lf 136355080093896) (lf 1130514569895690302) (lf 136355080093896) (lf 136355080093896)) (lf 12483387450)) (node (node (lf 15436406946) (lf 1053936877918650412) (lf 15436406946) (lf 15436406946)) (node (lf 130305886871693) (lf 9371981929517390020684) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007251) (lf 8559955859918876213260) (lf 2007251) (lf 2007251)) (lf 1116994970222805003))))) (node (node (node (node (node (lf 286725) (lf 105562445086784) (lf 286725) (lf 286725)) (node (lf 90067113590792198824411146) (lf 918828887084285996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 1035947767908483156) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 6272586616372495335436) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 13422362648) (lf 1155085) (lf 1155085)) (node (lf 3557179428) (lf 109956800512052) (lf 3557179428) (lf 3557179428)) (node (lf 8120967257) (lf 1103512759717183496) (lf 8120967257) (lf 8120967257)) (node (lf 69826907979838) (lf 909828289865531414) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 46731190542357) (lf 9150359765465805717532) (lf 46731190542357) (lf 46731190542357)) (node (lf 532528) (lf 1026932871938015286) (lf 532528) (lf 532528)) (node (lf 1859683) (lf 1130507971080994852) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 104465953439806) (lf 3244337) (lf 3244337))) (node (node (lf 8117414155484147122316) (lf 128655343566906) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933166948361) (lf 9371927879724791709760) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076604459) (lf 1130534361105285182) (lf 61030076604459) (lf 61030076604459)) (lf 13691347020))) (node (node (node (lf 1597587) (lf 1008918473160097803) (lf 1597587) (lf 1597587)) (node (lf 26391299309604) (lf 8265042159511796252716) (lf 26391299309604) (lf 26391299309604)) (node (lf 16040730831) (lf 8412724223781565628506) (lf 16040730831) (lf 16040730831)) (node (lf 1040503) (lf 8560081960708442816524) (lf 1040503) (lf 1040503))) (node (node (lf 7527046286980775231620) (lf 125351036878872) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638576050203) (lf 125351037141044) (lf 34638576050203) (lf 34638576050203)) (node (lf 15034163400) (lf 1103509461450686476) (lf 15034163400) (lf 15034163400)) (node (lf 1157564758855778496) (lf 7969759136447480545306) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1237138) (lf 1035913683047972892) (lf 1237138) (lf 1237138)) (node (lf 1614019) (lf 1144034160575987766) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1130507971215212582) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 130854232637534) (lf 3211601) (lf 3211601))) (node (node (lf 15101075615) (lf 13690896460) (lf 15101075615) (lf 15101075615)) (node (lf 119311039013061) (lf 8486421118188385828936) (lf 119311039013061) (lf 119311039013061)) (node (lf 9224444022773874507946) (lf 1130534362313244752) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 94563637493771))) (node (node (node (lf 11074084997) (lf 1053962168901124186) (lf 11074084997) (lf 11074084997)) (node (lf 8707655931444491223180) (lf 8634058105779951190060) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322190992) (lf 8634112177562782056544) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956185273) (lf 1071933684510867468) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3288473613) (lf 1008916274136809496) (lf 3288473613) (lf 3288473613)) (node (lf 12953559227) (lf 1144039658134208564) (lf 12953559227) (lf 12953559227)) (node (lf 9224362949183415074970) (lf 1103512760522489876) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260685) (lf 855785095276511268) (lf 3260685) (lf 3260685))) (node (node (lf 87421711769747) (lf 136350985551916) (lf 87421711769747) (lf 87421711769747)) (node (lf 55531042054213) (lf 918836584202731578) (lf 55531042054213) (lf 55531042054213)) (node (lf 531485236149411938) (lf 1130517867088445482) (lf 531485236149411938) (lf 531485236149411938)) (lf 196619)) (node (node (lf 11208532131) (lf 125358956118106) (lf 11208532131) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 8634085142770878251080) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773485287) (lf 855785093397463048) (lf 140203773485287) (lf 140203773485287)) (lf 128652189450292))) (node (node (node (lf 9740205138888510980100) (lf 1144039659006836836) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416605713) (lf 119852807667764) (lf 35737416605713) (lf 35737416605713)) (node (lf 48384216547396) (lf 1130494775062216712) (lf 48384216547396) (lf 48384216547396)) (node (lf 2105589) (lf 101165002637332) (lf 2105589) (lf 2105589))) (node (node (lf 1543675923) (lf 1026943867054456856) (lf 1543675923) (lf 1543675923)) (node (lf 96114251527134608588390430) (lf 981890277923356726) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825498701855) (lf 1130496975293464602) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195163) (lf 1044936280029069354) (lf 3195163) (lf 3195163))) (node (node (lf 1946370068) (lf 12885426230) (lf 1946370068) (lf 1946370068)) (node (lf 1026930679425286276) (lf 8043699256020504772672) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500755017) (lf 1103509463866605616) (lf 66527500755017) (lf 66527500755017)) (lf 85771235786780)) (node (node (lf 125905692565667) (lf 139653412798566) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 8412697194487219961932) (lf 1679437) (lf 1679437)) (node (lf 7382630448) (lf 6051198665889813790732) (lf 7382630448) (lf 7382630448)) (lf 864793387331960843)))) (node (node (node (node (lf 286739) (lf 1026926274868150283) (lf 286739) (lf 286739)) (node (lf 129204227498147) (lf 1053936877918666796) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854109071898132620) (lf 1026943867054456916) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859795) (lf 7674539165976971395084) (lf 1859795) (lf 1859795))) (node (node (lf 81000833945388945089052676) (lf 15033171992) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638307680279) (lf 1053952271081603124) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120901657) (lf 1130485979237498892) (lf 8120901657) (lf 8120901657)) (node (lf 140204310388927) (lf 1044936278686892054) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 83418980732527781374738436) (lf 1035913683047710748) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953575601) (lf 1144026463994478646) (lf 12953575601) (lf 12953575601)) (node (lf 7181492323) (lf 1130517866685792292) (lf 7181492323) (lf 7181492323)) (node (lf 3277119) (lf 972885284000301124) (lf 3277119) (lf 3277119))) (node (node (lf 6375596059) (lf 119859653066816) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874249) (lf 8634103152771341254720) (lf 57729796874249) (lf 57729796874249)) (node (lf 58830449360938) (lf 1103509465208782916) (lf 58830449360938) (lf 58830449360938)) (lf 15301959780))) (node (node (node (lf 872488965) (lf 1144026463994478603) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 918828887621337132) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 9371954915616207143002) (lf 1712209) (lf 1712209)) (node (lf 974903) (lf 1071957875780075532) (lf 974903) (lf 974903))) (node (node (lf 647179) (lf 139646432870424) (lf 647179) (lf 647179)) (node (lf 34088820228122) (lf 139646433132596) (lf 34088820228122) (lf 34088820228122)) (node (lf 1794139) (lf 1130496974890811412) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 936849887898239002) (lf 3227907) (lf 3227907))) (node (node (lf 48929945346069) (lf 9150638988642703196188) (lf 48929945346069) (lf 48929945346069)) (node (lf 1663171) (lf 1035953265466703926) (lf 1663171) (lf 1663171)) (node (lf 55531914428452) (lf 1130517866820010022) (lf 55531914428452) (lf 55531914428452)) (node (lf 3277151) (lf 8560262135479863541828) (lf 3277151) (lf 3277151))) (node (node (lf 15101075601) (lf 126457528238156) (lf 15101075601) (lf 15101075601)) (node (lf 128106595131529) (lf 981894675970031688) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676941) (lf 134705744511070) (lf 15906676941) (lf 15906676941)) (lf 1026915279751708683))) (node (node (node (lf 13221601413) (lf 1144034161448697946) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 8634085127377715462188) (lf 3288719403) (lf 3288719403)) (node (lf 696403) (lf 9372063005305799114848) (lf 696403) (lf 696403)) (node (lf 9445854497302812360888) (lf 7674539170375017906196) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5436219409) (lf 1008918473160097816) (lf 5436219409) (lf 5436219409)) (node (lf 12953559197) (lf 1117021358502264884) (lf 12953559197) (lf 12953559197)) (node (lf 14832853149) (lf 1130494776001740822) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 1044936279626416164) (lf 3211535) (lf 3211535))) (node (node (lf 120407060603027) (lf 12885426228) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926090784102505085681668) (lf 1053944574500307002) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577798375) (lf 1130531061228175402) (lf 16577798375) (lf 16577798375)) (lf 9328574488)) (node (node (lf 12013854883) (lf 139652607492186) (lf 12013854883) (lf 12013854883)) (node (lf 129206509478091) (lf 8634112164368642523208) (lf 129206509478091) (lf 129206509478091)) (node (lf 1144045712696983758) (lf 101164197330952) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 102258474139659))) (node (node (node (lf 109960827576452) (lf 774704900767711256) (lf 109960827576452) (lf 109960827576452)) (node (lf 106114751766673) (lf 139646432886836) (lf 106114751766673) (lf 106114751766673)) (node (lf 7986733145) (lf 138001058430984) (lf 7986733145) (lf 7986733145)) (node (lf 2007277) (lf 7674728321559367811092) (lf 2007277) (lf 2007277))) (node (node (lf 10403094675) (lf 1144040757645852696) (lf 10403094675) (lf 10403094675)) (node (lf 140200686117023) (lf 918844280247222326) (lf 140200686117023) (lf 140200686117023)) (node (lf 105785658228184424664121374) (lf 1130514567479771162) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178789) (lf 882806693846089776) (lf 3178789) (lf 3178789))) (node (node (lf 10537361549) (lf 14630469686) (lf 10537361549) (lf 10537361549)) (node (lf 15503794371) (lf 8633995066380284166208) (lf 15503794371) (lf 15503794371)) (node (lf 13282196222757368004680) (lf 134703329247300) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 1116978477548142603)) (node (node (lf 125355399856260) (lf 837764092583641132) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388872717) (lf 9371927886321861476428) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 828743704692031500) (lf 974899) (lf 974899)) (lf 102263910203450)))) (node (node (node (node (lf 1138821) (lf 1008916274136809479) (lf 1138821) (lf 1138821)) (node (lf 1053944578930204810) (lf 8043618180232095678508) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 5436465227) (lf 1144037459110920276) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 7453223273088327909388) (lf 2040053) (lf 2040053))) (node (node (lf 112711552868493) (lf 16643981336) (lf 112711552868493) (lf 112711552868493)) (node (lf 1573049) (lf 981896874993221684) (lf 1573049) (lf 1573049)) (node (lf 66526426865737) (lf 1130496974353940492) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153061709118554302) (lf 7969930271034297679894) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10000416900) (lf 864776894657511452) (lf 10000416900) (lf 10000416900)) (node (lf 12953526449) (lf 128649974677558) (lf 12953526449) (lf 12953526449)) (node (lf 15772459235) (lf 1103512761596231716) (lf 15772459235) (lf 15772459235)) (node (lf 3227973) (lf 111063023206474) (lf 3227973) (lf 3227973))) (node (node (lf 1302683) (lf 128655746220096) (lf 1302683) (lf 1302683)) (node (lf 15638012101) (lf 9371981922920320254016) (lf 15638012101) (lf 15638012101)) (node (lf 131407411962059) (lf 1130522267282505802) (lf 131407411962059) (lf 131407411962059)) (lf 16644137080))) (node (node (node (lf 1409392645) (lf 128649974677515) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125901) (lf 9371864818334892130348) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223437) (lf 8634112174264247173210) (lf 6510223437) (lf 6510223437)) (node (lf 2039929) (lf 7969903243938975268876) (lf 2039929) (lf 2039929))) (node (node (lf 1302673) (lf 123151745204248) (lf 1302673) (lf 1302673)) (node (lf 105015911276699) (lf 1053962166686400564) (lf 105015911276699) (lf 105015911276699)) (node (lf 51683154083914) (lf 138001058529300) (lf 51683154083914) (lf 51683154083914)) (node (lf 3211529) (lf 7969930273233320935450) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 105564659515436) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 1053968763756265526) (lf 15235375299) (lf 15235375299)) (node (lf 9003074085041039229124) (lf 1103512761730449446) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3285391)) (node (node (lf 123158188507280) (lf 14630469716) (lf 123158188507280) (lf 123158188507280)) (node (lf 8560262142083443753096) (lf 1053952271081701448) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1957999) (lf 7453115184498247565320) (lf 1957999) (lf 1957999)) (lf 9328574516))) (node (node (node (lf 73735) (lf 1053965467436007520) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 9371981911925203976236) (lf 3154468903) (lf 3154468903)) (node (lf 745555) (lf 9371999958209550696550) (lf 745555) (lf 745555)) (node (lf 2089211) (lf 828755799856988180) (lf 2089211) (lf 2089211))) (node (node (lf 14026940557) (lf 125351037141016) (lf 14026940557) (lf 14026940557)) (node (lf 35738356244535) (lf 918836583665713206) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008927827197264028) (lf 1130514567211335702) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3195157) (lf 855785095410728998) (lf 3195157) (lf 3195157))) (node (node (lf 6862900449933387776138) (lf 14630469684) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125907571876035) (lf 9371927876426256826426) (lf 125907571876035) (lf 125907571876035)) (node (lf 16040911015) (lf 1103489672657010736) (lf 16040911015) (lf 16040911015)) (lf 9328820248)) (node (node (lf 1351717) (lf 136354475212896) (lf 1351717) (lf 1351717)) (node (lf 129206509461699) (lf 9372062992111659581512) (lf 129206509461699) (lf 129206509461699)) (node (lf 139654017630414) (lf 7969876220142187741192) (lf 139654017630414) (lf 139654017630414)) (lf 109955995058187))) (node (node (node (lf 106507) (lf 1035913683047514136) (lf 106507) (lf 106507)) (node (lf 12886352016) (lf 105558753935412) (lf 12886352016) (lf 12886352016)) (node (lf 64877494992978) (lf 1130514566271811592) (lf 64877494992978) (lf 64877494992978)) (node (lf 1941693) (lf 7969687076654419230742) (lf 1941693) (lf 1941693))) (node (node (lf 12013723795) (lf 10469670940) (lf 12013723795) (lf 12013723795)) (node (lf 1144019871287689374) (lf 1026930672914726966) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 6510329944) (lf 1130531060154433562) (lf 6510329944) (lf 6510329944)) (node (lf 3227943) (lf 1071957878195994672) (lf 3227943) (lf 3227943))) (node (node (lf 103914386186381) (lf 15704342582) (lf 103914386186381) (lf 103914386186381)) (node (lf 15436677314) (lf 1008911876090396736) (lf 15436677314) (lf 15436677314)) (node (lf 136904835899593) (lf 134705745166440) (lf 136904835899593) (lf 136904835899593)) (lf 1138740)) (node (node (lf 10847144912193109417990) (lf 1008900880973856812) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 43985633050636) (lf 8634103159368411021388) (lf 43985633050636) (lf 43985633050636)) (node (lf 64877763379250) (lf 7674512144379207122956) (lf 64877763379250) (lf 64877763379250)) (lf 1026922978950807610)))) (node (node (node (node (lf 1204363) (lf 1117002666804314119) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 8043645201829859950636) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 1144040757645852756) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 7453277316283856453644) (lf 8121147495) (lf 8121147495))) (node (node (lf 6346382602072256233604) (lf 94563637493784) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16644571321) (lf 1117004865827602484) (lf 16644571321) (lf 16644571321)) (node (lf 66526963769369) (lf 1130514566540247052) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249067201) (lf 828753601236353050) (lf 17249067201) (lf 17249067201))) (node (node (lf 3691192343) (lf 9150422815860589019164) (lf 3691192343) (lf 3691192343)) (node (lf 1597507) (lf 1026940568519524406) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 1103478676869480486) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 1071971072872398928) (lf 3195211) (lf 3195211))) (node (node (lf 12819095707) (lf 13422461000) (lf 12819095707) (lf 12819095707)) (node (lf 14027399305) (lf 918844280784126024) (lf 14027399305) (lf 14027399305)) (node (lf 9224444023324234498250) (lf 1130534361910591562) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 837764092583575559))) (node (node (node (lf 4630683653) (lf 1008926169741606923) (lf 4630683653) (lf 4630683653)) (node (lf 103915460010125) (lf 1116987273641623596) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556937) (lf 9371999951612480929882) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121024600) (lf 936825694615896076) (lf 8121024600) (lf 8121024600))) (node (node (lf 1695903) (lf 1144016568389681176) (lf 1695903) (lf 1695903)) (node (lf 9224227824150620029082) (lf 1053965465221333044) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 120410684874907) (lf 1130517865612050452) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 1071941381092261914) (lf 3326217) (lf 3326217))) (node (node (lf 85231410240267290920763402) (lf 123156845821996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042021443) (lf 7527136375461634375738) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074085041038983332) (lf 138001058709546) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3219847)) (node (node (lf 2885984291) (lf 15704342612) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 8634058121173113978952) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324327) (lf 828752500516749320) (lf 69826438324327) (lf 69826438324327)) (lf 9328820276))) (node (node (node (lf 40133852209157) (lf 1035953267949748324) (lf 40133852209157) (lf 40133852209157)) (node (lf 7449468967) (lf 102258474139700) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 1130485978969063432) (lf 14698569875) (lf 14698569875)) (node (lf 2105595) (lf 882806691967041556) (lf 2105595) (lf 2105595))) (node (node (lf 1450129) (lf 139646433132568) (lf 1450129) (lf 1450129)) (node (lf 69823216705591) (lf 1116994970222805046) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034719) (lf 1103509462121775126) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227927) (lf 972878685722574886) (lf 3227927) (lf 3227927))) (node (node (lf 8043618172539877081226) (lf 15704342580) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125907571875973) (lf 8043681241621995257920) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755045) (lf 1130517867491098672) (lf 66527500755045) (lf 66527500755045)) (lf 10470121500)) (node (node (lf 55528894341157) (lf 136354743648356) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634004080183119200394) (lf 1053954470104957004) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449747505) (lf 8560262102494514708488) (lf 7449747505) (lf 7449747505)) (lf 119856096297014))) (node (node (node (lf 1155211) (lf 426008) (lf 1155211) (lf 1155211)) (node (lf 3959873587) (lf 1053947873035026484) (lf 3959873587) (lf 3959873587)) (node (lf 5973385289) (lf 1130522262853320712) (lf 5973385289) (lf 5973385289)) (node (lf 69826975227967) (lf 7969759134248457289750) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 7748434236364146507923) (lf 136349911810076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362584112) (lf 1144024264971190326) (lf 4362584112) (lf 4362584112)) (node (lf 15101272273) (lf 1103478676735262756) (lf 15101272273) (lf 15101272273)) (node (lf 3195179) (lf 8781623053369664536624) (lf 3195179) (lf 3195179))) (node (node (lf 14832345237) (lf 12482936890) (lf 14832345237) (lf 14832345237)) (node (lf 48933703852101) (lf 8265123235300205346880) (lf 48933703852101) (lf 48933703852101)) (node (lf 136355080077512) (lf 1130517868430622782) (lf 136355080077512) (lf 136355080077512)) (lf 12885426187)) (node (node (lf 1884327) (lf 1116987273641361452) (lf 1884327) (lf 1884327)) (node (lf 114912724033677) (lf 9150639015030982262860) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007219) (lf 8781316788803793485836) (lf 2007219) (lf 2007219)) (lf 1144016568389681163))))) (node (node (node (node (node (lf 548869) (lf 981890277923356679) (lf 548869) (lf 548869)) (node (lf 90068884478223274941366282) (lf 94563637575724) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132676) (lf 1053962166686400596) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056419) (lf 6493947545257412608012) (lf 2056419) (lf 2056419))) (node (node (lf 42334217707533) (lf 13690830872) (lf 42334217707533) (lf 42334217707533)) (node (lf 3557179412) (lf 981894675969933364) (lf 3557179412) (lf 3557179412)) (node (lf 6510288921) (lf 1130534357481406472) (lf 6510288921) (lf 6510288921)) (node (lf 69826371108926) (lf 936849887629803542) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 46732801155093) (lf 85765531271196) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953575613) (lf 1035940071326974006) (lf 12953575613) (lf 12953575613)) (node (lf 6913040483) (lf 1103489671851704356) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 1044939579503476798) (lf 3309873) (lf 3309873))) (node (node (lf 1302559) (lf 139650460008506) (lf 1302559) (lf 1302559)) (node (lf 57729259970569) (lf 8486511185782886891584) (lf 57729259970569) (lf 57729259970569)) (node (lf 60480320979018) (lf 1103496271069052996) (lf 60480320979018) (lf 60480320979018)) (lf 1138772))) (node (node (node (lf 1597603) (lf 1026932871938015243) (lf 1597603) (lf 1597603)) (node (lf 26391299309580) (lf 8633977040986658373676) (lf 26391299309580) (lf 26391299309580)) (node (lf 1695947) (lf 8486511200076538052698) (lf 1695947) (lf 1695947)) (node (lf 8523800631) (lf 936849886958714892) (lf 8523800631) (lf 8523800631))) (node (node (lf 139275) (lf 126450682724376) (lf 139275) (lf 139275)) (node (lf 32439015923739) (lf 126450682986548) (lf 32439015923739) (lf 32439015923739)) (node (lf 16644833497) (lf 1103512759985618956) (lf 16644833497) (lf 16644833497)) (node (lf 3162371) (lf 765696605356900378) (lf 3162371) (lf 3162371))) (node (node (lf 1294487) (lf 1116978477548601372) (lf 1294487) (lf 1294487)) (node (lf 13624713411) (lf 1053965465221333046) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 1103489671985922086) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244369) (lf 1071984267011932264) (lf 3244369) (lf 3244369))) (node (node (lf 12953297041) (lf 119860458373196) (lf 12953297041) (lf 12953297041)) (node (lf 114912455598217) (lf 8633995070778330677320) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726117) (lf 138003205570648) (lf 15906726117) (lf 15906726117)) (lf 94567328809004))) (node (node (node (lf 13221568645) (lf 1117012562409111559) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488486540) (lf 9150566939844758159404) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229322158224) (lf 9371981940512506298464) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303956054201) (lf 828744804740546580) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5435957261) (lf 1053952271081603096) (lf 5435957261) (lf 5435957261)) (node (lf 12685107373) (lf 1053968763756265524) (lf 12685107373) (lf 12685107373)) (node (lf 1126020317460381850) (lf 1130534358286712852) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293453) (lf 882806693040783396) (lf 3293453) (lf 3293453))) (node (node (lf 102815008792731) (lf 139649520484396) (lf 102815008792731) (lf 102815008792731)) (node (lf 55531042086981) (lf 8043699252721969889338) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257891) (lf 1130522265135022122) (lf 15638257891) (lf 15638257891)) (lf 1138712)) (node (node (lf 11476967587) (lf 126458467762266) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385855918090) (lf 9150593976835685220424) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411994831) (lf 882806691161735176) (lf 131407411994831) (lf 131407411994831)) (lf 136347495333899))) (node (node (node (lf 9740205143286557491204) (lf 1117019159478976519) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4362477613) (lf 126450682740788) (lf 4362477613) (lf 4362477613)) (node (lf 48384216547348) (lf 1130496974085505032) (lf 48384216547348) (lf 48384216547348)) (node (lf 2105581) (lf 1044936278552674324) (lf 2105581) (lf 2105581))) (node (node (lf 1812111379) (lf 1035951066443415576) (lf 1812111379) (lf 1812111379)) (node (lf 96114251522628260181950494) (lf 1008911876090232886) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 8523604059) (lf 1130500273828397082) (lf 8523604059) (lf 8523604059)) (node (lf 3244315) (lf 1071957877793341482) (lf 3244315) (lf 3244315))) (node (node (lf 1946370060) (lf 13422362678) (lf 1946370060) (lf 1946370060)) (node (lf 1026932878448541828) (lf 8265060184905422045248) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121032805) (lf 1103512762401538096) (lf 8121032805) (lf 8121032805)) (lf 1008892084880637963)) (node (node (lf 125905692565637) (lf 136355146301546) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 8486484170782192386124) (lf 44535388921925) (lf 44535388921925)) (node (lf 6979977264) (lf 6124985642184786214924) (lf 6979977264) (lf 6979977264)) (lf 918836583665713163)))) (node (node (node (node (lf 548883) (lf 1026926277485690944) (lf 548883) (lf 548883)) (node (lf 129205167038635) (lf 1116987273641377836) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854107422429315212) (lf 1035951066443415636) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 693631314737446924) (lf 1859763) (lf 1859763))) (node (node (lf 81000834017446539126980612) (lf 15301640216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307581975) (lf 1117002666804314164) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332425) (lf 1130488178260787212) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153061709118619886) (lf 1071957876451164182) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 85771907383428) (lf 1116978477548339228) (lf 85771907383428) (lf 85771907383428)) (node (lf 17248559295) (lf 119852807913526) (lf 17248559295) (lf 17248559295)) (node (lf 7181459523) (lf 1103500666968145956) (lf 7181459523) (lf 7181459523)) (node (lf 3350935) (lf 107764488323140) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 123158187999296) (lf 4228112407) (lf 4228112407)) (node (lf 57730333745161) (lf 9371972915721065496640) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407546245323) (lf 1103512763743715396) (lf 131407546245323) (lf 131407546245323)) (lf 15435874315))) (node (node (node (lf 1409359877) (lf 119852807913483) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 8265060173910305767468) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223439) (lf 8634103167064992415834) (lf 6510223439) (lf 6510223439)) (node (lf 17114800375) (lf 7453340366678639755276) (lf 17114800375) (lf 17114800375))) (node (node (lf 647215) (lf 112155286749208) (lf 647215) (lf 647215)) (node (lf 32438948806682) (lf 1008926169741606964) (lf 32438948806682) (lf 32438948806682)) (node (lf 52232909905947) (lf 1103478675661520916) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260675) (lf 7674701303260138422298) (lf 3260675) (lf 3260675))) (node (node (lf 48929945346057) (lf 11543150636) (lf 48929945346057) (lf 48929945346057)) (node (lf 1728707) (lf 1053967664244621366) (lf 1728707) (lf 1728707)) (node (lf 57181383196708) (lf 137999850127398) (lf 57181383196708) (lf 57181383196708)) (node (lf 3318163) (lf 8560262142076933308496) (lf 3318163) (lf 3318163))) (node (node (lf 105563720745104) (lf 128656551526476) (lf 105563720745104) (lf 105563720745104)) (node (lf 128107668971721) (lf 1008916274136907848) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676909) (lf 138004682096734) (lf 15906676909) (lf 15906676909)) (lf 1026915282369413164))) (node (node (node (lf 11074183301) (lf 1026943867054456843) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 9150593961442522431532) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 9150639028225121796196) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302812229816) (lf 828752501322055700) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 9731940489) (lf 1053954470104891416) (lf 9731940489) (lf 9731940489)) (node (lf 12684992669) (lf 1144042956669141044) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 1130496975025029142) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 1071957877390688292) (lf 3244303) (lf 3244303))) (node (node (lf 120409073885339) (lf 13422362676) (lf 120409073885339) (lf 120409073885339)) (node (lf 97926681079912863791333380) (lf 1116994970223018042) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 1130534359763107882) (lf 15638257831) (lf 15638257831)) (lf 102263909990424)) (node (node (lf 15235080355) (lf 125359358771296) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 9371981927318366765128) (lf 120410282221763) (lf 120410282221763)) (node (lf 139654017663206) (lf 1044936277747367944) (lf 139654017663206) (lf 139654017663206)) (lf 102263909990454))) (node (node (node (lf 109960827576452) (lf 85765531074584) (lf 109960827576452) (lf 109960827576452)) (node (lf 105564995944592) (lf 1026922976333217844) (lf 105564995944592) (lf 105564995944592)) (node (lf 6376071191) (lf 1130507969201946632) (lf 6376071191) (lf 6376071191)) (node (lf 2007261) (lf 7674755343157132083220) (lf 2007261) (lf 2007261))) (node (node (lf 12013707411) (lf 1144042956669141016) (lf 12013707411) (lf 12013707411)) (node (lf 140200551866527) (lf 109956800512054) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843297) (lf 1130517866014703642) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 936849889374634032) (lf 3309861) (lf 3309861))) (node (node (lf 12684861595) (lf 15033172022) (lf 12684861595) (lf 12684861595)) (node (lf 15503843529) (lf 9150503900445091135552) (lf 15503843529) (lf 15503843529)) (node (lf 136904835916005) (lf 134704134553680) (lf 136904835916005) (lf 136904835916005)) (lf 11543085067)) (node (node (lf 125355869642884) (lf 900814488306352172) (lf 125355869642884) (lf 125355869642884)) (node (lf 43985633099844) (lf 8634085144969901506636) (lf 43985633099844) (lf 43985633099844)) (node (lf 811091) (lf 7010429357724455305228) (lf 811091) (lf 811091)) (lf 981886979388424203)))) (node (node (node (node (lf 1204357) (lf 1008916274136809483) (lf 1204357) (lf 1204357)) (node (lf 8633913990596238000266) (lf 8633913990591875072044) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6376005711) (lf 1117018059967332436) (lf 6376005711) (lf 6376005711)) (node (lf 2007269) (lf 828753600296828940) (lf 2007269) (lf 2007269))) (node (node (lf 95118293049477) (lf 17046683672) (lf 95118293049477) (lf 95118293049477)) (node (lf 16644571321) (lf 1008918473160097844) (lf 16644571321) (lf 16644571321)) (node (lf 66526426865689) (lf 1103478675124649996) (lf 66526426865689) (lf 66526426865689)) (node (lf 1148555360443678910) (lf 972859989193064470) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 85771907383428) (lf 85767544553500) (lf 85771907383428) (lf 85771907383428)) (node (lf 17248559289) (lf 136347495596086) (lf 17248559289) (lf 17248559289)) (node (lf 15369789635) (lf 1130534359360454692) (lf 15369789635) (lf 15369789635)) (node (lf 3260741) (lf 972891881070067792) (lf 3260741) (lf 3260741))) (node (node (lf 1302679) (lf 136352327729216) (lf 1302679) (lf 1302679)) (node (lf 13490495625) (lf 9150639008433912496192) (lf 13490495625) (lf 13490495625)) (node (lf 131407411962027) (lf 138002266046538) (lf 131407411962027) (lf 131407411962027)) (lf 17046683659))) (node (node (node (lf 2483134469) (lf 136347495596039) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 981879282807242796) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223433) (lf 9150621008329054142554) (lf 6510223433) (lf 6510223433)) (node (lf 66528373178456) (lf 909804096851623948) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 1695889) (lf 136347495350296) (lf 1695889) (lf 1695889)) (node (lf 105015911211163) (lf 1117012562409111604) (lf 105015911211163) (lf 105015911211163)) (node (lf 51683154083866) (lf 1130507970007253012) (lf 51683154083866) (lf 51683154083866)) (node (lf 3227913) (lf 936833391197290522) (lf 3227913) (lf 3227913))) (node (node (lf 50029725442067) (lf 112161729380396) (lf 50029725442067) (lf 50029725442067)) (node (lf 1613893) (lf 1117021358502264886) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 1130534359494672422) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309935)) (node (node (lf 123158188490896) (lf 15033172052) (lf 123158188490896) (lf 123158188490896)) (node (lf 1663051) (lf 1117002666804412488) (lf 1663051) (lf 1663051)) (node (lf 7449960551) (lf 828743704423596040) (lf 7449960551) (lf 7449960551)) (lf 105557411659787))) (node (node (node (lf 188423) (lf 1117015860944044039) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 9150638997438796218412) (lf 4228243499) (lf 4228243499)) (node (lf 6107586627) (lf 9372063010803357253738) (lf 6107586627) (lf 6107586627)) (node (lf 2056427) (lf 7969759133148945661972) (lf 2056427) (lf 2056427))) (node (node (lf 1187977) (lf 126450682986520) (lf 1187977) (lf 1187977)) (node (lf 69823350956091) (lf 102260219002934) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510338139) (lf 1130517865746268182) (lf 6510338139) (lf 6510338139)) (node (lf 3227925) (lf 882806693175001126) (lf 3227925) (lf 3227925))) (node (node (lf 8043492070650799079562) (lf 15033172020) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907840311491) (lf 9371999934020294885434) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 1130511270421233712) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 119852807421963)) (node (node (lf 29140078338083) (lf 139653010145376) (lf 29140078338083) (lf 29140078338083)) (node (lf 129207314800843) (lf 981896874993287244) (lf 129207314800843) (lf 129207314800843)) (node (lf 1144045712696983758) (lf 8560172030501967134728) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 112159514787894))) (node (node (node (lf 221195) (lf 1116978477548142616) (lf 221195) (lf 221195)) (node (lf 1466419) (lf 981890277923356724) (lf 1466419) (lf 1466419)) (node (lf 531476438982475798) (lf 1103496267042521096) (lf 531476438982475798) (lf 531476438982475798)) (node (lf 1810621) (lf 828752501456273430) (lf 1810621) (lf 1810621))) (node (node (lf 14161207443) (lf 123155772080156) (lf 14161207443) (lf 14161207443)) (node (lf 139650863194270) (lf 1035937872303685686) (lf 139650863194270) (lf 139650863194270)) (node (lf 6510280784) (lf 1130534358689366042) (lf 6510280784) (lf 6510280784)) (node (lf 3260711) (lf 7453340386469849055280) (lf 3260711) (lf 3260711))) (node (node (lf 121506572230797) (lf 16643981366) (lf 121506572230797) (lf 121506572230797)) (node (lf 15436726472) (lf 1035933474257272896) (lf 15436726472) (lf 15436726472)) (node (lf 136355080093924) (lf 138004682702958) (lf 136355080093924) (lf 136355080093924)) (lf 442379)) (node (node (lf 88859811120685952352403462) (lf 1026915279751774252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 9371972922318135263308) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023669) (lf 7969660049559096819724) (lf 2023669) (lf 2023669)) (lf 1053944574500093963)))) (node (node (node (node (lf 1335435) (lf 1117002666804314123) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 8633941012189639344172) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 1117021358502264916) (lf 7449862223) (lf 7449862223)) (node (lf 991351) (lf 7674638245168773726220) (lf 991351) (lf 991351))) (node (node (lf 7526974222789667537028) (lf 981879282806915096) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16644571321) (lf 1144026463994478644) (lf 16644571321) (lf 16644571321)) (node (lf 103972048137830297449857048) (lf 1103496267310956556) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 17249018081) (lf 828755800259641370) (lf 17249018081) (lf 17249018081))) (node (node (lf 84022336846697872777953286) (lf 864776895999770652) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033730115) (lf 1035947767908483126) (lf 5033730115) (lf 5033730115)) (node (lf 15772442819) (lf 1130500274633703462) (lf 15772442819) (lf 15772442819)) (node (lf 3244363) (lf 118759604600920) (lf 3244363) (lf 3244363))) (node (node (lf 12819095703) (lf 125357748158536) (lf 12819095703) (lf 12819095703)) (node (lf 15638143177) (lf 8043699260418551283784) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023324234498218) (lf 138002668699728) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 837764092583575563))) (node (node (node (lf 4630814725) (lf 1026940568519524363) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 1144008871808499756) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556881) (lf 9372063002007264231514) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956299993) (lf 8781587004781436207116) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 113260302041226) (lf 105558753935384) (lf 113260302041226) (lf 113260302041226)) (node (lf 9224227824150619963546) (lf 1117015860944044084) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126020867820241098) (lf 137998642167828) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3178765) (lf 828753601907441700) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 125355869110316) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412161093) (lf 8043645209526441345082) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1130507971483648042) (lf 1892455) (lf 1892455)) (lf 85763786211339)) (node (node (lf 2886000675) (lf 16643981396) (lf 2886000675) (lf 2886000675)) (node (lf 58829979639883) (lf 9150566955237920948296) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324303) (lf 828753600028393480) (lf 69826438324303) (lf 69826438324303)) (lf 119852807651339))) (node (node (node (lf 40133852274697) (lf 1053967664244621323) (lf 40133852274697) (lf 40133852274697)) (node (lf 7449600047) (lf 109955995058228) (lf 7449600047) (lf 7449600047)) (node (lf 119860928987282) (lf 1130488177992351752) (lf 119860928987282) (lf 119860928987282)) (node (lf 2056429) (lf 909828289731313684) (lf 2056429) (lf 2056429))) (node (node (lf 1712273) (lf 1008926169741606936) (lf 1712273) (lf 1712273)) (node (lf 69823216672815) (lf 1144016568389681206) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510338127) (lf 1130534358420930582) (lf 6510338127) (lf 6510338127)) (node (lf 3277079) (lf 101166210596902) (lf 3277079) (lf 3277079))) (node (node (lf 1286173) (lf 16643981364) (lf 1286173) (lf 1286173)) (node (lf 125907840311429) (lf 8633977051981774651456) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273498697) (lf 1103500667773452336) (lf 57731273498697) (lf 57731273498697)) (lf 85765396856843)) (node (node (lf 55528894275589) (lf 139653278580836) (lf 55528894275589) (lf 55528894275589)) (node (lf 8634058124478226456714) (lf 1117004865827668044) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7047094321) (lf 1071931485487611912) (lf 7047094321) (lf 7047094321)) (lf 123151745204235))) (node (node (node (lf 1269899) (lf 442392) (lf 1269899) (lf 1269899)) (node (lf 3691405331) (lf 1116998268757737524) (lf 3691405331) (lf 3691405331)) (node (lf 8120901717) (lf 137997836861448) (lf 8120901717) (lf 8120901717)) (node (lf 69826438225983) (lf 828759098526138390) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1220629) (lf 774704901304713244) (lf 1220629) (lf 1220629)) (node (lf 4362584112) (lf 112155823800374) (lf 4362584112) (lf 4362584112)) (node (lf 17248821465) (lf 1130500274499485732) (lf 17248821465) (lf 17248821465)) (node (lf 3309867) (lf 882809992917844030) (lf 3309867) (lf 3309867))) (node (node (lf 12684861581) (lf 119859250413626) (lf 12684861581) (lf 12684861581)) (node (lf 57729796874309) (lf 8412697187890150195264) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 1130522266477199422) (lf 1925227) (lf 1925227)) (lf 12886040640)) (node (node (lf 15436406946) (lf 1144008871808237612) (lf 15436406946) (lf 15436406946)) (node (lf 121510062301325) (lf 9371999943915899535436) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056439) (lf 7453160222693544607756) (lf 2056439) (lf 2056439)) (lf 1144016569262653498))))))
set_option maxRecDepth 524288 in
private def p26138 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x430e2c28d96a183174c69b506d805a00bc649906d195542fe02a8033070e018a830c6590cae4182806c25f1a9d3f6e02a900d0e5e1be40f8800d000a3f6a806c0550d761b848064fb9883e3ee2358c6b103e942f632c86550cb62c9416b8ad8a17702c417286d10e6a1c3285cd0b1191942de32c865708363e2c66a50b59aa60a3c66846ff8da6081439786fe9fdb195c32d8cff1fda34ea859d0b319ed428e0e390a2a1670a946a747158e721c52858c07d0cae196c1178214a15f407c05850ad809608cc855c1c703d142a636680b09fd70a940588feb0279429e0409082a14b034c13750a38cae196c040822d042d428602a80c30116018c84fc6b70d854276074811ea137115426b84b6a133135c621509780f2081284ac6630cbe195c32d82190491420e32b865b2105424e05a8274a1231ca438786c8a11f108c846c32506e1422e02781148d8f1cbc363508987360dda843c0dd04e93e9e30d8fa6a10b01f406982372049420e0e58218a10303ac092507f8ba6337a83ec61b0c7141ee36980b0930b33a47e08cd292eb195c32d89850caa27a483d82dd12e941ee32b8659139219544f490798c4a139c342507784f60a1a83ac2191a7d2ba617d86570cb62ba483a8f64a02b016432b865b1f8607c480a8ce495d3195432b8ae905aa0b745cc4ae98caa195c59c82d715d141d616c8ada8b9b404c29f85cca0e718942708684a0e301fc32b865b042941be0ca8ff49f83066c7e0506d80fe196432d80ed02e6056a835c27d05ba0aaa7ddc0d11f7541a621285d28dab1b5439e86b4a0cf33942c28cec9ebb3d7462f5065884a02fa831d05505f1418620d903aa0bf067417c505d8caa195c2e9505b8cb60be2820d0410caa196c17c90598caa195c82a5057833e048282ac0bd0ba5414e18580d7035d410e13d8284a08341040f7865720851bee39d86faa08319544a34c91a082324464a5051819e01aa827c0bd05f1413632c86571f16350a825c7390de941266678cad18ce411e095811ea08b03240628c58a08716e44a150418446087c67d46b78e721ada81fc6590cae3e2c63a502d80b240b281ec5851a5140ee7c58d28a073037c27e81b49fff03240628fff1fa2316281bc6590cae3e2a81ac43d036940ce0af813e99230874648503180863e02817c6570caa2ce42dd8b34a05b00bc030502b8e7a1b02814c5bb0b6e30f2813c0d5204b012c04e50238e7a1bf2358c6b10de9408602c9012a03f1b2c39d86bea03b01f4020809ca03701b480cc6630cc2010402181849fa310847e850178d9e02c280ac1b90431404e0df81f29fa301f432c86571fa1404601182189f8301fc7e0400980f2087c0628008a01f3e2c676500d80c2000c08f500b811609ac36090098e7a1c0a803c083200b108405f50038b72225a383c6dd0d631ce436746a98d621c1a004c2530cb2195c1358fbf0e02002402b86a9199e1bec7c582070b0a3352800c07700f233927ffc0cd019231e27ddc07d02f23eea36dc73b0db53ef603080b11f7a1aca374c7350dd13ff632d86551ff7066417c4fd78cb6195418482f28de33f5c3784ff99f7e3ee46d74ff78312047a7fac16d1fc93fce39d86f09fe33fa4331865f0cb6195c123824b1fdb02047f64fef84963fb60e382189fd71b9439e86cc9fd306647f3c65b0caa0c3417a4fe58cb619640acc07f02b13f8e32d8fe18caa0be27efc19d1f553f7607581208def1b7c39a86f69fb7047c0308fd98db63f5e39d86b29fab1cf436a4fd3810208527e8c3f707bd3f3e35886f89f9b01040354fcb8df202c435886d29f93196c32a82f29f83196c32c8fc083df3f246bb41eb83d600640f74fc98cb619547e3c30b05e53f1603f8fc09f8706fc0f84fc181e605727dfc26b01621c047dec73b0d953eee024809c9f73196432b841b1f6f3e2c6ce4fb5816a0be27d9c1c503f13ec619283749f5f006c01381e89f5b188c3414fab8cb619647d4c07f02b93e9e24c856b0c6d073e0e681cf0c253e9604984108acb18742b2863682cb04e40b246298c5211d27d1c6270d090a4e08e82929f43195431786909f3f196c15e82bf0502084a7cec1d304253e6e3168487023a11da7a8c6070bf23d42224c2cd0cf1110622080b708913e6634c864c9f2f11f47cac44d08c93e4e0e481c71f113e467c48f8f8102071c1094f8d85d60af2280c32d0a013e2e0418427065a0f8a329c69f0ca50b0632d82c705813e2632d82c09f0f195434e8f85859619e27c1c0b7017a06c27c0c0d700d93dfe39a86de9efb151c2a686129ef7109c1b84f7981be0ec40364f7781e2117a7bac4cf08193dce31886509ee3035c0cb81b09edf035c03543ab81ae0eac0364f6d81d604420dbc4cf082106ce0db80b503653dae25086529ed318543294f678c2a18bc3274f658caa195c32d8b569ec703640374f6181ba3d7e18a82748a03020c21383da89f7140427d86789ebb31d42588c7e9eb7108c1c88f59864a0dca7abc423073a0dca1d3c0db074e01b27aac423073a0dc27a9c4d3059e19e27a8c2cd1e9f134c33c4f4d877a12d22c8c59104293d2e0e582109e930ef42c54f478c1217ec2d88f45899e19e27a1c3bd09753d062aa81fe9e7f188431d45ed8c7617b41424f3d84ce179a0ffc1cb03fd3cee26b8f3988aa12d279bc26704493cd6219843717e1) (q (ReplayFast.packedGroup 6 0x195c05e8195051a030c0658009191e33bc7e885d315a5002605e86590cae196c0cc903705ca417400488bb1b02365c6d782a5027122ee00482e5206e066432c86550cae196c45d8b5316aa2d4433f8d0296a31954172865b0cb222ec5aa80bd051a032c82e819719be369423784e11b5613f45a848bb801206640cb82a519a622ec2378d7e9177066405e828d019600241528f651af9002605e8009051a032c82e82e50332065c85386590caa34fc6678d491a9e351433f846f1a8e0e645e0837106ee0c942a78d41070e3532172c28d0186032c81b819705ca22ec6cb8fcb08de36527e5c0bd051a032c81b88bb1eca364a45dc0bd00120a3406180cb20ba40348538d3d03323f24152819705ca195c32d84b10b0a3f2c6d3812f11753f2e14680cb1b3e02f47b2c0b5218112be27e844685cb40546468fd119ad0a3600480bd0cb2195c1468f8b08e22b4a146c1950012429c8008187017a0154146819703323fe47e580b10d9a1cf437286fd0e3a11c432b86591f1619547b28b57095e03a40a182a5054e36046bd858507920b9461e503b8cf617d25abccdf16ae36127b2c6590caa195c69f904d199e35246a7867f054630f25abc0e9054a050a257ccd319aa0f041e442e78cfe430a146c1950012429c8008187017a015432c8657032e06647e48ff91a7a3f2c05886cd0da21cf439a86fd0e1a41647c5900d202a0a940e08d97095e19fc7b2828d05cd070615286550cae196c2c284b316ae082433e81c0a02b336c2588cd4a01b36bc2588fb69ff33fe412b825908e236127fcd0a71a7e11c42394fed86f60dc22c1c4730b053f2e05e86590cae41747dc90c70d8d3ede32c86571f6d3f2632c86571b023e2c2588d7a9a7b41342588d489a0716146bd45839a7e09646c2428d8b060a3267dc0b504e52b4e00490a7032a24564ba906719ed0f262c283c888e7095c80641c38d6e1c9a0e0c1c3038217d2238c6550cae43121e0c257054a003c008814307820822148c21d14310a36148828d0be90a8e07484b10b02050c151847308e217d245ec6cb01611c2e86582511a7d1be632c86570836403a369c6d304ba097c69246d39a6e096c6c246c79f16365a2ebc6b321b50bf615382e58cf60b9209cc58516a500260cb8009032a061c05c80550cae196c6648ccd19b601dc09c90b705fa333c10c802720b2337c12e85d709d6032406190b919a1175e05e853f06f113ae7e581f285fb002405e86550cae41fc0048cdb032a332432c86550cae40dc66a84b10b0a30f433f8ffd19a50b9619083230be904e605c86570cb606e40df8219199d002645e82fd00120a3c48a8d030272030c14786c7051e096c05e80b900aa195432b865b1f920a9417281f503e214fc0dc81bb0bae08647f68cfb1a9e325433f908503422baa172c1870cb21bd439c870b05ca13842739061034a2c6a09cc28f122a01dc12d818700aa1b1c09c81bb03e21be437a872f0e721b4c38580b109d60b92363c65b1ae6358c18a90610d8e2b4a681c8bd05fa0024147891500aa032482c8d031b5e01dc12d865b1a7a352415289629a7b061c05e80b90cb2195c32d8219042a009c10d83e31f7e10746cb4d0380aa096c14780c920b2245403b8195030e02e47e48d030cfe107c85d4d038cae196c7fc90b30436085248ac25b032a061c05e80b90caa195c67990150dea1ce438582e50cfe174c67b41398caa3f241528fed1a060c548308aeb0272136c48a81a315cd340e69e90a31a053f2632c865b20762b62004c1951ffa33a445e811b21ae0bf486c8d6b001206547e48ce8a04b161469f4fc98cb2195c7c58d7b09622632004c19519d201dc0c380b50172015432b865b03420c5485a80c9049e41646c2841f1f7e086c10a8d3f0012087464d90251a090bf60ca90d505fa3ff467442fda1aa435c17d88bd017a195432b8fc9219241d40748077030e02f402a86590cae0bf46be80cb082e02c436586cd0d9e1cec39e87390d661aac372871d0dea07cc29f8f8b1af612c409f815f21120c7400390db86e60dec0325089816a02e402a8013078600ac01683e5013e326a17ed07500aa42240f986f90e5e40dc6bd841b05f9422605e86550cae14fc2eb8d850a8642246c142fd80ee061c02a86d30162032417e50d9a0ea01dc0c380550cb2195432b90d903e21be439786d30dc242740978d7f1f1635ec20d84b101622c9406584e11afa13f458d50d9817a195432b90c984ba432286bcffd1b01435645e828f21a91b1e03b825b0172015432b865b054a04e46a48219042a42c40dc821b194607c4061802d01161b1c37c50d58caa196c4bc90d385ae258a860c4fd0732111a81dc6550cb6139c56f48bd832a196432b8ce31ffa349469788bd217a12c481d50bd8cb2195432d90bd05aa0b645aa48bd817a195432b88bd2181418632c86550cb62b945c282dd167d22f66978ffd1a4a065467186550cb619fc8308d1b054a2b7c08e88bca0c334bc7fe8d250cfe097c830819519c601dc0c380bd0172015432c86550cae196c10c8215004e086c1f18d2909622e1469183151a3e03247df50cf80aa433a170c2a505c1434635b8704a0eb02e432b865b037206fc83a406980aa01a2867c03100c143366a790a31a2d432e12b824d1aa543262e98d84a18f02f432a8657083a36bc862c5550bad) (ReplayFast.packedGroup 6 0xbf62c290b916a60bf461e50338242429c215858300ee015405886d10e6a1cb4366873d0dca02dc09b80090cb2195432b865b216e0a8c6a482a516a616e45aa42a3a14e01dc32c86550cae196c33f8b55187a13b415284ef209a0a8c66781230362038c819508980a204427f3c18b031a3602358c6b101610a9e12a8fc2824304840048fe682430a9c0908d7d01c204dc00486590cae422482e81ef1f1642d66bd80bf204b196432b8081204a2112844c2a7024240ee2118d7c8243048432c865703c23ee46d7841d0d8d0786209905c82430a9c09b80090cb219540f0905d024234bc6968d3705cf19fc070884d017d048615381e120ba1b4c09b86590caa195c32d8f8b024240ec1528b5305ce2d5281dc0092076420e6cf8d4901c22f0281dc1370012196432a867f109a1bb606e80be8243062c03b805501621b3439e871d0dfa1b9409b86590cb636940908fb701c20a940df83c107861fc40a0820507ca02240af821b014632a20f0c18b054e04dc03b80550cb2195432b865b017610ac36980b10d961cec35f86b30dda108c6cf8da50cfe2d541528d452002428c10c8215005a343400c80230372086c86781e10116040c0af810f19793fb639e871c9783020405f432381060f7a18ed08307850a9e09b807700aa196432b82a70bae0c8c6c0818d1f1635ec82e86d303de02c436586cd0e761cf4359871d21720c747f690828baf196432b8417082a1b1a191c2a720ba1b4c32b86591f1601dc0c5805501621b3439e871d026e195432d83230bae40ec1528b551782062c03b81370d9a1cf437282a50286038c0048b5782462d5a81dc6d10e6a1cb4366873d0e3a062c09b8077218604822ebc37b063a0dc2191c6570cb23e2c366873d0e3a1b940c5813700ee195432d90b50bae0a945aa814102be0c8c5e0c3c921890c8e00483231aed175e32b86591f161b4439a872d0d9a1cf438e818b026e01dc32a8121217619fc2768bc109e240ec2eb8435078540ee8268d4707860e4c1f38d4086470374844432180aa02c4365873b0d66019400284ea85cb03740d842a7826e01dc02a86590caa195c05d841305ca36040c68f8b085635ec36981ef01621b2c366873b0e7a1afc372871d2172001c00783210646050c8638d3f054e161481d8c3ca18f195c32d90b1042a326c10d83e9011d42e61e483c31a7e0fa48588c9a85cb104c09b807700aa196432a86570cb6062c21586d301621b34368873d0e6a1c743968f8b05ca42dc85c90c3054a0f245aa90c58cfe365a861c42d0cc2196432a865f217619fc276843107862fb482690b1081942ee6cb8d49078642c41f48ca2a173015409b842b082601dc0c586d301620024366873d0dca195c32c8f8b21720b941bd86cf0e721bd418e801106ea14fc0f950b78d9a1cf437e86e5031601dc7db8121078242da85cc18b00ee196432a86571a5e34a469b867f187a0a8c0938ccc85cb195c32c8f8b0d9a1cf438e81370caa42d485b82e50cfe30f45e0836f0b6e30e2172c18b082602ec09b807705c942de366873d0e3a1b940c58413016e02ec09b80771f6e04841e182a507ca0f9c1f481411b2232a40af804d013d0b961728d970792352285ac6cb0e761acc8415089862a06ba842c67f1399420e02a800700c941fe64d90b11a7d41d632c86572083020c1f15001994242c46a24fe39a9e42c46544d73870210e2355c0b704e5048636787390dea353c04090831a6e0b4c369800900aa195c32d90cd037608640f88023051e048466f42e3851e3f6a0e0c25104b6347a09bc6570cb23e2c17181370192358c7b08d72826f0b8c6cb90d71afe0b8c6d7841d00ee01540c5825f01621b3439e86fd026e429c0e08d48826f35fc1718daf083a01dc0c5805504be02c4366873d0dfa34bc09b8d490b0a0a940df8208826f0b8c6bf8daf083a01dc0c5805504be02c409b8d630bba1aac6cf4f658b0217d26c2c62d0be91aae00483bb88462d4209bc0810d9a1cf435586cb0e761afc171807700aa195c32d90b1042a0864651821b037200b4386808b077604dc00947ff81061ffa669c32701a610423ffc42101c202fa0f7c1ef1b090b8e32b86591f160b8a386c02d011d0b8e1718d7f0962367400486550cb61c347b28cd31a86195432d82a50cfe1ffc7e5c0df017d3d9621182e29b5702dc13a470d9afe12c46ce8fb9031a01dc3868dab0bad1c3606480c31ab242c464e42e38962364c0658d7f1b3a3ee40c680770012195432d82e30bae350c6698d931b3a195432d82a50cfe1ffc05f80dd0bba35622ebc0550cae196c0409083043234a401381b9038e097468480b100621b2c275873b0a7e175a171c4b11b26032c6bf8d9d1f72063403b800900aa195432d80b71b56350c12c80b10da21cd438682e305f23f22171c4b11b3a09646c9818d054a19fc17182fb0bba09d46ac4dab817635fc2588d9d1f72063403b800900aa195432b865b2106086469480230372097405886cf0e721bd40f8812105f240541478d7a9a2300247f142e580aa195c32d9083043234bc0e3825b05ca34426cac0c901863262146c28d01612d46331865f0cae196c0408215043202fc0e38b509aff195432b842b0ba5340e10e904099a70be46bd4b5181aa092a569c0d1017d22ee212905c85cb02c4018828d8d9e1adc03240098caa))) (q (q (ReplayFast.packedGroup 6 0x3e2c0f0842307751c062118cee88e702ec6bf80030012196432d81370e16429c239831d0e011c2e00181371afe1b4c06580bb0012196432b865b0e023f040ae802301c603b410c8f8b03c3104c4ba805503c201e405886cf0e721b7438385851a5233542df8cb88e0f015466f8cc70b7e34da0f0c4130176015402d81e11a36333c03d828f01621c1c82447018196104c05d800312ea015432c86570cb633dc7c5906719da428c858821500f63384647821b016200c41f4901f011d1b1e32c865b0176175e004831c8b9b161466745bf851e411a2c1cff519510f2633086590cbe01fc03e8083191e10344118cec878301fc37643bb8006002406180cb19423fd4677431d82ba0bf601181f885cf000c00486590cae196c6748d3f028301fc0a041e18006002432c86570cb633b46a18141a022057209bc18f0326336c7e08cf280073ff400140a58cb60502001c31d026e000c06480c30196078417e86590cae0b9c64d81ef1fa202946bd42e78cb6196409b82e7063b04dc00180c903c2196432a831d1aa635a48428d62863b000c061907f0006030c06581e11fc6002409b86590caa0c748429082863b04dc00180c90186032c0f0842305fb35746be8da5200242ec6cf41e19176000c06580c3019204dc32c865b1aba35f41739000828319644bf4121843e2852008d0bd20c1000e00180111f7236bc20e86590cae1b1a008c1e100071954001800920b5000e17e8003024204dc03b80550cb2195c7f3831d214e1c2c05886cd0e7a1b9437e871d0776160c0a08d7d03de3e2c6bd90250b0a0f241e3800f00220f9409f820702be086c10f8c9b01aa028a0a0c70b1fce01dc32c865b054a1fc40a181410b7e0034073815f040a086c10f821d2186331c6548d17009e0f022dfc6550cb619645aa865716a616e46d245838776000c17e831d214e04dc6a78d45216e160c2ed8d4c8b070e6c2a783768777000c7f3807700aa0bf4090831d214e1c2c05886cd0e7a1bf437285830b7e0eec6be45bf800604dc03b86590cb60a943f8814302820034073815f040a086c10f821d117632f46508d0d20ba013c05b809c8b07429c6a283bb884a11c218ec0031fce04dc03b80550cb2195c18e86d301621b34367873d0e721b9438e86f50776160c6be8d2503de3e2c6bd9013079214fc18f8f5b1af1160e09b86d30cb2195c32d82a516a640dc2c1903d1a6d160e7f38077026e0a940a180e30cb6196432a8b550012015480985bb16ad0eee001812100120eec6be903b16a234fa1ddc003024200242c18d1b077634b22c1c0031fce01dc02a831d0da60bf409b85bf0b060c7400181370012196432a8d4f216e04e433f884d1f9516fe32c86550cae35146d29029010202c4365873b0e02195c32d84eb037242f410b821b04d5160e04082fd0cae196c85a43c181aa027218ecfe7063a0f0409090cb05fa04dc03b80550cb2196c05886cd0e7a1b9437e85831a4a0a943f88143028200340af82050436087c10e8c93204e33e22c1c6cf0e721bd421280550caa195c2e643c1800604dc32c865b05ce35f218ec6550cae41a417e80030cae196c6968d451afa096c04082150316413217ecffd000604846ae831d084604dc0048d6305fa2d4469d431d8242000c45d8d5c8007175c00142a3854a0a3c56c40039a22000a052c5851391000e18e85dd1afe000c853858300ee015409b831d1ff2062c05886cd0e7a1c7437e86e50d961cec35981350781000e7f38d7f063a3fe418e85dd0b7e02046bf86d300ee015405886cb0e761acc18e82a31f6e000c032837b070242346c8400380ee015405886cd0e7a1c7437281370056001c001802d078604fc8198ca907ca057c10d80a48b7f35fc36985bf06390a8e18e8d7f2172429c2c18ff9031601dc02a80b10da21cd439686cd0e7a1c7437e86e50d961cec35990a7016e35fc09b8135001204e415183c0a1733f9c6bf831d0da63fe405d86570cb616fc85ac215209b086c819c07700aa04dc85e8fbe8b7f01dc02a80b10d9a1cf438e86fd0dca1b2c39d86b31afe04dc09a85dd07833edc6a790b3078216fc21983c2863b04846bf86590cae354c6b48f8b1ab2358c0c5807700aa097c05886d10e6a1cb4366873d0e3a1b2c39d86b3026e19fc2768437086a0c727fcc5dd03dd16fe09b807700aa050c001806485fb354c85d8d6885cf0a944bf4121826e002432c86550cae048485382e70826175c82e8fb905fa07bc6cf80e1017e21342df884485fb3ee47fc42e78012195432d82f905fa04848538137001242dc82e90b5209a40cc17350b59afa07bc07087ff216940ce32c865b054a42ec3f8903285cf196432a8d4f1a7e0b9c6a250b7885642dc85c903b218704e485dc6590caa196c152867f16a942e621584231b4942de2118d44a06702fc0708da485fb0bf47f48fe685fb3444819812105fa41746c0904da14e3fe609b81398cb2195c32d8d491b5e3e2c15281391b2d0bf603b8055206604847fc80b10d9a1cf438e90a7026e196432a86570cb6413485b8d3f03de3e2c17e8d7aa16f40cc09090a7026e04d400486590caa196c06e80bf0fe2213433f90b2a09b40cc82e482387d2208a819c0090caa196c17c8fe70242429c2158583026e01dc02a86590caa195c32d80b10d9a1cf438e90331a7e07bc7c58d7b1b02) (ReplayFast.packedGroup 6 0x32640208fbb074e3de46588d571ac2118c5a546d38006319c6a480df0da606c427e8d4708de333c09180251ea91b4e80c8f6e8d8f12c4008409d825202742ebc1e1027107be10d901d1f76057c65f80e7027904e633186610cb2197c32d8247081a04e415285bf03de35746cf821f096228522dfc6630cbe091c32c865b1932328c2588a150b073244276c0451edd07be32c865b07d2284c5a3821f0962358a09cc6590caa196c64a8d491a8a12c42df409d8382062c03b800318ca31e46338c6b00b2033420a82a5037e02c4366873d0dca1bf4102821b043e087462c8c6300fa012c7dd80d118b60274073815f027904a600186570cb604a405c8187027233a46768c5f19c601ec02c825b20b2245467b90a32162085410c841d19c2323c10d8019006e07bc1f180c719de33cc0cb8f79199211bc67841ef8006317c1f583e919d60e9c677413982723d846b54139825202e400186070bfe195c32d86dd027231d46948d9d03de335414784ed1a86086401387070aae366c7ab86d289db367432a86570cb60a9456f85b915b504e62ff81ef0dba04a40c380b90c0e195c32d81390402428c85882150432086c01384ed08e61c1c2ab8f5688e7000c32c865518ca31746438f5d18fe0a3c23944ed80ee181c2ff85830e0e155c363413989da0a9409c85d68dbb416409443c98cb2195c32d8adb15b20ef456a41ef832e04a600186610caa197c32b865b079202048588219003235fc0948ce919da317c6718cf7191e036405f86d90e0e1bd43808cf3081a33d41f4867f0a862fea094cd7f0cb60f2432b80810432000c0948c6f03de036405f8707207617646c1412980ee35fc32d83c90cae020410c8019042a086c85890a30402062c36c86dd01b204a405f86f50e0e1b1c6cd8d9d0da717646c946c78cbe198420686c70dbe1b4c1478d2d0bb234ca369c6d30b6e40ba36fcd37051e1b7a383c0d900320e8c03746f581b20dbc03746df8cb236947f1900d07d22c0236ec0030b0631d236cc0e1084602fa2c1c003190e107463280590b051b4e32c8657163e2cd41de8b068da311342fa41298cb60f2432b808102520862367c65b0cae020410c801900d51b1e32f8661081a196432a865b202a335c64685bf87d22d1c5f682dd160104a601181288b07000c6328c7918c6316412d803707d2031c1f1d0af011d0f260018127079224542c183e318de35ac06c83150b7e06ba1f1c6550cb60a941f18d2919aa367414790c515bd0f8e15286590cae196c36386cf16a60f8c2c2828f1a6d1b3e36586c682731b2c09c801121760c546bb46cb896240541478d2e8d8f0a942ebc6590cae196c56c8adb0b9b12c42c28dae8b7f40640354583879224540938d3f09db346c6678d4f051e196432a8d491a7a11ce33f8b248793049c00186610cbe22ec276897519d233b462f8ce3199233bc06c828f085602fc03e8473079113b609384ed085622ec33086590cbe0a8c06c80bf00fa10342c18d7b1f9235f44118c9a8b07196432b865b054a1f3c3f887f90fd240541de828f1a510a8e00186590cb6319462e8c6f1eba0a8a276c8bb0006198432c865f0cae319c69f8d431a36333c06c828f085602fc03e87e10fba11ce20683bd0fad0f0600186590cae196c6378c75190e0a942c28f5d16a50eee09180171edd0b9e36887350e5a35240018c671a86353c20e8ce51a7e196432a867f096213b447184ef090e3dc46a383a1203507860209050801b081400681bf028634a42588d2e80131cd436c40038cb600247f086590cae0f041dd8003078233a432c865b00fe00240ae802303c207e469241e180060f044c281e1032236020f0c1e10782354c001898519d2196432d807f001205740768cb702560b9c81686b30e761b2c127807b00aa02c420d8d808783195c32c8f8b1afe0f0485384730cb2196c03f85d68783000c09b81e11afe1b4c2e686590cb601fc004815d01da0b9c7e083c11afe1b4c0f085cd0b0616fc20d841d1b5d16fe838807b0cb2196c03f800902ba03b407182e71f82015405886cb0d9e1cec39c86b30dba1c1c2df86c720da3334655812b00c11b1e03d805501621b3c39c86f50d961cec35f821b12ea3efc2db90bd09d607d41de800503760a3c0478ccb046632322dfc05519a232c42df8d1e8b071b7c2c145cd800633dc2398ce719da338c03d841d026e0324001897500aa1734664828f0b6e1ac22e6c0810cae196c808800902450f8e2e68cde87bf24d449982d7128d0f066948cd519720a3c0958fda85cf00247fa8d9483c325d432c86571afe07840f782e70b0a0eee7c58d7a85cf0b9c0f0cd7f0012198432c865f0cae078436390a707820eec239842d01060f7c1f18cd3017d1b1e32c86571f1635fc36981e100120f0436346df8cb2196c03f800902ba03b40718fc112ea015403d841d0b0a346c6568ccf02560a3c08f86df0e6a1b4405880c31fea32522c1c003026e196432d807f0012057407680e31f8201546a78daf0e0e01e47dc86df0e6a1b442c180b08d8f000c4ba805519ee338c676847300f6107485190b119c2323c09b81bb018616dc27545838186160a239c0031229078623981e11afe429c36383bb800625d40048cef19ee1ffc83341e1800611cc09b80bb1afe002432c86570cb61b4c3808fc102ba008c07180ed0432)) (q (ReplayFast.packedGroup 6 0x1c62384c72f0e6d1c1e39787328ddf1cbc37747018e6a1caa357c73d0e25004e35780128d5b1ab400946a78d4e004a153c059054d1bfe07480571fed1bf60cc90528df302047ce46f58c2a3e62329c6150ca51b9630a8f7287b7020c1ed40a180fa028229bc6170a6d0f7604183dc87c3020c1f0459f8cae167a10cc0810431084604082108427020410946e381023d2a10bc081042d1a5e32a86968d2b195434a46918caa1a4215ec65b05791a3e32a868e8d271954349464b8c2a192a260c6590981168e32b85a28987196426144c58cb2131225fc659097d16460408590813f01f404f40a380fa028a29ac6170a6914f630b853c8a73185c29c453b8c2e14ea2d0c6570b41169632b85a48b3b195c2ce464d8c2a1932328c6150ca1193e30a864e8587196c16142bf8cb60afa15dc65b0575055e03f815682ab01fc0aa415b80fe056a263c659098d048604081208007000c81f46df865a3dea36ec0451ec50eae02383aa8da7000c64346cf800631fa366c00318f91b2e0018c788d8f000c63946c1800631aa2ebc00318cd17360018c648b7f000c63145838006316a259c00318bd11ce0018c8288e31a6c33c43fd8b5a19e21efc51f00510f260cb81268783065c1dd43bfa0121bf21dcc18b00b20a3c84e43a782f2012408c431d8cd219dc18d42e79db20a3c74242e19fd20032151c70f0e410a46021806a82bb1afc058c73b0dc5004603a80c5044600dc045400d8022003403f80030cb2196c0ca815d002e3dbc63a8c6f00f606547f2816b02be3fd47e0800318d631748228c5918b6094402b818f006a0a4404586c10e7a1b34058841b18fd0a46001821b043e41c463340118022003403f86590cb6065418e42658492034c13a41c1804a0d9a008c00d00fe196432d819502ba008c00881218cae196c10c40118cb2196c006807f032a057400b80dd000600440358c6e8023196432d807f032a057400b80dd1fea25d47e08011014b01ac04ec00318d9004606e831500d6004400186610cbe319463a8c5d18ce0a3c1de8585013a321c45d840c813b0274570400d801a429c052812112290296052800d0382354c0018c6f01ae429c69f8d7b0cc6198432f84ed00d63414121804300824064023821d196e326c1488d788383000c63780d7214e198c32f8264814b029400680d700d600640fc40a5814a003485381c10006319c06b8d431a76198c330865f09da01ac1218043008240640238cad192a32446a08291881e05841f589008383003485386630cbe03740e082659f6608547e68248842b037413941c181ba04a413a4137832e02fa094c003062a31b2090c42b08e100360068ced00f604a46748ce303820484673800318be198c32a865f0cb613b410a8ce119ca090c10e83de824333a409b8ce700b233cc37c800318be0bec2768ce102420784647400d825200346bd8d810962000c63784ed042a354c68286630cb2197c69f8243043a24ea102c04500dd027632a83c905ae2c32036c4b30be9003603681290006003463a8d9d1b2e19fc10a800318ea13b404e400d801a000c10286c718fe085606b86ce840b01b4006821504ca3524152858515d20812132c00d0d8d08563638dae801b01b409481c1031601dc00182fb001a31d46948d591b2e13b402c8fb91a1204840f08c9c813b34246ac86630caa197c32d8d4304860a94148400d825201b4006809d03de07840018f5d18fe19fc32c86551399048611180c51f7d027604e82fb0382062c03b8003190e36bc2768fb90242078465441219a2e03141118214813b020400186570cb631ac06b84ed013a00640209095042d0276001806b18d50036094806d00060994151809d05c2319468d8d2f0bae048400690ba813b04a4331806d0cbe02d40cb81a1013a11cc276824320390b86094806d04ca0a8c20e82e101a201f403681290cb2195c32d80bf05ce0f0415285850bae00345a942e78006319c21185d685c30164094826500da07040c58077000602740908c9518ce031406b82e701610a8e00186630cb2197c32d8c871a9e42cc6d784ed0962090c68b821d142909960018c6b1a760e9c2eb42159a6e01647df42058cb2195c32d8b3f0b9a2d020f7c0810cc6197c32b865b1fde0852036d0590cbe198c094865700da020432d82150432071c12580d1027310ac05f406d8cae195482a806c813b04a404e812105460e9c09c409d8cc6197c12380030cb2319c69d8d1b1a92333c258828f0b062822036c1290382062c03b800300da31d46948d4300b206fc15281e11a86356433186590caa197c32d8247193a087c0628a15040a286437e873d0d9a02c42748d9680db04a404e86d3074e04840f080a4801b01041d382a501be19540e0818b00ee198c32f865b096234bc02c800d0e7a1b34379870903de02c4170806d04ca3f0c27682d904862862036c2a501be195c32d8b41077a2cf481a806c85c307040c582fb05c2049c36541ef80823de46d386570cb60efc1dc8b49073a0ff48188d8b197e118c5a6400d80ee1b9437e81ef001902960018f5d054a0292090c2a5025207040c580770cc6196432f86570cb6091c09085bf043e031450a879d142e12c41df8d2f016206fc37f41218006196432d8f5d024231621d3c2a50cb2000c331865f0cb631ac6b184b109da090c67f8a150442) (ReplayFast.packedGroup 6 0x133433c4629889a18a27e1c10719cd0ece1d980709f730b1c15e415d818e06340b084b1142e05747dc48bb887222ec39348d5808223527e0c42b06e53eee19383da9f73039c0b0813e839f073c0fc4f4f85923d3a7dbc4b102852a9602b819120f50c4618583110575248e19a8612921701441b348d5819e01ba452c4290b2a0cd41ee4873914a2354439810712452356081810911a92296452890b020a2a927cec65b058a19e27ccc6330d1d3e163518f849f1b17c41444f7b868a3de628485289ee717ac2334f718a5617a431c4f6b83322f027b3cf590bde161a31bc61b0c6d11862f784610a59367e2898d9e99bf14dc29a805319bd3d8e3348667079a10327aec5090b0d3d6626d84b49eaf16dc28685869eab0b3c2d8809b048d0d561aa835d0051070600b81c09ea30b641804ad98106020456c4f4b863609842f14f019da23b642c28ee29dd716d42f14e858c6236be350864c8def1bdc0324da78c5e1a4a6d2c1051aed367e2b885349b3b18ac28685f49b370b4c3484d97810601fc26684c29b2b09cc18d4d93886a13ca6c8c47909e9131e041807f0c06131a6c5c0ff08d1360e1a385289b030d1c2324d7f80fa007400a807f1afb04540c24d7b83ba410a6bcc4d3081935ae24887ed8c3e18ea3edc4c90e9d1f3e03e8081048e09042d78d6a8f7b09e408182868f6b09e4143478781fe06123b0c5090a551d3e041807f09851d2e3a5877504f21d843a787ed0ecb041c1434761a0ee1e1c08387468eab124c3a6c44f08cd1d2e3e7874d0f6a09ec14381070fb51d063a087610e9604243aa4761820a040c3de47418e821d840838764852718b41494d77889a120423344778c5a047424084769ae7005400f81e89ad7005400f81ec9ad3111c2064d6389b612da6b0c02d00c6427c3864d5da17e3f6408f4d59809a02826abc9b9134a0d044ce4d538b7a3eb26a7c20305511976332865d1a9b07440e986129a9307140fd47e1864a1f826a3c25b0326405a6a2c0dd1a87066405f4d419e1a0e0478b4d3f89fa129269ec42b06ed34ee1168d37838e0842699c199061a0bc2697c44f096d34b6284852c9a530fa41f38df09a4b099c17f4d1f9bee04bc6f04d1b852a193a68bc0df01a237d2688c02d07d20232686c38b07023a4a684c18901d204f2682d09f0115261601e89848dab0e1423180630daa043267fc0f91f5133e6192804d080a02842d7836699ef1a6c34743bf849a09ac1df9096840f09340de821d040d03ce0cd80f302450da6213836899eb067415b82f099e716241698201057533c62f4868099df080c2dc8eea99db05f433c4ceb92be159c4ac4ce987ce13ca673c44d08f6119a672c5070a55338e35086788227046400b811299c303542224369865a0dca1b0c36100360da266fc32706c50ab616b82ac99b701d403c8ca299af053c0c24cd5841e0b02669c5b90b15334628a859c999f132c1e984be999b1334665c14f0981332628c8028998f136c25c4cbf80ee01ec63f4cbd8be60aba65cc61b0c7532de28c8517005132c6300853a995b01ec03c858a99570b1c33c4ca98352068c05f4ca384ce089a650c10902d1326e23f863a99330b4c1804c93841e167a648c27b055d323603d80751919323e03d80791905323621a83f0990f01dc03a8166990714242c64c7f889e12ea63ec2b720bd2b4e03e8ad298f3005c0f44c75864a0e4c1b84c738646410419381b698df185c0f64c6d806603241c380648a37146c2ce4c6b8082027a633c5b1081d3196063803907da023a56ac5a715a9318e0aa815901f612fa2a9c3b100e1154607082728a4300c403243df8a420f7a198c5510aa6184a197c331065e184a62fc07904ae3faa37bc6f103e50ee614783b90dee07c262ec4fd0881316e14780e5054e1bdc08f42e785ce3c0262cc319062619e25abc42306e52d560cc82f096a706640d74b51874201ba5a6c0e104e91f861ca83728e53013c3f08728969700b41c083ed1693018c5a3d09f01192d062d485a2967f145429a4b3d861a421a574c259202d2b7e17480be95b717542e98ad98a36168a56ac5150b4528660118114942f0fb40464a15816a0bc21ffc02703d908fe2118370847b08fc11e8678830703540c183ff013d284e32484a8930b118c086497f9f2607a24bac15f022d00260048012922b0c941bc4901837e1bec10482a105e1238e150813c917b1bc415348bb8d6e0192426c42b1eb109162d582428483091433a8240904716a433c47ff86b216b47a885348fc3008c08b47dd8d6e01823ebc32506c91e762d5824686570c2c14a432986560ca4309473d831a1c62345c68b05ed1cee34c8f668e7309e4142473781ae0a4239ac0c5006e088c3974733889e1cc619f84648e5f01d480543e380ea0f8a275c05909d51ac602c86b08e5b032c6b9472b80ea4282386c0750e191ca602781e88e43196c7c6471d8c2a3daa032c05500c9018602a806080cf0154033406380aa018a09ec077027907c602c81f0811f01d4047420780f2081a09fc077027d050e03b8142811701d404543c580f60f120fbc05903ed07ce02c81f283eb01640fa411f80ae047a1e1c07b07850f1e03d83c6811b01d4046420980f20822356c7390d591c6e39c87308daf1ce436b47198e7622f2353c73b0d4d1c4e39d871a8e1f1c3c394470b8e1e)))) (q (q (ReplayFast.packedGroup 6 0x404616290110d3a4432896ca45185e43f4590512b85b241ca894c1dd1279449e52390fd1645449626d8fd0a24707744a2512184263e2288fc6050579447609a911b85a60afa88cc60f0575445e0818168a0cf419c109493583ba24d27d2c4d31f4941b6586906d17f544561a38345174d419e28c90669e9f196c7a751138b7a4446311868088c311842fa4f73820e3dca887c135057d2aee0ee87608f4b19fc17f47a1820a22b233ac7a51566421455d42178ce619d410b84290f41443617587f282a3054417784c10c061a4a885c5f10b0d332629e853706be3322884c73916291c6e38d901688eb189422684e108e9054e16484cb02a60f2c0a7876b098218343088f91057a14ec1af80931ed5441e3078f90a20b075429b5103889a119a87dc4bd0c2535f632d82c9029e43ea049c0931af9440656085bd157543fe317868e8c3b16d42c3455d8c3a157287ec1dd0e711dae26682c90ed5248e1998922a1eb0b1467147a58a1a16f42c3426f81c209ba157d0f50f4a0abc164814f1af943ee26085fb0cf143e621480bea1ef180c26050f58046084a879c04b013d3dce7b9863aa1e30d1c08490ef850e17cc23450ed885a140a875c2d305fd43a60ea828482a711740a984c0a1cf1814390455d8aba18e2872c4e109e9438e196842707b91fce3f98692a1c309e422a85f4a1bf2c3c16c8c0a9957196c65540a5862a029286ec4d709e9436e82084210821436605e82f6a1af0b2c67150d58d32369a867c023043142e605e90b8a19b067417a50cb804a006c08a50c980463ea2863c6150d3e19e2862c62705b21a0a861c69b1f3142fe34e868ea17b10a485c47838f06163285dc1d3038e14da85cc219004e410284bcaa1212e2aa285bc491092a2f1285ac3591b3d42ce2f98466a163037c223501185d64042857cc57210a30ea84bd097155918f62b3863ca14717bc2c650a18a0e156c29450138ade404a84ec6231fb1425e6728aa291df30847e188eea12b16ec5c848798212041c43c4f3189b610dc7985085889e3d62438c109020e21c2841c4e71e0935066a08dcaa0ff006c0f6507b84da092a808c69d2021338e30a8ce2a0db09e46ce5067838e14ea830c5570ae60dc282fc43717a5417621e84a10a0541662b98556a07b014c208502f9cb639a433f8e64a037065405f5015821211aa7bdc5691ef52ec62418bb0a0231a54349863320a1403e05a8219004605527fbc48f09222a3a7dbc44d1b3922ee06588ba98bf062c62f472f818a1cba7d0c6232021351e02c8d4698b7063c62d43b984b60ee27b3c5ab205d340e073901a806f00dc80a4ce58b723d9a668c18d1f6d285e0638a1688ef113423b4b4b818e2d2a395c02d0e551dbe266876e9997105481e4c8f89a63fda427c55b19c91c36061870c8e430b14390471d8d3e1c72413c0770cae196403d900e82b7196432d815b004a195c0ac80bd20820674006480d8b4e33423d8c6991a05060e02481828df3165c37c47ad8d323e82157c2af0f4a028210bc32307ba009c1998ccb042d1e9600c82128f4319cc333868f0d2a180c15b84c08f0717bc25d476f829e130a33ac6750ce61dae0a784c10c223e222c5c07700f23242157c0b70426009c1ee41678ee61e842c580770f060abc03a8c8d0ede06ac0b3876a8f431dcc3c1858b055e32343b781ab0ee60abc3c185a700ea01ec1f9858b191a1dbc2d583e5022606b405187b110e60d1c3b181030ea51e0e2c582af00f601d43d085ab0f060fcc1a388348f431e842c582af00f601d466d87ad07e60d1c3d247a18b1620442d585a700ea01e43d0905d10191fce30282ba8f6301ec03a80791bd2164c6f947ad8f061eb42d387b08f0716bc2d5885e8edf01d403c88530b56169c3d5905d109d162e157876f0cce01ec03c8c8f0b16334c7ab85b50f1e3e643d985af10c51dbe03d80790b1601ec03a8079044e17741f842af8cce01ec03a8079055e169c2d785ad10561e8c2c58cd31eae16342da882d0f1e17c43198691044e0b4c13388011a9e4162157c76f0cce01d403c88270b6216a43d6885f044e099c406807700f601e42c58cd31eae16342da88630f1e17c43198691055e0bac3f9476fa0be1dbc2d88782a0bf01e403a905d83ba08a282dc1071aed41663f382eb105941563128680a0a7008c00b81eca0a310a42cc85d0a09b1a6c3495049868e34b281ac5692069411e5e68bcf0b6e2f4a5e6c5bb0b722f32822c99f206b15ac4ee499b868e0d144cd4c6b805a40d20f8c1bb04b607c2067c0cf18d540fe063841907c5147630983290a3a00a281ec31f07ce0f0a17cc2f905ee0b147c4503b8a923f0281bc1cb042540d60618d0500c140ce07d84bd1f5140be1078242a05b1204243848d182540a613c85f4a04f05b404f5025889e1192810c1e90a75407e1338304a03b05fc33c501b806a0584086415d807a057280ac223011d404e2898534a02316ec2a2500d837e13aa805c1dd0515402612a90209a0718bc32545d79a06175a800c5130a6d3ff612d82e28fbb1f743614ff987a616727fbc5b1013610427fac1dd0a5d1bd631786f49fdf00cc031834f869e3fae35786b49fd316bc7c34fe58b5e19e27f1c6af069937366e68e8b025639927f0c6270d013f6e1698fa29fb316ec3404fd185b23e8a7e6c4d303613f2e116826e9f93) (q (ReplayFast.packedGroup 6 0x11942f5863a86930d0c22784910542409479f8349067e0cec3ea87d315f2280c2338f431e9a040426e813d0dce17b41f8c1d70d590d0e2488f3f140a2bb42b28b070c6610dc2b58f3d22ea2b8219cd16315e6125485b851d17422eec5128815102e0ef413c8621089e31fc14382851e9a17d4073810b03ae06342878012801311440438453162e30245db8c1f106e28f441c8bdf04f210c41de83ef07e20d0c19c84f709360a1c14281d704421e0c07380091a05114e2298499161e45045d644998b8212645778a23176a09e431083bd050a18e40ea8559096a0cdc29c85131eae2eca25ac3bd07de0fcc2788221214612d22e0cf3f15de281c2188565162618cc8ba8ae304ce450a229caff22822e72228cbd918262c445d78c03182218841de863b22aa18e2043c2c917721a941648637178e2efc5918c3b108e21245238beb187e123c19f843104f2119423583f509e60fbc2f7845108a6042c043841b09ca0a140eb82210d5a16242e09016978f46ec57e8bc71793123c3994bc797aa42145e84afd97fa30045858f590c4e136c13c806d0b021a0231bc4911e7e18dc65c8b248c6f124479f90250c6e0cfc57e908515f118de5868aed0c6e136c1bf84f28d4b0b245dc815f05422f245948bf1178e313442c88571eee30ac62491bf04f20cfc3138f4d0bea0ef41f986a5031a144428780350202004e09e86e900252f265e48af3092a42dc5d08f4917752bce79f8b0315e61ccc58d4bb9982a2ee46058bad1f4e30225dcd1c320fa12648d98bb8a387307c5ef916f184541f683e8f3f162a45bc58c507da3662f8260acbd918262c4460a8baf180630441de86210c7641f48aac38322a93e468cb8f91224214ec00c8673237947065498aa1212f2aa41de9096a37f2fc47bb8c2b1e8631228dec18501a202828ddcd6318fe30041de8c56a2c72fc45e38c49067e458a8dcc44f1e8546de5ae833f16c946d68cb8f910a6d46ce65c8499173a2eb48b78bb4a10b0ef48424bc9979230b48d984952049358e2278d62a3672fcc19f8bc89f27146428b918c981f0b248cb85ad0a6a14dc1ab8f9323192ece5d98499181d46c63138682a1b7134c2d6801b01320d7c86d51ada15607a414082baa25f44bc61051978c1e1464890516d8592408615e82bf0502084a7fbc115232d3dde615844f18251a962348c128d131a245478483157d1a263448ff709322a12344ca89092a2a8a28ecb11092a2bca18bc31702a716b40a9876e862f454426985ad0c2e196c810835706b20d7c18b86a51eee35a48c4918d0d12008c85d851d0af535a603e8083016602ec6b44689859246248c682bb0d1245b2352c31720420b241ab835f09a6461c1ac918d22da18cc1ba4317a0420d7c1ab91510d4a46b418b51af80fe46528d6c2c9061e05ac8ca5133a176084a18bc6a522a20c5c81082c909a6461c352835906be0d5c8a88489061e46b48d78605057a052c0b69132a35f46348b6c02308be45b28d6d0372357462415d4489891211ec242902d11b51226244847f235d44ce810835f06b2134c2518f81024a16b48d59133081a10b427b4489982612245d746a58d4a4542833c07f003e4482810c5ad235a408483351af88fa2f1a8d5ce891dba372c7318f03051e04ac45a5067a2a216b416491ab0c0a1a2483382baa357134c2d690db235601f404c916d231946b62d6902122a2134c2d682c921b601f404c9067231a1a94140830f057546ae164860d0c22117c29d814b1f214086013801b0a2e40828d4c7c32319469e3179174a34b29a479d8a64a3470c8c8d0c42921fd466e4548a692336467e22a8f9aa33b14342db85889df727cc55a8a77150e2acc13384370b6e3bea7cfc2ef1f3d466e26b8ab4a333138426b8ab8a32f0b248c181990579465615e82bf010246228c8d191050d464e03f8081057d46462f982792301463e05980b90369463616491890052462e0a59120a2c7458c615518985020a0c014518780fe01f40c25177857e02048bb50e7a1ce45d28c2c4371e79460e0c280d1036946065918b0b166e45fe26b8f4c9e770ef479d50dba1b6103a06ac0d5088d45f634c8d1aa2f7282c6928ae6a2f329346928b88a2ef0bac7cf46f985761be430951758d3a0bac349517396363d0c58151718b723f828b7c3bd1eb145b630b865b05021464309516397e2458c5e3516b877a33928b4c4d709e5459e27091658c4a16e43404cf38a1a16f46798faca21f17ac1698589096e3c56100910e9c533c5478783eb1c51458e1de843307dd458613b8284a2bf04d415e514d89ce41527a4c5b9077a3d248a6858704020b4c2f782bf22bb04d47a14b6796ce4314581515ba1d214e2883c535220e14f28acc55722af10ac1b8515587120fba8a9d0c5161d42d62d690b4a2a3185c2d68f4ea29f15642f14f5989b6331c7ac81350bde17ac2c686852237080488d514d8b72161c2f48682a29709e43c34093812602fa3c3c289045202143c3510983ba44228a4c2bd05a641ca8a3c48f2049451630f8638a28715ac2f3514189323cfa798cb9917062d7c84a8f30a27f123c27b4da7a1d6369a89ec43508f644ee27084f2a27311ec872513784ce179289ac5590a7144ce7c582af899a1dac15785ad02a544c6270909ca25f301c8868c1a8a3b18cc28e510d89b6427287fc69921fd) (ReplayFast.packedGroup 6 0x2c82113cc0716f2449458a4153855e054c113856f0aea15640ed851d1332143c4a3451d8b72178421a843716b2143c510451197c2302c60e8281877a3d5a0a9c153050112d617b82bc85030a048b6849983320bda140c1db21b60abc26985750b5a35a4113856f0ab20b2409a84990c1e0a040f4853b06ae462224cc499096a251c6b1893a896b12d44cc850f84ce3cf42f18437208d12d66798d63138d126649c8499183a2dec2db835c893333cc2dc8b7706bb099c2f1422783ae0abc2ba8227088215bc2ac835d03b5125e00c80231fed0d76234835d0b9e11b416c8f30844f054c113445788ae189c7e890950d01115e84e8b34844f076c157856f22a2191411385750ab2115c09a916d05a60d761ae8a45143e29648928a0c86bb0d7423686270d0642548c28bcc88db2c848868b3488af115c234c35d14b1115e6b189c886bb417c79e8b98844f173c1388b791476308460d82670b763bd20edc2af03b6469c15781db0d32454416482270f6211e44e98457099a053c8cb84a508d209e4143828501fe07548de835d0a7111a65889103020e22d222bc69922a2089c3d884790592115c13c828503aa11a44d489c3204a46e419b8135232e14e2234ca39203e2dd222bd17b07e30b4c86a43498c22117489080191fed089e34c91510ab215d42b789d3135212642f385e3086616dc5e141db93ae0b2415781db0d4245444e982271e92075c2368468844f0b24157845703b61a848a889d30b722f64581862722e21a0c16981d7057e2f8c10083490962334a0edc1db07e2089c0eb82c90b722d9c7a4850e88d32f647a48c0288a30b242ac81d70b72178c24b8a2f1e922902113c3f108ae0abc5268bef1712099c22881d7149a2e241338c110592465c614844f08d20804112822703aa021429b85390ce60cdc6c5818488d30afc169917888a315642ba85e708662f121f8c457055e12d41f88b8b14a20d7c13385590ade178c2db8c4687e3054c22b835f21b60abc22b84b50592134c2d6851122a2465c2b7897f0b7214ec1f88337089e11a48b680ff05a606147d683f9170e1144525451194722dd41af85b904ce453a25aca4d18962e24133835f0ab215bc62285bb0bc50d7e26985ad0592441c1ac835f1ad2303a24cc93d092f099c4c74457855e04d40a784570d42454424b8499026a12d41a4846d963609e4143810711bd115e0a7813508ae125c24c846d096b2fcc8dc8c2c88db11b45be8f51163511b62278c7f1e8612dc8b98b670cf611b224ccc0317b211547a14497982230a46258349889e0d2222bc14f055e45444db8457096a16e424b84990a1f2df48628b1a893316e40a782c90b5a436c09a807f18fe0edc24c8ae70c4e3e4c341853705a646b224cc4d3218a1264505445184ce114224bc13507e231fc1db8496896b053c86d84d30b5a04d403f8b8b14a230b41338f9318fe0edc22885b70b0a311c79b856f2209126e2dc84d30933099c7c98450892f134c2d685590bc210b4244c16d081911b62c0902888af134c0a790db026a01fc6148a4d18962e242278f9304ce12ec25b83b70f4a11462d685e50bc610b42ac840d0a6e02140ea822a87e329045be82670ade191413885cf1de90d0e21a84f686770bac8bb4317867e3e5a157c1d70011076e5c5901f14a1075e0a784cd055e130a004c00903ae2adc1f98aa083af00240eb8aab062e2a7455f844f22fe2b320ebc3170012075c0ed833b0686124479f91a4868712441a1433b9e762a4a19cc5b50d1d076e55484911e7e29a20ebc3f3154504f655e8f49152d004e083875480130c5c00483390026272a085c71b0ad9004e244844f021604f400989b1077a3d3427883ef08c64642009c489021604f4227815f05422fc442c8857149e3d34594873904f2076c0eb828708da004a09ec47b1891042e244844f204a119c07f81010216125c4f383f1027a3cec519413d889e0cdc24c82c902be0a8424d8d9d096a3d0c19d8f4d026a01dc26e8457027a181437384511b3e199c339868f0d2606142e582ef15a511464338450896b2fe4289857122b5126e2279180893309dc13c845722ba2c2a1f8c337089e057c1508bf110b2215c52791bf06763d3409a818d08ae04f413b828507e21b9a24bc4890592125c24c91bb1e762bf224ccbf11e92313224bd0251892315c5fe90af09b633a2244cc13183e3cec5ef4339867212246b589b4892b199c29e448987e6300a22cc4971ee50ce618b800907e60ce222bc2c91f210fce30f8c9a8693139c25b43398672269479d89bc80771ce401d827920521444009433986f6057c29282a1106620c451c8c1117b20ef458882790c420a1c14281db03ae004c2f7845708b2163435382210e220d441f940139e9a17d47a1818d0a1e039c0094009862e00243448339153a2a3c5558733156d0ce600483170d120ce41a48f3f14c90d261a187331e7e297a1a1cf3f14c10ce600486891e7e298a004c3170011021e247873080130a840af808700120ce41a18349177e2fac2478453886213da1a4c15f0692122422782a108ce4094080810b067e0cec57d881f103a28a45e88f4d1e86137409e86e708a31ab40eb87388693113c5198bfd17522c2c2478279204a367419b8bf90c66144c79a917516de1ce479e81d522690d0e248834306923cfc2488af1067e))) (q (q (ReplayFast.packedGroup 6 0x143e1a38f94893718542d982950cf2193c26683af075227144d38347086a3c2a249c50904f211b622a8d8488a31a6431782950c9e11e486e435f8cb644847c48023004e117c6a641db8032008c0ed42ff915a29b48cc8f9a855f196c37c41d78906121c460413d88fa1204462410b886a2db2004c1d70011021e2ba87b08013021c08591510d320022085c08702160abc09e91a713ea1a6453c82671b4d04f68d382ff153627ec09e8a7c85ff0bfc54a89f314ee04f621a813c85ff3cec4a842df81ee049209ec267226e0bfc2da82d30f59021e085813d157a021c1af813d02162ad40858a9b155210d4454849322d104f6085813d155e04f40858ab90b7229942708fe0827b021c08582df027a436c00485ad06b215d429a85190a2e46a209ec2df02160b2409e8ac085bf021c16f835f86b2436c2d68009059215d4883853500fe3e4a16fc2df02162ab4085844f153e46647a642df8216470422784db1e9a45c45304087810e0022140c4210645021e08582df0ade021c350915123820a0454b8abd155e2b041de867485030a0454d8a8d17922ad2140c95505022a445e48a9e850316e426d82811792444454c4281a2d62a0a043c2df0ade1564085808722a2190c1408abd14f227d4880835c85030a0453a89f1230a2a12140c2710b9e0d7c1408a8714ee2ad44f9848f0b72099c77e435f8b9e2b3c4ff8a9115022b2c24782670b6e3bf2140c2710b9e136c14089fb151a29f4563848f04ce16ec77e42818b9e16e4140848f1e650a064f7850f14e1021e16f856f0ab2042c1648087157a11445604087888209c42e78efb010e29cc1408a9a85bf042c16f846d09a6436c2d68d690a222b0455e8a79154627d4557835f026a31fc1db849a8a230b7c085851113e22aa45428aad0a7a29d2288c2df08da16b42698d690a3a0cdc0858511156a2ae44f98a8714ee14f621b85b9226d14468a3810b15220d7c23ac4db026a34ba236c46d02162a5c236810b152a11b416f810b153e29cc26d8fd114c111b608582c908da2b0455e8f49155d11b62368087a12e2f240438a8c88db2ae45508475150d0b7e08586a122a20b7c5448a9715462abc19f847d20490b7e16f8a9f14c22a541a48a9a85bf0b7c2368bc9212d11b6548916b15190b7e5508317150d09a62528f68810f0ef42278f59010e2a42085c1d70215076e08a91bc82170abc08591a705be0abc085855703b614f41348469180d09a635091510a8209a432586190c6223bc288827908d9150689e8c3c88eb123c23a453d85be076c79d916713990b7e157810b0aae076c8d386a122a20b7c5ff8bdd16122fa431382790a23136c22782c90bea1a1428282d31ac604d488f854085bf1a848a882c905be159409a853d0a222bfc27091708a7b14f42dc857122622f9a2b8c2c9232e136c2a086190d0114f65868bed17f609e4227853c85bf1a848a885130c62192c4d3847905be113c2338571020e04d42a088d08ae3113c2338d63020e23422b2c571134e113c2b2906c8ae32f842b28bd68aaf0abc08581db03ae1a848a885750ade15648d385570ae210d42f085b90b6e27922b8d12f086a178489f90468aaf26bc2ab84370bc216e42db8bfa8aaf2e7c5d58aed0693136c8b8410b8216054e666814f099a0b241a4410b855e042c34c915103b6054c271450da1660a1a272c30504ce28da271c2950de90b7e57f8457119509a623c82df04d111a658a88d908af115426b8f9a84d309a45ee42df886a45a2113c3bd1e8617bc11342699f86233a0a9c5590aea15bc0a982df131a09a421a85e11e7a16dc52142df850226241de8f5713250a0613483bd086a3d5c79e894084d324dc1338f3d0bc610dc2db8ba4844f161c2da90fe82a726540a984351e7a250a0a9ca31230a2e9a085c1d702a6076c1578227050214fc289863108d2042c4e6853f0a2618c40858f3b16e2407c51a410b8c6a149422b850d0b7232b42b8837b0aae28745728b65100e189c8b884350d06139427185e10bca0b7c134810a8ae316e42ab8a1d16ba2d948db848f086e0fd423285e50bde087c2c44557a18a28242b88b008a1b2dcc2dc915288af0b2422b81350a810a0611381db0aae1434288858d089e0a0452a85bda03e2e52140c53d04f20a0229ecd9d05030a04586450d8592170430f86230b7a1434341858905a6080415f81350a7918861aa85348c3f2c7c5c085ed8b7243122e0cf5909b60ef48898b6b1fa22c1a2c6cbed187229245c284350b6e44da2b8c435226d15967ac84db1ac60ef48898bda8aaf054c86d835f00fe14741ab8147231216b489982c905ee0aea28ed0db0b5a147229ec4570a7a155c13c912b1f6e2e022abcb1f09c2444a29ecc0516e6437c6a944579eb2358c26d83bd16c63f4457f422782a6076c1578457044e2e6480f8a58844f18c42898227026a14f42a0c2c909b615043338d910c9515068da853704ee43a2234c2af0c62144c16485ad09a6454486d90b506be14dc29a8d69028e0d5c8c691ad038a1a2c2ab445788d244bc22b8b9914b22ffc62a8c3d1672099c21a862b089e179c2f285412051115e22b853d9706407c522445789b6115a234c5ad21b60d7c09a807f08d20d6428ecf930a6911a6897851d1ac62f4c62a856308d1147661a8b83177a29142b1850e844f089c6b18b832256) (ReplayFast.packedGroup 6 0x1246248863c8d03004c33a863a8cf7159c8a24675890a18f2235c14f08d5024e0a780928c7728f431ccaab08d3077423445e9826a053c84d8c0888d31ce458b4153834e02fa009c153002600244e741538026054c55e8b2721fa293217fc22b1eb9054e009815305fe469c23486370a122abc58d862504f217d42268c0288d317a452842ff80260bfc0a9846889270b24011918a88d311a42498a510bda282a249c4930bd218de2dc914c8bd32cac87e8ac089272abc87e8b1a88d32e2c5be8ae709ce45c2181c62521c10bfe009850902a60ba417f89f51482282c227861c85ff004c17f855909c50bfe55d848f14f10ba65518a3921fa2c420a9c4cd029e185400482c902a61a84174410b8c4e3e8c2fa82d3092500ee0ee8946802700ec004801302160bfc1818469185d0c0e0048013021600ec8b382ff9866135c2f48c1885d333347ce86110b66419c15e81a705d209fe17f80be802709fc009810b060618dc234c4db0bd211a231bcb2121fa29122f2c47b1f290c0e16485e509c20c0a30fc1dd2295004e13f803b0216004c61e8c210ae3135c2f440138a1215c4009841c8bd311ec27a40138bd2113c00988b90c3b09e46c245e99632467c46e45718a12135c20ecb2518160d2e13c862d0da10cf60ee884e84ff00ec13f810b2332189434085b923362ad2085c10b00120b240a78ccd0c220af47c482e90c2a1a842668f9d0b66069c5e082ff87961dba13fc03b14da09fc55c845505fd09fe3168acf0a121f2c3e482c9095a053c666844b0c223e248908aad040206e423d8465190617d41a3833d069609fc1ad86ad083a1c7c1e14303a2e217a2085c15300120c0c085803b0ae2187430f84e10c6e0b248b78fd1165d18de312868505b22c1230fcbf71e76314230ecc3309c2189434282d9163915c65c68b8f16d245ac5bf406d8c4a41cc84d806d05a604d4249c2770579042e181803b02a6042c2b884928bd7136c15d8f8905a604d434285eb096d15c6164857109b618742f286250d0a0b64506461d8ae2136c16482670bca3f4453481dd044a080484d911d20e515c62b88a351e7629622b8c5711e762b3c0ee8739167115c654f81dd0e722c32249c03b02a60c0c08584930ae2138430f45718ae216e455a81dd09c21ce42f44571a18a13842f444938ae22922085c2c90c3a138424985e50216189484d8685026a0b4c279909d0d020af415f8483172216d4302860f206e41645af461d96e22e1479d8b9888a3136c67884508bcb136c28485b90d0e443c340445189b61a1c6b1858905a63c52115c3b704ce08ac0428f371a5a161419b8451226d15c655c81dd0e722c92181c5710012054c01d8303026a179484d800909c2459461745e5a13630ca2b8c303026a054c2b8861d0bc9187e8b28a448c3b426c2708fd10bd3189434085b916411796270909b092515c618181350076054c2b8909b149115c62b8909b157115c60ee873921362c92249d16517050c0e004803b0606124c27085710c4a459c34282d9165d15c627091651719124e5c7901f14a50c0e01d81530606124c16484d30ae20b4c15e82bf04ee08042f482d90bca159450645e989c217945009171143d15c6839830289270b2424982d32041124e31291990d090c0e16484d30076054c181849305a60af415f8277040215c42f2c1dd0f0d15c65088a4908aa18b4814850914b1124e1808aeb170a124c5cc430385922a044ff82670ae206140428ca322360c0a2b8c0ff19ce2ab22b2c5090b72162201dd1a7007513964618af10a822eb2247c2671a4a0b4c77587ac88a310b4204435b8a12162201dc03b0d3218bc2528d1a8077123c01d849b08f200240a9835b026a114484d905b11c222cc39c81dd113d114622890dd09c9114684d8b7286b70b248c784d308a20a0c1ad448f891e04d40a7909b12a9024e26984970592419c89082bd0032008c1778092892f0f2c261448f8076134c164918f09361144141846b06b73e7c2699183036a40e408a8179016e006c1ad9041081111ae269845108a7184466644518592125c89044318032286201dd1a70075089e0ee82848077089c01d84510012267c4d58431176213da113c03b044e0fbe55491091475089e01d822708a60d042188f790ab21ec423c84f6844f114401d822702a62eb2113c22707de114e5498aff21fa28b2113c453059215c41de8227190604d41008c99057d114e5ad8a7508a60fbe2188341077a0fba229ca1b21fa2b8201dc4510012185434c82c90cb6159401d8bf517960cfc247902508d630ba01dc5650c2a1a64164815f0cb60a8401d899f08d6123c2298be48077113c01d8bc9135500ee5458ba31036206457a83bd04f20a1c01d90ff0bd218722b2c6150d320b2432d85650bca11ac4e445e58bca123c1a28f948bcb15c41a38f790ab21ec42e0c4791f2911ae266846a8acb159488a91470b1b2be451390fd151915962b2844f0ae20d1c1de8f4d204a13c41f7457194422bb487e8a828acb123c2abc3452049150608387b48a7b035c038451d868e4092228d1a708a1144621a85e6893718bc8be446b8b6619e2228c46b08a2002434c82c90cb618542d98679099a26d2235c4510d32002431782c90cb6126c3d8847902a6272428889a708d6416c470446b868e412423581dd020e227a288cab1152a)) (q (ReplayFast.packedGroup 6 0x6ac004860504ee089c229827f05fe0cd422781dd22c10bfe34f84a11a3509fe284827f08ea0bfc1a58a0884ff11d413f41db83b629c2227c44f0a1240941a2861d14050cd622785090aae361452f42ff8d022bc41a2845084ff3dec543422784ee114c49c850904fe089c2368a6285d343f4577427f844e2a82115c5690b720ba210bc465068a16320edd0ed1e7904d610b813504520b2411581db066a14740098c0083b70b240a79121001213440ed422b8592308c1158013181108ae1158c1e826b085c17f8135040306ac0044135859204d462b801304fe30ea09ac135059218942dc868305a60aec100835a84570b240a78f8904021dbc1db8c82826b308c2268a5b17360024268826704fe30fc25b8135097608ac0ee8ad084ff00240d1827e887f18c423042ff801206ac17f843f0592002422f84750026155c5e9445f8026308221fc2ff08be00247bd846b0c6218dc34f84d1087e4174515443f887e16f2235c45f095a185400484d105920d7c09a84750c6e3dec2358a2a88eb1a7c268905c88d73dec34f905d089e2d8425d822b03ba2a42230c69f094215cc325445f8c6e270217fc00903560ca44c682ff148a30f4590841d85b2349217fc50900121344194898d08be10742f68a0903ba16e417f445f92da26342f68ab884ff0b248338009035209fa194c0090592053c0d184b4855f0b24004869b0c2a18bc15782eb0cb60ca4309434985920bbc0a382bc8653051c30a806d0592419c004865b065211ac19d852300320d941a4433b8942126a10bc21708be08a419d8a3d0a3a28ca19dc45f042e08a422a84750a121184244851d0675122622a861d162d11d660f8d8117f9118622f821704522aac28e8a9c88bf085c036822918120cd62878bea84530b2400484d10cb616cc863421780da0024230822908be11540d5862f0c32085c52b8a0f0a1240a210bc06d0c5e117c00482c920ce077419a8135028e12ec1db821708ca34b460f43358c5e18cc16482bd05a60cd2114c46108ea125c1148a3d20b62282114c45500da002424982c920ce07741148135028e12ec1db84e50cda024c268848889cb051c32d83330c2614142968217866e085a114c06d00121a6c1649067057a3e240d4835f05de08045e0866d012608a4042868f08523dd224bc65b0592002430a9067092601b41af83330c26051c22a832908d6148c00c81350d36134425d83b720ba0d9410b447588c201b4893806d0012124c16490670cb618541af83330c261414896847514120d2c51b4475957615643d884a10ad21392230c00908ea06ac23044758c5e18cc56689fd087e2b22230c46100120b248338475155627f453f9025066e099c25b8135028e125c63f44b7859243ac15e447580da002416490670c2a0d7c09a814708ea27ec4f8846b13f2156c7bc84b718fd11d616480090d361854833849300da0d7c19982af05a611d225bc337092f0edc10b44758592419c2358d2514fa10fc53d446b80121a6c34785cb19510cd6180846a86530ca419a821688d72e5c21f8b9288c301b4004869b09260b248338ab70c2a18bc1af833308c227cc80f8a7688c30bac157c2af0d21117e31786331876291c61b843f8ab616dc1744349842e46848204333828e196c301845f06520ccc10bc4d1012605b42044093887e10ec05f406d80121a6c164906709a2053c0a8876f1afa085c0d48497017d004e273834880131184049800900da004c620847f18191186049800900da004c3f68c4080db002404985e900d911460ee8d2c8693115483c82d322be12da085c1dd0ae1024e235806d0126121465c4093812625844bc90fd128d01b6049801300120b240858c531882305c627806d0c2209dc5988627199a30c42278f591eca1142036c10b002600240498c531882305c62782c90cea30c47ac84510b0201b2085c0130216293c55f81dd0e722ca2085c0130bc6024c1a48a5b13fa295c284810b0c22283c6668a47089e1592085c01314b60b240858a4709b611d4230456584f2189c2fa4461857a3f6c507410b8026296c164814f141e333422584e102150d262f18093069209dc308801308c2089c0098acd14d614243138ccd156e113c2fa446184ee089c56843498bc6004c04982c90c3e18ec1a48c3b09b6358c09a82bd1fb62cda1a4c509002618ec164834903ba159410085eb164609e4313846105110d260098a6b06922ada30fc2c9029e13347c482010c3e19d6164814f2291187e568861f167518ee56890fd1675178e009863a88d311a451e40938126002433a85e307e6303233ac5e30012024c2f4cd6b1371178e049800900262772248cacd21fa2cda19dca9d21fa2c2a174c7610bc608741ad4093812617a4164833b029e0ba41f9801318922afc7bb849116510ba617485e98bd235ac2f4809305920cec0a78135002619d422686870a12426c61d46878c3a426c5914675a1362ada2f4c0930cea0b2419d80130bd1024e049846b802611ac1f9801313a91a0622684918a121872235c67b1825024e34084910d02024c23d846a8ae334b4231828a88d7004c23590dd224d11ae2b88ab681271a04009809308d62cdc87e8a5688d7004c34080930a1211ac0ee834b141d11ae009868120921ce42358b0a812729ac23d8acd0c5a113428484650bea0d1c13b80931539) (ReplayFast.packedGroup 6 0x1f4040879c8f33020c03e83590811126616284988f2b16ac56c47798b623d4a397c12b1cb5131e016872e85f31e5417c829501720be4040807f0ab21bd417b87c30c9a181426382c301720bdc3bf87790f321dec3c582d521051f0e2ac86f5017602cc041807d00420054040807f0cce19a4335869f15b6465413a85a10986091c05982750efe1e643bd87c30ee10be63a580b90ab2020403f89c305d60be4302830b1b5d1f162d68d6906b215923e0c07d010216bc3e047c385ae02041338cef1df2215426d88448f830b1c12347b98f8a1f0c3e0916b0f71270e040807f135f0b1415f49a78b5a33224cac5ad0a6926365e0824888e319542384987879612fa4b6c08101062b52451c38112d921be45188b1021221ba4bfc0cb0192356a1ffc05307fe0d924bdd129139d0a162f8828492db363402988d8928709741278d66927706ec480c24f03e523be04a824a91c30e441cd8d8c91bf032c30e47d7808e1f5a46cc6170fad233e4938107121d232e08488f691933b84746828f1e0d231e0ca82e4918b065487348c385d60c6a460c5b51b3522e62d785369167035c0d848ad8b8a43fa454c3d30edd007e013801f00320b248d548a18ce619dc123489f88be0c9c006489b8cb643ec7c445e38102178a0fac25b03e90d3e019831f07d60d3c433c0c300c92166211837690af1a742df869286830d04294484981be140a423c01b00dd20ce41989dd0ab6278a41bc9dd2246257a419c5670ac22762418c0e9027d207e6a68210903b067415b8c629037096c38c48198722423a031c02d00c50aae13e82aa877f01e403b8e04837b06f410e83be8e171c2c364455381b6154a40bc5af0a69205616785ab0605201e289856f0a6d1fb60e581f88fab065c8c147d3884e0cb41bc468b8b4e1a2a2e1c41f0b851f2626484c08f5b199c80947a58cae16a4671478785a63d2a3b0c3d9097d033606684171f7d1d56029846a8e670fdc67047318d3e1284325471b87e20c02388c19500fe037c80246f9832a055236ac18120390a3602a828c8da3153c3f046a7870a0fac5a441d39fa608440e9859c8d4b00bc36a4691861e0c1c33c45d38b32174a345c5150b3d1a2676e828f1e051a1e16986928d0b03240324681a1aa129a33dc59907b919d608487b48c77404425f46398c6e083c88c46378b56324a313c4cf20b90abe04d82ae8c3f166485e40c5858e3d9a01bc0c5006d08ae266822a8a4716bc29144618cb61182205c2cd19d9095612a89008813102c33984088c3b0e0401980628bdb018400281f28bd709b405f45e9821241da2f1c0df20c9175e0d685bf85da02fa2dece631b9604ac74445b3843209222c6c4db1f451606048907a8ae3011c7c0456580fa020c20744c580fe020c26240fd8c06181407e4557859202e417b91ae8a5b066417a45238a32079429b451da1760862287c1951f511416014814b23290896101822489cb254c4a7833f12a112de33f8ec4893301fc0408f88892f432410844939dfe3c3c33f8f1288d7020c23544698d82003423485be8693145429b83490923014c29a44898072285a23ac19d1f5111b60118c7888d70c9c01444698cae3f4c2eb4461804e008c32c8fa91fbe02f422fd075001905160a2819701f9114e7818f1f0cfe3c821f7c02f00c50d7e4bc898705aa266219dc33b21a6259207bc0f70c250d2e05a82f4869314542d190ab0a6d0cee16c82dd12f50cd616b86848667026c6bc41d788f6075a194c05102290c0e26890c681e303bc078861285ff0a5432642e9816e02f40da42af89a6319a13fc4cd097d076e0ed85a284570534115423d830208f2115c45d0981076e21485d4826b421c7aa40938b56083c04982cf0122042e06e82468127024c28a85ab041e167c2d1842901060b3c08580bf05de04d2085c2cf0216126415f4093841e14542d585a30b3e10a404982cf01062b7c0ed422988aa12ea10bc4e120a9076e05f8135828e0afa085c147017d024e167809104da091a036c45b07b9004e100867b00da024c08583350a120b2409a9127069609dc13c8013167504d655b822915a209dc009410b8592053c08584530969042e0d180088127042c09a806d012628ec13f847d144d024e284809304fe11a44f88a3f140e0c0c51b409380120ca430282ff0125042e03681350456042c13f8216821708ac004869f08f2134413f810b0c0a192c2ac8abb08fa076a085c22b04fe0b24194810b055e11f40098a90855f11f4543422b84fe0fbc1578aad04562a12157c2e9091643f4458427f88ea0022036c13500da117c0368009026a0cec049c469127101b609a806d001209fc21e86390126184413b8ccd04521d942304093801209fc16490670692024a13fc0090d3611e42688502842f120423e88c680db04d423c800900da0a0c26882c9034609fc10b406d8c5e1854164806d06660abc1af4469890211f444d446188fa232222fca3d09022282199c06d09260b2483380090c060ccc1af4451844631aa227c0b505ed0cd62488a56842f1a6c26880930a0504d631e8135042e09dc30883348697449c22a85f50c4a18ec52d4335999a08a42348285050e077408388a084532adc5668a6b08aa14246c24217842e08a213fc015022a461a113c1dd1271085e00481ab044e002430282ff07de113410b42278012))))) (q (q (q (ReplayFast.packedGroup 6 0x761b48de1003a01860c88df8803b0bf46f38025003a0da46f080e3051e37bc0fc83730a7e15441b78db3000237b430e8deb06121b646fa80610f0a37a467a8de300ee13ac19081bb06f637943c583708c3b0dbc6d9855106e614fc0fc802510a21874215837106f61bdc190461d9bfa176c6fd8dfd004a17740f88df486df18741b9801d00020dbc3e080be8c3b009400b87ae8b2f02dc1b845518aa21f0c6fa4551804a104c1b48de106e20e646fb846f1bf10ee65e08de886e700941bc84231bea01841b48de100ae104c6fc819103f2109c6f9807b0e321acc0718025023a11bc1ba8df707260e846f8861d1b65038e1b48de1004a038c211842b1bf237d46fe846f1bee0dcc1ba839f0fe10dce0718df906d237842118df508de37dc2158dfd06de37b42ec8a131bf5038e012837106d20dec0718f7f0d721dfc6d983b91bd6154468f8393073e0dcc6f8455190a201a208fc6d11bf5038e1b48de10002038c0c48de301f203ec08f8df51a2e0e6c4028dfa823f0ee46f58025191632241bc83310f41038e2a88def06d23784071801d023e1dfc6d98d1f07320e7c6fa8dfb1a8a1e622a8c3691bc2038c0c7811f0efe36cc68f8399073e37d46fd83b90f31106637b86b08773007400086ec86e731b46fd43698002049a171cdf30a7e1f4a12ec2a119a107e601181f9003a379c12d824f1bde37ac6a28de704ba10ac6fe42c38d1a165c30941fb8d1e18042ce41f5804e0de43e9858706ea37cc6fe8df908261fc41bd839f07460e546fb8db31be234a42788033117507c61cd823e8397106412f9016833f15243e940059ec237b2000c1fb000200146fa80bd07160e0443a8df6800300146fa87c3000a37d403080010396379c0c3877f032a06646d98de31bde01dc12d832080c3032c0fd400183f614fc0c380bd033e00041b98369064a37cc6f8807b00c1067e0e588791bcd000629f80bd03e237dc42281f51be21f846fd819f00020b8a0fac03305c507c60c383931be200cc146807b10c10186019828c800b07ec4328841000a37ec05e80b500c220a442240618396379c14782c30dc23f3c0e58de7051e061c7fe81f1054e03246f28de91bd608b42a840058396379c0cb8195033237846f18def051e226416183b90dc23dfc0028fcf0d72018429f81f4913302f405a90c1108921e612d886490eb31d46f8419f8396379c6fc838f00d21adc6a38def033e11bc6f042e3908a072c6f38059030e3ef403b8de303360674171486d9a9a0862171c2e31bdd21960cc8dee90c31f4c6f9485d87322162428c0c903f50186030806701960e1c6fa8f5b1be10b0e0cb81951bc21bfc6f141fb8efe36ca0e6c54f03f5072e0fc81c5039637a40e680b5032a06646f182c31bde37b41528f5f10a121561c680cb082e0a32428cde91bca37ac120821d126521160cb8d1e9083065c6f04829875e12ba3f6c7ed00f237a2407c22d04e5201605c80be8ff3032c14647f59f6637923c8c0dd026d0f1620a831f07891dfe3fa8dfb01ae1e446f58071073a1dfa3d3c7a704e91fd61d1853c81ef03d407b47f18bb237ea378c6f100c91f0606d8df501b237ac1d187c08f9f345c3e1c4171bf11f062ef8dfa8f7300c43ca47af86e202dc03747a7862a37b23d0c5dd1bf91e662ef8dea8f2b032c03247919bda035c7af478d872e011a3c5c0b71f951e1603c900c8f03176c6fd46f78002002c37b477f8bbe37d2171cde11a3e0b8a3bdc3952075158616385608eeb126446e47718ee21dd4481810711fd1dd6081810513e11dc644e886d021222623b4cd291cd91d763ae8e6f07d637d23aec3ed07ce37ca253c4a71ae11d6602983668ea3030c6b041178092045a3a4c615053e32ca3a3c87d1112042443546358c2a18d44db847f13a918d630a847b090a26fa30dc9b908fe27722c3c42b06f115ae30a82971ae9159602688d88ac30b040ce82ba893b21d449281071219126643c87a1122111c60958c5a860f03e40aa42f9929a24d44c84047808e01ba13bc3910a69043e26884708173043c17c85670ad61e343c085ad017202cc3cc8359087a3f342b2410f8eea127405c80b3021e06bc268827701fe461c1678307203e1d440838804860f1d2408387a684ef043c4228307101e161c24c82770ac1161e17c85671081126624c83bd0ac30be42b3856110c22174182879504ce1eba24cc2f90ace20a2183c845060e1e2c3c2896d077a1e42183c96d021e1e4418383050efd0c1e2ed910b050d09de14383050be2176c2c3410f893a06ac13b874112da0be431a829b002a007424e81ab021e211424c8307061a1f3c3a344998106397c0408e5500fe392c4e18e5b054a1fc43f483bd0ff109de24e81ab108a0be42b387590ed22104081828702ca09dc24c87f4893b0be430d85670eb22144414849d0685186e05c80b3036a186c3ba877103620b3403e80810b5e09240ea875c8ee3186c05c80b3036a06c4166884500fa020424c89c305d609dc18688a104821f0c3e0918703aa215407f82890f71186e17c80b9016606c40da808301021d2c24c89c300120bac30782d312da169442a85b50c361a0a3aed0430ef51d1e00a801d021e01f43ba875d0f0a1d1c3b88103011237b2407c2f90ace203a42ac2f90ace21923d7c2f90ace1eba422c0b90166365c3ed81b08f87) (q (ReplayFast.packedGroup 6 0x1a263448e88914f18c432748a18b6e178229cc6130572207a24ac575092a15d432586010a71146628c81c50a6d22761f4870c913325ec4ab487980fe406a43bcd7510eb21d42b3904490eb40d44d1486d864a0e5c2cb486780ea01ec70548658b723002430c41507d210e4848808e866740b4199485188ba116c01448459e42177477848418bb63bba414c94504ce265a343c5750d0d16a634d904d0b52140a0f6c209085218da025c04b03d91cbe3978dc4902b0194399802f00011e76163820f0f3919ee214867a8e7b01dc39e48058af215dc1cf873a860f067415a83068feb02d405e84468fe3139c62147ed858a0aea01dc03b12c11f863f0848108fe22da3f0c8b1091a2c5a2afc4291f750d062af850706811d36083874c8d0f0d643d343018d0e0c023bac1990d19126624c87751252040c55646218a46188213bc39b04ed1f3e52e891302122b5a0dec0c9037917ce0c581891d21106e20d88cf020a040c555441b91b621dc08488aa85ab0b5418042ab85aa0aaa143c103083617cc14347c38b36184a12bc25b04ae3b423bfc8a5097d17f630285fd0c161844436469781ea415a2d4c0df0d2d16062d4877e8a4b0b342c040138a4a004a3dcc3e7078917e61c687b88a3717e428d4373899e0dca3e0c4c9130d1ebe32b881480c7030c0314733805a219a2e9c4210e65008621485d2802b008400a46278d3e189a2e5c69b0b9516160b585848f4f169c59f43bf80ea0efa0cdc19b1f89141616485048f430b2c2d945578c624182234c65b08d1005600a85568f331b7c847840c8f2b04e42ce478b81a2409a3c2c19d17811e062cc8f8e8a37180430786070a351dfe00485b11e9d1dee30191748eef16ec2f0470b8d3a1a4a37dc5731d091bde16e90728de716c465546f18c2e3f9234bc4251a850f3e26585ad079e0d5c20741fb83f6130c25f819d0c061a5a2d2c5a503f719cc33481fa8b4b130c25f8c630c0618348ba869719ea1692377c5d50b3904f60eb813d175e122c46946ed81ba06d2375c11d0a950a2613d82888dd3190c33c45a98b523d3a103c5a7040d1b8623d89388db31a7416288c28da300e41a6870b01190a16142852a8d63040c083891e8b9718cc2e5868e867f1ac419f89aa86cb014486583648d8b0cbc1b8433f9aae1ac419f899e8d63266c6ab449d893a1ac40828109114d1ac646b8103154d1a9631986928d1b0bc434941bd854a06f21a8c52700ce3fac1a8461d81ce1a922dec203233903b607681568b0b03b40ca81568aa3012404f454b820604ca28dc32f06e913ae275855b0ac6267a275c9a10ad2276225cc5a91ff10dce2fb85ff06e512ae0228f80890b32dc29c44438b56083c16382488837041423343f9810643e21e1ce871cc204ac6e443bd89c2309a1dcc19511650cce19988e908f6236a1b4c5bd06d2391c0988db886d304bc0968db68667121423f88d286573a6c6ef812b1ce10b8e1de84b8854716bc29d4255834205c409380fc841316ac10785a283f30f4c5a041f58b5216c400441db8b620cca0e6c41703261c6209fc04316a1001e20b80c707d212c409f86eb0dd20a8c36283c3000e02320dfc1db0b9d04ee069822f04e5047e1e680618b52146a002c3f91ab1000600080dd1bd600141268de904a637f41278f411bcd001600087cf000a0cac6f64005800203043bf8db300aa0da46f08def031e018438c86b3016e047c6f880051bce0a3c358853f122900163bf8db303ea0da46f08def031e1dfc6d980550002030403087190d66047c6f880051a2d047e000877f1b66007468b406186d237846f787ed1bce0a3c3bb40058efe36cc00080c1016e01941c6811e800300041b48060800300146fa841b09d607346f3824f0efe36cc42880011be200cc1c0828d0dee01ec1714001837e37a4040841b09d607346f3824f0efe36cc428805500020c9409d901700f637cc21380be83e30dec36f413b82760dc40028df509d610ac3d041bf800a37d420d84eb039a379c127877f1b66214402a80790f0a405c29f86b7003a37c4192813b1f821e8209dc77f1b6613ac0028df50d6e00746f8837b0726095200ec03307021e52002c001084600744028004803b12ac2a581f11be637f4211800109560ee45e08de90b0a07346f381bf083613ac127801d20121bcc8118fed04120a8422183e5078e12b409d81f88773108c20d84eb039a379c1278851000215443c283b88aa312ac2a5c53f10b112ae6fe84eb07361e020f8c32d0846000440281f11bf5106e6fc8001082e106c6fa90071be501860308de084c313f425541cd839a37d40008423017e008405c8dfb0a9e0e6c5ab41cd89d609840e687991bf507362a781cc89d71e9c6f543738b623e120f1c1bb00621e540f186ef0d750dbe2db89e8854f00c437841f580621fd20e6c1f503990956428801d00021adc1b942078a2a14ea002c0051bd637ec6f684eb1bee037c428842506de0a9c6f486b30df609541038de689d7037c2128828854f1dfc6d98425003a000423c82a706e701a40918d1e854f0e146f885490fc1095600e80011fe64024153853f024a37841478def061617442bf825486df00042f142078002152c5e08d490ba237a46f2857f040d0c86192877a861316c413942fd8b56092a0fccfa91bc50386070906481c733d463e869d1f31) (ReplayFast.packedGroup 6 0x1be32a865b11aa01bc05b80db1f6a0e22520c2cd0c2e195434e83fc944b18c45124a3b8a2615bc3188fb322b108263b482089447288c4c841e583ce079401443ad875a15c251cc66b0cce09c4849898c946f15bc45c440d80123f4a03ec07d010610321efc2c70d3a0bac1ef44078dbe21647d884069453185c5144a358a9234f2519c41507ce1cb215ac2b519fd227e3898cca877b0ef444f499783324352197c32f132d28c62408487136d28be72b8dc1025639f250cca190309248e84986ec87b7248c1ed4a2d823a25ba515c2e9216128a62d68f4492cb04744b2484786ee0dd405b8846884b10942ea4a278bbe3c72512c56f0c99288e133893e944306ac1994a1f8aea193250ed0870495233e291802903ce233a50dc6590996237250cc1950dd9285e30a86550d321de21aec47d12f50ce619c835c942714542cf48a18ac6228228dc51b135f3ec429a43fd89a60ff2499c109137d23a6172831a8bdf11942f785288f33221c1a388888b43168443d45a39fba1f521e5c3cb12050f461e882ae881f1b7c3cc840e8b43077443e452b83ba14aa1c3c5a10b4610a46a1420d841a0e1a461c0db0821007e105801e8f83195c46144c5899e13143e080be8133134c04c903c823f171c08f4387899a08ac1c3452b9f1a14aa1b5c36d06d5207606d8fa48ed3009c83f41fb87ae07ea3b0c96d0ed11d3e16788e887ab147c1ea4539a0e214e21c3c74f0ec10d461c383508fe743dc85f43df841e1fca062c5ab018a110c292807d012e207456f81ed0c1e0f7c0a58cd4841308240f683da903b083c40e89af0c7210a44994a118afa35d2507c2cd05360c6a506c2cd0f292676167899c90c3031c4304a0b8a760eb429b44a38c2e14dc303867887530ea425145bd912621ec44885bd11010cc632a8330941325b45014a07884a1a524a2c8fd136202244a24a05886a221a501c5c9017d11c67728e671d1a3b846e784711e0d28061768154924f10a434745a5947a2f7c044892687ab0f542e4859c83f707ec2d249e7a19a13022cac595199e07e44ca42bb9f1e0aec17b82bb033a3e22432c86517f927260988dc48f2b19647e4435f86be1e521b5c32d06d61bba411c6571045227e84c8c328fe316ec34145198fe20d7c2ad84e10a310d7e1af84d718711fc63ca855b0fe11e561af8c468e5f1cbc74143898cc2196432f8657001a227c4e443839402279c1c783830712374a3b4c5150b4e1e523aec75d0ed239aa500c9e714020e141be8dda9403375c1c58f2a93ff0c2c00649a9886e10cc4d449fb9d2a34346dd49e793ce27ec1bf83811bb927ee6ec83871e5d27e621b8433119927d636f8d3d1019229e35088a693e73b740978e7a93df1fe414680c31c4d27a678d8f1107da38aa2cfc1bf0b3d16862cf85a101060f7a4f3cf2d1e520e346ea49d39f2e26ea110cebf1c2e088476849cd9e0a3a2c1478ede9393104419145ed8192093c13587050d6e412c2f649c7845a3e3a000c02f005a00024d3cd3d21fd268e08e896a921b1324486499f8ade3a124cec659099a1bc23aac8ab1eaa323c0ed81c70102014c19387550a0a433a477c08100fa092245fc8ef017d21c684388aa8d6321c435888be932b180c826446b991e11ac0ed48a1886e22820a2c125024e03d40a246a781861a9a46cc7db11b124961758924916f365c45b48a386f6228a467c517134d1dd6302877482b306740ac4867899a233a40ec2c71039145e28b89948cc701dc43345fd856617f2020c0412031056e0be81128243198c32f81210491010600b815b0cc6198432d86590082010c287425582fa09521a8c03106a10bfe34f82fe8587195416146a780721a9a30ec1310c39001e0c6800691470e3445143498b4e0d2248fc603123d1dd6308899d0f91123634d877520990fce24683f312d512362468f3e8b5318cc2d443bd89c21fc21afc4e707790cee19d835e8eff1324300877e933b0c1c826451989ae30ca0f4c51903d1266e08980008b13080c23285ef0b111dfe306877f19ed265e2c3868e932b0d5c4ca46a38a260c948ac444989a21a8c22449878b5e3e12246c47f091a22221aac02706a918862d7862086ab009400d8faf0b5e02e42ac8355196e14d23f8c7f11849074e0e985a09197232c4db404b8486012c12345a9899216a20e6c251039925ee08484668c730b1c31c48e989a623a22c6c2dd0b19171e2e380be86b7080c1ad46eb890e1baa4b3c4351d0d253e5aa8694926b02dc05e81ae9267051c2f549298d3a0c3434949258e9616fa287c50f0309099613282428fab03cc3ea491f8c221b12489c7b512cd24461ef8636921b1f2403684c291b7236c4ce490398c6130a47fc5b11f0d23a604d8c8f055e1c440c248dd8b62435a3d2c2cd09a61e9246dc88520b6253a142c1dd050923662e58ca891a7172487f4851868e428240ec20f223208220fcc4cb07a607e440e84c28ec321443b080288b2b13243068601097e165467b48cf8592335a2d4c7db0b5233da31dd1750c06132431d45c58b8a3e62217c42f0ff1230e2d58678916f1dac666820b10a10aa631986a50d1e0b4c2da82a90be317c42c441b78b5a06da2b0c19502d606ba0acc2b702b103862d5879d041e08242d0860f0ac2038207bc0f7024522ce2da90be916301ec03b8e7291570b3c04d85b10495))) (q (q (ReplayFast.packedGroup 6 0x3b744f981312102394a021c08f00860dec1c080711b7d010e70b83ed066e10b402180d301be2cf403f908681bf037c6df805507da031c03a8d211a462cf476a808104363194364902b0e1e1cb4277892306320c4c07782e5030e065c8548e7b04ae04ac1188e5302b619e2077c3130632086c63286bf1daa037c6908d23034217ac077825704be08c47718679081610a40b88e531dbe3b640ae8e9c81df3b5406380750e32063c0c583cc8103023c139407f9daa01fc040808313863a747688409054a1fa2069c0431b7e3b4c70b80d307da1b0c38f870d006e177410d821f1d7e3b8c76881c70f02084c76c857f0789034e1908dbe8087385c069804500863afc72980ef1dc2149c05983ed0072037c0ac871507420d4c2318edc82b30fb406386c30e4e122421c815f02c213bc1dc8e9c81df023c1d1807081bf105c76f40d3811e01aa060c3ed0da102ce038808f9dbe02cc05b80b515a6037470b8ed301a6394c0ac86e7011e086c10f843b1da23a740c681d10422058407388e2811f056436180b5016e2b4c70b80d71b7e00b407780df1db60304632889d011e3b5c76c83e51f7505660698e53016a02dc5698e1701ae36fc05983d10d6e018c09584a31cf5034e0778edf0b0a3a740c680b301a6072405a80b715a6385c03a80d71b7e00b406e8ed301be3b6c76f841707a21ccc4f786b504a2094c126902b1daa3b8c76885fd056608442cc821b113a3b62069c0b5016e2b4c70b807501ae36fc01680dd1da6037c76d8edf082e0f440608ebf0e6627bc11186b504a609348158ee31da2227404780d31db103e684f8c6481df02cc30880df1db612b40e680f91d3a130433986770996034470b81611ca6037476980ef009e014475f824b1dae088c1f6893681df02cc25681cd01f23a740688e1702c2394c077897481f3109405981cd02be03e405a815505723b4403c83071daa095c76f819302b2037c76d8edf082e0f4401687f8839b037c76d8edf01660f4406080d11c2e01d406b80dd1b7e3b4c02a802d08c2128c73d851d10623a7421d84fb01163b540e686be8a3b0c8437344fb81ba3b4c06b8dbf01660f44183843b02d61cac0958e52894703d409244619dbe06340c883cc887702cc30786050c22348410d821f0a723b42059c0df1db602dc6908d231dbe02cc2788edd01ba3b4c21d839f06ee247c7be443b81be3b6c2ef8ee086431adc399419fa10239ea069c3e507da19ec1938ed681673b7c06980b282b3035c6df40d381a63b640cf832081a7037c76d841701a61c9c39286b71fda40ac0ac832181ba3b4a0acc3d101be3b6c128824d1daa3b440688e1702b23b5c399886d1b7d05666658489095a12c40af81591d39034e1e880df1db6030421c83e907ce385c76b80d31da6094c19040b3816610960688e16833f037c76d85dd0bbe3b8c0cf8ee08167037c76d8edf082e0f4406080b700ea02cc73d805703221c64391843907da3b5c2378c751db902ce06f8edb1dbe105c1e880b70166035c3c88dbf1da600b445d83ed1dae0ff62ee83218bbe3b8c1908ee087a3037c76d80b706f60f4476e837d211a3b5a1e8c0df1db602dc1e88ee106fe0ff21e8c37b146a02dc77183d107fb31d476b43d181be3b6c1c08dbf01b20f3e2ee8ed2879b3a740798e7a86b3330c660867886af185434c8580861f18ac16c87f085c3185c1fe42af8d4215d43ff40bb87a612e430680ba848b173c793422d841e1daa106c5ab059e092c1228097041907be31884a883b718c432541a9853623a2090c8f5023f254c0818888821f0e2c45d40bb89a612fa03ec07d021e02ec08f8c8f0f4e0e6c515411f80fa02ec08782e9023e0d641b8411f86ae0f42087c07d12da134c30b82cf1046195c04d85af09f63d8c654407d8136134c16785af0c2e047c03e8027004a006c1e7846b09f6196c0ed407d823e026c16785af0c2e01f421d84fb1fe2117a03ec09b0b5e35e408f84d300fa04840d18617059e043c05d8dab05ee1d52090c1a903460b3c2d78c73045607944c6411f81760ba409081ef208202ec26987c50456047a0f7c02500360d5c08a874e83b70454287412183b6037c1e6411f83ca21c205dc0bb023e048429982af191e10840d381a1017d079e32d90b91f550486269809b11560b3c2d7861718b218242ff86070c160484230859500460ca40c2411f8176047c04d84d3059e16bc2918517119e079c00b87a109460c3c28240bb810602cc05d81ab0799079e26986170b5e06840f38f5518b217ac21382e083cf026c28b81e70a46047c26985af045a07ba1e6c1db055e0d6422341ef8c2e07bc28e86910a09047e269861711fe026c167882312da221408f81a7034202fc1e68f63084a2032442c65709a616bc30b8c59034e06844558533055e401c647411fa16a25b428b81a70342047c1b846138b5e083c5094061939e184c4e784e11b2626ac8b382172262276c2da89d900c20edc1e98f391389184e23d89b88b2b185c29d865f0c2513161f9841a8937222444383171109042e86a873b0616126a04ac5950b62133c34d85fb0ce217dc2608693033a131404a900f021521de2be887691a3234421a88ea948b0dec4238fb106ea2164012812513f5290e03c8ae884f707ac41b8d1281b709ec13e894880df006c037809d0caa196c1968fc70019) (ReplayFast.packedGroup 6 0xfbc3848fed0b86139c21983c680873b7c73d8191007a36fc0658ee3017a01540078ed900f6010c35986b70162072c76a830d01c60bc412e8e9c80873b7c73d8191007a36fc06580371ca600bc02a800707de2cf476a825f08661aac09d821b207e385a01ec0e901063b740218edb001e3b6401b8e53000e3b5c01e831f06fa0f9c231834d0e2e1c041f98119093d020e04780ea81030adc10c407f87e62772031c0e71d3900e62cc8fd2801f00e4047800f1c2e01fc21083f700c501fe03f8ed70072020c003808f1db602046df80550196237c35980b101ca109c19686df073e3b841e48e7b017e21e40c381991dbe3a746ae8ed5082e1cf412f825705b63b8c2cc8143095a4102040c00f03c2385a007c1f1006e00e403f8e5301023a740b0800f0aa636fc76b803d000e04441f280ee8103023c213887880ff045c01c404787e6127a01cc3b71dbe3b7476c8083011e11bc73d8137084e3b6201acedd1db611bc73d819700fe062a007c0371ca60304003800f006a07c401c8dbf0e56086c023805301023b4c10f90ab1da1011e10d808f04e603da01cc0e9001d00d601c8edd001e3b6c06380371ca600d4003808f1db20fa404686c30dae04340428dbf02720dec0234139806e394c01a8edb1dba3b641f480c7011a1b24387841508f610e2042c38b022100e676d80c7006e394c01a8007007236fc0428ed90fba3442042c117001d00e61d5800f9db60214003800f06f61b7c204803913f1003e76d8ed7000e2d2c6df80371ca6003c76e83a100721292072c0371ca6030607280e70799003e24486c30dae031c2318985001e030208bc3930dbd03de6df8ebf000e114476940ef806e394c74e81611b7e030c003808f1dae2d2c30e8edb1dba1084031c4fd088900e601c83251db6018c1b880bd01de01fc77040ef80723b6c19280630dbe3b6407791571dc63ec41b885cb017a023c6908d230bba3b4c07b811706c21d841f9856f10c9045e2678309081d03de192804d19f20d8c2678c5904e903be1f283e906c6013470b40639db60e541c98ee100c601fe05c808f0bb204e477140639dba3b7c23781971cf500e62778edb000e3b5c031807f01de36fc06f8ed90dbe0e7c7708edb0bbe00e476940ef817a0e841b8801b1f0101fe0318ed709de3b6c0478edf082e01fc6df80eb874201c203fc007011e237c06f86bd1db21c3c04186df0fa61cb41cf83e51dc201fc87140df91be070c519406380c6084a03fc5d90b8e3b8a031c1970776065c76b8edb09de001c6908d231b7e237c06f86bd076a1c3c5198ed90fa615342a380f68073069484940378226073439b80391dae057c01b816b034606ac74e819f00c613f40e48ede80c736fc061805500ea3b6c03f8ee100c603ac20a8ed9072a1b7a031cedb1b7e030c00386bf0d66344403181f11db103ae0c480070db602c438c86ff1a120b6c15082f11da901fe0c4802d000e0e34088806307ca0fa43598ed9016220c4256855f01dd00e601b808f00723b7409f815f000e36fc5a584fd1db500e60ac819e806f001c0bd837b02ba063476b80eb006e057c03f83e507ee385c01c8111073a36fa088c06301862d1a03fc15d00fe03aa01bc0eb02ba023c01b83f70aa100de0c9817b1c2e05740758421006e05ec1bd800702ba03ac210808f088a0f943a8821b0e5100de1bd8e17000e018c35a902b011e3afc22283e50ea200dc10d82211da633ec5e040eb831a3b5c0ae817b06f6023c76c822301d60a446df81171dba0ebc77081730222012402782311c2d05ce0c68ed7011e0a446df80331db205ec1bd800702be05cc70b806301860fac5a341739dbe3b640ae8007030605cc74e84c30962222a08bc2531c2e088c08b82530399045e075811684a7094c770808f04460a440c6817b1b7e3b5c76c831f06f6001c35380c307d6057c7f785271d7e013c7b6425382ba0e6c0bd42238446084e1098edc84633afc293834e844705741cc817a8427056473d41cd82f2385a0c6c15d072205ea0aecedf031a39ec075815d06523b5a0c6c18d039311bc76e418b872a3b820aecedb1dbe063476e815d011e065c14881b1031636fa0c6cedb02f606341c98ed6831b06340c9c7371b7d0636089818b800e057c0bc818a82f712940bd418b9696385a0bdcedf1dba42040aec46f1cf505662378ede81bf001c46f86bd0e1e28cc06f411989e23b7a06fc6df1db102ce46f83e7063e3f8c35a407f811e10842224007816636fc03f80071db613f404780df0846111a06fc00707323b6a059c0071db6010e1ce80b2800f001c0f0800700860e9c72940d384ae2152021cdbf0256037a003c00700860f2473d8dbf0256394c06981130342421a021c0431dae03a6047878c800f0f2473d80431dae001c76e89f3025a36fc72983972061001e0218ed701a60f2473d80571c2e031c0478d211a460eac6df812b1ca6014459e8ed5023206bc376856102be05ec0be84ff1d3a19e476f80e9082e001c62f8ed91da20c9c2c98231232a3f4a08cc0431dae0f2473d83ab1b7e04ac729805102b206ac08c415981a60c641e48e7b1a42023c0218ed7075636fc0958e53167a3b5402b8e17018e348c0d8815f02d6102c74e80e91dbe105c0038c5f1db23b442c98231081903be2ec8ee281bf0f2473d40d380863b5c1fe8ed280ff)) (q (ReplayFast.packedGroup 6 0x18f444a40c7940a44ea009c15d018e004c44b88831ea221fa063c0130e36220a009c18300261e940ae401390fa003c44780c7011a004c8218880818f031c0d5888c818f16c426983f3112a285c50d813f10fe225c445858d110100f62ac85690e62236a007c15d001e031c44b803d02e71284043403d807a126a063c0c7110e00f62d6800f099e189c01e856f080d00f6007862702e616b400786270a2e00f20b9c5ad0a35031e0078889062e236c21f88910b7621fc8628883035605ec435400f818e0574007817311261a1c2524173801e060c03e887b0b5a031c23c888902ba15fc00488810b7a404c19b81730b11060e43581831111003e444800f10d6060e43f817b8cea21f2007c88d140a031c23c8183110e223406384791b26057434c888d018e185c26b868121fe222c16985b5133a05ec2d38a0d001d05ee43d88930012220410185f11a9d05ce2da90ff2005031e0ae817302f601f443d80c71122061c44b86990c5e1ec452085590672220a0c3d1311119031e2d68513216a18c42b7880720261a8c06381e882f72234444847b02ba28140bd856f0f62060e89d889682e705740b9817b0c6215bc32586a1036505ee4468a05111211ec0ae913b112e021c4d3417390d62234444847b02ba05ec448817311b6021c3438897006a173c2708f3282e722240ae888d1142224c28a817282f716b48098337202a21f20b9c47b0c52058426b889721aa07e44454161886e44ea0aec3f31129056644685e5111105563338a1c82a319640f3414586aa1da20a1c513146d04fe32d90f4827706244184139833a0ad209bc51f06d5046637a8244822f185c7f4411186b623046a7410d84ce2662077c03506dd03a646a80710ae2230a04ac107136d00f651d900080030fcc08680e90002106c04a80e9007a430c086877502220a646598330800303bc34d84c9000217ec379803d0c66025424640ef822e043408880e9007a1a6c2e580950fb6132408c8151017e0374077411988960434074809500021a6c01e85a908f2171432c82d11452046420d8139026e25ec51e413988ce2aaa09bc137051207744bd8c16826f25ec5a74119923a2484487892d1256241413381dd0449045e0748095053d000601e85a909fa045c3ed803d0b961a6c35285c5121a067405f80dd012a04341f98cf5022203a42d484ef15a6035c20d829900ce12a472f8db71caa3964730837b0002087c4304117807a172c34d85c5121a1a94319810d012a067434682b107e633d43bf8775022203a444d841b0e910446089810d91b200f2074c03d0b5212843ed85cb0c6632a43ba86150cb21b1201ec7db0d36132401e80e902d61f242618603124e32a2074c1130079028e0618d05102900f634d84c9007a413434a8603097e1f240ca83f9007a413430187c901e61a6c34a84c9097e414486a8111012a035c14c81fd014500f608880e9012a1a6c264810d016e21240688a15007a12844d3403d899200f467b86030fa612fa01ec0950ba21e7401e410d833202543ed810d1a8610a4178876f035d04360cc8cf70c061f2404a87db0d36043405f40e9812a1f6c0748dab1a8903a606e869b0992413434a8603097e10a40744111812a1a6c26487d3098612fc0ca86030d261a3467b8cf5029e2b5449a85d0821b24d40a7894e81ef1ac448440ef883620a472c40e98fb621e46a189950f9102563ed8095034a06b405f40a38aee20cc2384095817a02dc04a863b099206ac1e58903014646841f980e7928a019a04ac63b0d36132432c82cb0de2039c0d580e9012a12fc07780bd07ae10a40aa86950046005c3c5830d0432414c12040ef89921a6c0d587db012a0b2c07787c10bee175c34940958c76132404a88fe81df132434d863b01ce03a425f83dd004a1be2074c60308ba280434940e785961a6c26487c909861fcc2fd845b1e8e10a407183dc81cb280c48840e385961f0206fc56f03b5034e26786f281971f3c14540c7892214da060c4b71d9502ce4e989a0811f252449881dd12e100ee01d89de811b16844474085906e3b32041d08105be0512033c41b1335018e082810314c5015630b898680870e547d8403d80aa018c0218f710079015601e82f900aa099c0318939125e11642d04063852e288c0f582711d82015618282f8808700f42b3899114460c1201ec271105207ac41b82971d8100de45e8732806b16ec2dc89e0801f21ec6928882800f3b7c0038ed700860e4402a8034800f010c1bd80371ca600f46df802f000e003c35a8066801f00dc72980551dba118c003803d1b7e003c76c831f008600bc1bd80b31db60e6c77083511d7e023c3578fd5069a0f941f58e1721e6057c0b6806313090156021837b006e394c01e8dbf005e003c76c807b000e023c1cc839f07263b6c7708ed70196237c06f83e701720c7c7f786b30a4e1c4c75f87b91996177c2ec857f1da63b8c4e3842b1a863b7c76a84dd01a5010e46d80551db6020c0218ed7007a36fc0478385095e3b7202ac00f1db2010c76b803d1b7e001c02a408380863b5c01e8dbf001e3b6400384231db6015676f88df01be1acc26b889e80870c941b891571f6203941e48edf10323b6c77184130a7e39ec02a8043079d01560c8803d1b7e032c7718055001e3b6403d80371ca6001c7688f011486096435b8aa52152) (ReplayFast.packedGroup 6 0x1b8c8288e031c26150c1cd8e10835f19fc3d98267102505a60cf82c902d21edc66d879a82d301d403c858b0f3e328c3f24151a19e05420b1c16300ee01d40b487bb0ea606ac88b876282d31dcc0b4905b03561cfa0cfc167060505a603b8075194205a4082c10510f9058e0b1819f035e32fc3a98cbf08ae1f620dec4a500d506be3ab87bf20b620ba0cfc16300ee01ec114883c833b115403b807b0975058e03b8075033a1e4c30a86a102c6255c4db8167141a32843b3416382c61a8430a819f02ce283439f419f80d611e443e819f21ca20ea0cfc07700ea32820b1c6a10c2a067c0b38a0d035e058c7e1875e82c701dc03a810502c506be03b807512ae445c3b3419f8d4218543dd87d902ce1ef45068762833b06743e3819f0b161fea0cfc77b033e33343b6419f8f8e01dc03a8ca1107106763b9819d0eb601dc03a91a70b1632843f5419d8c2a1a74166819782ce1e520bdccbb195e177466241339cb239fc0958dc2820f16ec0bd40df8db22b7202ec05d11b5031e08980b90e82399a059ccb3196a19e2043c6df047e1022041c6eb0a8226da035c00f00d600440898083010e252408e83c91c91021e0358083018e003c47a89a30a96254a041c00f00d60044240896b0f6a254a035c00f00d606ac518406b816601ac0078949023a1a8404180df062a0f240d58e8112ae021c52288da810f003c4a4811d010e15d44b08e990bb6085a035c06b018e06ac1a189b6818f416c007406b80d6003c4a88969134a0474050c1070265020e059806b05f60c2c18a81a703560284059800f03560bec30a86a106160c541e480c7145a01ac08e8082818f086c0af8cd91d223a0412880c71cf213b46dd823d098e3802063c25119b2057c00787351c0207840bc816d0daa08d46dd8e75037a28ba050c3c902be003c0f580c71cf23a44740889904a21cd470081e102da35640508dbb1cea3a4c01580c900ee17cc19f837b051a137c74b40c7823a28b4041c34312d101ae16680b3001e1a8430a82fb0f4a134c04180c700d61de4671830b062a06ac1008197023a25244b889631af624c20cbc1eb02be003c73c8e911d02226412887351c0207840bc816d080210141fd8dbb032e39d44fd8e95116200bc2f9842e832f07ac7248e5103270474047406b8cbe17fc36680410c960eb440e806a818f0b3435082e1055e031a0c6c8fb0f7a25ca0c3c0591035018e4378063122e041c48341839f620e0a063c53d0d9902ce0638949018e21f44538183030e02cc28380c70d423da42ac873b12c216ec4a98d83042e255c3138950830f031c3508f69030e15d44ac4187914e060e46d811d0916291208fd0532115031e08f86a11ed2060c2ba89710166031c19b90a08307031c4538fb0818f1cec08f89790d423da40c18575018d060e08f8971023e02cc0c182cb011e213a0c1c0b30b761a847b485590c9e18640bdc7870d05018603089de823f047c3da40c78e76229c059817b11b6047c25580c682f7236c42c8d3d13ea35040778f1306fa3c72063c20701de173c7898e691e420e1439b8dd08167229c0c189d1018e1a8439d8f69114e060c059817b0aea061c32786010c0a2bdc83982d305ba2d0c16287ed06360374139880f0545061e6238bcf090610dc42c8f1682f71a840bd811f114e3da40c385590a5627620c3c183114e1cec4e889e512e61bdc350864f114e060c4e8873b13ca250427089730c02260c0c3917113c1061e0f685d50c6d02ce059817b0d423da42ac88a7030e15d44a083371fea27620c3c183114e27440bd811f1226031e453873b018e2792059c2cb03061a8432785ff114e18540fe80b3030e432c48588dd0ef216c420190812112414c125830d13a226ec4b9847b0d11061e05986a11ed20eb44538187038204941b48890830f060c08f88a70e76286c0c340b38d423da445383370aea02ca0c5c43711b5061e1af8e64830706ac0bd811f0d423da445381830aea061c22687b512320d7457b418382f6047c4538183030f1ed4589418382f6047c3508f690ab2193c4538183035623ec878852b135a0dcc4a0418382f6047c45387b5165905ee0bd88a7154d05ee35088a70c9e180c08f873b159605ec533887d0226047423b84811c92138427380f312ae1f24559417b823e06ac6738956823f047c453895b023e229c24e81ab0e7605ec46b88ed11ce11ec2708f1e82f7041c60e89b709c2061a08fc18302f6047a0c1c183031605ec47a418b82f606ac4db84e11112061e2438f1e830705ec39d89c082f7060c083817b0e76225a0c1c17b0e7625820bdc18302f606ac4798105001d060e0bd913112ad05ee083800e82c313e402a415d82d6044a0acc5750de904fe49b82671311048682189808203120c89d40c789060582046c48709e500f616787c080270b748d840118242041408388f2801f031c444800f08fe2252007c00f111e00f400987991ef2224c444888710fa1d143a1852f0a52077c04681d921de142c3a3810902021ab43d786c3111a2814288801107e900f6007888f0026031c23c85590f62225c3cc817b007a0562063c13f001e223c009815d112e031c0bdc00f111e18c444885070ab63e82063c17b007a031c446417b801e223c00988890f3217ba0aec00f111e004c44388890f32409444580010686223209fc00f111e)))) (q (q (q (ReplayFast.packedGroup 6 0x4162040d0710c2a40cc3e98631103d01f603e80210b26002c00282710016007c0ed90cd20e2185403a8081012217742ec8e2502e205bc374409180ea020427885dd1c41020603a8e1f035e38c203ec16d00090086010800480e712e424b40218016007c0ed859302da008421684e1102644dc3d94021807241c430a80751c7e13c4720817102de065433c90330c7e197410840058016008401c800b00420014206406d83b613843cb4005801601dc03a80051c1e3af42e98eb7214a1774755400580160014137806d0ba601dc03a8e131c22176c703406d801610842e990b10ae60702002c0210b26209c005861500ee01d40368e0d1d7601cc8528ea90bb63ae406881790daa001472686431d623ad423186e104ce200a039c01f03b501b6010859b0016007c0ed843500da336c409880109b612e4404406d8f461ecc25c84db0f51008600f807700f20efc75385d31d4601cc0368ea509e20082039c615077e209c0b386d480db01dc03c86471d3d0086048880a803f01cc00f91a121aa28546a1401f8d3219540058615003e0084005807700f601e47508fd300da059c0e9406d80f601dc03c8ea100161a6400f86550c2a164436a402182ea05dc0b4401f8d3218bc03a807b00f2386c7e986550c2a08440e888ad065d002e30a807b00ea01e40368021003e020470d86630016435487f84750272008c07d82c30431002e049806d0102198c03a807b00f2386c00f800b1c5e0d2c3c2400b80f6020403a806d001638ec010807d1c6d002e036807500f6020400f8663219a38bc0498021033637fc71b846f1c6a31d471985d500160ef42d79012801701d403d80791c36002c055853f0aaa152470c8e39051e149c0fb8e151fe634ec3598e1d18da36d402280d716a1024e010801f00da0204331807b00ea01e470d80bd1f52008c10c88d300ea01ec33190cd1c5e10ac03d80751c6e01f471d40818042020409a85008103020431887d28103007c010861f21fe185404082f5012633fc81981410cae1f0a049d0ff004201b403b80751c1e384c03e8e088103007c010861f21fe01b403b80750a5a06547078e131c1219fc01e407d8cfe216c26b884a803f00840368093003e0d5c167807d09a601dc03a8079017a051c7028185041e432c820401f80da0084049835700fa01dc03a8079003e38141078f8a803f024c1ab82f7003e052c0368093059e18542c081f5010211ac04c815481030d5c388807d80fa07d4039807b00ea01e46bc8e1b0cc60384105808120d238bc71d8e370cfe02a2049c09300f601d403680791c36082c107866301024354717802103d2077440582d90fbd024e049820f004202b2049c02100da0efc0a380bb012602b68d180ac817704e405d91a121b102ee32d861507b618bc17b40938886024c31c88a5041102b60cf81c2804301b401082e900e6059c26682cf029e219c11584c1211618441258d451f7100f63fe858b0f95008601e8a1700fa01b40108149017602b405440bb8b6201ec03a807907a602ec6bc85e31c3502b6056807700f21fdc648895c815b01ec03c8cd2804301dc03a80790cc638141e980210a5a384c70480a90cfe19f42dc87f7066a2042054c07b00f2218c6418868807b0b3c30a803d014f1a640cb403d80da01dc03a81e7014e00f42968e09191a07c201ec1e7007a029e03b80790123076442d403d833e16ac0a684cd00da00f4306827f0b36029a01ec091016e053401e827f07b201b426685ab014e19ec05b86590fa6185431881cf0aad029e1678249048e422c50c403d859e01b40a485ab05ea1854266803d0cb201ec03a86030c2212f471b859d0dde168c29f8615014e02b405480ab00f601d46ff846f1c6a1b142aa864707420dec70c82e7083236d2048c149036901b6167861500da1a640cb809100ee01e40728cbf0fde32443df40e580ee01e43f58c910f750246036816d0122025c04d82cf00e601dc03d807901ca07348d18ea1046607240a1878f233a20ac6468852839301cc0b6806d039a0b3c04b809101ca01dc03d8079039220fc3c1885e839b025c45b41c980e60b3c04b80910392039666a820f05060afc17780e4839301dc03d8079190620d463f884280db026c03b807900da07a40e481cd03b2202a0f4c85b191a20b20e4c2cf02da01b40488097013607b441e81e909ce07220f4c091012e0b3c03981e883db01cc0ee81e999aa16ac107860f05060e1c15f41dd80f632344108ce5105501b60b684cd03ba07a42668097013601dc03d8079116e079c0f681f91d663a8c7578233045e0bd44f380bd041a01b20fcc07700f210d441682ad0fcd07b604d81ed086a07c641682d70fcd07b6167861500ee01ec03c8eb31d4608d411780210f2a3aa475d85db1d5a191475c41e98ba6130a0f3c07700f21f940efcc910f6d077603d807910b6076c1168cd310a5076e42d880b00ee01e40ecc2ad1301073603b80790396202442582ad0fdd072e03b807b00f2331c25d8cbd0ff9072603b882510a60b8c41e419f991a067a0e1c07b00f2214c669885a833f01ec03c882d19a620aa0b4c1670cf105460b487af02a20b3c0cf4141a17205020a8c07b00ea01e432d8827038632540a88c9c838741bc413416980ea01e40b4882720e241bc64a416982c605a20e0c78f00ee01d403c8e050cc6) (ReplayFast.packedGroup 6 0x15f46d04099871e0e146c64033806600c4683408987e60222049c6170c2a21d2040c093210e0c540404093a10e185418a81ab1442129a048c6150535020633786710cca185433681130101022630b861504f5021630a88328103131405940699b42320403488da80eb185430b81eb05363404036c3f3106d01a642683811b19019e845850e807b03047674017802e00f4317805587e6416c44a403d8c5e00e61f9895e802f18bc005c3f3137d002639c8976800345d401c81ab00420fcc000800905d606b444a88c5058a1a74302872101da055c00b8025013e0f8420d8067007a002c0448055140e0d9c3ae8a9d161615045ef40558caa015414d831c807b0fcc6bb85a48073008417582c50d3a45d401c88c505d61a741628021035100e60448a0e804318bc8ba8020804726a446d4021a1fe1d2c31780210856215a010d0ff0042002405b85d0804343fc86a830b0a921bd2004c69d0b8a0fcc0048021004600e4419803d043600240108023007220cc03a82eb1a6607f403683f313c61a7417d8d7501c6257c4d889dd109e075417e818101a2033c2a8834111fa399c081806880eb01b434e831b011224a2036c3f3059600f60f5808480730084004857680470a6c010c02106164352010c009100a1bd2004c03d001206f400485150b4e15ec4d740098042034406e81a7016e02d401e85150b4e1a7400482cb07be092c01188e9053615d40358c75102d008e1f9830b02b2257c0ea807507e6106c0404009804203440d383f300120c2c0ac80e68013435401080d1034e00f41f9806708360ccc2d2850d0011008601e896d07e61a7401185c9141216fc43c8997112a1a4c14d8603004219dc4ea84c1090e00e427a4023807a01b487f802280db20344b685a70d3a0b2c08b83df0d1e1a5404885bf07ae0f5426a818104aa07941254023807a169c30b869d004628340fd89250d29008e406868b0a2a169c30b869d0caa1a5480882ed0d220c2c1088d37004642ec29d8a0b024613541d4817d011900f62d3861707e619540008449012605cc01b8895053601b44af891b007a040c10a816501bd024e0d281ad1412203428a85a719be43fc2bd4091859634cc044408d86d2003a044c3150041020683b8ce7169d01f630884b480f70fc4149407989ae0232002c0050e3101de0028fbe80c304344a3403792aa003c82d89b4803f007c0358daf0c0217fc74286a10dea0b2c01b831b05a601e403d855b0ac6018446d85af0a6a01dc1d2808080f7279483989d0806f01ac6d785ff0c2a007c03d80890472316427c86011d0a1bd4136880f037e0c3435081fd000e01f41e4826906f602442a18dd11d1e3b9c7848e2d051e00da048c6a11d0a01ac6d785ff003e022411c86f50c2a316427c826913ca36bc035826d003e01ec04482390bfe185462c84f90792180474286f5101e06fc2cf830d03fa01f405c80910c42056c12a88c701f9024603584f90d421854165876902b640bc24e87950ef214641f087591b9a273471488ae81133a146d786010bfe1bd445c807900c2156c00789bb20b6256a040c081144e3bd2040c5d9108101f60f086f51d0a36bc2ff801f00f2180430186a10c2a0b2c1e4800f00fa06840cc831b046e22e4030855b031a256a03ec0d1059606c40c086d502f205b407186f1098208ec09985cf0a32176c195407980d612840b084ea803f00140358e8504360bec1e48e8d00ae07f4003801f01a201e4791807d03220c340cc8ef30362093c06684fd1e3501f600f82cb0d423a1403d81fd07920c6c1d3822f08e101e600f807b00f21a8474286f50c2a060407180ef0231007e0028e8500f607f40038dcf07923a3402b806b0dea086c17d8e2b005a030c03e830d1e0e007c12d818f01021c74044815f0342022c0a986bf0826061a044ce2b1f063c8c2ea8f2707260e6420f89e907c502061e48e8500f607f417d821b00d638ac03e830d119202040d5811300c6399a040c6a104d101f66e780c3005a001c779824f04d61c1438186b720561a14386837b07ca10cc62e8f1a80f701ac06b80ea80f301e474281fd07920c34464897280f3373c74281fd000e086c17d8ef312e617b408e83c91d1901de2e785d50c26413a034c0071de6093c7798dcf019209ac868806880eb04844ab40739266257a010c63303fa18bc1e48021106615dc46483f312ed008634e831b00420374317865507e601b401e827280db003c4af82790eca26fa01ec1ab02c21f8408980631cc500e64e584d713a9008631783f313aa257c4df8fc31129007e4e1874a8017464c05f4009953a243c04489fc800b0fcc643875b0f26058c0a88005033a1e22002c00505921854053800500160024454877d003e216c3d5841d0fbd007e66d8c8d0f450016002801f001601ec03a82f3004200e43cf87fd0f9a0b647178267214a3bda01cc01f004201dc01c82ab0fc5008603b87e5102641ac3e84005803e00f403c80050042007c01c87e505e61f3416c8ee88073008403c80770c4a0cd40ef4021803e01b2002c00b081a00140b6800b0072008403980751c8a38f42ee82711c4501ce010859b001600e400285d300ea391400586e3012209bc71185db1c860e6c03984408043166c00580390dc60014010807d0102024600f81db02921fd4048878f0b76072c42540918c62)) (q (ReplayFast.packedGroup 6 0x2c02085ff1b5e01ac00184a10762078437e8f830711010605180411edd028e00585ff019a36ba001c53d0006044c037c0110b05000e00586070cbe17fc6d780cf0a6a01bc006853d03d6028c0018423076e117c7eb8468819f15c4066c003076e27fa065c00b0812468442b40a388e61b1c05186ca8143002c08e806b08f20282064c98b08f6263a060c00b0c6215bc51286a30f5902fe4b7847b12d5015627384d711d500e62e781370b0d002e01c8055001502ee16585b111de17ac45f409188f600cc04885ee80a70b3404c8052817336f473b812b1c9d012e0258440816b026c01b40b381360b2415e8611006d02be1bc8915004a006c2424085810a440a056ce67015a3ec472e40ad8146216473040ab83560042054c4a903de1932053c38111b5017e02f88da814b0e3446d40a386fe236a04fc38b11b500de26080368137053c01b4099899a00da04bc4c9006d024e32c8036812315a446d40778306236a033c10111b5016639c9043019500260048036803312fc01b400d80ce197c166801904960784033865f059a006412190a70496025c455821b0d8202742e68059049e196432b82fb06161e2c00684b306463ffc7f380768033197c0338525059a195c32d80910b660064052409183c204a2033c4ed013a0b34185800d062a196432b86c100ce0a0419186cb0852177436940678cc2196432b865b01363d54867806680ef104c03b4089894201aa042c47d11b5020608590ff094228d4317904d0dea0c2c17f407f85f226444278992802300443a340758b6203a2039c873093a0cf43b8400980122832036c0090b0101a6004877880cb00240784053801219e2027c28b0f6a023a026c2271371012e207842301a9011e2b188da807f10cc46d4033868a236a018c00901a500be00b91748057188c2ad8106801302440048617005635bc01788db00620dfc3eb8d6c806300bc30b8615142100be004802f074635d2017c0811aa200ac2ef8d6e805700241ce86170c2a21da00ec37d11b5002601980090102185c30a803f0a7e00740188c691a7234744bf90091fe61acc015837b206a15f46b2402b8102185c290806519fa00ac0179053022a32ba018c615003a00fc29f80330012020430b86710cda01a40f590530436012c00c81b9006225fc0268d2b049e24048258ff30e0a1acc13582fb008e0dec81a809e809b02044bf866d0ce2185c0f5804b0372006410d90530a7e19bc33285df009a013c17d805300ca00bc08a83590a9205ea029c6b30d763fcc354890104d6093468c404f809a185433680810ce2185c0f5804b03720064829853f008e1acc7f98901053a001a026c6170c2a0dec2be88a2808f019401781150e9100c601f800900d9007601890ad0012071c6378053009e00ac30b81eb043600fc023806d0cda19bc20886170c2a007464f8d8719760cfc1bd80a307e601ca00ec5df0bba00746c685491b1d007600e86b5205631946528549194d011e0408d5b18d2325c6aa80f9003900c601f853f0066002404086170ce2185433680691ab631a467e8d1d006206ec03a80471aca086c1258875206a17e40f1836d0d66159c2938ff3137e35540f9804d072602bc1b38d5f07ca11ec0874075810201a467e80331a3a06ec634800912fe185401f853f0c2e15f41bd85210d663fcc0f98549128501a601f800900d201b663b85df0bba32042a48c8480d300fc019800900d234ac2ef85dd1a62152469a4069807e185403480310a7e002430b893b1fe61acc342837b206a15f46d08099003a15946c640698012342c2ef85dd1a26152468a4047807e14fc01980090102185c30a8089206a011c2ef8c771a56342c4bf82a71275011e30a8617010201b467e403f8066002404086170c2a15dc4198c811aca3684698897f049e17746d8806906f600fc8288d99008e344c29086bb0ad61aa417d826b043601d2023c61703d642b410d8ca50e66427c44e403f8c2a185c4198577007e07541f989e3109e277201fc0810c2e19c430a866d008e344a019c0810c2e19c430a866d006615dc41981ff007e01fc6898243106e25042ae893e80ff020430b86710cda0714054403f8c2e086c0f580811aca344c10e8d4a806700fc01980090a9e15546d085dd1b6100fe04080330a9e3592019c0910102354400485db0bbe15546d14009801200fc05580ad006631ec053807e806702ac01f80ad001202040198d5f19fa3554293807f8c2e185430d4033807e024c056800900660dec30b8615019201943598ff300fe0214419853f066610f41f989dd137e26c41a38d071276349a042c09306f600240568033019200fc03286bb0e0e021429f85550bb634546c7852707e615b203fc0090156343c01f80ad1b12149c30b861500fd02b61c88093812600fa055c03f0c2e18541cc8874814f31842938c70810b021401f40999a26020430b86710c2a19b4125806c808f090c036403f807e0e6401f861504c100fe004803f0c2e1854053403f990236a401f88e10c6a344c01880811aca03241bd80650d721c0433786710cca19b4277809906b2118c098804681334204055403f8846236c8468098806700cc638803f18c1021630b8084815733742378dac8153012c0f540098122075430b8615001235d4053c39b0af9002630a861719d618541f98008813f) (ReplayFast.packedGroup 6 0x2532015c00109a20bcc164809b006e068c03e401f812e140a002c005001d00361948365001619042988064800b00340028dc8801b1cdc1e0853d1cc23a1c09683a11e2d001602d800d003e0014713401f800206cc0c0817902fe1f541e1400d801a0f241e14005800a0f247434005800206cc01680c300b6046c1e1816b1d5a00044918eef031206cc0af8057145a2594131826701161afc05880050276136478c400d8002002c00684a10102420481881131d0e37240af805f00ba001c4b2817902ba3c647138ead0002007c8438eee803f015c131826701161afc058873d09d204ea006cf17001a39848408e87025e1cdc6e4400d826204b46e483c11d0d002600081eb007601841388ec2800f2584007905b1381000e00180070002262c4db912b12d5001e4b589530002002c4e0800709c615642ba857313720004316898b1376141c19e884f05aa24e40ea897d001226f42db854480130004163820f0b560992003c003136e075c0c584f68007002c04089c10002262c7a8896a8003002c015800700d61924001800900021a8416682e1134a00bc05189b68013003c015802f00d225ac04188f4800300ac01789b70002269421a80088003002c0008011005600bc03486a100da00344be801f20850026015896b0002004407f89b900d2002487e89388013002c017802b136e003c4b5807900d209e4004897d0dee01ec4e04001801600ac007802f136e01a403584790d4241dc4be89a30a9623d403689a5086a0004020807900110106015804100d10006005802b00d201ac23c800f1346152c47a907712fa047c0008041803e0a2a000c00b005600bc4db86a100da03144de916700022702017c02b015601a43da896a803f01340344013801e15044b74009801601ac003864900061a8402986730596001c04d8055030a184411a8310800f0024008800b0012044c0098069001e0104044802f000e013c063801f1cce01642a18e690b0e10ac0128145024a393c05781931c8d016647d89d10dd625ca027c00b00820e7c035404180160024089801300d6008642380ad004236da017c01303f90086021885d1cba029c730401380161bec009802f0042062c0488067138100860058021005e267c37d800900d201ac23c8113001e010401982871cba402c47888f700de0d82020c00f0012044c01083c91346391a017c00b00d200244cf88f91372042437d8084804302ac00488cb00d1004e038800b0026008403480090df601cc027402180160084005862f0e160bb401780690102002402c81d51f0602ea009c00b0dea15640098159008101c600580130dea1564020c18b001618bc03a401380160204017898100d200244db85e911ed002600582cd0012008450b86a10caa0b8437a8559002601040d3862f09a635fc42b806b08f2002c8d08465204a112c00c404180d226e4113852e8027002c004862f034e0b3401084d31afe024c19b80cb02f20784015800b0012008416686a10caa0b844dc8a1700d20f240f582270172003a004c00b035601ac252800b00121a840d5806d00d611e4009804100e20d0c58640718016010400986a103560024036806b08f201c446884f680e3002c020801300120f2435081ab00da024c03480a1023a259c5f04041802606ac03489b7165602844754013801606ac00486fb002601c40208095136e01a435080a109ce239c04c809b10a200dc4728603143d02564db809500d1010600981ab136e02d445a80411aed02d600581ab136e1bec312806901423f644734071801606ac4db86a100da01a458180a11199015604c80b48027002c035847921c9002600581ab00d201ac23c80090b6a01540388343136e26040098095a0b622d2038c055001216d4038802b168a004c57f4071801600240d382cd0d421e9400690631b2901564e0802b80e2003a004c00f001601a400480550ab206ac0358479005601c44db8285068628fc0068be080e3416c034402b801206ac4eb800b001201540d382cd00d611e4350802b0aea01c404e82e1068626ca015c069166615044dc4009801601540078009012a1bec015806920b626e2015c00b0d420b340d5802b12e6274437b8982812b01540078009035601a404a802303160034020804e812b002c04980691e3a16e404a87a520b626f204ac361067e3c2a004c00b0126069c0d582cd00d201ac23c86a10aea267c038809d05c2008c78e80350b76169c4dd874d0011015602a800b013236bc3018e850fa6006202ac0930356025402a806909ae416c4db40959e463c642ec8f248127002c0358399001606ac0de400980161a84004406980160334034809310fa02244ab8a93012a2a7c270844d1f362982066c00b012602244ab806b014711e41a14095801601a401040938016024c4a985c100d5024e2728069801601ac049806903561292034c00b01261e944ae800d055e01a44fb850913e21134350808900da27b44f5862d04fa17d2034c00b0112255c04987a5055e1a84036895d00d229bc1019167233a2b141548ac280d3002c04486a1012601b43d2895d1296002c350835b0b72258431780db0221003600586a1001a01a2037c4cf00dd024e4a9887d1b4a23ca03ac8b30bc101be005811311ba01d40374041812a255a001c6550126010408980030d9e160c27384988007))) (q (q (ReplayFast.packedGroup 5 0x373200dc00100d2432c1b8400989fa0006004806d0036156421685e10076006c2168001016216ec00f85e68013000400e8009009a006c2ac803b085a02c43bb80428013010430080670cce002400e803b0036000405882770049007e4a08267009d007600d803b10b1006e01d8001003600140118215007e0074778802f01310076002801b003e00fc01c802300da235400e83ad000208540db80991dd9007e002801b0072008c0008027003e02c4039808f00ea0b64017833f06c23bfc0428376804f08146b98faf08da01140138028803f3b2400e8fb11d8d006e0588001003601b4026807f0c4a007c7ec8fd112e5007e03084e7003d006e00280010162006c48a83791f5e01ec004802580fe3d4405f401b885601cc04287d30002006c026834900ce0104333866b0c0a180429b808b0069006e0048001016207ac01e808f00ea226416c84f11e09000600d8001017a049a000c025003603cc000803b016201cc092908101ea3ee42ea800f08a640bc04889c8804b006c0798073010a01c434b8ffb1ed60b0200dc0010076012c1bc802500360454046404b816e02f402c842300c2140c268807c8003012c1d180b100da002405f8f510001012e01d804b004601b42bc85af0159012e01d803910b2001201cc42d007100d60588073006a0244784404392b6276414289408077017c0358055007601840114039808601da011c13d00110066011844100090026004805f00d600ec02a86670cd2006401c88450096001201cc00900d6015402f803b012a01e4002803901b21b7446a80968073423404f40198012152403540099e3e01cc004800709c22742004c073015e173c00480391a79002603986670ce6169c2d5858f0076002430184e7003102c60398006815f3c8403985bb000d010e021809f815e007404f8dc6815f3c340538dca815b035c030806d00760eb41028cb08157002c49e80ab00a5009e0138596800300040644081800203da005c081001501fe000807e8157123c00540a382b2002a050c00b0002138a04dc00116a50266000813e812f000451c4095800236aa049ca1700150246000833a8117000415d4089944a002a042c00121b1020e00086b080fb000449a407b892a002a03cc001169901d600082f880e71cec005401580020052038c001089d01be37a800a80db194c005406b8dca002a034c4a10015019e7b4800a80cb1a6400540618d3e002a02fc63100150176000898a80b700044c44059800206d202bc001036501562b9800a80a700044c7404f8002264a026c57500150106328800a8077193c005403780020a52017c00b0d3e133c281402d8002) (ReplayFast.packedGroup 3 0x3974019897080170004034800b00c20d841ff8e4f011e00c4048401580220004006806900c202a400481130016396c00a8071076500460048010802b0024089800b002a1cba006c00900220024089800d1cb6002c00ac071013500360008009022601a400580210932018c16c80830102041402e4009800201a429e8009000a0034000806900c207f42a780a8801b0074000800f013a01a400580150122371439780a5014e3c1c0068efe802b00740058007000201a400a801f0862432c28280510092006c1ba842b010e030419f8492803f0074007800b000e13446e684e7016500760058007001e0214015801b09ce)) (q (ReplayFast.packedGroup 2 0x3644000400580060014004c9b70026255a002c001001a00242708007002e019405080a3075e001421a830100fe024c02d400d800600640018009001625bc4e88047001a001c04980aa801b0c3c029400b8316001469f80008013015c001c00f00020024089800d0022391c03480610112005408e80030016) (ReplayFast.packedGroup 1 0x370792000c004800b000a000402a806f000e44ac89c896a800b01740078fc30059000600180050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26138 : (runProg 6 (evenMask 217) (s26138,get4 s26138 0) p26138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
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
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h43 h46 h54 h56 h58 h61 h64 h76 h80 h84 h87 h90 h91 h99 h106 h107 h111 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s26138 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4427,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R Z5209 u91 91),Z1023,Z1023⟩,⟨Z1966,Z5752,Z1966,Z1966⟩,⟨(R u121 Z2955 121),Z6913,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1279 121),(R Z5351 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2246 43),Z6022,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7244,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z450,Z4926,Z450,Z450⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5456 u91 91),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u80 Z2500 80),(R Z6362 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3545,(R Z7735 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z5108 u20 20) u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1831,Z5627,Z1831,Z1831⟩,⟨Z2731,(R Z6592 u111 111),Z2731,Z2731⟩,(R (R Z4144 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4523,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,Z5247,Z1082,Z1082⟩,⟨(R u71 Z2007 71),(R Z5785 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),Z6988,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z296,(R Z4782 u76 76),Z296,Z296⟩,⟨Z1447,(R (R Z5374 u90 90) u106 106),Z1447,Z1447⟩,⟨Z2285,Z6084,Z2285,Z2285⟩,⟨(R u126 Z3303 126),Z7337,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),Z4989,(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨(R u1 Z1677 1),(R Z5484 u91 91),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2551 121),(R Z6410 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3670,(R Z7765 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z5133 u20 20) u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u99 Z1853 99),Z5656,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2769,Z6682,Z2769,Z2769⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4628,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1123,Z5285,Z1123,Z1123⟩,⟨(R Z2077 u120 120),Z5841,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3105,Z7033,Z3105,Z3105⟩⟩,⟨⟨Z334,(R (R Z4839 u76 76) u106 106),Z334,Z334⟩,⟨Z1498,(R Z5402 u90 90),Z1498,Z1498⟩,⟨(R Z2344 u111 111),Z6162,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3373,(R Z7512 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z623,(R (R Z5068 u20 20) u84 84),Z623,Z623⟩,⟨Z1724,Z5517,Z1724,Z1724⟩,⟨Z2614,Z6464,Z2614,Z2614⟩,(R Z3976 u76 76)⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1888,Z5686,Z1888,Z1888⟩,⟨Z2840,Z6825,Z2840,Z2840⟩,(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4680,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1182,(R (R Z5316 u90 90) u91 91),Z1182,Z1182⟩,⟨Z2145,Z5974,Z2145,Z2145⟩,⟨(R u126 Z3198 126),(R Z7132 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4877 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1574,(R Z5432 u91 91),Z1574,Z1574⟩,⟨(R u43 Z2407 43),Z6240,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3428,(R Z7595 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z657,(R (R (R Z5087 u20 20) u84 84) u90 90),Z657,Z657⟩,⟨(R Z1759 u106 106),Z5597,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u56 Z2671 56),Z6520,(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R Z4060 u90 90)⟩,⟨⟨(R Z885 u20 20),(R (R Z5183 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1922,(R Z5716 u106 106),Z1922,Z1922⟩,⟨(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184),Z6884,(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184)⟩,(R Z4356 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4439,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1049,(R Z5214 u91 91),Z1049,Z1049⟩,⟨Z1972,(R Z5766 u106 106),Z1972,Z1972⟩,⟨(R u121 Z2959 121),Z6923,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z267,(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),Z267,Z267⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5356 u90 90),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u43 Z2250 43),Z6030,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3244,(R Z7253 u28 28),Z3244,Z3244⟩⟩,⟨⟨Z459,(R Z4939 u90 90),Z459,Z459⟩,⟨Z1637,(R Z5460 u91 91),Z1637,Z1637⟩,⟨(R u57 Z2512 57),Z6380,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3608,(R Z7740 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5116 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1835,Z5634,Z1835,Z1835⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6614,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R (R Z4159 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4532,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5256,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2019 71),Z5819,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R (R Z6998 u28 28) u111 111),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4795 u76 76) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5378 u90 90) u106 106),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6100,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3318,Z7348,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R Z5020 u106 106),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R u65 Z1694 65),(R Z5492 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6428,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z3696,Z7808,Z3696,Z3696⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z5141 u20 20) u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1858,Z5661,Z1858,Z1858⟩,⟨(R u126 Z2806 126),Z6694,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4223⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4643,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1127,Z5291,Z1127,Z1127⟩,⟨(R Z2082 u120 120),Z5848,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3117,Z7049,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z340 7),(R Z4847 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1536 126),(R Z5410 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2377 126),Z6172,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3380,(R Z7527 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z629,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z629,Z629⟩,⟨Z1730,Z5538,Z1730,Z1730⟩,⟨(R u99 Z2645 99),(R Z6484 u111 111),(R u99 Z2645 99),(R u99 Z2645 99)⟩,(R Z3984 u76 76)⟩,⟨⟨(R u65 Z845 65),(R (R Z5168 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,Z5692,Z1897,Z1897⟩,⟨Z2865,(R Z6843 u28 28),Z2865,Z2865⟩,(R Z4309 u90 90)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4719,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u56 Z1198 56),(R (R Z5323 u90 90) u91 91),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z5986,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3202 126),(R Z7136 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4887 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1582,(R Z5439 u91 91),Z1582,Z1582⟩,⟨Z2415,Z6260,Z2415,Z2415⟩,⟨Z3446,(R Z7657 u111 111),Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z5091 u20 20) u84 84) u91 91),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1764 u106 106),Z5602,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u56 Z2678 56),Z6532,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z4100⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5189 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1928,Z5728,Z1928,Z1928⟩,⟨(R u57 Z2939 57),Z6889,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4455,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1070 u87 87),(R Z5221 u91 91),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1976,(R Z5770 u106 106),Z1976,Z1976⟩,⟨(R u121 Z2963 121),Z6930,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z287,(R (R (R Z4763 u20 20) u76 76) u84 84),Z287,Z287⟩,⟨Z1360,(R Z5362 u90 90),Z1360,Z1360⟩,⟨Z2254,Z6048,Z2254,Z2254⟩,⟨Z3259,Z7261,Z3259,Z3259⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4951 u90 90),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u80 Z1644 80),(R (R Z5466 u91 91) u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u57 Z2525 57),(R Z6392 u111 111),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3632,(R Z7746 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5121 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 Z1845 99),Z5643,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2749,Z6628,Z2749,Z2749⟩,(R (R Z4176 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4561 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1106,Z5264,Z1106,Z1106⟩,⟨Z2041,Z5826,Z2041,Z2041⟩,⟨(R u121 Z3046 121),Z7004,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4803 u76 76) u91 91) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1476,(R Z5391 u90 90),Z1476,Z1476⟩,⟨Z2310,Z6128,Z2310,Z2310⟩,⟨Z3326,Z7372,Z3326,Z3326⟩⟩,⟨⟨Z561,(R (R (R Z5058 u20 20) u84 84) u91 91),Z561,Z561⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5497 u91 91),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2589,Z6442,Z2589,Z2589⟩,⟨Z3795,(R Z7847 u111 111),Z3795,Z3795⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z5146 u20 20) u84 84),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1862,(R Z5666 u106 106),Z1862,Z1862⟩,⟨(R u126 Z2818 126),Z6710,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4239⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4652,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),Z5297,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2091 57),Z5859,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3121,Z7091,Z3121,Z3121⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4858 u76 76),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1547 u90 90),(R Z5417 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u126 Z2390 126),Z6192,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3386,(R Z7568 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z641,(R (R (R Z5077 u20 20) u84 84) u90 90),Z641,Z641⟩,⟨Z1736,Z5559,Z1736,Z1736⟩,⟨(R u99 Z2651 99),(R Z6494 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,(R Z4000 u76 76)⟩,⟨⟨(R u65 Z854 65),(R (R Z5173 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1903,Z5703,Z1903,Z1903⟩,⟨(R (R Z2874 u87 87) u120 120),(R Z6847 u28 28),(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩,(R Z4319 u91 91)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z4738 u76 76),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5340 u90 90),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u43 Z2202 43),Z5998,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨(R u126 Z3206 126),(R Z7171 u111 111),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4904 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1600 u87 87) u91 91),(R Z5446 u91 91),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨Z2459,Z6280,Z2459,Z2459⟩,⟨Z3498,(R Z7693 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u80 Z682 80),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),Z5607,(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,⟨Z2695,(R Z6554 u28 28),Z2695,Z2695⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R Z938 u20 20),(R (R Z5198 u90 90) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5736,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2946 57),Z6893,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4489,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1075 u87 87),Z5234,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u7 Z1987 7),(R Z5778 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,Z6965,Z3018,Z3018⟩⟩,⟨⟨Z291,(R (R Z4768 u76 76) u90 90),Z291,Z291⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5368 u90 90),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2259,Z6060,Z2259,Z2259⟩,⟨(R u126 Z3291 126),Z7288,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4961 u91 91),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u80 Z1652 80),(R (R Z5472 u91 91) u106 106),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u121 Z2542 121),Z6402,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3641,(R (R Z7760 u28 28) u111 111),Z3641,Z3641⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5126 u20 20) u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u99 Z1849 99),Z5649,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2761,Z6666,Z2761,Z2761⟩,(R (R Z4188 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4583 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1115,(R Z5270 u106 106),Z1115,Z1115⟩,⟨Z2052,Z5831,Z2052,Z2052⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7025,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4812 u76 76) u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1490,(R Z5396 u90 90),Z1490,Z1490⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6148,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3355,Z7390,Z3355,Z3355⟩⟩,⟨⟨Z609,(R (R (R Z5063 u20 20) u84 84) u106 106),Z609,Z609⟩,⟨Z1713,(R Z5505 u91 91),Z1713,Z1713⟩,⟨Z2610,Z6450,Z2610,Z2610⟩,Z3854⟩,⟨⟨Z811,(R (R (R Z5151 u20 20) u84 84) u106 106),Z811,Z811⟩,⟨Z1873,(R Z5671 u106 106),Z1873,Z1873⟩,⟨(R u56 Z2827 56),(R Z6754 u28 28),(R u56 Z2827 56),(R u56 Z2827 56)⟩,(R Z4272 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4667,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),Z5309,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2102 57),Z5956,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7118 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4864 u76 76) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1560,(R Z5423 u91 91),Z1560,Z1560⟩,⟨Z2403,Z6220,Z2403,Z2403⟩,⟨Z3417,(R Z7591 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z649,(R (R (R Z5082 u20 20) u84 84) u90 90),Z649,Z649⟩,⟨Z1750,Z5587,Z1750,Z1750⟩,⟨Z2666,Z6512,Z2666,Z2666⟩,(R Z4028 u76 76)⟩,⟨⟨Z873,(R (R Z5178 u20 20) u84 84),Z873,Z873⟩,⟨Z1914,(R Z5710 u106 106),Z1914,Z1914⟩,⟨(R u56 Z2884 56),Z6874,(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R (R Z4331 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4750 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5345 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z6012,Z2242,Z2242⟩,⟨(R u126 Z3210 126),Z7211,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4915 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1605 u87 87) u91 91),(R Z5450 u91 91),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨(R u80 Z2493 80),Z6352,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3505,(R Z7702 u111 111),Z3505,Z3505⟩⟩,⟨⟨(R u80 Z689 80),(R (R (R Z5101 u20 20) u84 84) u91 91),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),(R Z5613 u106 106),(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6572,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R (R (R Z4132 u20 20) u84 84) u91 91)⟩,⟨⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R Z5203 u90 90),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,⟨Z1957,Z5745,Z1957,Z1957⟩,⟨(R u121 Z2951 121),(R Z6898 u111 111),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4431 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1032,(R Z5210 u91 91),Z1032,Z1032⟩,⟨Z1968,(R Z5761 u106 106),Z1968,Z1968⟩,⟨(R u121 Z2956 121),Z6919,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1280 121),(R Z5352 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2247 43),Z6024,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7248 u28 28),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z452,(R Z4927 u106 106),Z452,Z452⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R Z5457 u91 91),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R Z2501 u111 111),(R Z6364 u28 28),(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3546,(R Z7737 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z696,(R (R Z5110 u20 20) u84 84),Z696,Z696⟩,⟨Z1832,Z5628,Z1832,Z1832⟩,⟨Z2732,Z6596,Z2732,Z2732⟩,(R (R Z4147 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4524,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R Z5248 u106 106),Z1088,Z1088⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5788 u106 106),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z3029 57),(R Z6989 u111 111),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z297,(R (R (R Z4784 u76 76) u90 90) u91 91),Z297,Z297⟩,⟨Z1459,(R (R Z5375 u90 90) u106 106),Z1459,Z1459⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6092 u111 111),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3306 126),Z7338,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z5015 u106 106),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u1 Z1678 1),(R Z5486 u91 91),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2556,(R Z6412 u28 28),Z2556,Z2556⟩,⟨Z3689,(R (R Z7766 u28 28) u111 111),Z3689,Z3689⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z5136 u20 20) u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u99 Z1854 99),Z5657,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2770,Z6686,Z2770,Z2770⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4635,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1124,Z5287,Z1124,Z1124⟩,⟨(R Z2079 u120 120),Z5842,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3114,(R Z7034 u111 111),Z3114,Z3114⟩⟩,⟨⟨(R u7 Z335 7),(R Z4841 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1499,(R Z5403 u90 90),Z1499,Z1499⟩,⟨(R Z2345 u111 111),Z6164,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3375,Z7518,Z3375,Z3375⟩⟩,⟨⟨Z625,(R (R Z5069 u20 20) u84 84),Z625,Z625⟩,⟨Z1725,Z5527,Z1725,Z1725⟩,⟨Z2620,Z6472,Z2620,Z2620⟩,(R (R (R Z3977 u20 20) u76 76) u84 84)⟩,⟨⟨(R u1 Z830 1),(R (R Z5165 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1893,Z5688,Z1893,Z1893⟩,⟨Z2851,(R Z6829 u28 28),Z2851,Z2851⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨Z163,Z4691,Z163,Z163⟩,⟨(R u56 Z1191 56),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2151,Z5976,Z2151,Z2151⟩,⟨(R u126 Z3199 126),(R Z7133 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z387,(R Z4882 u76 76),Z387,Z387⟩,⟨Z1577,(R (R Z5433 u91 91) u106 106),Z1577,Z1577⟩,⟨Z2409,Z6244,Z2409,Z2409⟩,⟨Z3441,(R Z7596 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z674 u16 16) u46 46) u142 142),(R (R (R Z5088 u20 20) u84 84) u91 91),(R (R (R Z674 u16 16) u46 46) u142 142),(R (R (R Z674 u16 16) u46 46) u142 142)⟩,⟨(R Z1760 u106 106),(R Z5598 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 Z2672 56),(R Z6524 u111 111),(R u56 Z2672 56),(R u56 Z2672 56)⟩,(R Z4083 u106 106)⟩,⟨⟨(R Z887 u20 20),(R (R Z5185 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1923,Z5725,Z1923,Z1923⟩,⟨(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184),Z6885,(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184)⟩,(R Z4367 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4443,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1054,(R Z5215 u91 91),Z1054,Z1054⟩,⟨Z1973,(R Z5767 u106 106),Z1973,Z1973⟩,⟨(R u121 Z2960 121),Z6926,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z268,(R (R (R Z4760 u20 20) u76 76) u84 84),Z268,Z268⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5357 u90 90),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2251 43),Z6032,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3246,(R (R Z7254 u28 28) u111 111),Z3246,Z3246⟩⟩,⟨⟨Z460,(R Z4946 u90 90),Z460,Z460⟩,⟨(R u80 Z1638 80),(R Z5462 u91 91),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u57 Z2515 57),Z6382,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3609,(R Z7743 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1836,Z5637,Z1836,Z1836⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6620 u111 111),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R (R Z4160 u20 20) u84 84)⟩⟩,⟨⟨⟨Z35,Z4539,Z35,Z35⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5257,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5821,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3033 57),(R Z6999 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4797 u76 76) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5380 u90 90) u106 106),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6120,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3319,(R Z7350 u111 111),Z3319,Z3319⟩⟩,⟨⟨Z548,Z5045,Z548,Z548⟩,⟨(R u65 Z1695 65),(R Z5493 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6430,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z3729,Z7810,Z3729,Z3729⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5142 u20 20) u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1859,Z5662,Z1859,Z1859⟩,⟨(R u126 Z2807 126),Z6700,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4647,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1128,Z5293,Z1128,Z1128⟩,⟨Z2083,Z5849,Z2083,Z2083⟩,⟨Z3118,(R Z7058 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4849 u76 76) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1541 126),(R Z5411 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2382 126),Z6180,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3382,(R (R Z7528 u28 28) u111 111),Z3382,Z3382⟩⟩,⟨⟨Z631,(R (R (R Z5074 u20 20) u84 84) u90 90),Z631,Z631⟩,⟨Z1732,(R Z5543 u106 106),Z1732,Z1732⟩,⟨Z2646,Z6486,Z2646,Z2646⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R u65 Z849 65),(R (R Z5170 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,Z5694,Z1899,Z1899⟩,⟨Z2868,(R Z6844 u28 28),Z2868,Z2868⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z4733 u20 20) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R Z1203 u20 20),(R (R Z5325 u90 90) u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z5988,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3203 126),Z7146,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4888 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1583,(R Z5442 u91 91),Z1583,Z1583⟩,⟨(R u43 Z2418 43),Z6264,(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3449,Z7659,Z3449,Z3449⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u99 Z1792 99),Z5603,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u56 Z2683 56),(R Z6536 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z4107⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5193 u90 90) u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1931,Z5730,Z1931,Z1931⟩,⟨(R u57 Z2940 57),Z6890,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4383 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4467,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1072 u87 87),Z5224,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z1977,(R Z5772 u106 106),Z1977,Z1977⟩,⟨(R u121 Z2964 121),Z6931,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z288,(R (R (R Z4764 u20 20) u76 76) u84 84),Z288,Z288⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5363 u90 90) u106 106),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2255,Z6052,Z2255,Z2255⟩,⟨(R Z3260 u111 111),Z7268,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4952 u91 91),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u80 Z1646 80),(R (R Z5468 u91 91) u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u121 Z2535 121),Z6394,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,(R Z7747 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5122 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 Z1846 99),Z5645,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2755,Z6656,Z2755,Z2755⟩,(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4563 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,Z5266,Z1108,Z1108⟩,⟨(R u56 Z2042 56),Z5827,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z3055 121),Z7010,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4805 u76 76) u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1484,(R Z5392 u90 90),Z1484,Z1484⟩,⟨Z2313,(R Z6130 u28 28),Z2313,Z2313⟩,⟨Z3351,Z7383,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u140 140),(R (R Z5059 u20 20) u84 84),(R (R (R Z569 u16 16) u28 28) u140 140),(R (R (R Z569 u16 16) u28 28) u140 140)⟩,⟨(R u65 Z1703 65),(R Z5498 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2602,Z6444,Z2602,Z2602⟩,⟨Z3799,(R Z7850 u111 111),Z3799,Z3799⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z5147 u20 20) u84 84),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1864,(R Z5667 u106 106),Z1864,Z1864⟩,⟨(R Z2821 u120 120),Z6713,(R Z2821 u120 120),(R Z2821 u120 120)⟩,Z4251⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4659,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),Z5302,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2093 57),Z5862,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3123,(R Z7097 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4861 u76 76) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1553,(R Z5418 u91 91),Z1553,Z1553⟩,⟨(R u126 Z2394 126),Z6200,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3388,(R Z7578 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z644,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z644,Z644⟩,⟨Z1738,Z5562,Z1738,Z1738⟩,⟨(R u99 Z2656 99),Z6500,(R u99 Z2656 99),(R u99 Z2656 99)⟩,(R (R Z4011 u76 76) u106 106)⟩,⟨⟨(R u65 Z856 65),(R (R Z5174 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1905,Z5704,Z1905,Z1905⟩,⟨(R (R Z2875 u87 87) u120 120),Z6858,(R (R Z2875 u87 87) u120 120),(R (R Z2875 u87 87) u120 120)⟩,(R Z4321 u91 91)⟩⟩,⟨⟨⟨Z194,(R Z4745 u76 76),Z194,Z194⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5341 u90 90),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u43 Z2208 43),Z6000,(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨(R u126 Z3207 126),Z7182,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1601 u87 87) u91 91),(R Z5447 u91 91),(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6284 u111 111),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3500,(R Z7695 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z683,(R (R (R Z5097 u20 20) u84 84) u91 91),Z683,Z683⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5609 u106 106),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2700,(R (R Z6560 u28 28) u111 111),Z2700,Z2700⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z940 u20 20),(R Z5200 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5737,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2947 57),Z6895,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4491,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,Z5236,Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R Z5779 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),Z6976,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z293,(R Z4772 u76 76),Z293,Z293⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5369 u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2260,Z6068,Z2260,Z2260⟩,⟨(R u126 Z3293 126),(R Z7291 u111 111),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z493,(R Z4964 u91 91),Z493,Z493⟩,⟨Z1654,(R Z5481 u91 91),Z1654,Z1654⟩,⟨(R u121 Z2544 121),Z6404,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3661,(R Z7761 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5127 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 Z1850 99),Z5652,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2764,Z6668,Z2764,Z2764⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4587 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1118,(R Z5273 u106 106),Z1118,Z1118⟩,⟨Z2058,Z5833,Z2058,Z2058⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7026,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4822 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1495,(R Z5398 u90 90),Z1495,Z1495⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6150,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3357,Z7391,Z3357,Z3357⟩⟩,⟨⟨Z615,(R (R Z5065 u20 20) u84 84),Z615,Z615⟩,⟨Z1717,(R Z5508 u91 91),Z1717,Z1717⟩,⟨Z2611,Z6452,Z2611,Z2611⟩,Z3866⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1876,Z5680,Z1876,Z1876⟩,⟨(R u56 Z2830 56),Z6760,(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R (R Z4275 u90 90) u106 106)⟩⟩,⟨⟨⟨Z141,Z4671,Z141,Z141⟩,⟨(R u7 Z1146 7),Z5312,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),Z5960,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7128 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4866 u76 76) u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1564,(R Z5427 u91 91),Z1564,Z1564⟩,⟨Z2404,(R Z6224 u111 111),Z2404,Z2404⟩,⟨Z3422,(R Z7592 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z650,(R (R (R Z5083 u20 20) u84 84) u90 90),Z650,Z650⟩,⟨Z1751,(R Z5588 u106 106),Z1751,Z1751⟩,⟨(R u56 Z2667 56),Z6514,(R u56 Z2667 56),(R u56 Z2667 56)⟩,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨Z881,(R (R Z5179 u20 20) u84 84),Z881,Z881⟩,⟨Z1919,(R Z5712 u106 106),Z1919,Z1919⟩,⟨(R u56 Z2885 56),Z6876,(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R (R Z4332 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5347 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u43 Z2243 43),Z6014,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3228,(R Z7217 u28 28),Z3228,Z3228⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4916 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1606,(R Z5452 u91 91),Z1606,Z1606⟩,⟨(R u80 Z2495 80),Z6356,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3517,Z7726,Z3517,Z3517⟩⟩,⟨⟨(R u80 Z690 80),(R (R Z5102 u20 20) u84 84),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1818,(R Z5616 u106 106),Z1818,Z1818⟩,⟨(R (R Z2717 u84 84) u120 120),Z6580,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R (R Z4136 u20 20) u84 84)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5204 u90 90),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1960,Z5746,Z1960,Z1960⟩,⟨(R u121 Z2952 121),Z6899,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4432 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1044,(R Z5211 u91 91),Z1044,Z1044⟩,⟨Z1969,(R Z5763 u106 106),Z1969,Z1969⟩,⟨(R u121 Z2957 121),Z6920,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z247,(R (R (R Z4756 u20 20) u76 76) u84 84),Z247,Z247⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5353 u90 90) u106 106),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2248 43),Z6026,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7251 u28 28),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z453,Z4935,Z453,Z453⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5458 u91 91),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2507,Z6368,Z2507,Z2507⟩,⟨Z3547,(R (R Z7738 u28 28) u111 111),Z3547,Z3547⟩⟩,⟨⟨Z703,(R (R Z5111 u20 20) u84 84),Z703,Z703⟩,⟨Z1833,Z5631,Z1833,Z1833⟩,⟨Z2735,Z6600,Z2735,Z2735⟩,(R (R Z4148 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4527,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5251,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2013 71),Z5817,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6990,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z298,(R (R Z4793 u76 76) u90 90),Z298,Z298⟩,⟨Z1461,(R (R Z5376 u90 90) u106 106),Z1461,Z1461⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6094,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R Z3315 u120 120),Z7339,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R Z5016 u106 106),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5487 u91 91),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2560,Z6416,Z2560,Z2560⟩,⟨Z3690,(R (R Z7767 u28 28) u111 111),Z3690,Z3690⟩⟩,⟨⟨(R u80 Z794 80),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1855,Z5658,Z1855,Z1855⟩,⟨Z2771,Z6688,Z2771,Z2771⟩,(R Z4215 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4636,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1125,Z5288,Z1125,Z1125⟩,⟨(R Z2080 u120 120),Z5843,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3115,(R Z7035 u111 111),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z337 7),(R Z4842 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1530 126),(R Z5407 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2346,Z6166,Z2346,Z2346⟩,⟨Z3376,(R Z7522 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z626,(R (R Z5071 u20 20) u84 84),Z626,Z626⟩,⟨Z1726,(R Z5532 u106 106),Z1726,Z1726⟩,⟨(R (R Z2634 u35 35) u179 179),Z6476,(R (R Z2634 u35 35) u179 179),(R (R Z2634 u35 35) u179 179)⟩,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩,⟨⟨(R u65 Z840 65),(R (R Z5166 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1894,Z5689,Z1894,Z1894⟩,⟨Z2862,(R Z6839 u28 28),Z2862,Z2862⟩,(R Z4300 u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4692,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1196,(R (R Z5319 u90 90) u91 91),Z1196,Z1196⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z5980,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3200 126),(R (R Z7134 u28 28) u111 111),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4883 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1578,(R Z5435 u91 91),Z1578,Z1578⟩,⟨Z2411,Z6248,Z2411,Z2411⟩,⟨Z3443,(R Z7650 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R Z5089 u20 20) u84 84) u91 91),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R Z1762 u106 106),Z5600,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2674,Z6526,Z2674,Z2674⟩,(R Z4084 u106 106)⟩,⟨⟨Z897,(R (R Z5186 u20 20) u84 84),Z897,Z897⟩,⟨Z1924,Z5726,Z1924,Z1924⟩,⟨(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184),Z6887,(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184)⟩,Z4371⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4447,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1056,(R Z5218 u91 91),Z1056,Z1056⟩,⟨Z1974,(R Z5768 u106 106),Z1974,Z1974⟩,⟨(R u121 Z2961 121),Z6927,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z269,(R (R (R Z4761 u20 20) u76 76) u84 84),Z269,Z269⟩,⟨Z1353,(R Z5359 u90 90),Z1353,Z1353⟩,⟨(R u43 Z2252 43),Z6036,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3255,(R Z7255 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z462,(R Z4947 u90 90),Z462,Z462⟩,⟨(R u80 Z1640 80),(R Z5463 u91 91),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u57 Z2518 57),Z6384,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3610,(R Z7744 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5119 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1837,Z5639,Z1837,Z1837⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6622,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4551,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,(R Z5258 u106 106),Z1103,Z1103⟩,⟨Z2030,Z5822,Z2030,Z2030⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z7000 u28 28),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4798 u76 76) u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5381 u90 90) u106 106),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2295,Z6124,Z2295,Z2295⟩,⟨Z3321,(R Z7357 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z550,Z5052,Z550,Z550⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5494 u91 91),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6432,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z3754,Z7813,Z3754,Z3754⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z5143 u20 20) u84 84),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1860,(R Z5664 u106 106),Z1860,Z1860⟩,⟨(R u126 Z2815 126),(R Z6702 u111 111),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4648,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),Z5294,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5852,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3119,Z7063,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z344 7),(R Z4852 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1542 126),(R Z5413 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2384 126),Z6184,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3384,(R Z7529 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z632,(R (R (R Z5075 u20 20) u84 84) u90 90),Z632,Z632⟩,⟨Z1734,(R Z5547 u106 106),Z1734,Z1734⟩,⟨(R u99 Z2647 99),Z6488,(R u99 Z2647 99),(R u99 Z2647 99)⟩,(R (R Z3992 u76 76) u91 91)⟩,⟨⟨(R u65 Z851 65),(R (R Z5171 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1900,Z5698,Z1900,Z1900⟩,⟨(R Z2872 u120 120),(R (R Z6845 u28 28) u111 111),(R Z2872 u120 120),(R Z2872 u120 120)⟩,(R Z4315 u91 91)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4734 u76 76),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1222,(R (R Z5326 u90 90) u91 91),Z1222,Z1222⟩,⟨(R u43 Z2195 43),(R Z5992 u28 28),(R u43 Z2195 43),(R u43 Z2195 43)⟩,⟨(R u126 Z3204 126),Z7147,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4897 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1589,(R Z5443 u91 91),Z1589,Z1589⟩,⟨Z2425,Z6272,Z2425,Z2425⟩,⟨Z3488,(R Z7689 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u80 Z680 80),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u99 Z1794 99),Z5604,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R Z2690 u20 20),(R Z6538 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z4115⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5194 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1937,Z5731,Z1937,Z1937⟩,⟨(R u57 Z2941 57),(R Z6891 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4384 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4485,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1073 u87 87),Z5227,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u7 Z1981 7),(R Z5773 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6953,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z289,(R (R (R Z4766 u20 20) u76 76) u84 84),Z289,Z289⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5365 u90 90),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2256,Z6056,Z2256,Z2256⟩,⟨(R Z3261 u111 111),Z7283,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4953 u91 91),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u80 Z1649 80),(R (R Z5469 u91 91) u106 106),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2538 121),Z6398,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3635,(R (R Z7756 u28 28) u111 111),Z3635,Z3635⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5123 u20 20) u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u99 Z1847 99),Z5646,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2757,Z6660,Z2757,Z2757⟩,(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4575 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1112,Z5267,Z1112,Z1112⟩,⟨(R u56 Z2044 56),Z5828,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3071,Z7023,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4806 u76 76) u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1485,(R Z5393 u90 90),Z1485,Z1485⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6132 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3352,Z7388,Z3352,Z3352⟩⟩,⟨⟨Z599,(R (R Z5060 u20 20) u84 84),Z599,Z599⟩,⟨(R u65 Z1704 65),(R Z5499 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2607,Z6446,Z2607,Z2607⟩,Z3823⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1870,(R Z5668 u106 106),Z1870,Z1870⟩,⟨Z2825,Z6725,Z2825,Z2825⟩,(R (R Z4256 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4660,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),Z5306,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5865,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7108 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4862 u76 76) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1554,(R Z5420 u91 91),Z1554,Z1554⟩,⟨(R Z2396 u106 106),Z6212,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3413,(R Z7588 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z646,(R (R (R Z5080 u20 20) u84 84) u90 90),Z646,Z646⟩,⟨Z1741,Z5565,Z1741,Z1741⟩,⟨(R u99 Z2658 99),Z6502,(R u99 Z2658 99),(R u99 Z2658 99)⟩,(R (R Z4012 u76 76) u106 106)⟩,⟨⟨Z864,(R (R Z5176 u20 20) u84 84),Z864,Z864⟩,⟨Z1909,Z5707,Z1909,Z1909⟩,⟨(R (R Z2876 u87 87) u120 120),Z6859,(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩,(R Z4323 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4746 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5342 u90 90) u106 106),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R (R u43 (R Z2210 u35 35) 43) u171 171),Z6008,(R (R u43 (R Z2210 u35 35) 43) u171 171),(R (R u43 (R Z2210 u35 35) 43) u171 171)⟩,⟨(R u126 Z3208 126),Z7184,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1603 u87 87),(R Z5448 u91 91),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),Z6288,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3501,(R Z7696 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z686,(R (R (R Z5098 u20 20) u84 84) u91 91),Z686,Z686⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),(R Z5610 u106 106),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,⟨Z2706,(R Z6562 u28 28),Z2706,Z2706⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z942 u20 20),(R Z5201 u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z5739,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6896,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4505,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,Z5239,Z1077,Z1077⟩,⟨(R u7 Z1993 7),(R Z5782 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z6986,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z294,(R (R Z4774 u76 76) u106 106),Z294,Z294⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5371 u90 90),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2261,Z6080,Z2261,Z2261⟩,⟨(R u126 Z3294 126),(R Z7322 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u43 Z503 43),Z4977,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1659,(R Z5482 u91 91),Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z6406,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,(R Z7762 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 Z1851 99),(R Z5653 u106 106),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2766,Z6672,Z2766,Z2766⟩,Z4197⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4623,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1119,(R Z5275 u106 106),Z1119,Z1119⟩,⟨Z2067,Z5834,Z2067,Z2067⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7028 u111 111),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4825 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1496,(R Z5399 u90 90),Z1496,Z1496⟩,⟨Z2339,Z6152,Z2339,Z2339⟩,⟨Z3359,(R Z7396 u111 111),Z3359,Z3359⟩⟩,⟨⟨Z620,(R (R Z5066 u20 20) u84 84),Z620,Z620⟩,⟨Z1720,Z5510,Z1720,Z1720⟩,⟨Z2612,(R Z6456 u28 28),Z2612,Z2612⟩,Z3868⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5153 u20 20) u84 84) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,Z5683,Z1879,Z1879⟩,⟨Z2836,(R Z6796 u28 28),Z2836,Z2836⟩,(R (R Z4276 u90 90) u106 106)⟩⟩,⟨⟨⟨Z156,Z4676,Z156,Z156⟩,⟨(R u7 Z1148 7),(R (R Z5313 u90 90) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),Z5964,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3195 126),(R Z7129 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4867 u76 76) u106 106),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1566,(R Z5429 u91 91),Z1566,Z1566⟩,⟨Z2405,Z6226,Z2405,Z2405⟩,⟨Z3425,(R Z7593 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z651,(R (R (R Z5084 u20 20) u84 84) u90 90),Z651,Z651⟩,⟨Z1754,Z5590,Z1754,Z1754⟩,⟨Z2668,Z6516,Z2668,Z2668⟩,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨Z882,(R (R Z5181 u20 20) u84 84),Z882,Z882⟩,⟨Z1920,(R Z5713 u106 106),Z1920,Z1920⟩,⟨(R u56 Z2888 56),Z6879,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5348 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2244 43),Z6016,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3229,Z7234,Z3229,Z3229⟩⟩,⟨⟨Z436,(R (R Z4919 u20 20) u84 84),Z436,Z436⟩,⟨(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),(R Z5453 u91 91),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160)⟩,⟨(R u80 Z2498 80),Z6358,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3519,Z7729,Z3519,Z3519⟩⟩,⟨⟨(R u80 Z691 80),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1829,Z5625,Z1829,Z1829⟩,⟨(R (R Z2718 u84 84) u120 120),Z6584,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R (R Z4139 u20 20) u84 84)⟩,⟨⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R Z5206 u90 90),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,⟨Z1963,Z5748,Z1963,Z1963⟩,⟨(R u121 Z2953 121),Z6900,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4419⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4437,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1046,(R (R Z5212 u91 91) u106 106),Z1046,Z1046⟩,⟨Z1971,(R Z5764 u106 106),Z1971,Z1971⟩,⟨(R u121 Z2958 121),Z6921,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z263,(R (R (R Z4757 u20 20) u76 76) u84 84),Z263,Z263⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5355 u90 90),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2249 43),Z6028,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7252 u28 28),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z456,(R (R Z4937 u90 90) u91 91),Z456,Z456⟩,⟨(R u80 Z1635 80),(R Z5459 u91 91),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u57 Z2509 57),Z6370,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,(R Z7739 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z705,(R (R Z5114 u20 20) u84 84),Z705,Z705⟩,⟨Z1834,Z5633,Z1834,Z1834⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6610,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R (R (R Z4152 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4531,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5254,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5818,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z3031 57),(R Z6996 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4794 u76 76) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1464,(R (R Z5377 u90 90) u106 106),Z1464,Z1464⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6098,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3317,(R Z7340 u111 111),Z3317,Z3317⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R Z5019 u106 106),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R u65 Z1692 65),(R Z5490 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z6418,Z2576,Z2576⟩,⟨Z3691,(R Z7768 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z5140 u20 20) u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1857,Z5659,Z1857,Z1857⟩,⟨(R u126 Z2803 126),(R Z6692 u111 111),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4641,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1126,Z5290,Z1126,Z1126⟩,⟨(R Z2081 u120 120),Z5846,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3116,(R Z7043 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z338 7),(R Z4845 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 Z1535 126),(R Z5408 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2347 u111 111),Z6168,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3378,(R Z7523 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z628,(R (R Z5072 u20 20) u84 84),Z628,Z628⟩,⟨Z1729,Z5534,Z1729,Z1729⟩,⟨(R u99 Z2642 99),Z6480,(R u99 Z2642 99),(R u99 Z2642 99)⟩,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩,⟨⟨(R u65 Z843 65),(R (R Z5167 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1895,Z5691,Z1895,Z1895⟩,⟨Z2863,(R Z6840 u28 28),Z2863,Z2863⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4701,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u56 Z1197 56),(R (R Z5322 u90 90) u91 91),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z5984,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3201 126),(R Z7135 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4884 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1579,(R Z5436 u91 91),Z1579,Z1579⟩,⟨(R u43 Z2413 43),Z6252,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3445,(R Z7651 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R Z5090 u20 20) u84 84) u91 91),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R Z1763 u106 106),Z5601,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2677 56),Z6530,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z4095⟩,⟨⟨Z909,(R (R Z5188 u20 20) u84 84),Z909,Z909⟩,⟨Z1925,Z5727,Z1925,Z1925⟩,⟨(R (R (R u56 (R Z2904 u54 54) 56) u64 64) u184 184),Z6888,(R (R (R u56 (R Z2904 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2904 u54 54) 56) u64 64) u184 184)⟩,Z4379⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4448,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1058,(R Z5220 u91 91),Z1058,Z1058⟩,⟨Z1975,(R Z5769 u106 106),Z1975,Z1975⟩,⟨(R u121 Z2962 121),(R Z6929 u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z270,(R (R (R Z4762 u20 20) u76 76) u84 84),Z270,Z270⟩,⟨Z1358,(R Z5361 u90 90),Z1358,Z1358⟩,⟨Z2253,Z6040,Z2253,Z2253⟩,⟨(R Z3258 u111 111),(R Z7256 u28 28),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4950 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u80 Z1642 80),(R (R Z5465 u91 91) u106 106),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u57 Z2524 57),Z6386,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3613,(R (R Z7745 u28 28) u111 111),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5120 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1838,Z5642,Z1838,Z1838⟩,⟨Z2748,Z6626,Z2748,Z2748⟩,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4559 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,Z5261,Z1105,Z1105⟩,⟨(R u56 Z2038 56),Z5824,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z3045 121),Z7003,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4802 u76 76) u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5390 u90 90),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2308,Z6126,Z2308,Z2308⟩,⟨Z3323,Z7365,Z3323,Z3323⟩⟩,⟨⟨Z555,(R (R (R Z5057 u20 20) u84 84) u90 90),Z555,Z555⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5495 u91 91),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6440 u111 111),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z3756,Z7844,Z3756,Z3756⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z5144 u20 20) u84 84),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1861,(R Z5665 u106 106),Z1861,Z1861⟩,⟨(R u126 Z2816 126),(R Z6708 u111 111),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4651,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),Z5296,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z5858,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3120,(R Z7085 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z361 71),(R Z4855 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1546 126),(R Z5414 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2388 126),Z6188,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3385,(R Z7530 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z635,(R (R (R Z5076 u20 20) u84 84) u90 90),Z635,Z635⟩,⟨Z1735,(R Z5549 u106 106),Z1735,Z1735⟩,⟨(R u99 Z2649 99),Z6492,(R u99 Z2649 99),(R u99 Z2649 99)⟩,(R Z3996 u76 76)⟩,⟨⟨(R u65 Z853 65),(R (R Z5172 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,Z5701,Z1902,Z1902⟩,⟨(R (R Z2873 u87 87) u120 120),(R Z6846 u28 28),(R (R Z2873 u87 87) u120 120),(R (R Z2873 u87 87) u120 120)⟩,(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4736 u76 76) u91 91),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5334 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u43 Z2196 43),Z5996,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u126 Z3205 126),Z7158,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4900 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1595,(R (R Z5444 u91 91) u106 106),Z1595,Z1595⟩,⟨Z2454,Z6276,Z2454,Z2454⟩,⟨Z3495,(R Z7692 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u80 Z681 80),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u99 Z1797 99),Z5606,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2694,(R Z6550 u28 28),Z2694,Z2694⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5196 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5734,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),Z6892,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4391⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4487,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1074,Z5231,Z1074,Z1074⟩,⟨(R u7 Z1986 7),(R Z5777 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z290,(R (R (R Z4767 u20 20) u76 76) u84 84),Z290,Z290⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5366 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2258,Z6058,Z2258,Z2258⟩,⟨(R Z3263 u111 111),(R Z7287 u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4956 u91 91) u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u80 Z1651 80),(R (R Z5471 u91 91) u106 106),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u121 Z2541 121),Z6400,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3637,(R Z7759 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5125 u20 20) u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u99 Z1848 99),Z5648,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2758,(R Z6664 u111 111),Z2758,Z2758⟩,(R (R Z4187 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4581 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,(R Z5269 u106 106),Z1114,Z1114⟩,⟨(R u56 Z2047 56),Z5830,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7024 u111 111),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4811 u76 76) u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1487,(R Z5395 u90 90),Z1487,Z1487⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6136,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3353,(R Z7389 u111 111),Z3353,Z3353⟩⟩,⟨⟨Z606,(R (R Z5062 u20 20) u84 84),Z606,Z606⟩,⟨Z1712,(R Z5504 u91 91),Z1712,Z1712⟩,⟨Z2608,Z6448,Z2608,Z2608⟩,Z3824⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1871,(R Z5670 u106 106),Z1871,Z1871⟩,⟨(R u56 Z2826 56),(R Z6738 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4665,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),Z5308,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2100 57),Z5871,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7114,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4863 u76 76) u106 106),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1557,(R (R Z5421 u91 91) u106 106),Z1557,Z1557⟩,⟨(R u43 Z2402 43),Z6216,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3415,(R Z7589 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z647,(R (R (R Z5081 u20 20) u84 84) u90 90),Z647,Z647⟩,⟨Z1744,Z5583,Z1744,Z1744⟩,⟨Z2661,Z6504,Z2661,Z2661⟩,(R Z4019 u76 76)⟩,⟨⟨Z869,(R (R Z5177 u20 20) u84 84),Z869,Z869⟩,⟨Z1911,(R Z5709 u106 106),Z1911,Z1911⟩,⟨(R Z2877 u87 87),Z6861,(R Z2877 u87 87),(R Z2877 u87 87)⟩,(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4749 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,(R Z5344 u90 90),Z1235,Z1235⟩,⟨(R (R u43 Z2212 43) u171 171),Z6010,(R (R u43 Z2212 43) u171 171),(R (R u43 Z2212 43) u171 171)⟩,⟨(R u126 Z3209 126),(R Z7205 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4914 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1604 u87 87) u91 91),(R Z5449 u91 91),(R (R Z1604 u87 87) u91 91),(R (R Z1604 u87 87) u91 91)⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z6292,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3503,Z7699,Z3503,Z3503⟩⟩,⟨⟨Z687,(R (R (R Z5100 u20 20) u84 84) u91 91),Z687,Z687⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),(R Z5612 u106 106),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6568 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R (R (R Z4131 u20 20) u84 84) u91 91)⟩,⟨⟨Z943,(R Z5202 u90 90),Z943,Z943⟩,⟨Z1954,Z5742,Z1954,Z1954⟩,⟨(R u121 Z2949 121),Z6897,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4407⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4507,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1079,Z5243,Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R Z5784 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6987,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z295,(R Z4776 u76 76),Z295,Z295⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5372 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2268,Z6082,Z2268,Z2268⟩,⟨(R u126 Z3302 126),(R Z7333 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z514,(R Z4981 u106 106),Z514,Z514⟩,⟨(R u1 Z1666 1),(R Z5483 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2550 121),Z6408,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3665,(R (R Z7763 u28 28) u111 111),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5132 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 Z1852 99),Z5655,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2767,(R Z6680 u111 111),Z2767,Z2767⟩,Z4199⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4627,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1121,(R Z5276 u106 106),Z1121,Z1121⟩,⟨Z2071,Z5837,Z2071,Z2071⟩,⟨Z3103,Z7030,Z3103,Z3103⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R Z4828 u76 76) u106 106),(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨Z1497,(R Z5401 u90 90),Z1497,Z1497⟩,⟨(R Z2342 u111 111),(R Z6160 u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3372,(R Z7491 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z621,(R (R Z5067 u20 20) u84 84),Z621,Z621⟩,⟨Z1723,Z5513,Z1723,Z1723⟩,⟨Z2613,Z6460,Z2613,Z2613⟩,(R Z3975 u76 76)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1885,Z5685,Z1885,Z1885⟩,⟨Z2839,(R Z6808 u28 28),Z2839,Z2839⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨Z159,Z4679,Z159,Z159⟩,⟨(R u7 Z1149 7),(R (R Z5315 u90 90) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5968,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3197 126),(R Z7131 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4876 u76 76),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1571,(R Z5430 u91 91),Z1571,Z1571⟩,⟨(R u43 Z2406 43),Z6232,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3427,(R (R Z7594 u28 28) u111 111),Z3427,Z3427⟩⟩,⟨⟨Z652,(R (R (R Z5086 u20 20) u84 84) u90 90),Z652,Z652⟩,⟨Z1757,Z5594,Z1757,Z1757⟩,⟨Z2669,Z6518,Z2669,Z2669⟩,(R Z4059 u90 90)⟩,⟨⟨Z884,(R (R Z5182 u20 20) u84 84),Z884,Z884⟩,⟨Z1921,(R Z5715 u106 106),Z1921,Z1921⟩,⟨(R u56 Z2897 56),(R Z6882 u111 111),(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R Z4343 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R (R Z4753 u20 20) u76 76) u84 84) u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1251 57),(R Z5350 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u43 Z2245 43),(R Z6020 u111 111),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3231,(R Z7238 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z440,(R Z4921 u90 90),Z440,Z440⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5454 u91 91) u106 106),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u80 Z2499 80),Z6360,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3524,(R Z7733 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z5107 u20 20) u84 84),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1830,Z5626,Z1830,Z1830⟩,⟨Z2719,Z6588,Z2719,Z2719⟩,(R (R Z4140 u20 20) u84 84)⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R Z5207 u90 90),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨Z1965,Z5749,Z1965,Z1965⟩,⟨(R u121 Z2954 121),Z6911,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4420⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26138 ok26138)
