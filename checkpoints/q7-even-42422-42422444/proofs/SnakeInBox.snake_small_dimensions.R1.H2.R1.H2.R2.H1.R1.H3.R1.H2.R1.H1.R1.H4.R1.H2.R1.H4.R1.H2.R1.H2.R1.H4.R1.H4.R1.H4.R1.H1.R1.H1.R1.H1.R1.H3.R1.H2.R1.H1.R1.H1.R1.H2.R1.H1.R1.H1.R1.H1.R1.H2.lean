import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s17826 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1117019159478976570) (lf 286739) (lf 286739)) (node (lf 15235326147) (lf 7969876227838769135638) (lf 15235326147) (lf 15235326147)) (lf 2007219) (lf 1026906483658752028)) (node (node (lf 14161191059) (lf 134702523547656) (lf 14161191059) (lf 14161191059)) (lf 13893198023) (lf 3227943) (lf 16107044916)) (node (node (lf 14966579355) (lf 137999715434528) (lf 14966579355) (lf 14966579355)) (lf 15101272279) (lf 3441023) (lf 16107044970)) (node (node (lf 3959873587) (lf 138004682096720) (lf 3959873587) (lf 3959873587)) (lf 57731273252903) (lf 105557411708952) (lf 117653784674356))) (node (node (node (lf 4630814725) (lf 8855464088253328293964) (lf 4630814725) (lf 4630814725)) (node (lf 15369674949) (lf 972885277557686304) (lf 15369674949) (lf 15369674949)) (lf 8121147495) (lf 85769020981276)) (node (node (lf 116558702747780) (lf 1103472078054785036) (lf 116558702747780) (lf 116558702747780)) (lf 14430134467) (lf 3244363) (lf 737338)) (node (node (lf 12013854883) (lf 1103489671851704356) (lf 12013854883) (lf 12013854883)) (lf 14832803997) (lf 9328607284) (lf 963864884029112364)) (node (node (lf 7010591510958326464662) (lf 101164196823048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 66528037642343) (lf 1035944469373550616) (lf 1117024657037197364))) (node (node (node (lf 9195012228) (lf 1026938369496268886) (lf 9195012228) (lf 9195012228)) (node (lf 8486466157489704943750) (lf 118759604551760) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1693419988264484952) (lf 1008892084881145884)) (node (node (lf 18143619768329) (lf 134702523645972) (lf 18143619768329) (lf 18143619768329)) (lf 9002984002601856041108) (lf 3318163) (lf 13691076684)) (node (node (lf 1324114369164140578) (lf 1130507971483648042) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 1585320401457315920) (lf 85765799510040) (lf 1035927976698888244)) (node (node (lf 483381) (lf 828743704692031500) (lf 483381) (lf 483381)) (lf 7584211047) (lf 1080989262411497496) (lf 1035927976699183158))) (node (node (node (lf 1695883) (lf 9150666050922397696102) (lf 1695883) (lf 1695883)) (lf 113263389532298) (lf 210014640652382) (lf 123156845821996)) (node (node (lf 86871888846986) (lf 1130522263792844822) (lf 86871888846986) (lf 86871888846986)) (lf 9076770979996205891734) (lf 3482023) (lf 136353804124246)) (node (node (lf 97318390243469) (lf 16443179112) (lf 97318390243469) (lf 97318390243469)) (lf 15504007331) (lf 16643981336) (lf 963875879145439284)) (node (node (lf 12886466742) (lf 7969687075554907602964) (lf 12886466742) (lf 12886466742)) (lf 132507192107185) (lf 136349911810076) (lf 116555346772026)))) (node (node (node (node (lf 1335429) (lf 8855355995265201438784) (lf 1335429) (lf 1335429)) (node (lf 15235375299) (lf 82470352060438) (lf 15235375299) (lf 15235375299)) (lf 2023603) (lf 819740897981153308)) (node (node (lf 12013756563) (lf 1130514566271811592) (lf 12013756563) (lf 12013756563)) (lf 16040714439) (lf 3244331) (lf 112162400469046)) (node (node (lf 999903581552459926) (lf 16443179040) (lf 999903581552459926) (lf 999903581552459926)) (lf 16711885013) (lf 116557561364504) (lf 94561892728876)) (node (node (lf 1387137825643986964) (lf 1130534363252768862) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 127008828350631) (lf 7114014744) (lf 123151745499188))) (node (node (node (lf 13221568645) (lf 9150666036628746534988) (lf 13221568645) (lf 13221568645)) (node (lf 117111747289221) (lf 1071978764487606304) (lf 117111747289221) (lf 117111747289221)) (lf 974903) (lf 8265060165114212745244)) (node (node (lf 100615985488019) (lf 134702523580428) (lf 100615985488019) (lf 100615985488019)) (lf 48933972369429) (lf 3424597) (lf 868410)) (node (node (lf 8338730055520019054755) (lf 134701180911652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6510338139) (lf 100064886997046) (lf 94565114003500)) (node (node (lf 9076653869361651826838) (lf 7969759126551875895304) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1630363545429098538) (lf 1008923970718318616) (lf 963870381587251254))) (node (node (node (lf 1663115) (lf 8855446079352376918102) (lf 1663115) (lf 1663115)) (node (lf 14564237449) (lf 130854232637544) (lf 14564237449) (lf 14564237449)) (lf 136905775325369) (lf 1116978477548650524)) (node (node (lf 48930482233365) (lf 137998642249748) (lf 48930482233365) (lf 48930482233365)) (lf 52232641372183) (lf 3490145) (lf 14227816532)) (node (node (lf 1035927981061849222) (lf 1130525563669954602) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 123709958095064) (lf 1080949679992307736) (lf 112155286782004)) (node (node (lf 532525) (lf 828747003226963980) (lf 532525) (lf 532525)) (lf 131957436235982) (lf 100066027552796) (lf 954868679756480570))) (node (node (node (lf 270349) (lf 1130484879457419272) (lf 270349) (lf 270349)) (lf 44535388921869) (lf 3260675) (lf 136350985551916)) (node (node (lf 18143888236565) (lf 137999044313114) (lf 18143888236565) (lf 18143888236565)) (lf 66526426882133) (lf 3252619) (lf 125359358771296)) (node (node (lf 792728653582860428) (lf 1130525565012131902) (lf 792728653582860428) (lf 792728653582860428)) (lf 57731139018789) (lf 963864884028997656) (lf 954875276826345524)) (node (node (lf 1581121) (lf 101165002522644) (lf 1581121) (lf 1581121)) (lf 16175186096) (lf 7895981168451274506268) (lf 126450683035706)))) (node (node (node (node (lf 1335435) (lf 8855401031261475225664) (lf 1335435) (lf 1335435)) (node (lf 13758931139) (lf 101165404782618) (lf 13758931139) (lf 13758931139)) (lf 1859795) (lf 819740901202378780)) (node (node (lf 46731190542357) (lf 1130525561388253192) (lf 46731190542357) (lf 46731190542357)) (lf 7584096337) (lf 3408183) (lf 125356540198966)) (node (node (lf 1335331) (lf 16844980256) (lf 1335331) (lf 1335331)) (lf 1558297154224275530) (lf 1105972) (lf 94564040212524)) (node (node (lf 101717107957927) (lf 666607513789169672) (lf 101717107957927) (lf 101717107957927)) (lf 1108016365720846534) (lf 1116998268757737496) (lf 1026943867054456884))) (node (node (node (lf 11074183301) (lf 8486511196778003169364) (lf 11074183301) (lf 11074183301)) (node (lf 179226167271490) (lf 909818391173873702) (lf 179226167271490) (lf 179226167271490)) (lf 16712130791) (lf 8412670146501176623132)) (node (node (lf 819742003734659206) (lf 1130534357749841932) (lf 819742003734659206) (lf 819742003734659206)) (lf 1531270608053633044) (lf 3359063) (lf 117660629778496)) (node (node (lf 125905692565637) (lf 1130507971215212582) (lf 125905692565637) (lf 125905692565637)) (lf 123710025162911) (lf 123154631229498) (lf 1116987273641672748)) (node (node (lf 136352328261814) (lf 101164197412872) (lf 136352328261814) (lf 136352328261814)) (lf 16175177933) (lf 123151745499160) (lf 100062672142390))) (node (node (node (lf 112710479093893) (lf 1026943867054456922) (lf 112710479093893) (lf 112710479093893)) (lf 14497136776) (lf 136905573990584) (lf 1035913683316555804)) (node (node (lf 10330573011789929414664) (lf 137998775877654) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 119311441748119) (lf 3457381) (lf 14227947604)) (node (node (lf 1342104577746755618) (lf 138000521101360) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 1859683) (lf 475160) (lf 123151745237044)) (node (node (lf 368669) (lf 855785093665898508) (lf 368669) (lf 368669)) (lf 62129856913489) (lf 116558702215196) (lf 1080969471201902650))) (node (node (node (lf 663561) (lf 134699301470216) (lf 663561) (lf 663561)) (lf 1495237412451287052) (lf 3383707) (lf 13690830900)) (node (node (lf 18143888187405) (lf 1130507970409906202) (lf 18143888187405) (lf 18143888187405)) (lf 66526426882073) (lf 3449251) (lf 136354475212896)) (node (node (lf 1062946280693858444) (lf 138001997692998) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1099008066820260036) (lf 105557411659800) (lf 1080976068271767604)) (node (node (lf 12953567416) (lf 101165136347158) (lf 12953567416) (lf 12953567416)) (lf 811091) (lf 8855211860285916020764) (lf 1035951066443415610)))) (node (node (node (node (lf 1597603) (lf 9150548943038434689100) (lf 1597603) (lf 1597603)) (node (lf 125907840311491) (lf 118759604551712) (lf 125907840311491) (lf 125907840311491)) (lf 2040053) (lf 954848888547131420)) (node (node (lf 117108525670533) (lf 1130484879725854732) (lf 117108525670533) (lf 117108525670533)) (lf 6107619411) (lf 3506497) (lf 12885426234)) (node (node (lf 11476967587) (lf 1103473179177041956) (lf 11476967587) (lf 11476967587)) (lf 15101305045) (lf 14228185172) (lf 1116987273641361452)) (node (node (lf 101717107859607) (lf 675614713043927048) (lf 101717107859607) (lf 101717107859607)) (lf 1108016365720617126) (lf 963886874261880856) (lf 1080990361923141684))) (node (node (node (lf 1122439) (lf 1035944469642133588) (lf 1122439) (lf 1122439)) (node (lf 14430101703) (lf 972881985465417790) (lf 14430101703) (lf 14430101703)) (lf 16577781943) (lf 963856088204754972)) (node (node (lf 7896026205551422750854) (lf 137998641659924) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 119311307415701) (lf 3391835) (lf 131954281152576)) (node (node (lf 125355399856260) (lf 1130525563401519142) (lf 125355399856260) (lf 125355399856260)) (lf 1008928926440472734) (lf 126452897726554) (lf 954863182198259764)) (node (node (lf 4228341803) (lf 8191327221019652587528) (lf 4228341803) (lf 4228341803)) (lf 15906480301) (lf 1035951066443415576) (lf 8486421108292781178934))) (node (node (node (lf 918820095354028164) (lf 1080989262411497562) (lf 918820095354028164) (lf 918820095354028164)) (lf 58829979607107) (lf 2007261) (lf 11543199788)) (node (node (lf 1270064576834273307) (lf 1130507970141470742) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 118211661586583) (lf 3457387) (lf 123159664394326)) (node (node (lf 1417261) (lf 134703329247300) (lf 1417261) (lf 1417261)) (lf 15504023779) (lf 15033171992) (lf 131948912001076)) (node (node (lf 4362592311) (lf 828744804740546580) (lf 4362592311) (lf 4362592311)) (lf 1657386792662138960) (lf 125354795368476) (lf 112157300195386))) (node (node (node (lf 1812127763) (lf 1130494775062216712) (lf 1812127763) (lf 1812127763)) (lf 1062962225558880396) (lf 3522841) (lf 15033172020)) (node (node (lf 990878240020267148) (lf 1130525562596212762) (lf 990878240020267148) (lf 990878240020267148)) (lf 66526963769369) (lf 3416479) (lf 136354743648356)) (node (node (lf 12886352044) (lf 138002266128458) (lf 12886352044) (lf 12886352044)) (lf 1099008066820014244) (lf 123151745187864) (lf 1026937269984591924)) (node (node (lf 5033746499) (lf 7969741119849947774998) (lf 5033746499) (lf 5033746499)) (lf 2023669) (lf 954848888547082268) (lf 1080989262411497530))))) (node (node (node (node (node (lf 1161964990027153412) (lf 131948912394298) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 13624729795) (lf 7969885235038023893014) (lf 13624729795) (lf 13624729795)) (lf 2056439) (lf 85769020932124)) (node (node (lf 10403111059) (lf 138001058430984) (lf 10403111059) (lf 10403111059)) (lf 14966972619) (lf 3260711) (lf 16643981364)) (node (node (lf 12819095703) (lf 137999849668640) (lf 12819095703) (lf 12819095703)) (lf 136904298930391) (lf 3506559) (lf 16643981418)) (node (node (lf 12282388643) (lf 134704670769240) (lf 12282388643) (lf 12282388643)) (lf 61029808136231) (lf 116553870163992) (lf 1008923970718318644))) (node (node (node (lf 9463472261) (lf 9150611993433217990732) (lf 9463472261) (lf 9463472261)) (node (lf 14295801989) (lf 972888576092618784) (lf 14295801989) (lf 14295801989)) (lf 8121147479) (lf 1080949679992553500)) (node (node (lf 1237015) (lf 1130493675819008012) (lf 1237015) (lf 1237015)) (lf 14430134419) (lf 3457357) (lf 15033172026)) (node (node (lf 15235080355) (lf 1130511269615927332) (lf 15235080355) (lf 15235080355)) (lf 14832738461) (lf 116557561364532) (lf 94564040261676)) (node (node (lf 9076653869361651925158) (lf 972852292208558088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 66528037642341) (lf 1080980466318344216) (lf 864791188308705334))) (node (node (node (lf 1155211) (lf 1080981565830021206) (lf 1155211) (lf 1155211)) (node (lf 14564253893) (lf 12348883024) (lf 14564253893) (lf 14564253893)) (lf 206716307161192) (lf 1035913683048022044)) (node (node (lf 48930482233367) (lf 138001058529300) (lf 48930482233367) (lf 48930482233367)) (lf 9003002017000365523092) (lf 3375457) (lf 131955086458956)) (node (node (lf 127005875298467) (lf 1130512369530224682) (lf 127005875298467) (lf 127005875298467)) (lf 1585320401457315872) (lf 1008892084880637976) (lf 100062672109620)) (node (node (lf 483373) (lf 666609716033650700) (lf 483373) (lf 483373)) (lf 7449960551) (lf 1117024657037197336) (lf 1035927976967716918))) (node (node (node (lf 1302663) (lf 1117024657037197418) (lf 1302663) (lf 1302663)) (lf 112163810721930) (lf 210014640652350) (lf 125355869110316)) (node (node (lf 85772310036618) (lf 1130525562327777302) (lf 85772310036618) (lf 85772310036618)) (lf 9076798001593970114710) (lf 3359091) (lf 15301640282)) (node (node (lf 130304007577765) (lf 1130512370872401982) (lf 130304007577765) (lf 130304007577765)) (lf 1035953273856082082) (lf 94561490010136) (lf 105559156588596)) (node (node (lf 12886466718) (lf 101165002129428) (lf 12886466718) (lf 12886466718)) (lf 16175186156) (lf 774704901304713244) (lf 1080980466318344250)))) (node (node (node (node (lf 1597573) (lf 954868681233039424) (lf 1597573) (lf 1597573)) (node (lf 1613893) (lf 8191327228716233981974) (lf 1613893) (lf 1613893)) (lf 2056419) (lf 7084369465202851627036)) (node (node (lf 7748434236364146507923) (lf 134699301863432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040845519) (lf 3260715) (lf 116560447045686)) (node (node (lf 53328528777241) (lf 138001460477984) (lf 53328528777241) (lf 53328528777241)) (lf 16711950553) (lf 85771235524636) (lf 918828887084269612)) (node (node (lf 1499191) (lf 134706147213416) (lf 1499191) (lf 1499191)) (lf 135805726941383) (lf 131948912001048) (lf 125351037190196))) (node (node (node (lf 10000375941) (lf 8265105231896812109908) (lf 10000375941) (lf 10000375941)) (node (lf 125908377182341) (lf 101166210482214) (lf 125908377182341) (lf 125908377182341)) (lf 7986798679) (lf 8412634117704157593628)) (node (node (lf 118208171532435) (lf 1130507969470382092) (lf 118208171532435) (lf 118208171532435)) (lf 48933972254741) (lf 3473749) (lf 16107044922)) (node (node (lf 1351717) (lf 1103500666968145956) (lf 1351717) (lf 1351717)) (lf 6510338135) (lf 100064887128118) (lf 8855301941074556616748)) (node (node (lf 9076653868811560468630) (lf 855785093397463048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1630363545428901930) (lf 117654858416152) (lf 100061598400566))) (node (node (node (lf 1155085) (lf 9150593984532266614870) (lf 1155085) (lf 1155085)) (node (lf 14497136836) (lf 909835983359918150) (lf 14497136836) (lf 14497136836)) (lf 136905708437720) (lf 8412724189696705167388)) (node (node (lf 48929945329673) (lf 1103512760522489876) (lf 48929945329673) (lf 48929945329673)) (lf 103367511432038939215151174) (lf 3514795) (lf 123159530176596)) (node (node (lf 126456052375686) (lf 1130534359763107882) (lf 126456052375686) (lf 126456052375686)) (lf 15101313244) (lf 1116978477548142616) (lf 116553870164020)) (node (node (lf 532509) (lf 7969687071156861091852) (lf 532509) (lf 532509)) (lf 16108085454) (lf 10469457948) (lf 963875879145439290))) (node (node (node (lf 663565) (lf 1103464381204840456) (lf 663565) (lf 663565)) (lf 42336231399437) (lf 3449251) (lf 12214255668)) (node (node (lf 18143888236557) (lf 1130493676758532122) (lf 18143888236557) (lf 18143888236557)) (lf 48934106603545) (lf 3375481) (lf 126458870415456)) (node (node (lf 1062946280693907620) (lf 1130514570432561222) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1603338648727339076) (lf 1008900880973791256) (lf 963882476215304244)) (node (node (lf 1441187619047604256) (lf 972878684514615316) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 16175169712) (lf 774704903854850076) (lf 7114276922)))) (node (node (node (node (lf 1597579) (lf 1008911876090445888) (lf 1597579) (lf 1597579)) (node (lf 14295802051) (lf 972862187813208090) (lf 14295802051) (lf 14295802051)) (lf 1859763) (lf 8855256896282189807644)) (node (node (lf 46732801155093) (lf 134699302060040) (lf 46732801155093) (lf 46732801155093)) (lf 1728595) (lf 3424567) (lf 126456051843126)) (node (node (lf 2617548835) (lf 138003608223776) (lf 2617548835) (lf 2617548835)) (lf 1558297154224275482) (lf 1138740) (lf 1008900880973856812)) (node (node (lf 101717107957911) (lf 828743704423596040) (lf 101717107957911) (lf 101717107957911)) (lf 1108016365720846502) (lf 954875276826345496) (lf 1080987063388209204))) (node (node (node (lf 13221666949) (lf 8855446078252865290324) (lf 13221666949) (lf 13221666949)) (node (lf 1468229559387742274) (lf 8781559997477323096102) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 16712130775) (lf 954848890023739420)) (node (node (lf 963857191810515078) (lf 1103464382010146836) (lf 963857191810515078) (lf 963857191810515078)) (lf 1531272257522401300) (lf 3424599) (lf 123158187999296)) (node (node (lf 94569074278532) (lf 1130512369261789222) (lf 94569074278532) (lf 94569074278532)) (lf 123160269340878) (lf 9329000506) (lf 100059450884148)) (node (node (lf 16644513974) (lf 1071957875511640072) (lf 16644513974) (lf 16644513974)) (lf 16175177901) (lf 125351037190168) (lf 1080963973643714614))) (node (node (node (lf 112711552835717) (lf 123152416637018) (lf 112711552835717) (lf 112711552835717)) (lf 14497120392) (lf 2056429) (lf 8855473069064303984668)) (node (node (lf 1269787) (lf 1103472078725873686) (lf 1269787) (lf 1269787)) (lf 122610110881991) (lf 3506533) (lf 131955623329876)) (node (node (lf 11544125578) (lf 1103500667773452336) (lf 11544125578) (lf 11544125578)) (lf 6913040483) (lf 14227767320) (lf 125351036928052)) (node (node (lf 1564735) (lf 999900281742016524) (lf 1564735) (lf 1564735)) (lf 62129856913457) (lf 117658213859356) (lf 1116998268757737530))) (node (node (node (lf 401441) (lf 137997836353544) (lf 401441) (lf 401441)) (lf 112713566560397) (lf 3227927) (lf 14227767348)) (node (node (lf 86321998758028) (lf 1130512368456482842) (lf 86321998758028) (lf 86321998758028)) (lf 66526963769429) (lf 3473785) (lf 126459138850916)) (node (node (lf 1450033) (lf 1130534361642156102) (lf 1450033) (lf 1450033)) (lf 1099008066820260004) (lf 116553870114840) (lf 1117004865827602484)) (node (node (lf 12953567408) (lf 972859988789952534) (lf 12953567408) (lf 12953567408)) (lf 811059) (lf 85765799706652) (lf 123152416636986)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008918473160212556) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125908377182403) (lf 122058139484192) (lf 125908377182403) (lf 125908377182403)) (lf 2007269) (lf 963856087936090140)) (node (node (lf 85771907383428) (lf 1130485979237498892) (lf 85771907383428) (lf 85771907383428)) (lf 14430150867) (lf 3547567) (lf 13690830906)) (node (node (lf 12013838499) (lf 1130496975964553252) (lf 12013838499) (lf 12013838499)) (lf 15101305037) (lf 14228217940) (lf 819749694074175532)) (node (node (lf 135802102669479) (lf 828744803935240200) (lf 135802102669479) (lf 135802102669479)) (lf 9076870067985174806694) (lf 116554273030168) (lf 1117019159478976564))) (node (node (node (lf 1237127) (lf 8855473099850629562452) (lf 1237127) (lf 1237127)) (node (lf 15503843527) (lf 108864000032838) (lf 15503843527) (lf 15503843527)) (lf 16577650871) (lf 8265105201110486532124)) (node (node (lf 18143619768341) (lf 1103472078591655956) (lf 18143619768341) (lf 18143619768341)) (lf 121510330671253) (lf 3440987) (lf 117661435084876)) (node (node (lf 1026915284114751620) (lf 134701315325990) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 122609909481630) (lf 126453166162010) (lf 963870381587218484)) (node (node (lf 4228341787) (lf 8781623031379431981064) (lf 4228341787) (lf 4228341787)) (lf 1957999) (lf 123152416636952) (lf 963870381855916086))) (node (node (node (lf 918828891447050372) (lf 126450951569498) (lf 918828891447050372) (lf 918828891447050372)) (lf 1486237360156401730) (lf 1941725) (lf 105564659515436)) (node (node (lf 1270064576834265106) (lf 1130512368188047382) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 122609976533143) (lf 3285391) (lf 125358687682646)) (node (node (lf 26941055082509) (lf 16443179088) (lf 26941055082509) (lf 26941055082509)) (lf 15369789635) (lf 15301640216) (lf 136347495383092)) (node (node (lf 4228341815) (lf 7969669061156398088212) (lf 4228341815) (lf 4228341815)) (lf 1657386792662138928) (lf 126454307012636) (lf 1080976068271767610))) (node (node (node (lf 10134659219) (lf 1130496974085505032) (lf 10134659219) (lf 10134659219)) (lf 1062970472097464460) (lf 3195163) (lf 15301640244)) (node (node (lf 120956816359564) (lf 134700510019610) (lf 120956816359564) (lf 120956816359564)) (lf 123709622509781) (lf 3359103) (lf 15435907174)) (node (node (lf 16107577516) (lf 1130534361910591562) (lf 16107577516) (lf 16107577516)) (lf 1892455) (lf 125351036878872) (lf 116555346772020)) (node (node (lf 13356277955) (lf 972878684648833046) (lf 13356277955) (lf 13356277955)) (lf 2056437) (lf 963856087936040988) (lf 1117018059967332410))))) (node (node (node (node (node (lf 1138821) (lf 136347495776314) (lf 1138821) (lf 1138821)) (node (lf 15235342531) (lf 7969903249436533407766) (lf 15235342531) (lf 15235342531)) (lf 2023651) (lf 1080949679992504348)) (node (node (lf 12013723795) (lf 1130507969201946632) (lf 12013723795) (lf 12013723795)) (lf 16040714443) (lf 3309863) (lf 12214288438)) (node (node (lf 14966579351) (lf 138000118136864) (lf 14966579351) (lf 14966579351)) (lf 16711885015) (lf 85771235328024) (lf 136355548954736)) (node (node (lf 12282388627) (lf 1103512765085892696) (lf 12282388627) (lf 12282388627)) (lf 131407143526599) (lf 6040272920) (lf 1080981565829988404))) (node (node (node (lf 10000343173) (lf 8855473095452583051340) (lf 10000343173) (lf 10000343173)) (node (lf 15369543813) (lf 118753162035232) (lf 15369543813) (lf 15369543813)) (lf 8121147447) (lf 1116978477548388380)) (node (node (lf 47832447000599) (lf 1130494775330652172) (lf 47832447000599) (lf 47832447000599)) (lf 963886882651390098) (lf 3375445) (lf 15301640250)) (node (node (lf 12013887651) (lf 1103490771363348516) (lf 12013887651) (lf 12013887651)) (lf 1826911) (lf 100064886734902) (lf 1008900880973905964)) (node (node (lf 9076653869361651925142) (lf 74773770272776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 61030076604459) (lf 1117009263874179096) (lf 918834384642457654))) (node (node (node (lf 1269899) (lf 1117010363385856086) (lf 1269899) (lf 1269899)) (node (lf 13356277897) (lf 999917876880851032) (lf 13356277897) (lf 13356277897)) (lf 206716307161176) (lf 85769021243420)) (node (node (lf 48929945346057) (lf 134700107169812) (lf 48929945346057) (lf 48929945346057)) (lf 9003002018649834291348) (lf 3408225) (lf 136353133035596)) (node (node (lf 100066766635142) (lf 1130514568553513002) (lf 100066766635142) (lf 100066766635142)) (lf 1585320401054597152) (lf 1026906483658555416) (lf 1080963973643681844)) (node (node (lf 483357) (lf 7969660049559096819724) (lf 483357) (lf 483357)) (lf 132507192058063) (lf 94568469331996) (lf 8855473083357955145782))) (node (node (node (lf 1695903) (lf 1130480481410842632) (lf 1695903) (lf 1695903)) (lf 113263322349706) (lf 210014640521278) (lf 11543593004)) (node (node (lf 86871821664394) (lf 134700241584150) (lf 86871821664394) (lf 86871821664394)) (lf 1777753) (lf 3424627) (lf 16107044954)) (node (node (lf 130304007577741) (lf 1130514569895690302) (lf 130304007577741) (lf 130304007577741)) (lf 1876069) (lf 94561892663320) (lf 1080969471201902644)) (node (node (lf 105565935550622) (lf 972858889278324756) (lf 105565935550622) (lf 105565935550622)) (lf 132507124990128) (lf 774704901707366428) (lf 117653784674362)))) (node (node (node (node (lf 1335431) (lf 8855392024062220468288) (lf 1335431) (lf 1335431)) (node (lf 55531042086981) (lf 972859989864153110) (lf 55531042086981) (lf 55531042086981)) (lf 2056403) (lf 7527091322972686172188)) (node (node (lf 1220629) (lf 137997836746760) (lf 1220629) (lf 1220629)) (lf 1071978770998051014) (lf 3391797) (lf 117659958689846)) (node (node (lf 6509830169) (lf 138001997414432) (lf 6509830169) (lf 6509830169)) (lf 1117015867454570708) (lf 85771235573788) (lf 954857684640104492)) (node (node (lf 34638307581975) (lf 138004682096744) (lf 34638307581975) (lf 34638307581975)) (lf 135805726941351) (lf 136347495383064) (lf 131948912263220))) (node (node (node (lf 11074117765) (lf 8855401042256591503444) (lf 11074117765) (lf 11074117765)) (node (lf 8412670172895966150788) (lf 1071957877524906022) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7986798647) (lf 918820093004709916)) (node (node (lf 118209782145171) (lf 137998105182220) (lf 118209782145171) (lf 118209782145171)) (lf 1531272257522516036) (lf 3490133) (lf 16643981370)) (node (node (lf 55528894341157) (lf 134701181108260) (lf 55528894341157) (lf 55528894341157)) (lf 6376087639) (lf 112159514787898) (lf 8265105209906579554348)) (node (node (lf 136902151184567) (lf 972878683709308936) (lf 136902151184567) (lf 136902151184567)) (lf 1630361895557480490) (lf 1080981565829988376) (lf 1008906378532044854))) (node (node (node (lf 3020005381) (lf 8855464093750886432854) (lf 3020005381) (lf 3020005381)) (node (lf 118760544960648) (lf 8781560015069509140550) (lf 118760544960648) (lf 118760544960648)) (lf 136905708437688) (lf 1008892085552283676)) (node (node (lf 48930482233353) (lf 1130488178931875862) (lf 48930482233353) (lf 48930482233353)) (lf 103367511432038939215151126) (lf 3391845) (lf 125358553464916)) (node (node (lf 1400875) (lf 134702523875376) (lf 1400875) (lf 1400875)) (lf 15101313240) (lf 11543085080) (lf 117653516009524)) (node (node (lf 434221) (lf 101164465258508) (lf 434221) (lf 434221)) (lf 16040902862) (lf 105563585773596) (lf 105559156588602))) (node (node (node (lf 270345) (lf 1130485978969063432) (lf 270345) (lf 270345)) (lf 44535388872717) (lf 3482023) (lf 475188)) (node (node (lf 15944730714125) (lf 1130494776270176282) (lf 15944730714125) (lf 15944730714125)) (lf 66526963769431) (lf 3408249) (lf 15033253984)) (node (node (lf 1062946280693907596) (lf 138001997496390) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1603338648727339044) (lf 1116987273641295896) (lf 1008918473160097844)) (node (node (lf 106115691389105) (lf 972858889278717972) (lf 106115691389105) (lf 106115691389105)) (lf 974947) (lf 8264916049926136627228) (lf 131948912263226)))) (node (node (node (node (lf 1335443) (lf 1008911876761583680) (lf 1335443) (lf 1335443)) (node (lf 15369543875) (lf 90166933094432) (lf 15369543875) (lf 15369543875)) (lf 1728691) (lf 864776894657544220)) (node (node (lf 46732801187861) (lf 137997836943368) (lf 46732801187861) (lf 46732801187861)) (lf 5839167571) (lf 3244351) (lf 12214681654)) (node (node (lf 2886000675) (lf 16442523680) (lf 2886000675) (lf 2886000675)) (lf 1558297154224209946) (lf 1105978) (lf 1035922479140732972)) (node (node (lf 105015777091751) (lf 7969660047360073564168) (lf 105015777091751) (lf 105015777091751)) (lf 1071983720075411622) (lf 1008918473160097816) (lf 1080989262411497524))) (node (node (node (lf 13221798021) (lf 9150593983432754987092) (lf 13221798021) (lf 13221798021)) (node (lf 13893165251) (lf 855785096081817648) (lf 13893165251) (lf 13893165251)) (lf 16712130743) (lf 8855392004271011168284)) (node (node (lf 963870385950048390) (lf 1130488178797658132) (lf 963870385950048390) (lf 963870385950048390)) (lf 119311307530389) (lf 3490135) (lf 125357211287616)) (node (node (lf 125355869642914) (lf 1130514568285077542) (lf 125355869642914) (lf 125355869642914)) (lf 123160269340830) (lf 112159514902604) (lf 864791188308672564)) (node (node (lf 136352328261814) (lf 7969903241739952013320) (lf 136352328261814) (lf 136352328261814)) (lf 15906676941) (lf 7114276888) (lf 864791190053584950))) (node (node (node (lf 112711552966797) (lf 1080987063388209242) (lf 112711552966797) (lf 112711552966797)) (lf 1663051) (lf 2056413) (lf 1080949679992946716)) (node (node (lf 50031738724379) (lf 1130496975025029142) (lf 50031738724379) (lf 50031738724379)) (lf 122610110881943) (lf 3391851) (lf 136353669906516)) (node (node (lf 94569476931722) (lf 134701986414640) (lf 94569476931722) (lf 94569476931722)) (lf 7181475939) (lf 14362001432) (lf 126450682773556)) (node (node (lf 35738356244535) (lf 101164465848332) (lf 35738356244535) (lf 35738356244535)) (lf 62129856716849) (lf 10469720092) (lf 954875276826345530))) (node (node (node (lf 663585) (lf 1103472077786349576) (lf 663585) (lf 663585)) (lf 1062970472097464516) (lf 3277079) (lf 14362001460)) (node (node (lf 120956816408724) (lf 1130514567479771162) (lf 120956816408724) (lf 120956816408724)) (lf 53332287332377) (lf 3506553) (lf 15301689444)) (node (node (lf 62126769446957) (lf 138002265931850) (lf 62126769446957) (lf 62126769446957)) (lf 1099004218327990436) (lf 117653515960344) (lf 963886874261880884)) (node (node (lf 12953518256) (lf 82470351667222) (lf 12953518256) (lf 12953518256)) (lf 679987) (lf 864776894657495068) (lf 1080987063388209210)))) (node (node (node (node (lf 1089541) (lf 1117004865827717196) (lf 1089541) (lf 1089541)) (node (lf 14295867589) (lf 12348882976) (lf 14295867589) (lf 14295867589)) (lf 2007253) (lf 85767947239452)) (node (node (lf 116558702747794) (lf 1130488178260787212) (lf 116558702747794) (lf 116558702747794)) (lf 14295916739) (lf 3227973) (lf 14227767354)) (node (node (lf 15235063971) (lf 134702523777060) (lf 15235063971) (lf 15235063971)) (lf 15101304989) (lf 94567328546860) (lf 918828887084318764)) (node (node (lf 105015642841255) (lf 7969669054559328321544) (lf 105015642841255) (lf 105015642841255)) (lf 62129454243941) (lf 1008922871206674456) (lf 131948912394292))) (node (node (node (lf 1368199) (lf 1080980466318524500) (lf 1368199) (lf 1368199)) (node (lf 15503909063) (lf 1071965575314260038) (lf 15503909063) (lf 15503909063)) (lf 1117028512710705334) (lf 963856089278496796)) (node (node (lf 13745439023113) (lf 1130493676355878932) (lf 13745439023113) (lf 13745439023113)) (lf 9003002018649834406084) (lf 3473755) (lf 125358016593996)) (node (node (lf 125355869642884) (lf 137999850209318) (lf 125355869642884) (lf 125355869642884)) (lf 1843297) (lf 774704900767711256) (lf 100061598367796)) (node (node (lf 34638576050203) (lf 8781650052977196253192) (lf 34638576050203) (lf 34638576050203)) (lf 62129856929895) (lf 1080987063388209176) (lf 8855401025763917086774))) (node (node (node (lf 918828892453707914) (lf 9150666047623862812768) (lf 918828892453707914) (lf 918828892453707914)) (lf 927853687049044106) (lf 137455329968348) (lf 112161729380396)) (node (node (lf 87421711769747) (lf 1130514567211335702) (lf 87421711769747) (lf 87421711769747)) (lf 9076798002144061571270) (lf 3408241) (lf 126458199326806)) (node (node (lf 97318390292645) (lf 134704671424600) (lf 97318390292645) (lf 97318390292645)) (lf 15369789603) (lf 15435874328) (lf 918839882200645684)) (node (node (lf 1432179870104240182) (lf 675621314945531924) (lf 1432179870104240182) (lf 1432179870104240182)) (lf 1657386792661942320) (lf 10469851164) (lf 116554273030202))) (node (node (node (lf 10403094675) (lf 1103478674856214536) (lf 10403094675) (lf 10403094675)) (lf 8707854107422429315212) (lf 3244315) (lf 15435874356)) (node (node (lf 10671579287) (lf 1130534358689366042) (lf 10671579287) (lf 10671579287)) (lf 14564384981) (lf 3383707) (lf 131956831289446)) (node (node (lf 16107700401) (lf 138003608223824) (lf 16107700401) (lf 16107700401)) (lf 61029942616135) (lf 131948911951896) (lf 1080980466318344244)) (node (node (lf 13624713411) (lf 101165136936982) (lf 13624713411) (lf 13624713411)) (lf 2007267) (lf 85767947190300) (lf 126450951569466))))) (node (node (node (node (node (lf 1204357) (lf 918839884214009920) (lf 1204357) (lf 1204357)) (node (lf 14161633475) (lf 909809595080851478) (lf 14161633475) (lf 14161633475)) (lf 2023635) (lf 1116978477548339228)) (node (node (lf 14161207443) (lf 1130512367248523272) (lf 14161207443) (lf 14161207443)) (lf 14966972615) (lf 3195179) (lf 105565330604086)) (node (node (lf 14966841503) (lf 138000520839200) (lf 14966841503) (lf 14966841503)) (lf 15101272277) (lf 9328558104) (lf 819749693805723692)) (node (node (lf 3557072917) (lf 134705073422430) (lf 3557072917) (lf 3557072917)) (lf 131407143526567) (lf 125351036928024) (lf 1117010363385823284))) (node (node (node (lf 11074084997) (lf 9150621000632472748108) (lf 11074084997) (lf 11074084997)) (node (lf 125908377247941) (lf 999917870841004064) (lf 125908377247941) (lf 125908377247941)) (lf 974935) (lf 8855301932278463594524)) (node (node (lf 1252047979033059346) (lf 1130496974353940492) (lf 1252047979033059346) (lf 1252047979033059346)) (lf 1744981) (lf 3391829) (lf 15435874362)) (node (node (lf 15235113123) (lf 1130514568150859812) (lf 15235113123) (lf 15235113123)) (lf 53332690034775) (lf 918834388870463542) (lf 1035922479140782124)) (node (node (lf 9076626847213796245654) (lf 738665112659066888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1630363545429098570) (lf 117653784674328) (lf 954863182198292534))) (node (node (node (lf 1400971) (lf 8412724221582542372950) (lf 1400971) (lf 1400971)) (node (lf 14564253833) (lf 118759604682840) (lf 14564253833) (lf 14564253833)) (lf 206716307046488) (lf 1080949679992815644)) (node (node (lf 18143619751945) (lf 134700107366420) (lf 18143619751945) (lf 18143619751945)) (lf 1761367) (lf 3440993) (lf 117661971955796)) (node (node (lf 126455045701766) (lf 138000118448170) (lf 126455045701766) (lf 126455045701766)) (lf 123709958095064) (lf 85769020735512) (lf 105557411708980)) (node (node (lf 532533) (lf 7969669056758351577100) (lf 532533) (lf 532533)) (lf 16108085478) (lf 10469408796) (lf 1080963973644107830))) (node (node (node (lf 113260301992070) (lf 1103463281693196296) (lf 113260301992070) (lf 113260301992070)) (lf 44535388921925) (lf 3195139) (lf 131952938975276)) (node (node (lf 1286173) (lf 1130534358420930582) (lf 1286173) (lf 1286173)) (lf 53332287348821) (lf 3506547) (lf 16643981402)) (node (node (lf 130303739076749) (lf 138001460625470) (lf 130303739076749) (lf 130303739076749)) (lf 57731139264549) (lf 954857684640038936) (lf 1116998268757737524)) (node (node (lf 12819284126) (lf 81370840039444) (lf 12819284126) (lf 12819284126)) (lf 132507124990128) (lf 7822194192156302082076) (lf 123151745499194)))) (node (node (node (node (lf 1204363) (lf 963875879414054976) (lf 1204363) (lf 1204363)) (node (lf 11953868503918561476612) (lf 8781623039076013375510) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 2056371) (lf 8486322014807327686684)) (node (node (lf 29139004497941) (lf 1130522262853320712) (lf 29139004497941) (lf 29139004497941)) (lf 62128917192781) (lf 3522869) (lf 123157516910646)) (node (node (lf 53330676293657) (lf 138002265882656) (lf 53330676293657) (lf 53330676293657)) (lf 52232909840411) (lf 954848892238331932) (lf 963864884029063212)) (node (node (lf 11437512784544503578646) (lf 5534689829625983565832) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 131407143297191) (lf 105559156588568) (lf 136347495645236))) (node (node (node (lf 13221601413) (lf 9150548947436481200212) (lf 13221601413) (lf 13221601413)) (node (lf 1630279) (lf 7453376409769309945894) (lf 1630279) (lf 1630279)) (lf 7986667575) (lf 7896161312436369653788)) (node (node (lf 118209782210711) (lf 1130525561656688652) (lf 118209782210711) (lf 118209782210711)) (lf 1531272257522515988) (lf 3539285) (lf 112163071557696)) (node (node (lf 125905692565667) (lf 1130496976098770982) (lf 125905692565667) (lf 125905692565667)) (lf 123710025162959) (lf 9328869434) (lf 9150548925446248644652)) (node (node (lf 12886417590) (lf 999900281473581064) (lf 12886417590) (lf 12886417590)) (lf 16175177957) (lf 1117010363385823256) (lf 1035927976698921014))) (node (node (node (lf 42334217805837) (lf 9150666042126304673878) (lf 42334217805837) (lf 42334217805837)) (node (lf 13289160840) (lf 1071967769371410506) (lf 13289160840) (lf 13289160840)) (lf 1121531563521802424) (lf 1026906484061798428)) (node (node (lf 10330573015638421454868) (lf 134700240994326) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 103367511432038939215052822) (lf 3424613) (lf 126458065109076)) (node (node (lf 58827831877675) (lf 134701986218032) (lf 58827831877675) (lf 58827831877675)) (lf 15101296856) (lf 426008) (lf 6040272948)) (node (node (lf 434205) (lf 972854491231813644) (lf 434205) (lf 434205)) (lf 1974385) (lf 112160655638556) (lf 105560230330426))) (node (node (node (lf 401417) (lf 1130488177992351752) (lf 401417) (lf 401417)) (lf 1495239061920104516) (lf 3514795) (lf 12885426228)) (node (node (lf 1946378253) (lf 1130496975293464602) (lf 1946378253) (lf 1946378253)) (lf 53332287348761) (lf 3424633) (lf 131956428636256)) (node (node (lf 1062944631225090188) (lf 1130525565549002822) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1603338648727093284) (lf 3892740120) (lf 1026932871938015284)) (node (node (lf 106115624272048) (lf 81370840432660) (lf 106115624272048) (lf 106115624272048)) (lf 974931) (lf 774704904928591900) (lf 136347495645242)))) (node (node (node (node (lf 1597587) (lf 8265096220299510841420) (lf 1597587) (lf 1597587)) (node (lf 117111747289283) (lf 101166210138144) (lf 117111747289283) (lf 117111747289283)) (lf 9224480056518695862450) (lf 918820090991296540)) (node (node (lf 117108525670547) (lf 1130534357481406472) (lf 117108525670547) (lf 117108525670547)) (lf 6107603027) (lf 3277119) (lf 131953610063926)) (node (node (lf 11208532131) (lf 138004682096672) (lf 11208532131) (lf 11208532131)) (lf 1558295504352788506) (lf 1138746) (lf 1080958476085526572)) (node (node (lf 105015777091735) (lf 666607518621007880) (lf 105015777091735) (lf 105015777091735)) (lf 1108012517094375590) (lf 1117004865827602456) (lf 1117018059967332404))) (node (node (node (lf 7231862348606289805445) (lf 8855464092651374805076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503777987) (lf 104465953325118) (lf 15503777987) (lf 15503777987)) (lf 16577781975) (lf 9150539909450900865052)) (node (node (lf 963870386419851398) (lf 134700106776596) (lf 963870386419851398) (lf 963870386419851398)) (lf 117112149942421) (lf 3359067) (lf 126456722931776)) (node (node (lf 1026915284114751620) (lf 137999850012710) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 123160269275294) (lf 123154631229530) (lf 918834384642424884)) (node (node (lf 16644571321) (lf 972852292208951304) (lf 16644571321) (lf 16644571321)) (lf 15906676909) (lf 1026943867054456856) (lf 8486367065097252634678))) (node (node (node (lf 774704907278172292) (lf 1117015860944044122) (lf 774704907278172292) (lf 774704907278172292)) (lf 58829979623499) (lf 2007277) (lf 11543150636)) (node (node (lf 1270046982634954770) (lf 134702523662358) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 119311441649815) (lf 3441003) (lf 14362034262)) (node (node (lf 11476942986) (lf 138001461477438) (lf 11476942986) (lf 11476942986)) (lf 7181492323) (lf 737304) (lf 7114014772)) (node (node (lf 4362592315) (lf 675621310113693716) (lf 4362592315) (lf 4362592315)) (lf 62129454063665) (lf 123155772080156) (lf 1035940071326974010))) (node (node (node (lf 663601) (lf 1130493675550572552) (lf 663601) (lf 663601)) (lf 990904631520952460) (lf 3293463) (lf 737332)) (node (node (lf 120956816408716) (lf 137999044706330) (lf 120956816408716) (lf 120956816408716)) (lf 66526426865689) (lf 3219847) (lf 131956697071716)) (node (node (lf 132504104607917) (lf 1130525565817438282) (lf 132504104607917) (lf 132504104607917)) (lf 9003074083391570215076) (lf 6040223768) (lf 1008922871206674484)) (node (node (lf 5033730115) (lf 738672809240461334) (lf 5033730115) (lf 5033730115)) (lf 1666396739890462770) (lf 918820090991247388) (lf 125351439925306)))) (node (node (node (node (lf 2483134469) (lf 8486529206778466173004) (lf 2483134469) (lf 2483134469)) (node (lf 15369609413) (lf 130854232637472) (lf 15369609413) (lf 15369609413)) (lf 991351) (lf 1008892084880883740)) (node (node (lf 116558232961156) (lf 137998104789004) (lf 116558232961156) (lf 116558232961156)) (lf 14295916691) (lf 3211591) (lf 14362001466)) (node (node (lf 11476983971) (lf 1130507971080994852) (lf 11476983971) (lf 11476983971)) (lf 14832804045) (lf 94567328596012) (lf 954857684640153644)) (node (node (lf 100617327796375) (lf 675614717875765256) (lf 100617327796375) (lf 100617327796375)) (lf 66527500755045) (lf 1026937269984591896) (lf 136347495776308))) (node (node (node (lf 1630343) (lf 9150666041026793046100) (lf 1630343) (lf 1630343)) (node (lf 127008023044291) (lf 111063023288394) (lf 127008023044291) (lf 127008023044291)) (lf 2039929) (lf 9150548916650155622428)) (node (node (lf 48929945346069) (lf 1103478675661520916) (lf 48929945346069) (lf 48929945346069)) (lf 9003002018649834406036) (lf 3490139) (lf 126457528238156)) (node (node (lf 161631833481250) (lf 1130534359494672422) (lf 161631833481250) (lf 161631833481250)) (lf 53332689952801) (lf 85765396856856) (lf 1008906378532012084)) (node (node (lf 532539) (lf 666609712812425228) (lf 532539) (lf 532539)) (lf 7584211051) (lf 1117015860944044056) (lf 1008906378532306998))) (node (node (node (lf 1302667) (lf 1117019159479009382) (lf 1302667) (lf 1302667)) (lf 927853687049044106) (lf 7449862207) (lf 116559775957036)) (node (node (lf 711654513434574986) (lf 137998776270870) (lf 711654513434574986) (lf 711654513434574986)) (lf 9076798002144061571222) (lf 3457393) (lf 131955757547606)) (node (node (lf 97318390292621) (lf 134705074077790) (lf 97318390292621) (lf 97318390292621)) (lf 15504007363) (lf 16107044888) (lf 954868679756480564)) (node (node (lf 106115691372703) (lf 828747003763834900) (lf 106115691372703) (lf 106115691372703)) (lf 1657386792259289136) (lf 131951865233436) (lf 1008922871206674490))) (node (node (node (lf 12013707411) (lf 1130500272620437512) (lf 12013707411) (lf 12013707411)) (lf 1062970472097415308) (lf 3293467) (lf 868404)) (node (node (lf 12819095707) (lf 134701180551200) (lf 12819095707) (lf 12819095707)) (lf 136903762043093) (lf 3408255) (lf 136354877866086)) (node (node (lf 3691421747) (lf 16442523728) (lf 3691421747) (lf 3691421747)) (lf 61029942616103) (lf 136347495333912) (lf 1117009263874179124)) (node (node (lf 14161584323) (lf 1071957876451164182) (lf 14161584323) (lf 14161584323)) (lf 2007251) (lf 1008892084880834588) (lf 1080990361923141690))))))
set_option maxRecDepth 524288 in
private def p17826 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14c657e840b080621e44428889112e06f41d287eb066a2b141cd8b17110d0006000848791ee01d44744001964a00ec0008b11158a121c033800515fa224401d8040890f1154562834b045e00ec2438b0b061e06f44ba890f0a62019a243c455158a0d2c01d8487037a259c485833f0a6e019a243c03b0a5e019a000cb2505160a2406c8231000211ee489807512dd08c64ba8075121d00060de845506960c3c00087e709ee0cac24f8585021a08c448640d992ce01d44854001890e11ec18781bd0002036259ccafd10e601d44464b3787a21f12592c03b128e2bf443d806b1566229a06dc1510003000408a80db126a0c3c49c4b0585162c4257fcaff11cd2b0e22f8ac295ff0e9446a4afb92960e0c497489d88aa114c02280430092227413d853511e9216e498813d0816100c1cd89630706216a4b6cafb15fd1f96592896d160a259c22f87e4960b26044b6c28912d925be145897c8fcb25bc4a48989104606f458289768a6b09a429a453b8fce0cac3f24539827a24c42058403045e0e0c1cd85390a76019a59ac17702a513e61c9824081b313e406c426180920982599c92f15e62292598c93f165f0e044c64b13962625da596c8ab15e6250240dc26910352cae180834e84cb01241324b298dfa0f0c380404b88aa114c025826904f61f5e3ec83c30fad2c9e1d287b0964b0a1c4b64b1992ea26041d28b189623102c2018b10963308bc2058403163224da565cacb11bd2c8e143828b12e513e60e8815089ab135427c84ff08c12c8622a8287163f0cec58f8336957f114c55f4b1f85a60d3a58ec37d0ff92c6e49c89890816100c4b78b1987362c5e1c187fc962b24cc1be893c9627117c4bd4531867e14c2588c397079909ce139824e91fb23f44a04b0f88be25da586c8e3061e2372557c989061e2aba585c96312d2208c187896492032404187894891fb2c244a5473195a61cc447e4b0988be2522581cb0312252c1e4b4810511b12b0e5618976960b0e943f54b03820e242a580c1d70d092bee0ec8afa95ff1ed40ed87cc953706f40ee411180be044408a8a9a95fb01b4038891095f7075c3d5449789b6125a57cc1e902b205e257acaf511f9057608c815c95ef00ec08282d501652bd60de894a893b13a424e4af38086057c0a9415d808e05740aa4af183da06aa577c19503e5162e2c581c10af92bb60e087f895d703fc0f14ae9852e0ab23cec79d0382200a573caa900fa03ea572c04508aa001c018802d15b52b8e229815702dd1f3e0e081c70f9d2b8601c8ac095bf05840bc462183821882564c04302c22b222c4c1c10b112b76003802315b703ec0714ad980c62b02118c1f904612a8614b82f7154111be23784ac95af07b40f0474383821d0a56ac41f088512e627c84b894f30d0c53c844489df13c427744b5896a132c28144a789f2129a569c6a915a3070433f4a9b82ae250245cc42706561192072c0fd01c913ee27e84fb15351cc647783a511e90cd619a886e8e5f1cc4196872e916b0a2c19b489f80fa2ae22f2c1c10bc9226644f88b5113203a444e48b581e203ac45a489f917223a4076889e957f0fac1e541978076040c0cb415b82e601cc0ad4901928a208c4a1415b957e00e40208455000e008c0138025157205b444f80f7120222e447480ed02b61712567cab3113d25c61bf838312e12b3603281e68f8f1f1c1e087c292d724d41c1896a959725b4562897c959300b402b4ac5850e2b12563c4550046009407c423383f20b241194ac585b60cea561c82312dd2b060128040957f01dc037888c957b19940e186a89577008c534416d88a605b40b880470232055a070c04501c12ae607f8aa8956f01ec0584ab5808e054a539c04914e52ace0118040956313e426a413d827a245a0cbc197016104f603a8980826b04d4004813c81cb011404180e4955f25cc411897a89bf00f408b814488db11b426f4aad801600640994aab88aa10341fd822105792aa602280e494cb299419b4a5b883e296a553c3cd00ca078a552c41d043a0c7c15e41218242048c20b4aa388320c242254aa1855e2a7e256844508df11bc27a447188e213ea54ec10b06852a6e20f8464891b13e4246447188e213ac2224a99886a10640d6844e952f107c2224a95823a006a263c343052a131c25482ae952710a42324a91894e13e42624a8f852e0aba546c43308320c1422544e589ca0fda254c4f1095112de25284fd096d124e20c844a88d711ac249818e95170c4c1fb84bb09e21392544c4a5096313f42584a87802a005c1b14a85885e0bbc541c0a505992a0620583fd14c129fe18f83b5044e09d253ec44114f70d0453cc4ef09e2131a414c41b06e2116c15e4827852a0ab2412c07f01350976101825c90470124140820304c9208603d809a903f207c410839d0746209a410c829073e209240fc82310420e8440f4a778136005409c411d8236047420b4a7580922244539c28304c929c601f844b086210cc1204a6f87c629b6145806694d702041524a6980720102228c30b08a1299e20c845084bb0124140825c94cb11541a7433591120c3c4484333866a01941994a63884a0be42224a61864611721d5c2570755297e221836d14bb13b4266c4f90999296e2218a5988c613ac52bc4fd09f5295621182f10889294e14e829f0035294619382990621) (ReplayFast.packedGroup 6 0x7c00183fb0816114c00e827b07c60e4c1b982470896029c0a881db0222063449b804b1665029e22983e3130222c44c68269103d01e6000840f080601340d58078809b0004082801f000608bc02f80a7022a01340a087e9061e117c29c411580ca018c057840b0806010400584f8803f007c11840db928a054c0bb80d796021a1a00fc00100ca0f2c031805f15fa1154207840308a6007c0d5811515e6054c0ab827b02ee002407b80d701b6010443c40db831a234444d811101d607542e640d792da036c06a80d6822b103c201801f0356000403cc00300f204540de852d00c62bf40ac818d156621b20acc45508a6036c13a8245167104560318afd156621ea03cc45508a609ec07b8079037a036c088818d126e240c08a88a48223234446f8115113501e64a38905125e229c46a826901d60634306401f8002018c02f801f02ae00240208b38803f00040828003045e01e400f8141037a04440318ab2828311541a58947120a24044a4833f0f7e076c3f3401f820a11541a58065079a08bc229827b01ee007c0de8141061e08f429d4141915e244c4be811581d609a430b411188aa0d2c57e833511222234439833f0fcd036e3d887ab04ae1e9203cc001020a11541a58065079a0dec001822f00c6114c0c580af01b62acc13d8079003e24e40de830f0a75036e57e8335112221ec0de853a80f31154229827b003e06f408a8141090a120426084e908fe122424a80db15f22a6a00fc4550696251c48288a71202252419f881a800700040328b1102b22594498813d12c604440fc8383051a236403c82c9074a2504596815d123e007c001846709ee127c119806916050b26201893100ca2c4409e896307062bf4442840b0736115442d87fd01aa194456c80f4851b24c40328b11027a258c1c1840308160e6c22a80a3160e242c187885b074a25045968af301d603dc3214159880600040328b1108160e6c02f840f02b224d44bd896b05920194588897b04b30414587415980020194588840308160e6c22a840f02b206ac1698259029a2bcc07b828d08d2240c0348b3288d30634468806911350a361468b1512e20a363d787c101aa183a12cc40308160e6c12c828d126624bc49e81bd074a2c72169c40308160e6c22a893f11ce25cc0c6898d07021ebc3e08af501aa2bcc07b860e859306ac46e818d0f5e1f0c0de81d7077e25143db8b350f890a360c6852b037a235212cc47b037a2c9a0acc00100ca2c4402f8105014e14dc02688fc82a305441e187c682a31f043e182570f71035e30481d70c15029e57e889708be2242000c00115e60074023804d82ae003600680090081007657e888d00d62192000c45500020b2439885270a5200744b2813d074a035c58f822f1616214a00ec40f080606ac0de801d126a23744bd811500f206343d8845f078625dc0a082870676121416384c108ee029a00ec1bd045e103c20181ab003a035c02687eb15fe0e940c6893e809b08bc00e82d30099035e143828c809b0c3c586818d127100760de85250f561ec41878aff074a096403c893f13122c8c08a833b058e029c23a847309b613a4234848b08fa000c0a880d7003a01340ac80e700ae22c2294c52705921cc42018afd08160e6c294888512ca24c44b1813d00720e0c1d288e910b514a620182c908160e6c2938731081e00040d581bd0a5224d446e897b12d606343d745298a4e0b24398840f080600040d585288a57063446d88e715fe2c5a294c1bd0a5214ac296c93700ea240a295c18d11a201d446f45298806102c1cd87b10f5e0e9449f8b2f12e5149e1648731081e100c00081ab128224bc46a894b031a11ec5908b0885a70cec1698a6488f7102c201894307362bec0dd87ae8593103c201800103562bf422a845308f62b4c47888f510de23b447788cd11ee00e40c682c90512019c021852711390b2647688cd031a100c2068b0511e60b8c47c82c903721ea223dc0010a5211ec01f822f05120f34295823d067514ae2078403035611542298067008609ec29589651616259c29a88aa8a5706f4292852f0a6614b45868257031a24d223dc40f080606ac2068b0505c611ec4b2896312d22364164830f0dad11ee5828b11037a103420182e308aa0d2c295847b046114ae3d5853b12720634471447b861e11ea294c40f080606ac57e845508a621ec4a08945125e235401c818d0a620a2403380430a5614a4293c27b04ae149a298c8d508061034582894305c62524164830f0f75000659280010e621f942988ac5045e16144b28b0b027a0e94429c969121611541a58967067e214a2c2cac5045e1cc42c28ac3037a2b1411780a3074a1fac187891300ea2b2a2c2cac5045e2abc29cc98908aa1612298c40308160e6c298803b110e25944988963027a14e41c183a511d31ff406a8651158e0102443c45511d225ec22f888712ed23a622a8537110f0cdc19d82d5069d14de0de8537074a117c58d45378806102c1cd897313120c3c29b4585869616144c047e584620004592828d158a0c9406c80a3037a1f9458c8aca8fcb06f4201840b07361f941d287fd00ea240c1c1890c8fcb01d448b428d851a08bc3f28b1312c91f9622a834b0fca1fa6489807512f91f9618787e50b0a242c09e833f074a214a2c2c1bd08be1f9c19f89168a6f06f422f8b310fd1)) (q (ReplayFast.packedGroup 6 0x5e41d9817c92170c74477483585d60bbc1788834915710841a988ab088523b64768442920f0c7c134490587fe0fe4171447188e21182481c0f101d2272a247c31b091d240616988fd882209a247cc31f053609a247bc7c707b123d6211844491e71f1c56a48f190362b52477c3b308b923b61ba84ea87330d641874395873210141ca48e9883e1182299c3b90a65239e227834291c70ebc16948df82ee07d246ec0bb1349236e21a81ad04b1236604982b291ab02ec4cd48d191a2030406389d891a3278c05e89f08f531ea426148cd88ca11fe23f850291630edc16448af86b20e5a456c29509422a2454244a18126194224eca690012051212dc3210519083e133825b041e127425042098412105a318c00901350ae6019822d057209422bdc1c70eb112f61fb84bc8a8b15ec4568545012618c2456c08f012a167a2bdc57b0c0202443bc400f807602cc0078066915713b4266836a914f060406a8a8a914b0a6c21d8416913b0c2455243f387e6062244dc35506d5225618e834a89ab0ca444a83f107de13541d34897878e04f244ac329089a221a448c41f0881223e07b80f50056016a446c35905a522261df846986aa11a41d3488786520c42442c3bd06ae0e9a290c215044a006a06dc00701b5147e0b983da8a3b1474290851e9107129425882cc90ff02444344241860a090243dc43104b114760e1851c90f30ddc43bc44b055921ce021800f000a011404f80f890df0c8c13d486d93c6277c07589c08a3b070428e4853860e0a32286c043008a1432290c1cd0a41013621b804c904b0c6417d85268a47076c52d450f86aa0db2286c31d01ed142e0d4850c8a13095c188450785ea2a3a282c5050a16141c04a85088a17024404785228a0b141428580930a1d143641288530a1920960e2882490d30a5417582ae90cb10bc05282eb01220b3454482ae8353010c0078005008a06a4079485b88b603da267c4cf02dd11ae235850090a70704285482986520c4a120c433048120960e78520904303b44e7411f823e051a092c125024e105a40fc117028d206e27d84ea8ffb0d5452f47e994ba110a272c4e507511f961ed87c788da13ca3e2c031013d1f0e01a801a8f830d7c3dfc439082d02e607e8083017111362268503097a0fdc1df83a707da11823ddc16500b51ee6191805501f51ede3408683074619ea3d7c651065612943d4ca5708c11cc60e981f08d0f0b9c2634651852a0b9c157464385ce183e19588b90686113c281460b86320a32050c43504b102760508007013918261df84628b9b100c22e44d788220b4a234c36b08d2135a2c2c3af07d514ee19483428a73129c266836b07e20ab229bc295094e0ab229ac41b08b914ce02a827e8a6310ec171452f88760692296c2210a570a6c15e452984420b02293c29b057d149611382c289fb088441444f9813209a227bc35d06b6006a278c307068d13a60bb81f289cf05dc1f344e589de135a271c4bb09c313bc22244db852e0c5a26cc007026513460178058899f106c09c44cb863a03ea06fc0fd0106037a1c5c3b904f902c607e80b0870b005c03f808100820e141c5841689930d8c20b44c1863e107422e44bf808603e2259c32108b911d623a84bb062112b601d810300cd128e0188820893f0414058449b800e29a224ac16308b9123e1d8845c89170ecc0b74489820e29b2243c2fd05362a92242c31f057d07ee0fd80408277047409d4481843e0ed454082d2840308040ff841688ff113c1a041a9813e0c8407b41a1834210240d4447d883229c223dc03114ed0cd657e833488a310642284479851e09ba23bc03b158111d627884e488e713c4259446989e2133a233c49b091d117e24d8478889f132c264444d899612fa225c4cb09590fde27084d887371384251437989c213421bac4fd06e90dde27383f686eb138c1fb437388622a8a1b8c0311049016e021805a861f106c1b94145807a051212fc04904bd098e0248262829300f40a44147807a051a0a5c03d029505560238154857f107415f40b1807602c205bc03b016d02e601d80b880b3010c02c40578086015a02ec04300b902d601d80b4816700ec05942d388360dc2164c41b06f10b1620d83748587106c1bb42c1883a0b1215ec41d05810a3620e82bc84d31074161425988321132120c419089d037e02280de81c701140714157808e055a119c431092508c657e889083f32bf444741d595fa22320decafd1111063657e887e82bb2bf443b415995fa21ca0a9cafd10d9054657e886882832bf4437411595fa2252088c03b156d018e1dc8274808300fc120401d81b200040f681e300c6017c0888af302ae0024020801c822300040f681e3167205e40318ab308a6000c0b740db802e08b206ccafd1105029e012804508aa2b72000c001167200e4022845500822acc003802515b501e608b8138809b08f4170400180022ce401e804d122201a455988ac809b00f403a806b159d012e180834880030004025895100e62442025c07700ea241a00fcafd111a01dc43f4001890e000406c4003804e29a2000c00100be103c2058403003e000c49a897b009606ac46e818d009a0e4c4bc837f01b62cdc4ba404d92f6102c20181bd0f620f0c1c987ae8097007c001897b04b20002001c07908aa2bcc07b815d029a103c201804d0356) (ReplayFast.packedGroup 6 0xa8c0c2841697130c84529801b012e0afa5bfcb7f037e071c3364b7f96fe19ba437c05510dd1e9e17987a68b4f169c2d8832d0b512e1e019809e8fa71f4c0e381bf0eb51f4e3e987668a6302bc298407f80fe020420b438b86460e2a5c2c1b7034514560e08514970701f407b4b1f836e2c7a5c0c1c10d592dfe0e0869889df13bc4744b7d863a11725bdc28704a12de617885a2909f20fc2e182eb109d11ce217829904ae0cb442184730621127e170849f05b92dde1288aa114d12dd618e834e96e70cb449a43ad829a09541d64b71836e06825b7c1b7034d2db61aa83a690f307343324843865a21e2395c297052a210a2bac5750e552a0e21c839290f30a64541480b885221e23bdc77b10152dae18e8b2a860710cc181849296d310d41044b67884e0b34230477b838e1dea5b2c43104112d8e0e68666897b0c8415f4315874e12f418a423f847e0e425b0c437082e1fee1af87fa96bf0ec410e827496bb0bdc2ac4217842e09a2166c4b50599196e1d184ef126915a617c82ed0ad118860e381cd0cb5140620f862089c322e427085008a4f0bf42934b5b876209fa52eca5d088d2d662208a5d94ba143a5abc2f705d216a21bbc42f02fe0dda2bac1c70ae91cae39587648f53109c1df87a906852d56194832b1085169e194832b0b4d0ea61aa83a88e5707343954b53850a081c1324b51897a0e9a137c25704dd09060d78240969f000c1274b4d85be0b8414383369697082c4714b4981ea03dc015809e91070a544414a5994b211125a3c087016929462398a5085070a0c13042a18542105a25dc3bf162912a625d84a915d12a1614c832715092d1611282c4968704ac10582c896830d6459b4b3f81a603d2283c0930a0d2cc621b8b30967b08f41284b3b86b20b1259bc23d13bd2cd61d7839896670ebc1644b31847a0e5a597c39b095529ee53d8444965b0a3c1df83d88f7f106c1ac87be964f095c2714829852e20a2272c4e508852c9641182dc96470efc52d4b21865622b258fc0b303412c7619583290f01113612b844c839319bc0e48656897f12fc2bc82f10f0515d638b81c90ec912fe17c82ed0ae9011602284be926b0efc47448f785360c8449a44d584ae1352448c8f711212c6e19582ed08fe23a258cc29b12692c5e19688e8962b1f9456a49cb876a272a589c3b5044e0b4a226c299065a11341884b11823a04ca18bc0d3062d131e17384c6953b0cac54e4b0f83fa098a239c47309752c3622284f5089e0ca41a0484186522102330c12d0cc12c2e21c8361082d2c26196832910952c1e22d83e2908f0cb44234b05875e2232581c437082d2c0601a803104d12bfe1d783e295fb0ec41f14afb825a1b32273c3b309cd24361d983e290ef0f8c48683e88fd31fa444d44d390ee134a57cc12d0cb52bd610684b695272a4c22042af81260aba579c20d0a712b761fc83fd07212b6e38681d10bf110b6195846086eb05fc2168374959f0d44095830e959710cc2494ac7886e08f416e42098616124a103c207041124461cc83951222137a562c35707860e9a561c1cd0bcd2b061428066956f0eec1f14ab38a420b4a557c3bb07c9131e19584c6954b08344134aa1849600a41284a9b850a0f32549c4ed09722942545c1cf03821892544c09700352106195884095030c7c11484f889c3107c27047d183821f4253bc1bf0e9d1f4e0e087d294eb071c3e6c1c10f9929c60bf818894cb087c2994a1381262a824f8c1b71239278e00b800b013d17f60e285fc91db0d5c21088ec824f12f418b4119824e046418744e3883e0bcc271898889df13bc28049df886e0e424e7c411080a0b724e5c21f11192706105888c8c4f0fd415741cb8c4e072a4d2c1cf0c6926362768442907b13b422344dd956213741ec4839907220f2313c1cf038e189a41cc3c1107120ee1df83c310751d4e1df875293130a5c44349818546105a25bc29709b612dc156497d854602b4298497b8a7213b24bcc035027125de534824e92eb02445504973801604e24b8c17707d525be14283e692db2a7c159481b903607040e387c890371d2c0df875e8c43206c22246038c42180a0e5c60503961d924b5c131058525a610f824e92cf05dc4a24543812602542a14965839e18ca4b1c41f14bd254627684408beb18542fa494b836607c24a4c759038a18122ccc2ed0b31251e0e085408fe324544c3833f12fd187e1e187f08bff17fc0e781c10c3d17fe3a881c50bfd221644281c1039e1862442c5f9038a1d2a3abc3f711091d4e1e187988c43073c3104615838e073c0e086148c031d4c0e286008beb17d40e581bf0be5180e3ab81c50c0517d62fa81c50e8d22ae17982f50afd133e1cf88aa841f115c26741f783ee083a3d7c4270f5d0e16144838489ab0efc26a48a5883a2292432c29510c925161d883ea90a70c644294533864614ca4a1c1d9152502c604180b092832bf453a493f81c6005c070806504ca03fc000493d851e0d02237c93708de295249cc307069d24de0498868926b0bf41464933880e124a277c4ef15a924c600a8007027124be21c81a7123f104c1cb49178f8e111a481c28b020e0cda2b8c1c1037e15c2410c9031042284a489c319057d244621c8359072104fe21d82db034d044e089813e8ff70d8400d47978f2e07043fd490f8b8a176409685c6921b))) (q (q (ReplayFast.packedGroup 6 0x1f0e0148a68801b00340a346f185160cea1c6c3870719179e4e18075137d178e14480408b0300e4033420184021f0a2b8c10501650e0e1c1886c8acf031406580cd13ad09b6494892104da22822b1c43b05bd14f629e85630bce024c2f14563811e0244386453d8ace14f404a856286230a6418842ab8ae216040e3856e80f310640bb81b71212247c0bb8831055601e40bb891f076622240048023175d01e601380788c530a243144079883601e2314cb5f071e006402042ab923e05dc41888ab0de205dc1d984770c52116420c81b711fa25741a782aa8c53116457b89f11576092447e895912be0d2c454895b01f609fc078826d067e18a24f8c419036d22ae455841902ee06dc03488a89157247c1fc840102ee27c40d38abb115527c620c8177036d256620c81b712b1263620c89f092d719f40e086a68de31bc448fc177083206dc038895a91fb10640db88c085570aac02246f1800e05dc44442ab883223f415582e90de123f620c841d05ce0bb436a48ab883206c4440488994d220c620c81b7110120863378af90d691b8614783448d070ed434140eb904203aa26bc22109ae214a341c31f044e09f2330c221163114a618c83070a51122e021804709150c4612b8b510621197e1dc8a608c6f102420983908b7310d455145b78812247a2d9c29b05f60b8202fc06100be0cea2cfc31f044e23f4292458d84fe09ec1058255111115e610e827e8a6b0edc29a4577876e08ac4b5457380b205ba1a3c41b068d1476106889a841f004402380050086083c28e45618cc21ba21a3c161026906ee0dd841d0cbd06ee20d841d15f5011602281bb01922452155c41d0d9506ee0dd8419055315fc0e0858c837701141728419083a0aac2b988ab0af20aa41a38577064a2b5447884ed097215bc0dd8312855710742a9804505560aa42b0804505ca023422c841b083a15142cf82a905e616dc56a84ed09720d1c19285b30b432cfc189434788b20d1a2b0c41f1782263201dc45707c600ec1fc83ff14de019c14482dc8a37019422b8a6e80970cbc025451990620be42d0450585e60bdc2dc43ab8c6e024c303403f85e60bdc2de403b87f20ffc01d803f05c101160228419083a155436382f70dc10116172841b0756141417b855b073e01142ae450585ca0eac20c868301261582022c3f907fa08f41c883ff05ba0a2c17081050076023422c841d00ce011428243ab88360ff41fc8419083a0ffc28c86cd0a361b541cf86cf047a0b841c882dd020a29b218ac4390355049e18a825707560fc4093431584ae0c52272c357077a0e84272495182e60532259c41d096514e629c895093c30edc18749819302006a4e6c32911d11196211832714f90b3621382cd08c922e614a842711720cac17382cc87ef0c841fb49c9973207f40004825904a0c6417d86ff80660a32284c2990a111bf614583ca87070e0c37e86fe938b0ed41644705864209a21c1c0f10dfd0df61be8a3114960e0c527437d8e0a28bc1be8a328e0b0e041bf8a4c81d727144f080eb13c91bfe4e680e913911bf60768a108df31bf437c8705073a1bfa5e7c6f90d0604b433446fd8dfa1bdc1d086f28dfb0e7c1d186fc9623009c588419b8296051c0cd8120979b005404d4bcb80fe026a0a0c93f02812e7e0418b9e9793009404f4bc78502080c0204bc5876605aa5e1c07b01692e8608180b6965f129c49b44e185da1382592c31909e12c561e083a10a4507be52d8b1503a607ba1fbca5305190de615182e0829b0d541bc83f7029a0db2539c3bf174207cc0b98b1489bb13741d3446194e62c921a0c4c509fe0d041e8846088f30b9c23c8b2f104d14de174853694770e0c1bf8a3a97831334253836f030e0ac25dfc221076e2232235c42708d622e253cc42714f107760e081dc8a03074c2804bbd8442238a28fc46d0a3d237605e88dc829b0ea4095814d02d514de54b853709d907be0b981ee97770edc47e82c297730ebc5dbc22111192d7e1c78146871701541c54b09863e2d7a292c3b50a4909e61db8b0884ef09e422d82768f63009c54a47438e861ec25dac4cd06dd2ece14c80d5062528961338a2497630f341f149fb93d626b405e89fa975f055c0b7427d8086012413e49818fce260210dc35b04360b4a5d6c413080a06921c6c38d082d2eae08381e2975310e41cb4ba783821a125d2c29f15512c261ae812f061d046608c815690af03ec07b807d0f892116584884510ad09860328261000126861ae8ba2854310ec15044a98952262240bc2f9102d235633b82570ce1234646889a111aa264a5d1c3af061d1f2e0e087ca95cf2b9c07b4ba183a6296a5cfc0fd0165136600a84d88e4b073439247ef8f1e07043f74995973627944ca80c113b52e760bb81709737268c4ce80c713e5268e05d80bd1345237e0d988de9573006400a8aa9157201945ccc26500012e5e0d381a3020602ca5cac40d08b928a65148aa9169128a607f8b48937b28a403689bc92df25bc13047c988721f9c20b41d983861ab206bc1d901ad1d7e3af81c10f912e4e0d38087082d1e7e3ad814f0f3d260621d89808fcf060c3f3472583821c923f3c18500351a660e087e683b307640ed8698954f2a9c0004a59883e2962238c41f08e1211619588449723040c0f1461f8c3e1fca5c7ca67171b10d40d74b8b8876) (ReplayFast.packedGroup 6 0x68c0d082db0b6d0b6620f8b0c859f104416c8ba8845f28c413440a3952e13ac2588a57083e1384216832b03a60eec4fa8395045e0c5405182ce89f3084c00d43d187a20e8c355843f16ad0b2e14c8439106e0cb420982ca896b0c8420a87e7044613e2165c41f08722ea41c9822f07760b2c25a88e88b7b170442482f10b79170617c82ed0b5916ce04b8a3087a310fc37c83d10b8210ec285823d083e213418c8b190f6216cc10980ad00361fec576484d8dc6156c42689750d99213621f86f90b8208f41e883010a1617642ad831d109a1b3458c85270f62084c50f8aed14dd213620f86e3087e270a2e0c5c1163920de19682990346069c0e980a30599170649a884d08460f4418e85c10f2a2d7c49c88369387284c3db49358db6108c1e8855b16c2295436684eb060e295c4e18325126a1bd25b0c43f0ab61edc50986e287a30f443744aed82862ea21e8c3d115da1e525afca1310b10d061958869094e0d025abc1c10f6d1ad635281bf0d69144604b851087a31b8c2ad82f9083e0ca423883d114f52d4603d80ea969710e41c98ba9168b08ec1e549a393462e5a59fc1df00cd2cae19582ed08e12c7621f87b70a97073c2ec42fb85f6152a53cc1f103ce041c44a4a2580aa0c8c07b446b814a11aa4a8c3bf12a10c5e191831687b30bb41ec4a23853629e2510ca21144a288a585c1b303e92c0e0be816a92f304744bc40b1816203d24c0c0ff01e914462888980854314441504a318a2228c2098c5110261169628885a4943f144450f44df8a22137a417c511105d1fee28887fa94f314445b047c98a221f2227bc51109ed146e288851a87ef14441fb4a6f8a222e223f3c5110fcd14862888520891314442444a538a2229ba033c51100cd006e288801a89a7144452943d9864e29e20fbc1f707b10fbe1f8863486d7083429c83ed07de134c1b5451f89e6147c0f9483d85ee20f218bc055071603e412a831695e70ee402a816e92a311b44a883da88d3095c234483d95e620f2541c1431505145603d80b28a2314542884afb80ee0f62232c2ed08c92be606080bb10cd2bde175882695eb016c0794ac9876e12ca560c2e9104d17c62f881cf0e2d18ee196832901aa18ea480c3b5044e0c7c4804ab386420b021d3c3a707b113f62028407061213f208bc35d022e0c3a2b0c5610cf11906320832d0c751e2622b83e28bcb2c742f287888e3f077c0f8464983821c7a31fc649065a18fa54ac25715e92a26183831905812606529826885430a844c0459580921652473c42311cd2a1e1108138901b20340e3877c95030ba417986d889cb01ec56c80b2884310842724a7d838a0704303478385d22de22f2c32d0f050e9e13383a68a93073c0e685e4812b14642a480950af9040e08181f102f1039607280f282630edc09882790a4127d620484130725038608080e0931f0a3c1ef486d85e62a3a305c2fd0139030e061898e826304c4169408b815a022a098c4f702620b222d2c279156515062d285410add169604780910e95152e14d860a8757152c1d58091011e1dfa2a5c5a50a9602542bf416982fa05a242ec9e711ba27d241fc41310d9205e17b88168b07217417a883e8a83160c30c80930a81160e04a808f0b0525260db886c8c472524071c1c1039e188a044c08901c529b6530874d038a17ea530c1cf0382186a216c4270859293e1838b7482bf057c0bd423f886e08fa10bc31f042d29360bb8bc48a5b0bf4296482587662e723d8c29b10490e5e201840b078e0e5c14483ca807300e43d849a3830a2e4a421c427108502fe05f89a294970c6c5954a3383062c2a518c031152928be0b088a092230ebc1e2823b1221287e04c80970ff528461da821f04e914e610682f30a7127fe149841116960ab24bdc97b088d233619588cc93f70ecc25949f1913a101c55144df876a089c10d88e308220d743828a81151110c60a3881f06ba0c3a0c0c0a5030107ee21888af09be0e620edc25303f609420c0c1db030211aa4ecc3590dfa0e424ebc14302511f963f2844286270a5c5478313011a2cfa4e2c31912710b7611e843705360b724e1c31d0691218e5338b8d09252186172847090bf217c43083c310c5217e1df83c110bd26ce50f89ff018226ca4dfc43705c1266e10f88e293270d64581497185c201ec24f486d90da069a473c2ed16b121560e086aa9097070435241d983b219a241ac307013d0ae615c824e87c30f8422e482f882606140c1852111c518c62cc8363150e18c23d7c21f13890ea61df83a88a07109c2168b670f5e140c05d88e687e70a3c1ec436d899a12341f9836c90570ecc4b84635841a0daa2dfc229120d0d7e1ac8b44847f0d7c11f45af847a22ba2cec3b307d5166600b800b0135146628c80910126181228cc635011e1df2024c8350b320bdc17c882a807b012401e8ac08a0b141428c4599906a212c41a82f5105d165e5aa88548b2b16542df85a505ce16ba065c101155103164fd80c513b2032c4cd40c5818a02fc4c945958b2a2d5c2ce459585e616622c9c5930b2a0bcc2cb4959880e10540d24201807a0802494c3b705852486202840709f9247e0e0877691fb074c52c45cd87f217323a8c1c30ea122ae083833890df0ee443748a9882610140d148a1805a016c5308ac89113208c13b4201822e0802436c121028d)) (q (ReplayFast.packedGroup 6 0x2dda051c6b3038e19e203dc0a3087e022403d83af0592088418680df97620f8c1448b7680f70e7c1d783d1040100e60518089075e10fc00e8221177a086c5998411081610141ae803900f60af4172814701be06dc45481d3156e296206fc01d011208845de8411075e10fc051821b1666102c202803900f60af429682e501be14bc27484d9016601945d840398a1620bc20d82cf12910076051843f01120ebc1ad84b5003a0c345bb82350bc90076285882f075e10ec00e81b7034e02b4098817907d5007611c8b7708760ebc41583e309b22ab40018285059e00741688038896b02241d7843f05920e7c112821514d20f4418685e504a10f46032850b0472294c4be40398836142c08e80390a42093a1cfc3af0a160b244d0852086b702240518200862b0c5436582f90aa50c561798b5c859f142c41783af07a2069c0f6858484030ebc5d841a3820e2d32075c8270c2a03963b081bf0e99037e415850b105e0ebc20d82d316661044205840506ba0e7c58881a3095a0f8c144824e814702241d7888d08722cd400183591772142c417841b087e028c07281b701b21efc16789a3061a1654100807f010e0ccc06280de81cb0ebc4468215044a244459a8bb90a1620bc20d82db03be2e640f984e9114204cc26c87c5022e039418a40a381120ebc4468b3500062ee4285882f087e027405181b701b20b3c1868595096a0ccc06fc5a71489028e04483af111a08944888b3508722ee421f835b0a1620bc16d81df105604cc05181170b5e1652051c911075e223410a8b990f7e13445dc809d044a2cd421c8133022e22bc18a824301be03ac21c88af047a2ee454b84ed0bfe129c05189ff0c5d007600e858489bf1f2c3b0435b933610142058411043e1ebc4e5850b105e106c31b894909be0d6c129824b157622221adc35b0619137e1d7850b1202137c03d435b93360d6c202840b0822106c05682d7007225a231bc99b080a102c20887af13960ebc20d882b07c62ec4588828912d117962f183e280f701ec04d803109c916de0e785da87d310ec14d819c87a3142c1e888e3006a1f9c1f481aa87a3104c1e8452f83a607b45578a58873f104c1cf44e58a160b24187822b09ed12d64d689eb018e28620d1c14703450fa61d7843087a3207c0d5439f880a069e21881a6859f0d6421c841b0a161efc5c58201059e2dba13dc3af08aa09942c28adf04f50e361098a6e81130e3404483918d6a0e7c4b541378032002c09b438d86760f421c4c84710a10e1e17e823916ed08de0e6823681130f44044833b90560ce611b81c1057f073432c42378cda070c32b419f85f20bb42aa400f88720694054800e833b107420b8455057d04fe11b82c0811310fc1e880890f620eec0db841d0a16067c0e9813f0672050c0ce833b09a620dc550433b878a142c19d838d02f2036455d800315c50ce609f850b07a210fc3d883c5033e06dc256892e827f142c1e88439011210fc09f87b1078a067c0db82370c5212b41c481a6833f142c1e88089087e04fc3d889c5072218a40a183bb033e134c19c8aa0833f0f4421c8089087e04fc3d883c5138a0e440db8629070e0eec0cf81a5081e0fa419cc2e506721ac21f4c41d0a16092c55082130f91067e20e819f071a11544e480d909ca09a21c8c43f011206dc21c850b034616dc11b8389896a17d216dc50b00cd0b0620e84d30f9108fe1118253004a0b0209fc29b05fa06dc563813f138a0b6a09fc29b05fa2b1c11e89bf047e04fa19dc8b507d10ce623885e503ff0cb4195869883232a0436382ed0d9504260df874a81130f440ff8089087e0ce41c48595061a04240c88a41032214ba084c089087e0e2408488ab08720cea1c4c33902120c9411e8389082a067c31b89bf077621821c4c23d0212022421c838907221f3c21c843f036e240c0d247cf8a1602bc033438982120ce41c482e50f9e0c9421c843f036e14040d243398212022421f887711560ce40828b7090ef10e421f823d175216dc5b787cf847a142c05682d515421fea358c6b114b2075c34f438987122dda084c089087e042418681b70b2a2904297c07514310b2e53589950b4d0a963e7867e82130f4408481ff878a21da084c23d087207fc0848415033e0b8a084c1ff02860b2c1c383bb087e06dc11e810905ca0a9416888fd0a5d23a655d816e854b142c15248b5957e0e34337c45707d5042611e850b158e0ffc2068108859708f428589df08220a96298806683ff08f42db8ba9139e0b9421f81b708720e540d183bb11f9042655082a081131bfc3d883bb059618a4044832510c22dda044c3d10f620b2c1e2850b112a07fc0cf819d0112042403341ff8f620b2c1c386ff0c5210fc0db83bb08720d2c22a8459082e07fc45a81a483ff021c152800b03fe25da165c43f036e1bfc474818505962eac0d08105163d0b2e1a687b10dfe10fc0db889507760b9416586150cdd0b2e49a82cb14b2075c3504935838e19d2474c43f036e0f443d883c50872142c0d184ad034d22d60e9884d869a20de1728a588f6321dc1e846ff847a0c045bb461b8c360cb430e433b836e0694082833a871f01e40bc42db85360e3c0db82da871f0e3c4df80af11690b6e48182da8b8302b404d423f828608fc14d850b015a006c58384e0827f0e544fa813e89c31bfc15f42db8872) (ReplayFast.packedGroup 6 0x58402d4271816a2f0c14f8912847f2e840f840ef85fa0b72071c0d706f608ac1bd867f01c6035c007843f0f6e272c1ac85c7047e074433986710cae05141db8675111a0ba41058ac10cee12ac12b839b096e03bc138423f88360c1c18c85291556248411f8bca86f7035c0e7837b0bbe0e842ed437b839e038c06b837b060e0c6411f83d1073e17621bdc37b039a073c06b800f07a217642e28145076e152a1e8c3a30bbd0e7e183841d0a520d64555892117950e463c1882d05ee16b2071c0d701c60e441cf822b177e0f121cfc4e507230e441d085b701c60e441cf89cb177e2edc22d8661039e073432e85ed051e15521cfc391039e0e8c2ec40e381ae038c1e880d7087e15241e885c70aba0f4433f8391001e074433c86710cae0a3c0a2839f0ce915761e884e48a93272c3db43dd8cf20bcc33943d181ae038c1e881cf07220e8c4e585d887a3035c07181cf07220e8c00783d10bb215240a2819087a3003c1c881cf039a1724212844509da13cc27a84a708da113c1ee83d1076e22342e881450416209c2e943d18cba17bc2f6828f07a21b821eec1cf07220e8c315864b051e0f722abc1cf158515560e781cd0bd217bc1cf85d68a97073c2e885d30bb6270429b452f801e1a5a290c78505e215f227dc1cf0c25038e11580e3074216da071c0d701c608aa272c0d707c310fc3db43dd884a111427a844f09e611b40e785d70c9e0d141e8c3bf00e60f721cfc3bf16350e4606b8622855b1cac1564315862a20421c4c423084a1ef21c1c31907a1051613c8145073d0c560e3878483cb0bf429541b184422cca06bc3391056079420e800f087e06c427d83210a5e035c0f0895707c228dc03b8a3483cb079419c84fb14ca0e0c1c842e390820e220f2c4fb0672003c21f850b105606c4290841b0262005c13182e300ca0794000890b09ca0c5456f80d7146e01ac4e84315801e01940f28b33062a035c51c8a37049201c44d5452187060ce41c8c82b07210b8e171838389f614841728b750705148619c852f077620ac290452f921a0ce2290c0d714b114063c882f30ef113ee19c882b0be913962ce833885c70ce41d98bb085bf0b7c12182e28983148447144b5912a2dd419282e5087e06cc28081f0891f208c127447185ee15721e2c3c50b8d10c619083d087d70fac0e181c10e0d0fae38d81cd0e650f4621b823d05fa0a6c4b8852681af003c06b438385ca0e0c0c843c583a20714384439f886e16ba11bc2370b8a073c32b4383847a2dda1adc3b909810cbe5b1808885b71d140e087b285a3107451142cf839e1722165c09d0bcd07e62f881f903a21812162c1d1039a17ca15ec09305ee11140ca84ed06d2129c46c42b38cc6073433d42a18a9619ea142c07d10b5069e0d3822a839318840e4427b805a00c407d41a7838e069a0fcc1cd0be1069638a81c30ea9050e0e681c10e4d00fe01f883305f2168a075c7710cfe095c3c6400f81d62714007411795d2155c57b86d681131c5c0e18758803b07043f1400f801e022400e822b00fe08bc17b8093083e111427684a7032a04ac0a181170591065622284ed094e123431381888287082c159407f8d9e0e84369401d8112045c142808906b210e4007850b003a169403f82e5018a08f415180ad05c1031606286c705e2154a062c2e905ee155203fc439050a022444680350836142c10a835900fe000c10589cb018a07e413182430002065445740c58f920a4c54b84ed094e0ab4043c6730107070434e401d911a00d41ac8133150600741e5407f8a1602244468215050a00d43f3843900060d64007841b04f6148404182e501b21f240a1807f010e03142a982e90aa9020e1428089111a00d4285800f04f614840018089111a022410a820b087203ac00781a508aa020c0fc41a58a161f9c04483590872106c3e4814300fe021c0d288d103a6154c2ab855515d20cb427d84a484f70d6413d414386b210e420d850b047a0a840a188ae810302045c3428581120d644f083388107020c1a5427b82862d2a115c67d07421a020d3c22b0d7103ae00780eb034d094622d82d2845f15741d0855e84570e8435b41a783420e844b541a380822dda0d0c8550d0103ae04480eb176e045e1db833881d702240d0822514d202240078359022e10fc1868251047603ac21c83cb072503ae044841b034208942858359042a003c08b8191087e0c340fc87c90286006c04380ea83430224007811706b210fc162830d0006094a08bc3590872142c11e88af0286045c29089d912f9045e5a782c481d70ccc1658a2700da26e2041c24313b100761ac8439022e2a0c14488ae801f007404483af09ae0ce420d850b0262001c534843f105606dc06c890b013a068c02c83e3002e003c11585e3049e082c0d382e508620eec2388a59152e074c27681a1094e020c1c1861b01d607042fc400f81120ebc00e83391056142c09883e3077620bc21f8b351222000c16d8219036e003c0e98107109908ae1d78301054602b42b1832f176108661808b3c8403001c11584e50436106c28582d30822102c202822e8347106c57e894503462a6c0bb8aa7091d068e4a2817715fa106c5828b35078a086413d848e80f70bf40d182de80732e7c5a8401d81120ebc20d850b007201ec00e8221177a086c208840b080a16cc38241a78bca)))) (q (q (q (ReplayFast.packedGroup 6 0x13cc23684ed097214443ce83c30382169c3c9455f8abe22522d1c41f0a0a00fc1e087e48a2314441ed801c8b2f1044205883e8acb0f04524455f864a23c22a3c2370a8e05dc03f860314e6188a2a3c23702330edc08c816a8a5f0c8404c80fa86af00040f680d885b7070415ec1cd0ac907e618e888e8287245c0a141ef8a8e19fa0d2c18313ad050e0a1832e81bf037c03f81a503de06c4527874305b607e40e087a50f5a23cc59641f98b5a07e20f7c1a50abe0af41db81ef00fe165c297839903820d5a2cbc1a500fe07bc2af874305b6111c27984f508da113c0fc81c10f4a01cc3d641f98e6e07e439f455f96fe20ac15ec3eb034b07bc19c82bd036206921e1c7ff0fda1fd41e189cc834b0edc0d281a0857b2dfc19c81ef076e0af40d2c07f084a110c279846d079e0e640d243c58dda0a3c36042bd90561b4c38086c30dca2c9c37741a592d62c542af4143834a07040e6872502861ca415e871c834b19fc1e28597057a06920f7c0df08360c742d185af00fe2dfc2e18b6303de21e22e1c67f03de1a022d1c3b70b4611722deca730cfd16de2d18ac88b670c8449482c5177516be26880de8b5b0c8433084be8b4f03ac4c4878c8b4b0edc20d8b7d0b47102c4f045978e16070c3a4456f8e22070c3a7456b85ca2dd22a3ca730ef913ee539878c89a30ebc20d8b7d08162e8a1e2c7510e2507e620f84410f8e2cb206fc1f9059e037c0fccb7f03f22ccc26888250789037e0fc80df16fe15ac0fc807f084a110427684a7166620ac105856e81bf0b9459a83af01bd07e62a384fb0ad6151c0fc89a50ef907e62a386810a8e073c32a860502fe01fc0fc83b70c8e0a5c47683990ca5151e2a385c9039e19aa2a3c597039e15ac2e88597084a073c2d186451426151a2d1c07f16fe07be21f83bf036607ba2cec3b70731165e33f807f084a110c279846d0af312ec1df8afa89f713ec3a2456f8aae073c0e685788a7f15bc0e2853e8b07171c2bdc1c50cd915e657485ea86af1cfc3a287370e8219fc1ab873c8ad7088445882368aaf155c56d4539823e2c0a26ec1570ae505a61778a9c808f011c0218168899300440098362877b0c345bb42dd8bc21b140278668823b0474264402d805a0b721abc3570779049e34e86a30a721a6a06ac0d5024d0ef61de8257051e13722b4c68f051e1a222afc6ab0d461aa435382bd0d3515765d084e883b7076c59245598cd207442f042f18ad215ac178872c833f067c36c82f10ab1155650a89f70182269a260c4f7098112c625880fa8a972bac07b41db96f6076a2a4c4ab04ae1d5a02bc27f0056015a126c24d04e914be3d387ac896300bc28d43918722213a24fc4b1093e265a28dc05b01f5144641d883884bb217c44b424b84ba092a272c5830b850846108824e89af26c450e80c113f911a623487028963217406380c113b9127e46e899e88f32064196881c8843053c21043a5935226ec1d289b4888b2d5422244698d8a095c373444590920cb42cb43f3947a28b41c08a4887df1f043fd87c8875b0fbc5e04073851e1b8403983de862f2a3c574808d062d05be023804302dd0ade1aa87e9056e143a1d0c7cd0ec509365e3824c86330c64330438984160234559437b841a11a21b5c1c70a9d0c5610e8532858b026404b84f6829b2abc0a64095812a14642d142bd877a0fca15bc12b041606d2156c0b917862bd214ec35706e909e6179836a845f070c1624081856e020210bc29d042d08b62298bae80471154011802501f508ae18f857884370ed413f420180c2146a058cbc3016106d657983ad0715069e3fe867e832b0ed4187419180a600cc13f4145806608b208bcad512a213ca071c437047a0a6c17e849e806f014401b40d782562d62062c2e5069e1652051c30d148d01fe06b82bd067209e41db80a301c608ac08b81450a5e109403f80c50abd0516115800f07421a4c21286cf045e031604982f7032a2d0c06241178a160884190821b0402144400d40c5822e14bc03f80c50abd045e00783a10d2608bc36780c5884a0bdc4b640a381ae003c19c82bd028a2efc21f80a3076e038c0628191111a082c08b8389036a007600e877c822f10fc00782bd01460ce40a283b701c603144e5888d04162efc04381a703821aa4351869b0d3e045c35041a78cea19fc33c86710cee045e12b8478818b293c0d9837a81470af406b800f014607241db81a709ae22340a2820b018a203429b8314818b003c20f80c5088a13b427584a70962045c34585530d8e210c36440a3801e0af406b81c9076e069c5df8145111a028c40683890b7a082c0daca9f0559028e15e800f087e06d40e480a313962efc0a28191061a12dc1478a40896f19c40e386ae88df0c745c184ca88630f4438681c30e950f460e68648857b035c15e84e501c610fc52786d30f6e157c5ba846f06021b7a15ec0d7057a14bc15e83d0862f082c18b42bd81ae10fc37c80d7087e038c3db84e50abe1bbc17c8a6309d612c415e86df150a12da15eca6309da129c212800f08621b4c15e850710b1139621f80d70f6e0e8c42544b7884a165c22284f5089e29ec03a834288e311c43e8876488e306fc2bd43d18746003c348439f877e10b2062c3a101ae031437f847100fd0dee18e89cb03ea0dec1cc835f0f76132c07b807d013d0dee42b827b05bb) (ReplayFast.packedGroup 6 0x19a045c185011503563c786070e321dcc3ad867f0f3e035219fc53310de082c12a84a882d319445488168825b199c096868082bb05640ea815d067e08c21edc67f025a19921b0c3610a99081e103826287870bf407a83ad8132088c38243a794fa1d6c0e78624845304942b94037845200da1c6c89b0cfd0d86096854e854f0cb45d941f78ea619fa045c2a30115069e03283cc81eb0e341fb40ed96fe028e03f81a70146087413381a70a66099c21f81f701da028c24381a681db0d8413381a7014603d420f832301da110427684cd054e2af444d889f041603dc58483899576123a07ac3231302087407a42a787122af207ac323054e03d213bc21d04ed0a9e5d289068147099c0d380a303cf1ee402a832301ee01f41dc8b8704fd028e0f38abd065e028c0e98b2281470a9c0f3832f157a0e9c05184ed15a9028e1b284cd0146143a1d3c447077e147a1c4ca73065d079e13381a7087e0c8c1d881b303e2079c4c08ad901b21174484806d11010cfe19f856086c310fc4a542a7896a099a0fbc1b314f1069e010812b04ce0a9c17281a703ee258c1f6844309da0db41c48bb483ef069c1538361075a07dc1d343ad854e15ac13341a7834e0082153c02102560d841e1844709da133428783ad03821f643f982a710050f4600c897287870eb41b2802104ce0c7413d813902560d7c22384ed06da023426580f502ce2ae4259843f04ce00841b2835f063a06cc42b816103e90eb601082f182560bc21d3c43f102e164a1b0c43f06ca237c1afc13500410d6621f83650f6d099e5bf807f04cd0d1e18d893884cf08dc56a84f304ce0ee430189510c46099c1dc814c868318143c6877d0f260bcc436882901d214ea188c32b0c71099e03f831104ce0d0421281a50256297c0e783550c590d060e7860c862319c4133c07f04ce073c0d281a78256107c0d342f194ba19fa133c41f034a04ac03f8ad514be13b41f88355099a123425c867f0c220dbc53881190416023431981e51512191431e864d08ca099c44342b186b22eba0d2c0210be905561968310829f08341584143828614fa076c2f1039a12fa053c361034900a627e8aa2804f29a40118abb004e0024116802508aa10340148269117a14f40aa891b1246002c229827f04c6249c451826b014e23ac076862d029e185a0dec2ef068101ee14d807a8337109c46640e781ce1502093c347145d02060cd81aa804301fc0108081024e08540d081bd054f2b54279846d044b2cb4569421583821a8a0fbcad509e611b427681190d9607dc56a84ed02321b420fbcb2d0da5049e0fb8a4f01022b542768021024e085408c81bc842b1b4453986d2824f0204010804703821fe453987f6810307dc19c83b302ee02044fd896f0002074c5578a5a810308540fb83390042020420f8126842b0084023884a824f070409341f7836200820f7c50f0fb106f656a84f308da1b0c2bc86c08233133408c41b1839e05ce0e085ca82d7070434d4143839e251a010c07f02862b5427684f3099a2ac4236817302d619fc44d850f004206f415381b10eda1dc432d83bf065207dc5b641b195aa13b4266889b15620d54279846d03621a020decad509da1334279846d037a19c20b5c1730672050c0b58ad509da12e4266831d042a07bc33f889b14e6082c17d84f10f0a0c9428484fa842b05cc2de877083df2b5427684cd0cfe14740f74173867205cc0a141d1955e2732040c177010207ca0dec51d037a2cb43bb414d82ee05320dec79304f21df20b5cad509e611b427684cd02e619fc1aa889b02d62ac431181b1877e0e9a0b9c17707662b54279814d0cfd05ae2fb81c50e91050e03f8339028605ac023876f0cfe29cc3ca83b302ee20944fd8abb0f1625bc12b81bc8287011c3b78ad509da129c3bc81430f2214043c584e305b2099c574414382d6011c0a185bd0f2905ae023860082af2cb433f4143863a1434274834b0912139a08cc20d0759037e106836e8147158417983d107b902060e9855e80b714f40e8890e808f011c2ce835e808f08541af85b702320204023805b00fe10fc1e3803f0a0a06dc2b2404782320d7c1db805b00fe011c494835d078605cc0ab404786be020421f805b023201fc06f841b044a011c4f080a309ed04661af805b0102037c20d843f1746122c0988405023206c42ca411980b60d7c24581311746020406f807f083610fc051c405028606dc05680a280b7085418e808101be10fc08c8221060e14a433088530132025c0db8411125205ac4ac805b0a9505ae2b8834882330f6c04080df083610fc1af83b709a224a4209840506ba14e40db8143023222a425d8b9682af055c0b544d1842a0d7c040843f07b60c7406f822510e6278427b89e1080a0edc20d81b7028614e445484bb8152078a1edc4d104290d7e04081c886b300ac26e4215810217d20d8c0ad028706dc2cb4119828e10ec2cb8b911151020606f854702320d6459d835f0732278422d8453042a08841ac841b10e61f24040851a8233151c08c822102860edc0b785b282870464110854711ee06c403f8a4f033e050a162c411058a1c1208cc54700fe0ce4415811902e616942d18547067220ac08c85a502e601fc1e1c44709e611b41e1411982320ce21e1c3c307b612ec0e087d7131e187a25dc4bb0cfd0f0e22384eb14ae)) (q (ReplayFast.packedGroup 6 0x271c5598a010996083413586c901d61402198c31313e60cbe036899c855b001c15643138602087c052830f95322e9c335428588320a1432f833886032b2c17dc67503821a7a0a7c63507e2053a17cc0b5000e0162142c403092505164f18253028a2e1c142830e85bb24c43e2419b85de066a16dc8d50cfd0af64ce89f9048a0e0450142ab853625c2154cb8f15450a46085822684c319fc03f850e845f138c04880930b8d087e2a781c10aa108662258376825f02442684085844204ba027c085009d04ce04487a081ff24fc22a8ab90266058457380ff15ca04e41898260837b109c0de407b85f601ea102c00f15a907e610a867882870a6c1e14101877e10b2075ca511509035606a83090551035607580d50b1503ae03f80eb177a102c1d784b3028503ae08080eb0a9d069e1d784428203050c0d3821d0a6604020d3c2ab05ca111c27684cd0a9e104c287858881ab0c1c06a85bb05ca0bf42d488f509d6295c5b985b083270af42a740d585ca01fc17e80d50b560a4424640d585ca107c03f844109d6295c1cf80d50b6904c6209850e82030b6c2a740eb8382161a06ac29108c901ae1df867e80bf2e840f9405d95e206ca027c193016900b6102805f0b0a035444a89c5069a0c2c016805d00d6013c16e89d2809f081402f858501aa22544e2834d061600b402e806b01d6081402f858501aa22544e2834d061600b40358301009d01ae03f8a4300ea2872016c06b008e01fc016847e80d702741d589e90a1604c4003805900d603aa06ac05f069a0c2c06a882b036d035602f834d061622544e2809d01aa04042ac404f8c7e1cbc0278478820301fc4f3807513dd0356117853c80bf017c1d78a5301aa041c2748b7e81ab2bfc10c82f9043e081419286f10202069c0fc8b651516035217cc07f043e0c94277421980be0cc41d78a5280bf017c1d783e309fa086417c43238ada07342bf421f87762bfa102c21f1396292c10287ae8627137429a42f980c20f32178c41b13250ba65e7891c85970d842ad427186460ee42784255847a10dc07182fd06f1089e177832b0f5107de19086608397220c49b412d9626089c34182c481d70eac16540d784e2271a044c08901ae1df4075812d077607dc174820b0a6e2d043c2412d80fe2b542758a5709da12e43ac878d01ae1df42778523139a2c5c19287450f261e140e58255104604b426d897d063a034c5a442e981d60edc44681f6839703ac1db841b08ea074c0008b7d025b181420f80d70efa1e344ba857c81d7072c075878501ae1df417488f509da129c0968793012a19420e5c0d70efa03ac3c282e90f2a23d427684a7154a1dc42118502825b03ac3c280d70efa0ba43ca88f509da129c5528771063615f443f8605112a0c94189878c81d70f8407587930f2a035c3be857d107a292c3b840eb81d601fc06b877d05e61e5422384ed1562133413c87710cfe0d54287889b0256082c0e581b50ae903ae06b877d05e60cf43ca80a3001e09e4223877109da13d425384b91562113c075812d041619fc1aa832f036a0d02096c0d70efa0bcc3ca80a3001e25ea075c0d70efa0bcc3ca80a3001e0bc206bc62301d61e5419080d70cc21e1206bc0d70f260cbc5958bbf03ed03ae09680d70f2603ac17c87850146003c010812b11ce19fa17cc0eb0146003c06b87930afa0be422384ed099a23dc105838c81d7035c3c9876501d61e142be810f05f20d6422384f5089e0d0c19288f701de082c267879881d71d9406b87930afa043c1ec878c81af035c29080eb0f2a0bec105841f063319fc03f87e881d70c6429080d7825a107c075879501da003c238802101ae19fa075ca9709da2ac4096867f01d62b143cc8bbf011104b6096862285db108c03f82ed04aa29fa096c07f15aa13b455884cd083e19fc28287950a1e0adc096450594ca0cba281cab1099a01fc33f82b701110c4e25384b910d20c4c28c448d877e2242102c003075e238c5a7820509190c5e14b831687830f045944501923e1f7a210c6f70dea1a9433184210de513f655d80030f5e011c5468a690f860b24458845b0cc2009403e83ab05ba179a1f9c4e514760fca1e0c3c1077e1bea27dc84501da0b8a272c4fb142d00fe01f84e489f701d451544f79192231c22e44f180aa1632271c5d10ce6023c2a944dd88160edc10f82d2862b0c5440044d18216090a25fc6f914910c560e0879a85cf0a8437b86e90db60b9c2618a57073e1bd2173c6f70dd21b6c19582e70d7a24f4177855a85cf1ba436d83150d9a0b9c19f86e28977151407683aa88ff290c03589d4885b0cac23f842c851700245e6427b85160d2a099c27b026511d603f8a5a88d3008423443f785320cb423a424385ea0fda0fdc88d048607ea209c12b00410206202841301022eb203ec0fb01ee01f45e444b5806a00bc5d744b1864212c455944a9972a09a224dc84501460b8a246c5e5049d0bb61768a9289170b9c19582950a05032611e843712e1030e24d80b4817f26542b380c3017e03244cc40c38ace030c4c8448985d60bbc36544458d1e029436c4037813200da0edc30703b510461ea8444822b1be408a412f825e1044429444384420b14169442586122a62188c33310be21144de42c386520c42097c3b706ba04bc1614411882215dc26943f78a762a44547404b8096) (ReplayFast.packedGroup 6 0x1542654061861600a2029c10f0a75012e0e68035838619b2018c8c5117e0f54465402f800a00bc077838301c609540558387066d00be0178035000a2dfc02580a3074d00be01789fb006a00145bf804b014600c4110885f078e06cc25f404b96fe20ac018822105fa0a6c02584bd0541012e1e38b7f006a00c4110802f090e001420e82bb009606cc37c8a4910be1254010404b96fe00d40028b0a806b0bf40028029048100c60f282fd15c2094a017c2fd000a121c22a8b19161e00040f08acb159a100c14d840f0816067455580c905560f3412284e70229001614d843b005e01ec002848705fa00c4109804b081606741318001087600d416f82e1050e041c040847a806b00d421d80ad14d2035a025c005083a00bc03d803108760a6c4bc40319632079447b84550062229431882fd05361704026400580f600bc21d829b083a001402580110086132411684168097001404588f704260a6c1d68061012e012c029843b083a006c04d811f024206dc22988e901b1026e0258053005e10ec5b7804b00a600bc057843b03c62e12045c06105fa0a6c045828d09c202fa045c061090e10ec14d841d08b61154065406185fa121c03d802f08760a6c20e8527019e07941f484bd08b61154111808b02de0b44068404b85fa121c03d802f08760a6c20e8005009622940308527019e12f422d80d080c30a6c21d804b000a01ec01788a5099218c40a1812305fa01840d582e10ac6077c11c808196ea0cda030c41d009610ec243802f040e0a6c002807b114a13243188143024a29340918053015e018411c806680c3121c01080e080970bf4243802f08760a6c229840b08aa05bc0ce828d09c22c3c05f8001012e077c0258b4d08ee035a002c2fd090e00bc21d829b009a03bc05680050816067414184770101001617e829b009a02b4243802f087610743e08a3301d600140a183ef09c2116c065400585fa0a6c02680af015a03bc002806101362dac19b40eb8a4e079422d822302de006a070c3c7062a0fcc1be8469036d035e04081fd08c1032e06582b0810303640cb800080f700bc06b88a505360bc421d841d0a5a088447b80e1094601ec04040e1844223dc2968487005e035c452835d076e0ac206bc4550cc102fe05f809a81a30d8c08e80cb801208a2029c2ff0876124a017c053005e06140c182fd03ca23dc070809a80a700bc0c2818301960c7c1dc827d00a623e400d809b04060e2a065c02f030a060c14d805311f2026c0658a2480670f445d7402f805e060c0c284f90442060c0c2802f0352026c06b8526805f060c0298033006a00bc25a80e108b60bfc07d80d080a70a6c1dc80530b7e00c45d740e18536138422d8321096a14ac1b882b081af116c09c816e819706140658531155103460d283a6819f084c0f2408b817e022c21d82a3015a038416f40bf800e005405f8a87013902fe305809d043a069456583a68173024c10f40b795de07d2047c8c11186117202fc1810e0d013e5a3804f082d016604e8039957601f2014c301043e017c02c803905de00a41a385fe8053023c33b808f00be171c54c866b00b20c041b9867d005219ec1a98299019e0cb4453866c811f2a64180805906e6033c014805f011e073c0bf85d90bb6173c2ea85dd06a6095c1fb408f80be2a6416740398072034402c808f00be16641458301058e2a645e1821f06e6052405c866b0cfa02944fc80eb05b6098c503408f86b6103444e4039816e016402f8301058e2a640478b47090a00e2047c30100b2087c05b830f014a2a6416389db011e27cc05f810b01e22aec06b867881d70e041bf8a030bc6283a068c05f046d02de02f80b582e6171a02cc05f043e0c0454c8059016a17242e385d71642174205ac0590602087c244805f045e02740e7821f0cf2042c4f24059843e017c117809d06020b1c54c80b7110a02e433585c7014a21944ed832500b202d205cc05f036100e618082c7153202d417c803880b300e41a480070636016205bc21f00be0c04175888480bf087c180805f016e2dd424440b78602087c02f82ef03f20c841a7405f80be00a402f8233043e0c0454c80b90cd619f4052814b0926101405b8a0d01a227e44ed838106fe278c5018a0f051211f2068ca0d13e602345cd80c715760af412880fa816f0c041638a99016a02dc00b8065034502e60418a99060202e410f40cf885610bc34940b9838202e405286848173024c49b84af08be033c03680d080bf0a1402f816b0ce1017e189828506020b1c54c805f0172238407980eb13f6026425840eb81e6017c07582850626087c54c8301058e02e4249840501ea00c45e4802b028903d605f8abb0f86271c500826b04962812079c05f01d62a6418082c7050a02e410f80f301ea2e1c3e180be81eb0c4c54c8301058e0a1405c88e10466052c0d489fb026a124c204840501ea2ad409440f380be03ac54c8301058e0a1405c80f31266096a079c21f013e29a405f40eb850a06a400a8007002e29bc06d8a6904a502e605a855d0559017e142821f06020b1c54c81a101d62d1c05c8bc3016a02dc05880c300be12f4079801700ca0c7406d815f04be0f2c510832f136e0e941e2432f818e01c44f640eb862627cc075867b065e087c3e18ae11566276c04986cc81d70c3c189821f06020cc455d87c315c2))) (q (q (ReplayFast.packedGroup 6 0x203a024c03f007a01144098763009216e43af404985de128425384c5021a0d0a022c8db007900fe0e38a76807b00f405f803d037e0e8201ec0ad007a01140e0803e808b00ec3f7403f8fde01fc01e8a730fd500f6415878d03821fb201dc67f00fe29ca018c00b14d100561db81fb0051003600681c10bf9003630e81cf0e9d002603b810d0689001e00682e50012005400384590836106420e845707fe00c402c83e700760b1c02680450df213da01dc459083a003420c80c48063116400a841d00b20024003845707ca003420d841900621be44c5895512fe13dc1ea8095007e2dac1c8403188b2005420e805915760024003845707ca003420d83fd07f2106459b8393173e0e44061800301f200c40cc891d02e2016a006c009000e115c1f2800d00122614003895313060f4c0d0400d8076002456e800708ae0f94006403b848e0052004c0150006002400a800708b2106c20c84570076092455d817104fe2f3c1368080807700ec01e8045058e02340048419083a0eac2ca80151576132a01ec009002a001c20d841908ae24ac5e78abb02e100ee00a8459083a016422b8007007a05c4004841b08320172004c3bb00760c9427780090832030201dc03b083a005422c8038807b2aec00a403b807600f40038049117e01dc46240498836106420e809b0fe214042a18678807b11641a54009800e25344b0866f0012256a01dc41d0139005600a80070cdd00560038015129e01c443e4015834201bc44583d71125003620c841b0df20032004c3d70341001e107803b000e01fc4b04007802a00ec20c81b3001e245407780090166001c534806d1125005620e803b0832002422c845700ea00540d9800f122a00f404e84f701de03f408288fb130e03a41a580ce807b10640d9800f122a116420e803d169203f4077403d883206cc007891500ea106c068893101ba02a4512892d11ca0334165401592c207c40078107002a225401e403b8076106410f8459083610740248079026a02f45e7804b10ea2aec02c807d075622ea025c8ff083206cc22c841d018e023c45d80fd015202aa024c03b0092106c20c87b70382027a024c419043e116420e8457122a258406681b311ca03f40548b49013a0eac27b403b8832106c01d8bcf00f2019c02486f90095012600484590832107411d8add04f60ef201dc419043e002422c841d00760b941a78048807703c403c8419043e002422c841b07f6107422b806701e6049c49880030f8a215c059803b075602ba079c00908b2106c20c841d125a24ac37c830d047609ec56e40f18832002422c841b083a04d40bd8067018a1e2413d830d1255030600781b2813f1064356403d83e2041c01e895e81031064362403d8836106424d4009807a0204004408f8836107406380c111660b74469403d813e00f40cc808f122a03be472821f019b116422b80c10176224c57084f6811f027c01e819908361064007821f011e01e409a8bcf11fe234c06080bb10ea2b8445d408f8832027c20d800f17021eda01ec009013e2dfc22c841b07fa106420e845712c2003c05e80790f6e1b5411e8b37043e024c047809d13c61c7c01e886f00b20ae205ec41b083204d417440af90ce030445b409f80120ff404f849d1661027e04f8065083206cc10f88811212116422b80c70182023c08888d6813f2dfc10784190366087c44081f1121212b406088d6802b116420d8419083a115c04e801481030ff45984075871e05f201dc41b08321074472809b11650026004841b08321be401d8009009710641e3885f131500ee004807f001b0f1c1e0898a8013142c006800900761604100804b120900ee20e800d08ee01e422c841b083204d401d824915762d6c0bc835f179e03ec496809b117500ee004803a80bb2f3c45d4009801a116420d8419083a115c0048ad91576023c03e809b12c1002603c807502f200241fc84010832017203ac419015e06cc08140158976023a006c00d0029012e1448788802b106403c8459083604d44c68831036e0b2c41089090182033408788d712ba158416a834a801b106420d8079026a00241fc8401001a005418a8081179e21d448c891d03da23fc0d580cd12560b5c4928075070225fa00ac079001a106c09a800f125a01e4006841d002a06ec3394015801e062c004893b00f2106c16582f703d2005452c81130906012c24b81dd0cad00561dd8788801b106420d8135036624745e780a30565002603c800d103e106c20e814b028e002400a809f017a21d444082cb033221ac57c8870817b01e405e800f01dd02f603c841b08322f3c040891d1176031c05e8199119d03be20d8961125a066424f82ca81d70bd419f40e3812205a2070c1f90d6a003c40d8279096d035e3ea81c10ed1034649880208193032419c40cf85861902065c02910c503264158b7e815b02b42b740bf94ea1d3a056c1c1039a1c8a055cb490139026e1d5800f097501a6415825910f600a446d8433080a0b9403481f103a602ac228800313c2068410f82e7073a026a055c0290616236c12c8433047e07c40e9806900520b9443d882b0156026c10f40ab829613941bf821f078e26ca04dc6930dba1bac052846b06560fd41664069943a026c55d806913a9026e46d8259086608fc26b821e81170a3c080408186460dac415859080f7) (ReplayFast.packedGroup 6 0x68403f8ad509e611b400782250ce10086002867a803b001433d800f067a0f7400e86710042068414782d900190086007833d07ba007e54b84eb14ae2dfc01e8338803b15ec24085c6803302d40e7857a801f2dfc002800f0cf619e4016803b0341003e5bf81c1067206c400d86a2800b03b4007820509da13340128005003a0692002c0ed040a13b4266800f00320ce41908045000a09841b6808d0042059c07d4005803e1054095840d080e009401580ed001e0034002843f00460a9412b81b7147d011600f840d09660062010c01f00320a6c19080ed040a13b425c84cd001e0034149850f06de0984105836d038e0234544802309be205419385a0803f03b45bf820509da13340078019004a0084095836f0416007c3828261011a0db200fc00f040a13b4266802500420076095850f0c05001600e80a3040a13b4266800507460094010812b0a1e0112002c0190672001400f800313f5007e012801f0fb50016133800f004a0694095820509da133428787d9001a099c10284ed0972006419c8005004a07043b582a70bed006600c80ec803b009425b4019804a007400c84b7040a13b4266800f0c6a0fb40234019803a081427684a7099a003c00c814f041a18d406f83ed030e0c6200cc02500420094007820509da133400c812b03dd008e01280208033007400c820509d6295c2768ab1004a008c20f8047009206fc404860903720ea2024c1bf100d011e10284ed001e083408c831880472b4410284ed099a003c0128130803b007401280d6803b008c00c820509e611b400783391036007400d850102ae0814279846d001e006400e83390046206c00d850103822cb43f04023801e009410284ed099a0694095850f12ca098200cc00f040a13b4266801902560cec012802301be003c10284ed099a143c13081c7100d008e19d800f040a13b426680190256143c3bd4019867200940d2833b087e011c00c81b701b2008c5344047804a0cec1b280e0808b2b443ec402581da08142768ab1001e0ce402280250382133420f82b70d5101160d8802581da0814279800f06720ee433f8025029a03b433f8339001e0ee408b8088804b03b410284ed099a09840958ab10cfe0ce41aa800f1136082c0da85f4803f070404440038006007c55d8b38803f11542298baf157203da001c003003e11540b080ff01ed006e00d8a65063a14d441583b700c200941cc804704b9009600d850d010a0c7429a885715760584025401b863a006c55d846f09960d3c0128834803701240f98895063a0184025801b0dfa07d42868045009a01840fa823b072a02dc0d9404596d6225402481f3008a0c740ed804f050e093c06d8a28809f01240f9850d167e01240308b0a809b2cfc0d9404b83e6056c0c64049808a012444a828306ad01265ba831d0096059407b800d01a6058c030804505ca0c1c01087970daa1c0c54a86c480870c1401440418652003201bc3b90636012a019c009131d001e003804e8057001c103401b800e23ba00cc0071215005e003865e8027001c5be401181ce186404985f2801727c4243800d00220d1c00b80130015005e00883a680170044005802b074d0046527812d063e004400580fb00aa005a008c01b000e121c00c80110016087418f89cb076a0b14292843d0366000c08d80d9082e0ad4126401b890e002c27d8333001606cc04c8a69135e01b450d4019843a00dc18f801904fa086c04c80970036002c019801680330ee41da8018806f002c02a8037076a005a01bc00b090e0ccc2598037108a03b409682e2806f2aec118402b81da0a8200cc00b002f076407682b2802707e41768a6c8017002c1dc822b043a0c7c1c4806280170c7c243834700b6002c1d88b09104625a409a80668017001c005805b00560d1c10e831f090e004c34189cb076a28441268017095213640bd82b50b9a001c51881d5128204f4208818c802f0ed4341821d063e06542cf82c500ad004e02d821d091e002c02d821d063e09d413b84530026005c0218135046e01442698ab5014d005e0038439043a010c18f89071466012401b82368027087418f800b00b601640158347090e094c12780d50082019402686f9039204d418885550342108453983da8017016c005805d046a0842005c00b002e004c00c805b068e0c7c24383b1098204dc033c0070666057422e405d8026072459f817b03e5016e55d8a690a5e08da02cc425039100ae02c8ae1000e016410e848704a6093c15a8823051218a45848277072e010c015838507921fec519813e80b3001c10e831f090e09a410b8407081a10545a98b0904ee2aec1278b450bc500de01b8a1f0581013628a80b3053e09a2025c00708b901260038b0102750116003831d077201ec32f8055144a064455c8139175d00f60bb83b303a2003601e8a8d001900fe14a8219126d003601e800d0616299c006803d061600a45b481ae801b011400687810cf2153c39e81810e9d0036022800d03821eaa006c03d001a00a418486d703fe10a401e802905ca00fc28085b1014a072a01fc03f1642087a01fc59b03021f72006c045066600fc01e800d101e204c3b187b50656163c17780a5115a206c19083090162282a022c03f007a011446d858e808b00fc024804b008a0cac409404b807e012c01e4049807e00f4024804b91b6)) (q (ReplayFast.packedGroup 6 0x89c33f40038006001c0058009000a19e43be82f5002600443c2400b800e002400286790016021c04882f5002600442fd400b800e0024002800f001619e40068087004a004e45c80bb0c1d003600e810f03d6126422780530019003e0028011000e19e400981e7001d004e0cd8674801f001c147801b0ed61da408786428017007c0148032800b001400583ea800b0014007800b0e75003e003800f00161ce2007c67f084e003c23180310ea5003e175800f00161d140108736801f13fc00c84b9094e0c5c0064009804e002400786790056043c00a8013005e131c00b402f800e0422015c027001200bc0158007010e003c33c8013000200d6035848a80670b94015402f800e002401380230efa003c33c810f04860032013c027005b002c00f4027800e08540e3808700220004195810d0d0d00960088000801300a400f40038012062c001401b8036009200fc00300110076019865680370a3c0114009801200bc0168013004e00d40fc80370002021c00e801f0a9e060400d401f803a22b410f401d803e070400e4037805e00d40fc802d004e004c172821f021e0d0c26284a7006e19ac34689370d1500de01682e5043e043c1a184c314ae250a01ac02f03f200b4009832b05f500be017802c806705d40d0400586060012018cb65000900be1858004805b299c002402b89260012014c4350009009e18480048003000426f402580021d72011c0010ec9007e0008734803b00043d1401b80021d1a00bc00101c9004e182800480232a34002400f84120012005cb69000900260508004800f001400083090551000e0d78001802e00040d081c110560afa000c0130002020c00b4001802e02e400b81cf003e087c0008005002e001c00780090006003400585dd0a0e0a5c2ed829d0949000e00283b7002e000c0068507052e002c25284af00221afa007c005076e00a4172800f0036003414b8a8f0016129425786eb0023119c011400f80220072004c007051e00341db80170a0e0a5c25584a5095e0e6c2338a71004604ac164859d041609bc37d4007800a00740d680170b92006c001800d00161a3c34486950a0e15243494001800a087c00f801d035a003c000801b000600242b480050006005c01482e5055e129c2628007008600941478b210d75009600d80170db200fc1aa86ec8013001400f80010036000c00b821f00520b9400782af094e131400384ab08da00240028043043e003c00e81ad004a1a340de868e804b001400b802905ca0abc2578467004a05fc538836710150096002801d035a005c1b4820d14e21a22004c005008600740d6802905ca27bc1ef8bc3141200242224007800a000c00d802905ca1ba435e8041127900060028017039e00740d6800102fe1722000c005002e00a4172821f001e0abc25784670312010c002801d0026027400b81cf005200040d68449004a1724150803f014a0d9c1a8800713b9009653080168047005c5388acf06e9007e0028061000a005c0e080430326005c0e086a3000a005c0e681c1003a06b400f871b1642005a00fc01f002d007600288db000a0964219801700d2007400fc1c1039a1c8200ec00500d2004c218800500d2005c10f801f07d5005e00b86710192001433f801d00c219e401482e50116001433f801d0a9e00a417288db0e8a11cc006401d803a19d200bc0050046000c01a801700c21c2433c854f11b6017a00bc023000600743a681c30e1d000e001801680470014011801300c2259c57e86790a9e0eec2ab801d004a122c2fd4023800a007400980610cf2153c01187850efa038c30240238046171c00280610cf2153c012c01d01c619d2011c0050a9e004c00e87750bf2018433c82910cfd007602180048023001401484490412175a000c005002600a4006830b00860ccc00e809d000208c40a081510c760042000c005003a24fc201825908aa114c009809d0052102c46d824915760b4c13f889900022b5c0b6890f004d0006000803104c5007622a80130072001422a88db008602c4006802906160ccc009823102a600740ac80bb02a2278c0118001113e0cd2011c45504ca098c032828104e62b9a009c0130009007e21780a502fe2cbc2488731031d007619683290b5100560658005808a008c00240118022087a009c3090051002e46d8014800b00140158132800b002c019800d079e004c002802d004a007c00e87b706f5002e006803d000600dc33c800b004a03ac10f402d80660f3c0098005003e00741aa802f007605540064021889a0032009c047001a0edc09980210cf200f40018012805720ac01681bf0055008600f84d50066008453280488043001426a8033079e00ac0e280210f6e09c2024c021003e0124012812f043d012626a800b0065011e023882b0089008e0e08022800b00143cb4047800a1f4a022c00503b100f600283a6807700143c34033800a1dca016c0050ecd00ae002875a804b00143bf4023800a1ab2010c0050c0d007e0028ad1100900760358132801f0a5c0064005800a0074425801d036212040078021003a007c1798082803f003c011801f0341008e03f800f003a111c27984f508da113c0e080730d35008600e800f067a12040fb807f043e067c22384f309ea11b422781c10a2e1a6c0d380330341007600e800b004200742898583034e) (q (ReplayFast.packedGroup 1 0x87c00380010012024c04340018022001c0438003005a19e40008005006a008a002c003000200b433c810f0006075c0028758800300040eb874c800b) (ReplayFast.packedGroup 0 0x192))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17826 : (runProg 6 (evenMask 217) (s17826,get4 s17826 0) p17826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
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
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h3 h8 h15 h20 h28 h30 h63 h64 h76 h80 h84 h87 h90 h93 h100 h104 h109 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s17826 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5579 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z1695 65),Z7268,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2953 121),(R Z4946 u90 90)⟩,⟨⟨(R u65 Z422 65),(R Z5990 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z2016 71),Z3501,(R (R (R Z5085 u20 20) u84 84) u90 90)⟩,⟨⟨(R u71 Z746 71),(R Z6296 u80 80),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u100 Z2273 100),Z3883,(R (R (R Z5187 u20 20) u84 84) u117 117)⟩,⟨⟨(R u57 Z1248 57),(R Z6688 u104 104),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2623,(R (R Z4813 u76 76) u93 93),(R (R Z5382 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5740,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u100 Z1752 100),(R Z7464 u80 80),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u57 Z3020 57),(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z6046,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R u121 Z2123 121),Z3665,(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109)⟩,⟨⟨(R u65 Z851 65),Z6370,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u126 Z2393 126),(R (R Z4260 u90 90) u93 93),(R Z5226 u93 93)⟩,⟨⟨Z1388,(R (R Z6783 u28 28) u80 80),Z1388,Z1388⟩,Z2671,(R Z4863 u76 76),(R Z5415 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5790 u109 109),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1817,(R (R Z7759 u28 28) u104 104),Z1817,Z1817⟩,(R (R Z3092 u58 58) u64 64),(R Z5029 u109 109)⟩,⟨⟨Z551,(R Z6130 u28 28),Z551,Z551⟩,Z2186,Z3756,(R (R (R Z5144 u20 20) u84 84) u117 117)⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z6460,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,(R (R Z2475 u46 46) u64 64),(R (R Z4737 u76 76) u93 93),(R Z5322 u90 90)⟩,⟨⟨(R u62 (R u30 Z1507 30) 62),(R Z6891 u28 28),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R u63 Z2830 63),(R Z4891 u76 76),(R Z5483 u109 109)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5866,(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R Z1921 u109 109) u117 117),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z6220,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,Z2239,Z3830,(R (R Z5163 u20 20) u84 84)⟩,⟨⟨Z1114,(R (R Z6562 u28 28) u116 116),Z1114,Z1114⟩,(R u121 Z2548 121),(R (R (R Z4766 u20 20) u76 76) u84 84),(R Z5343 u90 90)⟩,⟨⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z7064,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,Z2908,(R (R Z4919 u20 20) u84 84),(R (R Z5547 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5605,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z1704 65),(R (R Z7285 u104 104) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2957 121),(R Z4952 u93 93)⟩,⟨⟨(R u65 Z430 65),Z6008,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z2022 71),Z3521,(R (R Z5091 u20 20) u84 84)⟩,⟨⟨(R Z754 u80 80),(R (R Z6310 u28 28) u80 80),(R Z754 u80 80),(R Z754 u80 80)⟩,(R u100 Z2282 100),(R Z4012 u76 76),(R (R Z5194 u90 90) u93 93)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),Z6708,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2655,(R (R (R Z4822 u76 76) u93 93) u117 117),(R (R Z5390 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5750,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1756,(R Z7487 u80 80),Z1756,Z1756⟩,(R u63 (R u57 Z3031 57) 63),Z5005⟩,⟨⟨Z531,(R Z6062 u28 28),Z531,Z531⟩,Z2140,Z3710,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117)⟩,⟨⟨Z859,(R Z6382 u104 104),Z859,Z859⟩,(R u63 Z2404 63),(R Z4340 u109 109),(R (R Z5231 u93 93) u117 117)⟩,⟨⟨Z1392,Z6825,Z1392,Z1392⟩,(R (R Z2741 u54 54) u61 61),(R Z4869 u76 76),(R Z5422 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5799,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u100 Z1859 100),(R (R Z7768 u28 28) u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z3107,(R Z5034 u109 109)⟩,⟨⟨Z559,(R Z6164 u116 116),Z559,Z559⟩,Z2207,Z3762,(R (R (R Z5149 u20 20) u84 84) u109 109)⟩,⟨⟨(R Z967 u84 84),Z6484,(R Z967 u84 84),(R Z967 u84 84)⟩,(R (R Z2503 u80 80) u128 128),(R Z4748 u76 76),(R (R Z5329 u90 90) u93 93)⟩,⟨⟨(R u62 (R u30 Z1515 30) 62),(R Z6922 u28 28),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R (R Z2874 u87 87) u117 117),(R (R Z4906 u20 20) u84 84),(R Z5511 u93 93)⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),Z5960,(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,Z1928,Z3323,(R (R Z5071 u20 20) u84 84)⟩,⟨⟨Z653,(R Z6236 u80 80),Z653,Z653⟩,Z2245,Z3854,(R (R Z5172 u20 20) u84 84)⟩,⟨⟨(R Z1123 u94 94),Z6592,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2576,(R Z4775 u76 76),(R Z5363 u90 90)⟩,⟨⟨Z1606,(R (R Z7132 u28 28) u104 104),Z1606,Z1606⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),Z4928,(R (R Z5561 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5622,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u100 Z1739 100),(R (R Z7297 u28 28) u80 80),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u121 Z2961 121),(R Z4962 u117 117)⟩,⟨⟨Z453,Z6020,Z453,Z453⟩,(R u8 Z2050 8),Z3574,(R (R Z5096 u20 20) u84 84)⟩,⟨⟨Z811,(R (R Z6332 u80 80) u104 104),Z811,Z811⟩,(R (R Z2316 u46 46) u61 61),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R Z5200 u90 90) u109 109)⟩,⟨⟨Z1369,(R Z6733 u80 80),Z1369,Z1369⟩,(R Z2660 u116 116),(R Z4836 u76 76),(R Z5397 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5769,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1787 u3 3) u36 36) u39 39),(R Z7621 u116 116),(R (R (R Z1787 u3 3) u36 36) u39 39),(R (R (R Z1787 u3 3) u36 36) u39 39)⟩,(R u121 Z3046 121),Z5015⟩,⟨⟨(R Z540 u76 76),Z6100,(R Z540 u76 76),(R Z540 u76 76)⟩,(R (R Z2161 u46 46) u58 58),Z3716,(R (R Z5118 u20 20) u84 84)⟩,⟨⟨Z909,Z6416,Z909,Z909⟩,Z2434,(R Z4396 u93 93),(R Z5290 u109 109)⟩,⟨⟨(R (R Z1442 u84 84) u90 90),(R (R Z6846 u28 28) u116 116),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u126 Z2812 126),(R (R Z4876 u76 76) u109 109),(R (R Z5427 u93 93) u117 117)⟩⟩,⟨⟨⟨Z291,(R Z5817 u109 109),Z291,Z291⟩,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R Z3123 u116 116) u128 128),(R Z5047 u117 117)⟩,⟨⟨(R Z570 u28 28),(R Z6176 u80 80),(R Z570 u28 28),(R Z570 u28 28)⟩,Z2219,Z3780,(R (R (R Z5153 u20 20) u84 84) u117 117)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z6516 u104 104),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,Z2507,(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R (R Z5333 u90 90) u93 93)⟩,⟨⟨(R u62 (R u30 Z1520 30) 62),(R Z6992 u28 28),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2884,(R (R Z4911 u20 20) u84 84),(R Z5518 u93 93)⟩⟩,⟨⟨⟨(R u8 (R u7 Z341 7) 8),(R Z5970 u80 80),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,(R (R Z1949 u46 46) u54 54),Z3341,(R (R (R Z5077 u20 20) u84 84) u90 90)⟩,⟨⟨Z663,Z6260,Z663,Z663⟩,Z2252,Z3861,(R (R Z5176 u20 20) u84 84)⟩,⟨⟨(R Z1128 u94 94),(R Z6648 u116 116),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2607 u116 116),(R (R Z4786 u76 76) u90 90),(R Z5370 u90 90)⟩,⟨⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z7192 u28 28) u80 80),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,(R u57 Z2945 57),Z4934,(R Z5567 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5723,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1744,(R (R Z7449 u28 28) u80 80),Z1744,Z1744⟩,(R u126 (R u121 Z2992 121) 126),(R Z4969 u93 93)⟩,⟨⟨Z484,Z6032,Z484,Z484⟩,(R u57 Z2095 57),Z3618,(R (R (R Z5102 u20 20) u84 84) u93 93)⟩,⟨⟨(R u65 Z843 65),Z6350,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u126 Z2386 126),(R (R Z4150 u20 20) u84 84),(R Z5206 u90 90)⟩,⟨⟨Z1375,(R Z6749 u80 80),Z1375,Z1375⟩,(R Z2664 u116 116),(R Z4859 u76 76),(R Z5409 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5779 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u100 Z1796 100),(R Z7737 u28 28),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u121 Z3059 121),(R Z5021 u109 109)⟩,⟨⟨Z545,(R Z6112 u80 80),Z545,Z545⟩,Z2177,Z3735,(R (R Z5124 u20 20) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6440,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z2452 u127 127),(R Z4630 u109 109),(R Z5317 u90 90)⟩,⟨⟨(R u30 Z1449 30),Z6878,(R u30 Z1449 30),(R u30 Z1449 30)⟩,(R u126 Z2818 126),(R Z4884 u76 76),Z5459⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z5825 u109 109),(R Z295 u72 72),(R Z295 u72 72)⟩,Z1888,(R u126 Z3205 126),(R (R (R Z5059 u20 20) u84 84) u93 93)⟩,⟨⟨(R (R Z623 u5 5) u15 15),Z6200,(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,Z2230,Z3806,(R (R Z5158 u20 20) u84 84)⟩,⟨⟨Z1076,(R Z6538 u28 28),Z1076,Z1076⟩,(R u121 Z2535 121),(R (R (R Z4761 u20 20) u76 76) u84 84),(R (R Z5337 u90 90) u93 93)⟩,⟨⟨(R u63 Z1560 63),(R Z7043 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R (R Z2899 u54 54) u64 64),(R (R Z4915 u20 20) u84 84),(R (R Z5538 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5980,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1973 u104 104),Z3439,(R (R (R Z5081 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z703 u94 94),Z6284,(R Z703 u94 94),(R Z703 u94 94)⟩,Z2261,Z3875,(R (R Z5181 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z6668 u116 116),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,(R Z2612 u116 116),(R (R Z4792 u76 76) u90 90),(R Z5376 u90 90)⟩,⟨⟨(R u1 Z1672 1),Z7223,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2949 121),(R Z4942 u90 90),(R Z5574 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5581 u93 93) u117 117),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u65 Z1698 65),Z7274,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2954 121),(R (R Z4948 u90 90) u117 117)⟩,⟨⟨(R u65 Z424 65),(R Z5992 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z2018 71),Z3503,(R (R (R Z5086 u20 20) u84 84) u90 90)⟩,⟨⟨(R u71 Z748 71),(R Z6300 u80 80),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2274,Z3885,(R (R (R Z5188 u20 20) u84 84) u117 117)⟩,⟨⟨(R u121 Z1276 121),(R Z6694 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2632,(R (R Z4816 u76 76) u93 93),(R Z5383 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5741,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u100 Z1753 100),(R Z7475 u80 80),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u57 Z3021 57),(R Z4976 u93 93)⟩,⟨⟨Z493,Z6048,Z493,Z493⟩,(R u121 Z2125 121),Z3675,(R (R (R Z5108 u20 20) u84 84) u93 93)⟩,⟨⟨(R u65 Z853 65),Z6372,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u126 Z2394 126),(R Z4276 u90 90),(R (R Z5227 u93 93) u109 109)⟩,⟨⟨Z1389,(R Z6789 u80 80),Z1389,Z1389⟩,Z2677,(R Z4865 u76 76),(R Z5418 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5793 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u100 Z1846 100),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z5031 u109 109)⟩,⟨⟨Z553,(R Z6132 u28 28),Z553,Z553⟩,Z2187,Z3758,(R (R Z5145 u20 20) u84 84)⟩,⟨⟨Z958,Z6468,Z958,Z958⟩,(R (R Z2477 u46 46) u64 64),(R Z4744 u76 76),(R (R Z5323 u90 90) u117 117)⟩,⟨⟨(R u62 (R u30 Z1509 30) 62),(R Z6896 u104 104),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R u63 Z2836 63),(R Z4901 u76 76),(R Z5499 u117 117)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5869 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1922 u109 109) u117 117),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z6224,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,Z2241,Z3833,(R (R (R Z5166 u20 20) u84 84) u109 109)⟩,⟨⟨Z1115,Z6576,Z1115,Z1115⟩,(R Z2556 u117 117),(R (R Z4768 u76 76) u90 90),(R (R Z5344 u90 90) u109 109)⟩,⟨⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z7072 u28 28) u80 80),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z4921 u90 90),(R Z5548 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5613 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1712,Z7287,Z1712,Z1712⟩,(R u121 Z2958 121),Z4953⟩,⟨⟨Z436,(R Z6010 u104 104),Z436,Z436⟩,(R u71 Z2023 71),Z3522,(R (R Z5092 u20 20) u84 84)⟩,⟨⟨Z771,(R Z6316 u80 80),Z771,Z771⟩,(R u100 Z2285 100),(R Z4060 u90 90),(R Z5197 u90 90)⟩,⟨⟨Z1341,(R Z6710 u116 116),Z1341,Z1341⟩,Z2656,(R (R Z4823 u76 76) u93 93),(R (R Z5391 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5754,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1758,(R (R Z7592 u28 28) u104 104),Z1758,Z1758⟩,(R u57 Z3032 57),Z5006⟩,⟨⟨Z532,Z6068,Z532,Z532⟩,Z2151,Z3712,(R (R (R Z5112 u20 20) u84 84) u93 93)⟩,⟨⟨Z864,Z6386,Z864,Z864⟩,(R u63 Z2407 63),(R Z4356 u117 117),Z5244⟩,⟨⟨Z1393,(R Z6839 u28 28),Z1393,Z1393⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4872 u76 76) u117 117),(R (R Z5423 u93 93) u109 109)⟩⟩,⟨⟨⟨Z247,Z5800,Z247,Z247⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z7821 u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,(R (R Z3118 u116 116) u128 128),Z5036⟩,⟨⟨Z561,Z6166,Z561,Z561⟩,Z2210,Z3763,(R (R Z5150 u20 20) u84 84)⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z6492,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z4749 u76 76),(R (R Z5330 u90 90) u93 93)⟩,⟨⟨(R u62 (R u30 Z1516 30) 62),Z6928,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z4907 u20 20) u84 84) u93 93),(R Z5512 u93 93)⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),Z5962,(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,Z1931,Z3333,(R (R (R Z5073 u20 20) u84 84) u90 90)⟩,⟨⟨Z654,Z6240,Z654,Z654⟩,Z2246,Z3858,(R (R Z5173 u20 20) u84 84)⟩,⟨⟨(R Z1124 u94 94),Z6632,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R Z2581 u54 54) u58 58),(R Z4777 u76 76),(R Z5364 u90 90)⟩,⟨⟨(R (R Z1631 u28 28) u64 64),(R Z7133 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z4929 u109 109),(R (R (R Z5562 u93 93) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5625 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u100 Z1740 100),(R Z7303 u80 80),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u121 Z2962 121),Z4963⟩,⟨⟨Z456,(R Z6022 u116 116),Z456,Z456⟩,Z2083,Z3575,(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z6340 u80 80),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z2318 u46 46) u61 61),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z5201 u90 90)⟩,⟨⟨Z1370,(R Z6738 u28 28),Z1370,Z1370⟩,(R Z2661 u116 116),(R Z4849 u76 76),(R Z5400 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5771,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1791 u3 3) u39 39),Z7622,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,(R u121 Z3047 121),(R Z5017 u117 117)⟩,⟨⟨(R Z541 u76 76),Z6102,(R Z541 u76 76),(R Z541 u76 76)⟩,(R (R Z2162 u46 46) u58 58),Z3719,(R (R Z5120 u20 20) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6424,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R (R Z2448 u109 109) u127 127),(R (R Z4408 u93 93) u117 117),(R (R Z5313 u90 90) u93 93)⟩,⟨⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6847 u28 28),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u126 Z2813 126),(R (R Z4877 u76 76) u109 109),(R Z5428 u93 93)⟩⟩,⟨⟨⟨Z292,(R (R Z5819 u109 109) u117 117),Z292,Z292⟩,(R (R (R u100 Z1870 100) u104 104) u116 116),(R u126 Z3197 126),Z5048⟩,⟨⟨Z599,Z6178,Z599,Z599⟩,Z2220,Z3782,(R (R Z5154 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z6518,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,(R u57 Z2509 57),(R (R (R Z4758 u20 20) u76 76) u84 84),(R (R Z5334 u90 90) u93 93)⟩,⟨⟨Z1553,(R Z6998 u28 28),Z1553,Z1553⟩,Z2885,(R (R Z4912 u20 20) u84 84),(R Z5519 u93 93)⟩⟩,⟨⟨⟨(R u8 (R u7 Z342 7) 8),(R Z5972 u80 80),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,Z1957,Z3425,(R (R (R Z5078 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z6268,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,Z2254,Z3862,(R (R Z5178 u20 20) u84 84)⟩,⟨⟨Z1182,Z6652,Z1182,Z1182⟩,(R Z2608 u116 116),(R (R Z4789 u76 76) u90 90),(R Z5371 u90 90)⟩,⟨⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z7198 u80 80),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R u57 Z2946 57),(R (R Z4938 u90 90) u93 93),(R (R Z5568 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5725 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1746,(R (R Z7450 u28 28) u80 80),Z1746,Z1746⟩,(R u126 (R u121 Z2996 121) 126),(R Z4970 u93 93)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6036,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u121 Z2112 121),Z3620,(R (R (R Z5104 u20 20) u84 84) u93 93)⟩,⟨⟨(R u65 Z845 65),Z6356,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u126 Z2388 126),(R (R Z4152 u20 20) u84 84),(R Z5208 u93 93)⟩,⟨⟨Z1376,(R Z6754 u28 28),Z1376,Z1376⟩,Z2665,(R (R Z4860 u76 76) u109 109),(R Z5410 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5780,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u100 Z1797 100),(R (R Z7752 u28 28) u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u121 Z3060 121),Z5022⟩,⟨⟨Z547,Z6114,Z547,Z547⟩,Z2180,Z3737,(R (R Z5139 u20 20) u84 84)⟩,⟨⟨(R Z915 u90 90),(R Z6442 u116 116),(R Z915 u90 90),(R Z915 u90 90)⟩,(R (R Z2453 u109 109) u127 127),(R Z4632 u109 109),(R Z5318 u90 90)⟩,⟨⟨(R u30 Z1450 30),Z6880,(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z2825,(R (R Z4885 u76 76) u117 117),(R Z5473 u109 109)⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R Z5828 u109 109) u117 117),(R Z296 u72 72),(R Z296 u72 72)⟩,(R (R Z1893 u5 5) u39 39),(R u126 Z3207 126),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z6208,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,Z2233,Z3823,(R (R Z5159 u20 20) u84 84)⟩,⟨⟨Z1088,(R (R Z6550 u28 28) u104 104),Z1088,Z1088⟩,(R u121 Z2541 121),(R (R (R Z4762 u20 20) u76 76) u84 84),(R (R Z5338 u90 90) u93 93)⟩,⟨⟨(R u63 Z1566 63),Z7049,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4916 u20 20) u84 84),(R Z5539 u93 93)⟩⟩,⟨⟨⟨(R u65 Z415 65),Z5984,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1974 u104 104),Z3443,(R (R (R Z5082 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z6286 u116 116),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,Z2269,Z3880,(R (R (R Z5183 u20 20) u84 84) u117 117)⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u87 87),Z6672,(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,Z2613,(R (R Z4793 u76 76) u90 90),(R (R Z5378 u90 90) u117 117)⟩,⟨⟨(R u65 Z1689 65),(R Z7253 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2950 121),(R Z4943 u90 90),(R Z5575 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5582 u93 93) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z1701 65),Z7279,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2955 121),(R Z4949 u90 90)⟩,⟨⟨(R u65 Z427 65),Z5996,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z2019 71),Z3505,(R (R (R Z5088 u20 20) u84 84) u93 93)⟩,⟨⟨(R u71 Z749 71),(R Z6304 u80 80),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u100 Z2276 100),(R Z3976 u76 76),(R (R Z5190 u20 20) u84 84)⟩,⟨⟨(R u121 Z1277 121),Z6698,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2651,(R (R (R Z4818 u76 76) u93 93) u109 109),(R Z5387 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5744,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u100 Z1754 100),(R (R Z7479 u80 80) u104 104),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u57 Z3022 57),(R Z4977 u93 93)⟩,⟨⟨Z503,Z6052,Z503,Z503⟩,(R Z2131 u109 109),Z3707,(R (R (R Z5109 u20 20) u84 84) u93 93)⟩,⟨⟨(R u65 Z854 65),Z6374,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2401,(R Z4316 u93 93),(R Z5228 u93 93)⟩,⟨⟨Z1390,(R (R Z6791 u80 80) u116 116),Z1390,Z1390⟩,Z2735,(R Z4866 u76 76),(R Z5420 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5794 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u100 Z1848 100),(R Z7763 u28 28),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5032 u109 109) u117 117)⟩,⟨⟨Z555,(R Z6150 u104 104),Z555,Z555⟩,Z2188,Z3759,(R (R Z5146 u20 20) u84 84)⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z6472,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,(R (R Z2480 u46 46) u64 64),(R Z4745 u76 76),(R Z5324 u90 90)⟩,⟨⟨(R u62 (R u30 Z1510 30) 62),Z6897,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2857,(R (R Z4904 u20 20) u84 84),Z5500⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5956,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1923 u109 109) u117 117),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z5069 u20 20) u84 84) u117 117)⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z6226 u116 116),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,Z2242,Z3837,(R (R (R Z5169 u20 20) u84 84) u109 109)⟩,⟨⟨Z1118,Z6580,Z1118,Z1118⟩,Z2560,(R (R Z4770 u76 76) u93 93),(R Z5349 u90 90)⟩,⟨⟨(R (R Z1604 u87 87) u127 127),(R Z7078 u80 80),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,(R (R Z2926 u116 116) u128 128),(R Z4923 u93 93),(R (R Z5551 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1729,(R Z7288 u116 116),Z1729,Z1729⟩,(R u121 Z2959 121),Z4955⟩,⟨⟨Z440,(R Z6012 u104 104),Z440,Z440⟩,(R Z2024 u104 104),Z3564,(R (R Z5093 u20 20) u84 84)⟩,⟨⟨(R u8 Z776 8),(R Z6324 u80 80),(R u8 Z776 8),(R u8 Z776 8)⟩,(R Z2291 u76 76),(R Z4068 u93 93),(R Z5198 u90 90)⟩,⟨⟨Z1358,(R Z6712 u116 116),Z1358,Z1358⟩,Z2657,(R (R Z4824 u76 76) u93 93),(R (R Z5394 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5758,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1763,(R Z7596 u28 28),Z1763,Z1763⟩,(R u57 Z3033 57),(R Z5008 u117 117)⟩,⟨⟨Z535,(R Z6084 u104 104),Z535,Z535⟩,(R (R Z2157 u46 46) u58 58),Z3713,(R (R (R Z5113 u20 20) u84 84) u93 93)⟩,⟨⟨Z882,(R Z6394 u116 116),Z882,Z882⟩,(R u63 Z2413 63),(R Z4380 u93 93),Z5278⟩,⟨⟨Z1427,(R Z6844 u28 28),Z1427,Z1427⟩,(R (R Z2744 u54 54) u61 61),(R Z4873 u76 76),(R Z5424 u93 93)⟩⟩,⟨⟨⟨(R u8 Z259 8),Z5804,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R (R u100 Z1866 100) u104 104),Z7822,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,(R (R Z3119 u116 116) u128 128),(R Z5038 u117 117)⟩,⟨⟨Z564,Z6172,Z564,Z564⟩,Z2212,Z3776,(R (R Z5151 u20 20) u84 84)⟩,⟨⟨Z1023,(R Z6494 u28 28),Z1023,Z1023⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z4751 u20 20) u76 76) u84 84),(R (R Z5331 u90 90) u93 93)⟩,⟨⟨(R u62 (R u30 Z1518 30) 62),(R (R Z6936 u28 28) u80 80),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z4908 u20 20) u84 84),(R (R Z5513 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),Z5964,(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,Z1937,Z3335,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93)⟩,⟨⟨Z657,Z6244,Z657,Z657⟩,Z2248,Z3859,(R (R (R Z5174 u20 20) u84 84) u117 117)⟩,⟨⟨(R Z1126 u94 94),(R Z6636 u104 104),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R Z2582 u54 54) u58 58),(R Z4782 u76 76),(R Z5366 u90 90)⟩,⟨⟨Z1637,(R Z7163 u104 104),Z1637,Z1637⟩,(R u57 Z2939 57),Z4930,(R (R Z5563 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5634 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u100 Z1741 100),(R (R Z7409 u80 80) u116 116),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u121 Z2963 121),(R Z4966 u93 93)⟩,⟨⟨Z459,(R Z6024 u116 116),Z459,Z459⟩,(R u57 Z2086 57),Z3609,(R (R (R Z5098 u20 20) u84 84) u117 117)⟩,⟨⟨(R u1 Z823 1),(R (R Z6342 u80 80) u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z2319 u46 46) u61 61),(R (R (R Z4134 u20 20) u84 84) u93 93),(R Z5203 u90 90)⟩,⟨⟨Z1372,Z6744,Z1372,Z1372⟩,(R Z2662 u116 116),(R Z4852 u76 76),(R Z5405 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5772,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u100 Z1792 100),(R Z7688 u28 28),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u121 Z3048 121),Z5018⟩,⟨⟨(R Z543 u76 76),Z6108,(R Z543 u76 76),(R Z543 u76 76)⟩,Z2166,Z3722,(R (R Z5121 u20 20) u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6428,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R (R Z2450 u109 109) u127 127),(R Z4524 u109 109),(R Z5314 u90 90)⟩,⟨⟨(R (R Z1445 u76 76) u84 84),Z6870,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u126 Z2815 126),(R (R (R Z4879 u76 76) u109 109) u117 117),(R Z5435 u109 109)⟩⟩,⟨⟨⟨Z293,(R Z5820 u109 109),Z293,Z293⟩,Z1871,(R u126 Z3198 126),(R Z5051 u117 117)⟩,⟨⟨Z609,Z6188,Z609,Z609⟩,Z2222,Z3803,(R (R Z5155 u20 20) u84 84)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z6526 u116 116),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R u57 Z2512 57),(R (R (R Z4759 u20 20) u76 76) u84 84),(R (R Z5335 u90 90) u93 93)⟩,⟨⟨Z1554,(R (R Z6999 u28 28) u116 116),Z1554,Z1554⟩,Z2888,(R (R (R Z4913 u20 20) u84 84) u109 109),(R Z5532 u93 93)⟩⟩,⟨⟨⟨(R u8 (R u7 Z343 7) 8),Z5974,(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,(R Z1971 u104 104),Z3427,(R (R (R Z5079 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z6272,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,Z2255,Z3863,(R (R (R Z5179 u20 20) u84 84) u117 117)⟩,⟨⟨Z1197,(R Z6656 u104 104),Z1197,Z1197⟩,(R Z2610 u116 116),(R (R Z4790 u76 76) u90 90),(R Z5373 u90 90)⟩,⟨⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z7200 u80 80) u116 116),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,(R u57 Z2947 57),(R Z4939 u90 90),(R Z5569 u93 93)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5730 u109 109),Z35,Z35⟩,⟨(R u100 Z1749 100),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4971 u93 93) u109 109)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6040,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R u121 Z2117 121),Z3635,(R (R (R Z5105 u20 20) u84 84) u93 93)⟩,⟨⟨(R u65 Z847 65),(R Z6362 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u126 Z2390 126),(R Z4192 u90 90),(R Z5224 u93 93)⟩,⟨⟨Z1378,Z6760,Z1378,Z1378⟩,Z2667,(R Z4861 u76 76),(R (R Z5412 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5783 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u100 Z1799 100),(R Z7753 u28 28),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z3069 u127 127),(R Z5025 u117 117)⟩,⟨⟨Z548,Z6116,Z548,Z548⟩,Z2183,Z3738,(R (R Z5142 u20 20) u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6444 u116 116),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2454,(R Z4734 u76 76),(R (R Z5319 u90 90) u109 109)⟩,⟨⟨Z1461,Z6882,Z1461,Z1461⟩,Z2826,(R Z4886 u76 76),Z5478⟩⟩,⟨⟨⟨(R Z297 u72 72),Z5850,(R Z297 u72 72),(R Z297 u72 72)⟩,(R Z1919 u109 109),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z5062 u20 20) u84 84)⟩,⟨⟨Z626,Z6212,Z626,Z626⟩,Z2236,Z3827,(R (R Z5160 u20 20) u84 84)⟩,⟨⟨Z1103,(R Z6554 u28 28),Z1103,Z1103⟩,(R u121 Z2542 121),(R (R (R Z4763 u20 20) u76 76) u84 84),(R Z5341 u90 90)⟩,⟨⟨(R (R Z1574 u15 15) u23 23),(R Z7051 u116 116),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,(R (R Z2902 u54 54) u64 64),(R (R (R Z4917 u20 20) u84 84) u117 117),(R (R Z5543 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z418 65),Z5986,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1975,Z3445,(R (R (R Z5083 u20 20) u84 84) u90 90)⟩,⟨⟨(R u71 Z742 71),Z6292,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u100 Z2270 100),Z3881,(R (R Z5184 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1233 u72 72) u84 84) u87 87),(R Z6680 u104 104),(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,Z2619,(R (R Z4796 u76 76) u90 90),(R Z5379 u90 90)⟩,⟨⟨(R u65 Z1692 65),(R (R Z7255 u28 28) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2951 121),(R (R Z4944 u90 90) u109 109),(R (R Z5577 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5604 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z1703 65),(R Z7281 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2956 121),(R Z4950 u90 90)⟩,⟨⟨(R u65 Z428 65),Z6004,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z2021 71),Z3519,(R (R Z5089 u20 20) u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z6308 u80 80),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u100 Z2279 100),(R (R Z3988 u76 76) u90 90),(R Z5193 u90 90)⟩,⟨⟨(R u30 Z1305 30),(R Z6702 u116 116),(R u30 Z1305 30),(R u30 Z1305 30)⟩,Z2652,(R (R Z4820 u76 76) u93 93),(R Z5388 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5745,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1755,(R Z7483 u80 80),Z1755,Z1755⟩,(R u63 (R u57 Z3030 57) 63),Z4988⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z6056,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,Z2136,Z3708,(R (R (R Z5110 u20 20) u84 84) u93 93)⟩,⟨⟨(R u65 Z856 65),Z6380,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2402,Z4328,(R Z5230 u93 93)⟩,⟨⟨Z1391,(R Z6804 u116 116),Z1391,Z1391⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4868 u76 76) u109 109),(R Z5421 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5796,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u100 Z1853 100),(R (R Z7764 u28 28) u116 116),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z5033 u109 109)⟩,⟨⟨Z557,(R Z6162 u116 116),Z557,Z557⟩,Z2189,Z3760,(R (R Z5148 u20 20) u84 84)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z6476 u104 104),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,(R (R Z2501 u104 104) u128 128),(R (R Z4747 u76 76) u117 117),(R (R Z5327 u90 90) u93 93)⟩,⟨⟨(R u62 (R u30 Z1513 30) 62),Z6913,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z4905 u20 20) u84 84) u90 90),(R Z5503 u117 117)⟩⟩,⟨⟨⟨(R (R (R u71 Z333 71) u72 72) u87 87),Z5958,(R (R (R u71 Z333 71) u72 72) u87 87),(R (R (R u71 Z333 71) u72 72) u87 87)⟩,Z1925,Z3319,(R (R Z5070 u20 20) u84 84)⟩,⟨⟨Z652,Z6232,Z652,Z652⟩,Z2243,Z3840,(R (R (R Z5170 u20 20) u84 84) u109 109)⟩,⟨⟨Z1121,(R Z6584 u104 104),Z1121,Z1121⟩,Z2564,(R Z4774 u76 76),(R Z5350 u90 90)⟩,⟨⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z7080 u80 80) u116 116),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,(R (R Z2928 u104 104) u128 128),Z4927,(R (R Z5559 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5617 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1734 u36 36),Z7289,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u121 Z2960 121),Z4961⟩,⟨⟨Z452,Z6016,Z452,Z452⟩,Z2044,Z3570,(R (R Z5095 u20 20) u84 84)⟩,⟨⟨Z777,(R Z6328 u80 80),Z777,Z777⟩,Z2310,Z4084,(R Z5199 u90 90)⟩,⟨⟨(R Z1364 u28 28),Z6731,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2658,(R (R Z4830 u76 76) u109 109),(R (R Z5395 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5759,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1765,Z7612,Z1765,Z1765⟩,(R u57 Z3034 57),Z5012⟩,⟨⟨Z538,Z6092,Z538,Z538⟩,(R (R Z2159 u46 46) u58 58),Z3715,(R (R Z5116 u20 20) u84 84)⟩,⟨⟨Z897,Z6404,Z897,Z897⟩,Z2432,(R (R Z4392 u93 93) u109 109),Z5283⟩,⟨⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6845 u28 28),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u126 Z2809 126),(R Z4874 u76 76),(R Z5426 u93 93)⟩⟩,⟨⟨⟨Z267,Z5814,Z267,Z267⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z7842 u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,(R Z3120 u128 128),(R Z5043 u117 117)⟩,⟨⟨(R Z569 u28 28),(R Z6174 u80 80),(R Z569 u28 28),(R Z569 u28 28)⟩,Z2214,Z3778,(R (R Z5152 u20 20) u84 84)⟩,⟨⟨Z1032,(R Z6514 u104 104),Z1032,Z1032⟩,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R (R (R Z5332 u90 90) u93 93) u109 109)⟩,⟨⟨(R u62 (R u30 Z1519 30) 62),(R Z6942 u80 80),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2878,(R (R Z4910 u20 20) u84 84),(R (R Z5517 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),Z5968,(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,(R (R Z1945 u46 46) u54 54),Z3337,(R (R (R Z5075 u20 20) u84 84) u90 90)⟩,⟨⟨(R u30 Z660 30),Z6248,(R u30 Z660 30),(R u30 Z660 30)⟩,Z2249,Z3860,(R (R Z5175 u20 20) u84 84)⟩,⟨⟨(R Z1127 u94 94),Z6644,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R Z2586 u54 54) u58 58),(R (R (R Z4785 u76 76) u90 90) u93 93),(R Z5367 u90 90)⟩,⟨⟨(R (R Z1654 u94 94) u128 128),(R (R Z7165 u104 104) u116 116),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u57 Z2940 57),(R Z4933 u117 117),(R (R Z5564 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1743,(R (R Z7413 u28 28) u80 80),Z1743,Z1743⟩,(R u121 Z2964 121),(R Z4968 u93 93)⟩,⟨⟨Z473,Z6028,Z473,Z473⟩,(R u57 Z2089 57),Z3610,(R (R Z5099 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z6348 u80 80),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z2320 u46 46) u61 61),(R (R (R Z4136 u20 20) u84 84) u93 93),(R Z5205 u90 90)⟩,⟨⟨Z1373,(R Z6746 u116 116),Z1373,Z1373⟩,(R Z2663 u116 116),(R Z4857 u76 76),(R Z5406 u90 90)⟩⟩,⟨⟨⟨Z87,Z5776,Z87,Z87⟩,⟨(R u100 Z1794 100),(R (R Z7736 u28 28) u104 104),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u121 Z3058 121),Z5019⟩,⟨⟨(R Z544 u76 76),(R Z6110 u80 80),(R Z544 u76 76),(R Z544 u76 76)⟩,Z2171,Z3733,(R (R Z5122 u20 20) u84 84)⟩,⟨⟨(R Z913 u84 84),(R Z6432 u104 104),(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R Z2451 u109 109) u127 127),(R Z4624 u109 109),(R Z5316 u90 90)⟩,⟨⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6874 u104 104),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u126 Z2816 126),(R Z4883 u76 76),Z5438⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z5821 u109 109),(R Z294 u72 72),(R Z294 u72 72)⟩,Z1879,(R u126 Z3204 126),(R (R (R Z5057 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z6194 u28 28),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,Z2224,Z3805,(R (R (R Z5157 u20 20) u84 84) u109 109)⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z6536 u28 28),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,(R u57 Z2518 57),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R (R (R Z5336 u90 90) u93 93) u117 117)⟩,⟨⟨(R u63 Z1557 63),(R Z7038 u80 80),(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2897,(R (R Z4914 u20 20) u84 84),(R Z5537 u93 93)⟩⟩,⟨⟨⟨(R u8 (R u7 Z344 7) 8),Z5976,(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,(R Z1972 u104 104),Z3428,(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z6276 u104 104),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,Z2258,Z3868,(R (R Z5180 u20 20) u84 84)⟩,⟨⟨Z1223,Z6664,Z1223,Z1223⟩,Z2611,(R (R (R Z4791 u76 76) u90 90) u109 109),(R Z5375 u90 90)⟩,⟨⟨(R u1 Z1666 1),(R Z7213 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4941 u90 90),(R (R Z5573 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5738,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u100 Z1750 100),(R (R Z7452 u28 28) u80 80),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4972 u93 93)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z6044 u80 80),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u121 Z2119 121),Z3644,(R (R (R Z5106 u20 20) u84 84) u93 93)⟩,⟨⟨(R u65 Z849 65),Z6368,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u126 Z2391 126),(R Z4200 u93 93),(R Z5225 u93 93)⟩,⟨⟨Z1381,(R Z6762 u116 116),Z1381,Z1381⟩,Z2668,(R Z4862 u76 76),(R (R Z5413 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5786,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1805,(R (R Z7757 u28 28) u116 116),Z1805,Z1805⟩,Z3071,Z5027⟩,⟨⟨Z550,Z6126,Z550,Z550⟩,Z2185,Z3739,(R (R Z5143 u20 20) u84 84)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z6448,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,Z2463,(R (R Z4735 u76 76) u90 90),(R Z5320 u90 90)⟩,⟨⟨(R u62 (R u30 Z1504 30) 62),(R Z6886 u80 80),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R u63 Z2827 63),(R Z4887 u76 76),(R Z5481 u109 109)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5864 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,(R Z1920 u117 117),(R u63 Z3231 63),(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R Z646 u93 93),(R Z6216 u104 104),(R Z646 u93 93),(R Z646 u93 93)⟩,Z2238,Z3829,(R (R Z5162 u20 20) u84 84)⟩,⟨⟨Z1105,(R Z6558 u28 28),Z1105,Z1105⟩,(R u121 Z2547 121),(R (R (R Z4765 u20 20) u76 76) u84 84),(R Z5342 u90 90)⟩,⟨⟨Z1585,(R Z7058 u28 28),Z1585,Z1585⟩,(R (R Z2904 u54 54) u64 64),(R (R Z4918 u20 20) u84 84),(R Z5544 u93 93)⟩⟩,⟨⟨⟨(R u65 Z421 65),Z5988,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1976 u104 104),Z3447,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117)⟩,⟨⟨(R u71 Z745 71),(R Z6294 u80 80),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2271,Z3882,(R (R Z5185 u20 20) u84 84)⟩,⟨⟨(R u57 Z1239 57),(R (R Z6682 u104 104) u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2620,(R (R Z4797 u76 76) u90 90),(R Z5380 u90 90)⟩,⟨⟨(R u65 Z1694 65),(R Z7256 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2952 121),(R Z4945 u90 90),(R Z5578 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17826 ok17826)
