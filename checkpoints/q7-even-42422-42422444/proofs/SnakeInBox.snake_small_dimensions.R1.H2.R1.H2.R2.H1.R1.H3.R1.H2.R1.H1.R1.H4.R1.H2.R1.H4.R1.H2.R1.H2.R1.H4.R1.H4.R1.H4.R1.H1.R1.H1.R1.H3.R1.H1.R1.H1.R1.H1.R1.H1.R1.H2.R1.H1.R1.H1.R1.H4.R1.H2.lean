import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s28657 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116558702215196) (lf 90117) (lf 90117)) (node (lf 15369281699) (lf 1144024264971190326) (lf 15369281699) (lf 15369281699)) (node (lf 48933166964745) (lf 7453376393276635529224) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523800631) (lf 891803992664358950) (lf 8523800631) (lf 8523800631))) (node (node (lf 1155211) (lf 112163071557696) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 9150566950839874437184) (lf 97318390243469) (lf 97318390243469)) (node (lf 696403) (lf 891813890684928012) (lf 696403) (lf 696403)) (node (lf 3326235) (lf 972881979022901310) (lf 3326235) (lf 3326235))) (node (node (lf 10134659219) (lf 7084324429206577840156) (lf 10134659219) (lf 10134659219)) (node (lf 12148170917) (lf 1144030862041235540) (lf 12148170917) (lf 12148170917)) (node (lf 123159933730974) (lf 7453205264187376533526) (lf 123159933730974) (lf 123159933730974)) (lf 1105974)) (node (node (lf 86322065875085) (lf 9371900847131911159852) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362584096) (lf 7453160220494521352200) (lf 4362584096) (lf 4362584096)) (node (lf 13282196226605860028488) (lf 7305703374689027883040) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 1116991672963498036))) (node (node (node (lf 1335431) (lf 119858310889516) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 1117018059967332406) (lf 15503581351) (lf 15503581351)) (node (lf 58829979639883) (lf 6272559594774731063308) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905708208312) (lf 101166479114282) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 7527046286980976582794) (lf 13422641224) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 8855355999663247949896) (lf 11879702695) (lf 11879702695)) (node (lf 5906276372) (lf 6125012668180596998164) (lf 5906276372) (lf 5906276372)) (node (lf 3244331) (lf 118754235842640) (lf 3244331) (lf 3244331))) (node (node (lf 10182836931262867980292) (lf 1144000075715231772) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1531963) (lf 1035953265735155812) (lf 1531963) (lf 1531963)) (node (lf 6778806339) (lf 855766399552307222) (lf 6778806339) (lf 6778806339)) (lf 15033171979)) (node (node (lf 12819112095) (lf 7379535397975390371892) (lf 12819112095) (lf 12819112095)) (node (lf 1663171) (lf 7453205256490795139080) (lf 1663171) (lf 1663171)) (node (lf 110621361578709332299202606) (lf 909815091028377632) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 139647305891894))) (node (node (node (lf 9463472261) (lf 125356405981236) (lf 9463472261) (lf 9463472261)) (node (lf 101166882275464) (lf 8412616119798322495546) (lf 101166882275464) (lf 101166882275464)) (node (lf 5369339916) (lf 6051225687487578062860) (lf 5369339916) (lf 5369339916)) (node (lf 3293443) (lf 891809488611885104) (lf 3293443) (lf 3293443))) (node (node (lf 1433739) (lf 131955623329876) (lf 1433739) (lf 1433739)) (node (lf 91882494649641645491191824) (lf 9371954905720602493000) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8120901705) (lf 6272631656766815633428) (lf 8120901705) (lf 8120901705)) (lf 3293511)) (node (node (lf 10604437638) (lf 9150539909450900865052) (lf 10604437638) (lf 10604437638)) (node (lf 1532061) (lf 9372063014101892137072) (lf 1532061) (lf 1532061)) (node (lf 15369781412) (lf 828752501724708890) (lf 15369781412) (lf 15369781412)) (lf 774704907143184412)) (node (node (lf 123705863938193) (lf 9371900851529957670964) (lf 123705863938193) (lf 123705863938193)) (node (lf 15369674953) (lf 7305658325498614562824) (lf 15369674953) (lf 15369674953)) (node (lf 62129856716849) (lf 7305703376888051138596) (lf 62129856716849) (lf 62129856716849)) (lf 105562445267008))) (node (node (node (lf 1368199) (lf 16107044918) (lf 1368199) (lf 1368199)) (node (lf 837764100167843978) (lf 9371981919621785370682) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 53331750412365) (lf 720652913172807692) (lf 53331750412365) (lf 53331750412365)) (node (lf 3211535) (lf 108864000032838) (lf 3211535) (lf 3211535))) (node (node (lf 5435957257) (lf 126459138850916) (lf 5435957257) (lf 5435957257)) (node (lf 8855301943827497320592) (lf 9150539935839179931724) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 50033349713947) (lf 7453340371076686266388) (lf 50033349713947) (lf 50033349713947)) (lf 3285391)) (node (node (lf 120409073868947) (lf 900814488306368556) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705591) (lf 5682263782215928414216) (lf 69823216705591) (lf 69823216705591)) (node (lf 1071983720075411622) (lf 891797393983979546) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1008900883591462956)) (node (node (lf 12013838499) (lf 954868679756480566) (lf 12013838499) (lf 12013838499)) (node (lf 6912811079) (lf 7453277314084833198088) (lf 6912811079) (lf 6912811079)) (node (lf 679987) (lf 828759099599880230) (lf 679987) (lf 679987)) (lf 1117018059967332363)))) (node (node (node (node (lf 155659) (lf 126454307012636) (lf 155659) (lf 155659)) (node (lf 15369347237) (lf 1035944469373550646) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874249) (lf 8781541966586139164680) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114800375) (lf 8781559997477323096102) (lf 17114800375) (lf 17114800375))) (node (node (lf 1155085) (lf 125357211287616) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 8855464081656258527296) (lf 1433647) (lf 1433647)) (node (lf 6107586627) (lf 7453340366678639755276) (lf 6107586627) (lf 6107586627)) (node (lf 3277089) (lf 1071961172301643838) (lf 3277089) (lf 3277089))) (node (node (lf 10403111059) (lf 6862999529118679597084) (lf 10403111059) (lf 10403111059)) (node (lf 34638307680279) (lf 9150593986731289870426) (lf 34638307680279) (lf 34638307680279)) (node (lf 139652608147614) (lf 7453223278585886048278) (lf 139652608147614) (lf 139652608147614)) (lf 12483387450)) (node (node (lf 10805813389) (lf 9150611975841031946284) (lf 10805813389) (lf 10805813389)) (node (lf 12953575601) (lf 6051225685288554807304) (lf 12953575601) (lf 12953575601)) (node (lf 60480320782378) (lf 8781442900588476366880) (lf 60480320782378) (lf 60480320782378)) (lf 112159514787894))) (node (node (node (lf 1597579) (lf 11543593004) (lf 1597579) (lf 1597579)) (node (lf 11208532105) (lf 136347495776310) (lf 11208532105) (lf 11208532105)) (node (lf 113813212455107) (lf 7305577262904345001996) (lf 113813212455107) (lf 113813212455107)) (node (lf 8523792494) (lf 7453376411968333201450) (lf 8523792494) (lf 8523792494))) (node (node (lf 647185) (lf 116561923440716) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 8412670170690432434248) (lf 12819226795) (lf 12819226795)) (node (lf 118761551708308) (lf 7305604288900155785236) (lf 118761551708308) (lf 118761551708308)) (lf 3211569)) (node (node (lf 117108525670533) (lf 9371783744745506291740) (lf 117108525670533) (lf 117108525670533)) (node (lf 34088820293658) (lf 1080989262411546724) (lf 34088820293658) (lf 34088820293658)) (node (lf 15369789635) (lf 909809593470238742) (lf 15369789635) (lf 15369789635)) (lf 15301959780)) (node (node (lf 1302683) (lf 7822320306140008218676) (lf 1302683) (lf 1302683)) (node (lf 14161600707) (lf 6272631650169745866760) (lf 14161600707) (lf 14161600707)) (node (lf 140203907735759) (lf 1071944679627030560) (lf 140203907735759) (lf 140203907735759)) (lf 900822189384204346))) (node (node (node (lf 10000375941) (lf 136351522422836) (lf 10000375941) (lf 10000375941)) (node (lf 32438613270563) (lf 9150485882748046737466) (lf 32438613270563) (lf 32438613270563)) (node (lf 5436465227) (lf 7010456379322219577356) (lf 5436465227) (lf 5436465227)) (node (lf 3211529) (lf 909823888732012592) (lf 3211529) (lf 3211529))) (node (node (lf 1695879) (lf 125358956118106) (lf 1695879) (lf 1695879)) (node (lf 132503030849709) (lf 9150611991234194735176) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769417) (lf 7453232284685629177876) (lf 66526963769417) (lf 66526963769417)) (lf 3178833)) (node (node (lf 32437673615379) (lf 8486529180390187106332) (lf 32437673615379) (lf 32437673615379)) (node (lf 1482925) (lf 5903588682303826657288) (lf 1482925) (lf 1482925)) (node (lf 57731273252903) (lf 7305658335394219212826) (lf 57731273252903) (lf 57731273252903)) (lf 864776894657298443)) (node (node (lf 1008894837821505680) (lf 9150666023434607001652) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14295867525) (lf 8781397851398063046664) (lf 14295867525) (lf 14295867525)) (node (lf 62129789599792) (lf 7453340379872779288612) (lf 62129789599792) (lf 62129789599792)) (lf 1117002667811340360))) (node (node (node (lf 9740205138888510980100) (lf 109963645616186) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 7822320312737077985344) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192783) (lf 738667311682322444) (lf 62128917192783) (lf 62128917192783)) (node (lf 3326223) (lf 111063023288394) (lf 3326223) (lf 3326223))) (node (node (lf 9731940489) (lf 139653278580836) (lf 9731940489) (lf 9731940489)) (node (lf 3557187603) (lf 9150611993433217990732) (lf 3557187603) (lf 3557187603)) (node (lf 14698569931) (lf 891794095449096212) (lf 14698569931) (lf 14698569931)) (lf 3187075)) (node (node (lf 8043618172539877081226) (lf 1026915279751790636) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200686117039) (lf 7010429355525432049672) (lf 140200686117039) (lf 140200686117039)) (node (lf 66527500755045) (lf 7305649331493499338784) (lf 66527500755045) (lf 66527500755045)) (lf 1116987274916986924)) (node (node (lf 15235080355) (lf 1035933474257109046) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 891813890416492552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023603) (lf 891813892429758502) (lf 2023603) (lf 2023603)) (lf 1117019160754192486)))) (node (node (node (node (lf 548899) (lf 139648446742556) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 1008926169741606966) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512009) (lf 972852292208951304) (lf 13490512009) (lf 13490512009)) (node (lf 2039929) (lf 7305703380186586021930) (lf 2039929) (lf 2039929))) (node (node (lf 81000833945388945089052676) (lf 136352327729216) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 1144019866924957760) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 891789699013197836) (lf 14698569923) (lf 14698569923)) (node (lf 3162407) (lf 972886377069412422) (lf 3162407) (lf 3162407))) (node (node (lf 14161240211) (lf 837755296490635292) (lf 14161240211) (lf 14161240211)) (node (lf 531458844581576742) (lf 1117012562409242714) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 6510280736) (lf 7305676347593705472022) (lf 6510280736) (lf 6510280736)) (lf 13422878792)) (node (node (lf 2214846491) (lf 864790088797044788) (lf 2214846491) (lf 2214846491)) (node (lf 106115691323553) (lf 7010456377123196321800) (lf 106115691323553) (lf 106115691323553)) (node (lf 69826572574827) (lf 101165807829024) (lf 69826572574827) (lf 69826572574827)) (lf 125351036895239))) (node (node (node (lf 7158066364012550996100) (lf 12080037940) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589989) (lf 7822284280641524072506) (lf 12416589989) (lf 12416589989)) (node (lf 927853687049044106) (lf 666609717644263436) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114718399) (lf 909820590197129258) (lf 17114718399) (lf 17114718399))) (node (node (lf 647215) (lf 13691076684) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 9371900862525073948744) (lf 16040583343) (lf 16040583343)) (node (lf 64877092290582) (lf 6125039689778361270292) (lf 64877092290582) (lf 64877092290582)) (lf 3162431)) (node (node (lf 954862087519248530) (lf 9371810766343270563868) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819325083) (lf 9372026978707803340900) (lf 12819325083) (lf 12819325083)) (node (lf 1035953273856082082) (lf 6051252716781923729434) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1138794)) (node (node (lf 1318945) (lf 8486403092794760036404) (lf 1318945) (lf 1318945)) (node (lf 14295834819) (lf 7453223270889304653832) (lf 14295834819) (lf 14295834819)) (node (lf 1144046262788341934) (lf 7453232293481722200100) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 102263910383674))) (node (node (node (lf 1220741) (lf 13422362678) (lf 1220741) (lf 1220741)) (node (lf 58827831861283) (lf 9371900854828492554298) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731147) (lf 6051252709085342334988) (lf 7449731147) (lf 7449731147)) (node (lf 3326217) (lf 909831590682116158) (lf 3326217) (lf 3326217))) (node (node (lf 7600842271574581133446) (lf 136354072559706) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879686289) (lf 9150620998433449492552) (lf 11879686289) (lf 11879686289)) (node (lf 136904298930377) (lf 828759098391920660) (lf 136904298930377) (lf 136904298930377)) (lf 3342673)) (node (node (lf 85232590831888008332066826) (lf 1144000075715657756) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 6493884492663606050824) (lf 1564735) (lf 1564735)) (node (lf 131407143526567) (lf 7305676349792728727578) (lf 131407143526567) (lf 131407143526567)) (lf 1026906486276390940)) (node (node (lf 1008911880453062800) (lf 981886979388424246) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 954875284611940484) (lf 7305676339897124077576) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 16175186096) (lf 891802893152731172) (lf 16175186096) (lf 16175186096)) (lf 1117004867103031372))) (node (node (node (lf 9731907717) (lf 123157785346106) (lf 9731907717) (lf 9731907717)) (node (lf 26391299309580) (lf 8486403099391829803072) (lf 26391299309580) (lf 26391299309580)) (node (lf 62128917192777) (lf 7010528436916257636364) (lf 62128917192777) (lf 62128917192777)) (node (lf 3227927) (lf 130854232637544) (lf 3227927) (lf 3227927))) (node (node (lf 11879456905) (lf 16107044970) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 9150566961834990714964) (lf 12550824099) (lf 12550824099)) (node (lf 15101288655) (lf 8781559987581718446100) (lf 15101288655) (lf 15101288655)) (lf 10470088732)) (node (node (lf 15944730714125) (lf 7822284272944942678060) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019871287689390) (lf 666607518621007880) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 66527500755017) (lf 6272640670563140157472) (lf 66527500755017) (lf 66527500755017)) (lf 864790093830291508)) (node (node (lf 1351717) (lf 918844280247222326) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 101164197412872) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135255098540210) (lf 101166210678822) (lf 135255098540210) (lf 135255098540210)) (lf 1117024658312331376)))) (node (node (node (node (lf 1204357) (lf 105564659515436) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 1117015860944044086) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 5682263784414951669772) (lf 1663051) (lf 1663051)) (node (lf 8121139288) (lf 891813892698193962) (lf 8121139288) (lf 8121139288))) (node (node (lf 112711552868493) (lf 119860189937736) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243495) (lf 8043699260418551283784) (lf 4228243495) (lf 4228243495)) (node (lf 48933972369429) (lf 8781559983183671934988) (lf 48933972369429) (lf 48933972369429)) (node (lf 3309863) (lf 1071965570348154950) (lf 3309863) (lf 3309863))) (node (node (lf 46731190509587) (lf 1026906483658768412) (lf 46731190509587) (lf 46731190509587)) (node (lf 136902151184565) (lf 1117015860944126048) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101264032) (lf 891813891356016662) (lf 15101264032) (lf 15101264032)) (lf 14228185172)) (node (node (lf 4228112411) (lf 1008905279020384308) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 693629116385280008) (lf 1597507) (lf 1597507)) (node (lf 69826438324327) (lf 7453376406470775062560) (lf 69826438324327) (lf 69826438324327)) (lf 126453166161974))) (node (node (node (lf 2483101701) (lf 112162266251316) (lf 2483101701) (lf 2483101701)) (node (lf 828759099600830600) (lf 9371810782835944980538) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1679437) (lf 6272568601973985820684) (lf 1679437) (lf 1679437)) (node (lf 3195139) (lf 909828291610361904) (lf 3195139) (lf 3195139))) (node (node (lf 1302673) (lf 123159530176596) (lf 1302673) (lf 1302673)) (node (lf 35737416605713) (lf 8855419050058031251528) (lf 35737416605713) (lf 35737416605713)) (node (lf 5973385289) (lf 7305631310497920057364) (lf 5973385289) (lf 5973385289)) (lf 3350935)) (node (node (lf 1237015) (lf 8486403079600620503068) (lf 1237015) (lf 1237015)) (node (lf 855786745484361882) (lf 9150666050922397696102) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 57181383442468) (lf 7010483408616565243930) (lf 57181383442468) (lf 57181383442468)) (lf 16644137080)) (node (node (lf 87046201075363972919820304) (lf 7822338320538517733428) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15369674947) (lf 6272640657369000624136) (lf 15369674947) (lf 15369674947)) (node (lf 1144045712428351662) (lf 7453250307880231714852) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 900825487650652224))) (node (node (node (lf 319495) (lf 15033172022) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 9371954898024021098554) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 7010483400919983849484) (lf 16040714443) (lf 16040714443)) (node (lf 3260685) (lf 1071961177267748926) (lf 3260685) (lf 3260685))) (node (node (lf 3288473613) (lf 15033253984) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833297) (lf 1144024264971468872) (lf 132503030833297) (lf 132503030833297)) (node (lf 136354006204616) (lf 909828289731313684) (lf 136354006204616) (lf 136354006204616)) (lf 3309929)) (node (node (lf 120409073885339) (lf 7084360466799689891884) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823350956087) (lf 7453115184498247565320) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407143297191) (lf 909828290133966874) (lf 131407143297191) (lf 131407143297191)) (lf 94567328563244)) (node (node (lf 2886000675) (lf 102261695397942) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964864132) (lf 8781415865796572561416) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 974931) (lf 8781559996377811468324) (lf 974931) (lf 974931)) (lf 1117012563684425818))) (node (node (node (lf 106507) (lf 131953878499386) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 8486457142587358347328) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901283135817486237712) (lf 7010555458514021908492) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3195163) (lf 891817186803892286) (lf 3195163) (lf 3195163))) (node (node (lf 1543675923) (lf 139654083887216) (lf 1543675923) (lf 1543675923)) (node (lf 29140480991253) (lf 8855473099850629562452) (lf 29140480991253) (lf 29140480991253)) (node (lf 17114603679) (lf 5903651740395191353366) (lf 17114603679) (lf 17114603679)) (lf 11543085067)) (node (node (lf 15944663597068) (lf 8412616112101741101100) (lf 15944663597068) (lf 15944663597068)) (node (lf 1144019321196232862) (lf 6272568599774962565128) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66528037642313) (lf 747685504442744864) (lf 66528037642313) (lf 66528037642313)) (lf 1026919677798285323)) (node (node (lf 10773132750418740527108) (lf 1026930672914726966) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933703852103) (lf 855758701360300040) (lf 48933703852103) (lf 48933703852103)) (node (lf 991351) (lf 855775195645329446) (lf 991351) (lf 991351)) (lf 10469425180))))) (node (node (node (node (node (lf 155653) (lf 119857237147676) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 954875276826345526) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259986953) (lf 891787498379329544) (lf 57729259986953) (lf 57729259986953)) (node (lf 974951) (lf 909818389563260966) (lf 974951) (lf 974951))) (node (node (lf 1269899) (lf 116561118134336) (lf 1269899) (lf 1269899)) (node (lf 11879686285) (lf 8486511185782886891584) (lf 11879686285) (lf 11879686285)) (node (lf 6107603027) (lf 909828289194442764) (lf 6107603027) (lf 6107603027)) (node (lf 3178785) (lf 104460584615998) (lf 3178785) (lf 3178785))) (node (node (lf 10403094675) (lf 7379472334386467536924) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 9150666041026793046100) (lf 101716973625493) (lf 101716973625493)) (node (lf 139653010899102) (lf 6272631657866327261206) (lf 139653010899102) (lf 139653010899102)) (lf 442379)) (node (node (lf 10537361549) (lf 8486484153190006341676) (lf 10537361549) (lf 10537361549)) (node (lf 35738289045536) (lf 675614716265152520) (lf 35738289045536) (lf 35738289045536)) (node (lf 61030076604459) (lf 7453277327278972731424) (lf 61030076604459) (lf 61030076604459)) (lf 105562444922934))) (node (node (node (lf 1597575) (lf 123156845821996) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 1144039658134208566) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 6493920523659648335884) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905708208312) (lf 7453340383171314171946) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 7527046286980775231620) (lf 131954818023496) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 9150503904843137646664) (lf 12819243183) (lf 12819243183)) (node (lf 14564368595) (lf 6272586620770541846548) (lf 14564368595) (lf 14564368595)) (node (lf 3260715) (lf 130849266532432) (lf 3260715) (lf 3260715))) (node (node (lf 10182981046450943836164) (lf 7084387479601361141788) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638576050203) (lf 8855473108646722584676) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 7453376400973216923670) (lf 7181492323) (lf 7181492323)) (lf 15033524320)) (node (node (lf 1319071) (lf 8043618184630142189620) (lf 1319071) (lf 1319071)) (node (lf 1728707) (lf 720650712538939400) (lf 1728707) (lf 1728707)) (node (lf 140203907735783) (lf 909815092638990368) (lf 140203907735783) (lf 140203907735783)) (lf 864793387331960843))) (node (node (node (lf 10000343173) (lf 126455917625396) (lf 10000343173) (lf 10000343173)) (node (lf 101166882259080) (lf 8486403096093294919738) (lf 101166882259080) (lf 101166882259080)) (node (lf 13758980237) (lf 6125012663782550487052) (lf 13758980237) (lf 13758980237)) (node (lf 3318163) (lf 891809490222497840) (lf 3318163) (lf 3318163))) (node (node (lf 1695883) (lf 136353669906516) (lf 1695883) (lf 1695883)) (node (lf 11216124835161333678096) (lf 8486529204579442917448) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53332287332425) (lf 6493992585651732906004) (lf 53332287332425) (lf 53332287332425)) (lf 3195211)) (node (node (lf 1269787) (lf 8486484144393913319452) (lf 1269787) (lf 1269787)) (node (lf 1581237) (lf 5460866824533992112136) (lf 1581237) (lf 1581237)) (node (lf 1892455) (lf 7305649328194964455450) (lf 1892455) (lf 1892455)) (lf 810733704162213916)) (node (node (lf 123708011454621) (lf 8486511179185817124916) (lf 123708011454621) (lf 123708011454621)) (node (lf 14295834757) (lf 7453232278088559411208) (lf 14295834757) (lf 14295834757)) (node (lf 62129454063665) (lf 7453277329477995986980) (lf 62129454063665) (lf 62129454063665)) (lf 1116998270033264704))) (node (node (node (lf 1630343) (lf 16643981366) (lf 1630343) (lf 1630343)) (node (lf 837765199679471754) (lf 1116994970223198266) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843434573) (lf 7010501415318493364236) (lf 62127843434573) (lf 62127843434573)) (node (lf 3244303) (lf 1071965575314260038) (lf 3244303) (lf 3244303))) (node (node (lf 3288604689) (lf 15301689444) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 9150593979034708475980) (lf 1466419) (lf 1466419)) (node (lf 6107578442) (lf 855765298430066708) (lf 6107578442) (lf 6107578442)) (lf 3309935)) (node (node (lf 6862900449933387776138) (lf 954857684640120876) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96111964126363120197550110) (lf 5903624711100845686792) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1108012517094375590) (lf 909811792493494298) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1035922481624170540)) (node (node (lf 15235063971) (lf 981890277923356726) (lf 15235063971) (lf 15235063971)) (node (lf 5302181955) (lf 792708306576998408) (lf 5302181955) (lf 5302181955)) (node (lf 64877763379250) (lf 7453277330577507614758) (lf 64877763379250) (lf 64877763379250)) (lf 1117018061242564708)))) (node (node (node (node (lf 286731) (lf 10469851164) (lf 286731) (lf 286731)) (node (lf 12148056197) (lf 1080980466318344246) (lf 12148056197) (lf 12148056197)) (node (lf 57730333745161) (lf 909801896888844296) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712130791) (lf 91266445082662) (lf 16712130791) (lf 16712130791))) (node (node (lf 42333143932933) (lf 126456722931776) (lf 42333143932933) (lf 42333143932933)) (node (lf 3288719403) (lf 9371972915721065496640) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 855760901994168332) (lf 14698586323) (lf 14698586323)) (node (lf 3293473) (lf 909835981749305414) (lf 3293473) (lf 3293473))) (node (node (lf 12013723795) (lf 7084360458003596869660) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 8486529214475047567450) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843297) (lf 828753600967917590) (lf 1843297) (lf 1843297)) (lf 12886007872)) (node (node (lf 10537312397) (lf 8855473077860397006892) (lf 10537312397) (lf 10537312397)) (node (lf 12953575585) (lf 6125012661583527231496) (lf 12953575585) (lf 12953575585)) (node (lf 58830449360938) (lf 855785095008075808) (lf 58830449360938) (lf 58830449360938)) (lf 116557561364534))) (node (node (node (lf 1335443) (lf 131952938975276) (lf 1335443) (lf 1335443)) (node (lf 12416589991) (lf 1117024657037197366) (lf 12416589991) (lf 12416589991)) (node (lf 120410416455883) (lf 7453151215494289850380) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826908110910) (lf 891806190077001770) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 647179) (lf 123158993305676) (lf 647179) (lf 647179)) (node (lf 16040452267) (lf 8486457146985404858440) (lf 16040452267) (lf 16040452267)) (node (lf 5973270551) (lf 7453178241490100633620) (lf 5973270551) (lf 5973270551)) (lf 3244337)) (node (node (lf 117110136283269) (lf 7379562406379015110684) (lf 117110136283269) (lf 117110136283269)) (node (lf 34088820228122) (lf 1117018059967381604) (lf 34088820228122) (lf 34088820228122)) (node (lf 15369789603) (lf 909809595080851478) (lf 15369789603) (lf 15369789603)) (lf 15436144742)) (node (node (lf 12819095703) (lf 8043681235024925491252) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 6493992579054663139336) (lf 15235342531) (lf 15235342531)) (node (lf 140203907735727) (lf 1071944679627227168) (lf 140203907735727) (lf 140203907735727)) (lf 1026922976333217803))) (node (node (node (lf 11074117765) (lf 139650057355316) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 9371846811632964010042) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 7305604284502109274124) (lf 5436465223) (lf 5436465223)) (node (lf 3227913) (lf 8781560002974881234992) (lf 3227913) (lf 3227913))) (node (node (lf 1433759) (lf 126458467762266) (lf 1433759) (lf 1433759)) (node (lf 16174686383) (lf 9371972920119112007752) (lf 16174686383) (lf 16174686383)) (node (lf 123709622493385) (lf 6494019607249497178132) (lf 123709622493385) (lf 123709622493385)) (lf 3211601)) (node (node (lf 50031738740763) (lf 9150611967044938924060) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482909) (lf 6051162634893771505672) (lf 1482909) (lf 1482909)) (node (lf 61029808136231) (lf 7453232287984164061210) (lf 61029808136231) (lf 61029808136231)) (lf 864776899690758172)) (node (node (lf 1008911880453079196) (lf 864793387331960886) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15369609349) (lf 6494019600652427411464) (lf 15369609349) (lf 15369609349)) (node (lf 62129386946608) (lf 855774096133701668) (lf 62129386946608) (lf 62129386946608)) (lf 1117002668079775816))) (node (node (node (lf 9740205138888510980100) (lf 112162668904506) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 8043681241621995257920) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 828753600296828940) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195157) (lf 118759604551760) (lf 3195157) (lf 3195157))) (node (node (lf 10805715085) (lf 131956831289446) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 8855473095452583051340) (lf 3959873587) (lf 3959873587)) (node (lf 14698569883) (lf 891794097059708948) (lf 14698569883) (lf 14698569883)) (lf 3219847)) (node (node (lf 1286173) (lf 1144008871808253996) (lf 1286173) (lf 1286173)) (node (lf 140200551866543) (lf 7305577260705321746440) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273498697) (lf 7453223284083444187168) (lf 57731273498697) (lf 57731273498697)) (lf 1144008872681259052)) (node (node (lf 12013887651) (lf 105560230330422) (lf 12013887651) (lf 12013887651)) (node (lf 127007486189767) (lf 909828288926007304) (lf 127007486189767) (lf 127007486189767)) (node (lf 1859795) (lf 909828290939273254) (lf 1859795) (lf 1859795)) (lf 1144040758518464614)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98967589650476) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1080983764853276726) (lf 1368103) (lf 1368103)) (node (lf 119310502125705) (lf 74773770665992) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528440295513) (lf 7453277332776530870314) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 81000834017446539126980612) (lf 139650862661696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 9150666030031676768320) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 909804095912099852) (lf 14698569875) (lf 14698569875)) (node (lf 3211559) (lf 108858631127110) (lf 3211559) (lf 3211559))) (node (node (lf 7748434236364146507923) (lf 864776894657511452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 531458844581576726) (lf 9150666044325327929434) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 6510215200) (lf 7453250300183650320406) (lf 6510215200) (lf 6510215200)) (lf 13422911560)) (node (node (lf 2214846487) (lf 900818886352879668) (lf 2214846487) (lf 2214846487)) (node (lf 12953526433) (lf 7305604282303086018568) (lf 12953526433) (lf 12953526433)) (node (lf 69826572574823) (lf 101165808025632) (lf 69826572574823) (lf 69826572574823)) (lf 125351036895243))) (node (node (node (lf 1089541) (lf 102266661453876) (lf 1089541) (lf 1089541)) (node (lf 11879620745) (lf 8412580091001303466042) (lf 11879620745) (lf 11879620745)) (node (lf 981897982156300426) (lf 8781316788803793485836) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 140204243271870) (lf 8781559999676346351658) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 81605370723245044590002182) (lf 131955086458956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 8265123239698251857992) (lf 1450033) (lf 1450033)) (node (lf 64876689539094) (lf 6272613642368306118676) (lf 64876689539094) (lf 64876689539094)) (lf 3211583)) (node (node (lf 954862087049461892) (lf 7822320292945868685340) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12550824091) (lf 9372063007504822370404) (lf 12550824091) (lf 12550824091)) (node (lf 1876069) (lf 6125039693076896153626) (lf 1876069) (lf 1876069)) (lf 16107044875)) (node (node (lf 53330676293661) (lf 8855337974269622157364) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369576643) (lf 738665111048454152) (lf 15369576643) (lf 15369576643)) (node (lf 1080995317645164718) (lf 747687703466000420) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1080966172666970123))) (node (node (node (lf 1351813) (lf 13690830902) (lf 1351813) (lf 1351813)) (node (lf 90067113590792198824411146) (lf 8486484160886587736122) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 6125039685380314759180) (lf 7449731143) (lf 7449731143)) (node (lf 3178765) (lf 104465953325118) (lf 3178765) (lf 3178765))) (node (node (lf 1187857) (lf 139652607492186) (lf 1187857) (lf 1187857)) (node (lf 16174686381) (lf 9371981927318366765128) (lf 16174686381) (lf 16174686381)) (node (lf 1117015867454554312) (lf 7010555462912068419604) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3318163)) (node (node (lf 85232590957989897477251082) (lf 9150666010240467468316) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244535) (lf 828739306377019400) (lf 35738356244535) (lf 35738356244535)) (node (lf 127008828350631) (lf 7453250302382673575962) (lf 127008828350631) (lf 127008828350631)) (lf 1116978477548142603)) (node (node (lf 1335331) (lf 1008908577555300406) (lf 1335331) (lf 1335331)) (node (lf 1026932878649868420) (lf 7453250292487068925960) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 16175186096) (lf 909817290051633188) (lf 16175186096) (lf 16175186096)) (lf 116557561544788))) (node (node (node (lf 13490069641) (lf 125356808634426) (lf 13490069641) (lf 13490069641)) (node (lf 24741830492172) (lf 9150485886046581620800) (lf 24741830492172) (lf 24741830492172)) (node (lf 62127843385361) (lf 7305676342096147333132) (lf 62127843385361) (lf 62127843385361)) (node (lf 3277079) (lf 7453376422963449479230) (lf 3277079) (lf 3277079))) (node (node (lf 11879587985) (lf 16643981418) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 9150593983432754987092) (lf 12550824083) (lf 12550824083)) (node (lf 17114603739) (lf 81370840432660) (lf 17114603739) (lf 17114603739)) (lf 10469212171)) (node (node (lf 18143888187405) (lf 9371810775139363586092) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019871287689374) (lf 5682272789415183171592) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 66528037642341) (lf 828753601639006240) (lf 66528037642341) (lf 66528037642341)) (lf 900818890580885556)) (node (node (lf 29140078338083) (lf 954873077803057206) (lf 29140078338083) (lf 29140078338083)) (node (lf 1035941177416278150) (lf 1071957875511640072) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023543) (lf 1071957877524906022) (lf 2023543) (lf 2023543)) (lf 1144050654123114616)))) (node (node (node (node (lf 1335429) (lf 109962706092076) (lf 1335429) (lf 1335429)) (node (lf 10847144912193109417990) (lf 1035953265466703926) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 50032947060803) (lf 5903624713299868942348) (lf 50032947060803) (lf 50032947060803)) (node (lf 136905775325369) (lf 909828291207708714) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6346382602072256233604) (lf 123158724870216) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 8412634141893413404744) (lf 7449468967) (lf 7449468967)) (node (lf 5906276434) (lf 5682272796012252938260) (lf 5906276434) (lf 5906276434)) (node (lf 3326247) (lf 972888576092667978) (lf 3326247) (lf 3326247))) (node (node (lf 29139004465157) (lf 85769020948508) (lf 29139004465157) (lf 29139004465157)) (node (lf 16711622837) (lf 1144037459111002208) (lf 16711622837) (lf 16711622837)) (node (lf 1859683) (lf 909828289865531414) (lf 1859683) (lf 1859683)) (lf 14228217940)) (node (node (lf 4228112407) (lf 1080962874132054068) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 6051252706886319079432) (lf 5033746499) (lf 5033746499)) (node (lf 69826438324303) (lf 891800692518862880) (lf 69826438324303) (lf 69826438324303)) (lf 9329000502))) (node (node (node (lf 1409392645) (lf 116560312827956) (lf 1409392645) (lf 1409392645)) (node (lf 101166882275492) (lf 7527172404258653405242) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388921869) (lf 6493929530858903093260) (lf 44535388921869) (lf 44535388921869)) (node (lf 3227907) (lf 7453340386469849055280) (lf 3227907) (lf 3227907))) (node (node (lf 1433745) (lf 125358553464916) (lf 1433745) (lf 1433745)) (node (lf 62126769446957) (lf 9150566955237920948296) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120901717) (lf 7453205263087864905748) (lf 8120901717) (lf 8120901717)) (lf 3162439)) (node (node (lf 10256632915856606773254) (lf 9150485866255372320796) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581243) (lf 9372063008604333998182) (lf 1581243) (lf 1581243)) (node (lf 6778798116) (lf 7305631313796454940698) (lf 6778798116) (lf 6778798116)) (lf 17046757502)) (node (node (lf 10625756967207516225552) (lf 8265096207105371308084) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14295867593) (lf 6494001586253917896712) (lf 14295867593) (lf 14295867593)) (node (lf 1974385) (lf 765702101975515172) (lf 1974385) (lf 1974385)) (lf 900825487919087680))) (node (node (node (lf 581639) (lf 15301640246) (lf 581639) (lf 581639)) (node (lf 6862972516324592599178) (lf 8855464078357723643962) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695943) (lf 7305631306099873546252) (lf 1695943) (lf 1695943)) (node (lf 3293453) (lf 909835988728627270) (lf 3293453) (lf 3293453))) (node (node (lf 5435957261) (lf 131956428636256) (lf 5435957261) (lf 5435957261)) (node (lf 16174817457) (lf 9150666034429723279432) (lf 16174817457) (lf 16174817457)) (node (lf 136354476007624) (lf 101165002522644) (lf 136354476007624) (lf 136354476007624)) (lf 3342697)) (node (node (lf 102815008776339) (lf 7379508371979579588652) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823350956063) (lf 630578719991365640) (lf 69823350956063) (lf 69823350956063)) (node (lf 135805189808295) (lf 972878684917268506) (lf 135805189808295) (lf 135805189808295)) (lf 837764098019508268)) (node (node (lf 6644129827) (lf 1116994970222805046) (lf 6644129827) (lf 6644129827)) (node (lf 1630279) (lf 828759097586614280) (lf 1630279) (lf 1630279)) (node (lf 974899) (lf 90166933454884) (lf 974899) (lf 974899)) (lf 1144034161448697946))) (node (node (node (lf 221195) (lf 136351925076026) (lf 221195) (lf 221195)) (node (lf 11611234469) (lf 8855392024062220468288) (lf 11611234469) (lf 11611234469)) (node (lf 101553901350691461298454544) (lf 7305703363693911605260) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3244315) (lf 8781541996272953114686) (lf 3244315) (lf 3244315))) (node (node (lf 1812111379) (lf 139654620758136) (lf 1812111379) (lf 1812111379)) (node (lf 3557179428) (lf 9371981933915436531796) (lf 3557179428) (lf 3557179428)) (node (lf 17114554575) (lf 828747003898052630) (lf 17114554575) (lf 17114554575)) (lf 11543863340)) (node (node (lf 17594132365324) (lf 8486403088396713525292) (lf 17594132365324) (lf 17594132365324)) (node (lf 1581121) (lf 6493929528659879837704) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860044900) (lf 747685506053357600) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 1035926879670681652)) (node (node (lf 10773348923200854310916) (lf 1035937872303685686) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874311) (lf 7969849198544423469064) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121147447) (lf 8781505954281794551846) (lf 8121147447) (lf 8121147447)) (lf 102265050841116))))) (node (node (node (node (node (lf 286725) (lf 123155772080156) (lf 286725) (lf 286725)) (node (lf 12148121765) (lf 1008922871206674486) (lf 12148121765) (lf 12148121765)) (node (lf 57730333810761) (lf 7969885227341442498568) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798647) (lf 7969903258232626429990) (lf 7986798647) (lf 7986798647))) (node (node (lf 1400971) (lf 119859653066816) (lf 1400971) (lf 1400971)) (node (lf 11611185293) (lf 9150593972437638709312) (lf 11611185293) (lf 11611185293)) (node (lf 5704933443) (lf 972878683977744396) (lf 5704933443) (lf 5704933443)) (node (lf 3211553) (lf 1071961172301447230) (lf 3211553) (lf 3211553))) (node (node (lf 12013707411) (lf 9371720694350722990108) (lf 12013707411) (lf 12013707411)) (node (lf 12148056213) (lf 9372026969911710318676) (lf 12148056213) (lf 12148056213)) (node (lf 1144037465285836958) (lf 6493992586751244533782) (lf 1144037465285836958) (lf 1144037465285836958)) (lf 1138742)) (node (node (lf 88521223348365) (lf 8486511174787770613804) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362469408) (lf 675614717875765256) (lf 4362469408) (lf 4362469408)) (node (lf 60480320979018) (lf 792721500716531744) (lf 60480320979018) (lf 60480320979018)) (lf 109960223064118))) (node (node (node (lf 1204363) (lf 125355869110316) (lf 1204363) (lf 1204363)) (node (lf 11879637157) (lf 1117019159478976566) (lf 11879637157) (lf 11879637157)) (node (lf 99740291179273090748661770) (lf 828743704692031500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16711876792) (lf 855777394668585002) (lf 16711876792) (lf 16711876792))) (node (node (lf 253969) (lf 136352864600136) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 8043735289215570313288) (lf 16040468655) (lf 16040468655)) (node (lf 14295916693) (lf 828747003763834900) (lf 14295916693) (lf 14295916693)) (lf 3309867)) (node (node (lf 117108525670547) (lf 7379535384781250838556) (lf 117108525670547) (lf 117108525670547)) (node (lf 32439015923739) (lf 9150621013826612281444) (lf 32439015923739) (lf 32439015923739)) (node (lf 6913024067) (lf 891795194960723990) (lf 6913024067) (lf 6913024067)) (lf 15301927012)) (node (node (lf 10671579287) (lf 7822284277342989189172) (lf 10671579287) (lf 10671579287)) (node (lf 1859779) (lf 720650714149552136) (lf 1859779) (lf 1859779)) (node (lf 132507192058063) (lf 8781559994178788212768) (lf 132507192058063) (lf 132507192058063)) (lf 864793392365174842))) (node (node (node (lf 11074084997) (lf 12080463924) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 900822187169611834) (lf 1400875) (lf 1400875)) (node (lf 13758972044) (lf 6272586616372495335436) (lf 13758972044) (lf 13758972044)) (node (lf 3326211) (lf 8781541988576371720240) (lf 3326211) (lf 3326211))) (node (node (lf 1302663) (lf 139652204838996) (lf 1302663) (lf 1302663)) (node (lf 11879702701) (lf 1026930673317609544) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769429) (lf 7453223277486374420500) (lf 66526963769429) (lf 66526963769429)) (lf 3244363)) (node (node (lf 32437673631771) (lf 9150566931048665137180) (lf 32437673631771) (lf 32437673631771)) (node (lf 1581229) (lf 5534653800828964536328) (lf 1581229) (lf 1581229)) (node (lf 61029942616135) (lf 7453223280784909303834) (lf 61029942616135) (lf 61029942616135)) (lf 85771235541020)) (node (node (lf 123708011454609) (lf 9150593965840568942644) (lf 123708011454609) (lf 123708011454609)) (node (lf 15369576581) (lf 747672310303211528) (lf 15369576581) (lf 15369576581)) (node (lf 62129789796432) (lf 792723701350400036) (lf 62129789796432) (lf 62129789796432)) (lf 1144019867797536832))) (node (node (node (lf 1122313) (lf 17046683702) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 9150666026733141884986) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 7305649320498383061004) (lf 53331750412361) (lf 53331750412361)) (node (lf 3260687) (lf 111063023091786) (lf 3260687) (lf 3260687))) (node (node (lf 5436088337) (lf 131956697071716) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 8486529206778466173004) (lf 3691421747) (lf 3691421747)) (node (lf 6107578394) (lf 855765300040679444) (lf 6107578394) (lf 6107578394)) (lf 3342703)) (node (node (lf 8043492070650799079562) (lf 981879282806997036) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96114251527134608856825886) (lf 6124985639985762959368) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1108016365720617126) (lf 909811794104107034) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 94567328989228)) (node (node (lf 11476983971) (lf 1008911876090232886) (lf 11476983971) (lf 11476983971)) (node (lf 56630151012419) (lf 8781442887394336833544) (lf 56630151012419) (lf 56630151012419)) (node (lf 2023651) (lf 8781442903887011250214) (lf 2023651) (lf 2023651)) (lf 126453166194790)))) (node (node (node (node (lf 548875) (lf 131951865233436) (lf 548875) (lf 548875)) (node (lf 15369412773) (lf 1117009263874179126) (lf 15369412773) (lf 15369412773)) (node (lf 468422745127460934) (lf 909801898499457032) (lf 468422745127460934) (lf 468422745127460934)) (node (lf 17114783975) (lf 1071947978161913894) (lf 17114783975) (lf 17114783975))) (node (node (lf 42334217805837) (lf 12885770304) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 9371981922920320254016) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 7453376395475658784780) (lf 14295916739) (lf 14295916739)) (node (lf 3195173) (lf 909835983359918150) (lf 3195173) (lf 3195173))) (node (node (lf 14161207443) (lf 7379508363183486566428) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 9150612001129799385178) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287299617) (lf 7453232285785140805654) (lf 53332287299617) (lf 53332287299617)) (lf 12885426187)) (node (node (lf 720662262378037388) (lf 9150666019036560490540) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691389105) (lf 6272586614173472079880) (lf 106115691389105) (lf 106115691389105)) (node (lf 1957999) (lf 891813892027105312) (lf 1957999) (lf 1957999)) (lf 119856096297014))) (node (node (node (lf 1597587) (lf 136350985551916) (lf 1597587) (lf 1597587)) (node (lf 11879637129) (lf 1144050653250650166) (lf 11879637129) (lf 11879637129)) (node (lf 120410282221763) (lf 666609716033650700) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523792446) (lf 891806191687614506) (lf 8523792446) (lf 8523792446))) (node (node (lf 385055) (lf 125358016593996) (lf 385055) (lf 385055)) (node (lf 12819226791) (lf 954873079279550536) (lf 12819226791) (lf 12819226791)) (node (lf 7986536471) (lf 693635711844433940) (lf 7986536471) (lf 7986536471)) (lf 3309873)) (node (node (lf 810733704834072708) (lf 8412580074508629049372) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 32438948806682) (lf 1144039658134257764) (lf 32438948806682) (lf 32438948806682)) (node (lf 15504007363) (lf 8781559988681230073878) (lf 15504007363) (lf 15504007363)) (lf 15435874315)) (node (node (lf 1302679) (lf 8265042163909842763828) (lf 1302679) (lf 1302679)) (node (lf 14161633475) (lf 7010501413119470108680) (lf 14161633475) (lf 14161633475)) (node (lf 140203773452463) (lf 828753601907441700) (lf 140203773452463) (lf 140203773452463)) (lf 1035930178205564986))) (node (node (node (lf 1155205) (lf 12482723894) (lf 1155205) (lf 1155205)) (node (lf 58827026554915) (lf 8855392020763685584954) (lf 58827026554915) (lf 58827026554915)) (node (lf 7449747535) (lf 7453178237092054122508) (lf 7449747535) (lf 7449747535)) (node (lf 3260681) (lf 1071953475720249392) (lf 3260681) (lf 3260681))) (node (node (lf 1695903) (lf 14630600794) (lf 1695903) (lf 1695903)) (node (lf 132504104607919) (lf 1035937872572366920) (lf 132504104607919) (lf 132504104607919)) (node (lf 136904298930389) (lf 828755799856988180) (lf 136904298930389) (lf 136904298930389)) (lf 3244369)) (node (node (lf 50031738707987) (lf 9371972895929856196636) (lf 50031738707987) (lf 50031738707987)) (node (lf 1417373) (lf 6124949611188743929864) (lf 1417373) (lf 1417373)) (node (lf 4353927054535982596166) (lf 828755800259641370) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 954848892238331932)) (node (node (lf 8265006124671624773776) (lf 900822184887795766) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15369674885) (lf 828755799051681800) (lf 15369674885) (lf 15369674885)) (node (lf 1974510) (lf 7453376408669798318116) (lf 1974510) (lf 1974510)) (lf 1144024265575612488))) (node (node (node (lf 1188989884648439812) (lf 116560715481146) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 26941055082509) (lf 8265042170506912530496) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418185) (lf 7453232280287582666764) (lf 62127843418185) (lf 62127843418185)) (node (lf 3227925) (lf 12348883024) (lf 3227925) (lf 3227925))) (node (node (lf 11879456909) (lf 136354877866086) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 9150621000632472748108) (lf 12148170915) (lf 12148170915)) (node (lf 14698504347) (lf 909808493958610964) (lf 14698504347) (lf 14698504347)) (lf 9328574471)) (node (node (lf 18143888236565) (lf 7084387488397454164012) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551866527) (lf 7453151213295266594824) (lf 140200551866527) (lf 140200551866527)) (node (lf 66528037642343) (lf 738678305187987488) (lf 66528037642343) (lf 66528037642343)) (lf 837768490630152203)) (node (node (lf 15235113123) (lf 1116998268757737526) (lf 15235113123) (lf 15235113123)) (node (lf 927851487757353094) (lf 101164197216264) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1859763) (lf 101166210482214) (lf 1859763) (lf 1859763)) (lf 136348770959466)))) (node (node (node (node (lf 1106053) (lf 11543167020) (lf 1106053) (lf 1106053)) (node (lf 56628540203047) (lf 1026943867054456886) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270217) (lf 972852293282758664) (lf 14564270217) (lf 14564270217)) (node (lf 66528373178456) (lf 792726999885283370) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 81000834017453136398098442) (lf 112163608428616) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228243499) (lf 9372062987713613070400) (lf 4228243499) (lf 4228243499)) (node (lf 981901281160872082) (lf 7969903243938975268876) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3227943) (lf 1071965570347958342) (lf 3227943) (lf 3227943))) (node (node (lf 1220629) (lf 900805692213346332) (lf 1220629) (lf 1220629)) (node (lf 531454995955236886) (lf 8486529217773582450784) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 53332220182560) (lf 7305703369191469744150) (lf 53332220182560) (lf 53332220182560)) (lf 13691314252)) (node (node (lf 4228128799) (lf 918833285130797108) (lf 4228128799) (lf 4228128799)) (node (lf 12953460897) (lf 7453178234893030866952) (lf 12953460897) (lf 12953460897)) (node (lf 62129856897071) (lf 7453340377673756033056) (lf 62129856897071) (lf 62129856897071)) (lf 125353654517814))) (node (node (node (lf 872488965) (lf 105565196386356) (lf 872488965) (lf 872488965)) (node (lf 12416491657) (lf 8486367067296275890234) (lf 12416491657) (lf 12416491657)) (node (lf 981896882577490058) (lf 5682272791614206427148) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3162371) (lf 93465468338218) (lf 3162371) (lf 3162371))) (node (node (lf 1187979) (lf 136353133035596) (lf 1187979) (lf 1187979)) (node (lf 35737416622125) (lf 8412697192288196706376) (lf 35737416622125) (lf 35737416622125)) (node (lf 1777753) (lf 828750302298767380) (lf 1777753) (lf 1777753)) (lf 3277119)) (node (node (lf 7822230220957683957892) (lf 8043681221830785957916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550758555) (lf 1080990361923174502) (lf 12550758555) (lf 12550758555)) (node (lf 57731139264549) (lf 6272613645666841002010) (lf 57731139264549) (lf 57731139264549)) (lf 16107266160)) (node (node (lf 10625612834976808796176) (lf 9150485879449511854132) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14295867587) (lf 738665112659066888) (lf 14295867587) (lf 14295867587)) (node (lf 1144046262788145326) (lf 7010528450110397169700) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 1116994970222805003))) (node (node (node (lf 73735) (lf 14227767350) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 8486511182484352008250) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 6272613637970259607564) (lf 13893198023) (lf 13893198023)) (node (lf 3195149) (lf 972881985465417790) (lf 3195149) (lf 3195149))) (node (node (lf 1140957193) (lf 125359358771296) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 1080973869248757832) (lf 106114751766673) (lf 106114751766673)) (node (lf 123159866671304) (lf 7453277320681902964756) (lf 123159866671304) (lf 123159866671304)) (lf 3211625)) (node (node (lf 85232590957989897410068490) (lf 9372062967922403770396) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244527) (lf 7010393326728413020168) (lf 35738356244527) (lf 35738356244527)) (node (lf 135805726941383) (lf 828759098794573850) (lf 135805726941383) (lf 135805726941383)) (lf 1116978478823964700)) (node (node (lf 2617548835) (lf 1026922976333217846) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276696379524) (lf 765686708812726280) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 1974448) (lf 7969903257133114802212) (lf 1974448) (lf 1974448)) (lf 1117009263874179083))) (node (node (node (lf 900799099506311300) (lf 126456320278586) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26391299260428) (lf 9371846814931498893376) (lf 26391299260428) (lf 26391299260428)) (node (lf 101553901350691461298487368) (lf 7453250294686092181516) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 3293463) (lf 891817185193279550) (lf 3293463) (lf 3293463))) (node (node (lf 792721505079361672) (lf 17046683754) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 837768498751226002) (lf 9371954912317672259668) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 15101288607) (lf 972858890352525332) (lf 15101288607) (lf 15101288607)) (lf 10470121500)) (node (node (lf 17594132414484) (lf 7822320301741961707564) (lf 17594132414484) (lf 17594132414484)) (node (lf 9371810785588751483038) (lf 5903633718300100444168) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 62129454227529) (lf 7305658338692754096160) (lf 62129454227529) (lf 62129454227529)) (lf 918833289358835764)) (node (node (lf 55528894275619) (lf 981894675969933366) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035941177349128326) (lf 7305766411889671651336) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8523817079) (lf 7305766428382346068006) (lf 8523817079) (lf 8523817079)) (lf 94568469331996)))) (node (node (node (node (lf 1597573) (lf 112161729380396) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 125351439925302) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829040083011) (lf 6051198665889813790732) (lf 58829040083011) (lf 58829040083011)) (node (lf 16712122584) (lf 101166478917674) (lf 16712122584) (lf 16712122584))) (node (node (lf 7526974222789667537028) (lf 125357748158536) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 8486421118188385828936) (lf 7449600047) (lf 7449600047)) (node (lf 48384216547348) (lf 7453160227091591118868) (lf 48384216547348) (lf 48384216547348)) (node (lf 3162411) (lf 111057654382666) (lf 3162411) (lf 3162411))) (node (node (lf 46731190509573) (lf 1080949679992520732) (lf 46731190509573) (lf 46731190509573)) (node (lf 16711688377) (lf 9150666047623862812768) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 972878684648833046) (lf 6913040483) (lf 6913040483)) (lf 14630871130)) (node (node (lf 10805829787) (lf 1116991671687888948) (lf 10805829787) (lf 10805829787)) (node (lf 441397848425676867) (lf 6125039683181291503624) (lf 441397848425676867) (lf 441397848425676867)) (node (lf 110620845065368920025317422) (lf 891800694129475616) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 131950724382774))) (node (node (node (lf 2483134469) (lf 119858847760436) (lf 2483134469) (lf 2483134469)) (node (lf 96768164659336) (lf 7822320309438543102010) (lf 96768164659336) (lf 96768164659336)) (node (lf 5369339978) (lf 7305586270103599759372) (lf 5369339978) (lf 5369339978)) (node (lf 3252619) (lf 855780693203468336) (lf 3252619) (lf 3252619))) (node (node (lf 1695889) (lf 126458065109076) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 8412724213885960978504) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510288969) (lf 720657309608706068) (lf 6510288969) (lf 6510288969)) (lf 3211591)) (node (node (lf 86871553228934) (lf 9150503880653881835548) (lf 86871553228934) (lf 86871553228934)) (node (lf 1532085) (lf 1117024657037197418) (lf 1532085) (lf 1532085)) (node (lf 6980149284) (lf 7453205266386399789082) (lf 6980149284) (lf 6980149284)) (lf 17046683659)) (node (node (lf 123705863954589) (lf 8855392017465150701620) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369609417) (lf 828753600028393480) (lf 15369609417) (lf 15369609417)) (node (lf 62129856913489) (lf 765702103586127908) (lf 62129856913489) (lf 62129856913489)) (lf 1035933476740448320))) (node (node (node (lf 1122439) (lf 15435874358) (lf 1122439) (lf 1122439)) (node (lf 783720904639398026) (lf 9150611983537613340730) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714439) (lf 7453205258689818394636) (lf 16040714439) (lf 16040714439)) (node (lf 3326221) (lf 108863999836230) (lf 3326221) (lf 3326221))) (node (node (lf 2214731785) (lf 136354475212896) (lf 2214731785) (lf 2214731785)) (node (lf 16174686353) (lf 9372026963314640552008) (lf 16174686353) (lf 16174686353)) (node (lf 1117015867454554312) (lf 101165002719252) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3162479)) (node (node (lf 120407194820755) (lf 837764092583657516) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576148527) (lf 8781280757807751200776) (lf 34638576148527) (lf 34638576148527)) (node (lf 1108016365720846534) (lf 7453340374375221149722) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 864785695783780396)) (node (node (lf 11208532131) (lf 900825483422728246) (lf 11208532131) (lf 11208532131)) (node (lf 5302198343) (lf 7010555456314998652936) (lf 5302198343) (lf 5302198343)) (node (lf 811091) (lf 828755801064947750) (lf 811091) (lf 811091)) (lf 1117015862219309152))) (node (node (node (lf 352267) (lf 139650460008506) (lf 352267) (lf 352267)) (node (lf 11611234445) (lf 9150539929242110165056) (lf 11611234445) (lf 11611234445)) (node (lf 101553901350691461164236816) (lf 7453277316283856453644) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3277083) (lf 909831583702794302) (lf 3277083) (lf 3277083))) (node (node (lf 1812127763) (lf 6641602571436743295004) (lf 1812127763) (lf 1812127763)) (node (lf 3557179412) (lf 1080980466318524500) (lf 3557179412) (lf 3557179412)) (node (lf 17114554527) (lf 7305604289999667413014) (lf 17114554527) (lf 17114554527)) (lf 12080701492)) (node (node (lf 88521223397525) (lf 8855392013067104190508) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356162593) (lf 7010438362724686807048) (lf 35738356162593) (lf 35738356162593)) (node (lf 13282160193960349040712) (lf 7305676353091263610912) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 98965375500340)) (node (node (lf 11611185315) (lf 1080973869248479286) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453641) (lf 855758702970912776) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523800679) (lf 7453376409769309945894) (lf 8523800679) (lf 8523800679)) (lf 105563585773596))))) (node (node (node (node (node (lf 548869) (lf 125354795368476) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 1026937269984591926) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852041) (lf 891787499989942280) (lf 48933703852041) (lf 48933703852041)) (node (lf 974903) (lf 909818391173873702) (lf 974903) (lf 974903))) (node (node (lf 1663115) (lf 123158187999296) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 1026926275271098432) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 745555) (lf 101164465848332) (lf 745555) (lf 745555)) (node (lf 3244321) (lf 8781623061066245931070) (lf 3244321) (lf 3244321))) (node (node (lf 14161191059) (lf 810733698457960476) (lf 14161191059) (lf 14161191059)) (node (lf 828761849185206420) (lf 9372062998708729348180) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 139653010800798) (lf 7305649325995941199894) (lf 139653010800798) (lf 139653010800798)) (lf 12482723851)) (node (node (lf 10805813397) (lf 8855464070661142249516) (lf 10805813397) (lf 10805813397)) (node (lf 12953575609) (lf 5903651732698609958920) (lf 12953575609) (lf 12953575609)) (node (lf 60480320978986) (lf 792721502327144480) (lf 60480320978986) (lf 60480320978986)) (lf 109960491499574))) (node (node (node (lf 1335435) (lf 126455380754476) (lf 1335435) (lf 1335435)) (node (lf 12416508069) (lf 1144040757645852726) (lf 12416508069) (lf 12416508069)) (node (lf 99740291233317385788735498) (lf 7010429357724455305228) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2089087) (lf 8781505956480817807402) (lf 2089087) (lf 2089087))) (node (node (lf 385041) (lf 139651399532616) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 8265096218100487585864) (lf 11745452199) (lf 11745452199)) (node (lf 14564368533) (lf 7010456383720266088468) (lf 14564368533) (lf 14564368533)) (lf 3178801)) (node (node (lf 117110136283283) (lf 9150422815860589019164) (lf 117110136283283) (lf 117110136283283)) (node (lf 34088820293674) (lf 9371981942711529554020) (lf 34088820293674) (lf 34088820293674)) (node (lf 15504023779) (lf 891795196571336726) (lf 15504023779) (lf 15504023779)) (lf 15301640203)) (node (node (lf 12819095707) (lf 8265006135112823734324) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 6125057697579801018376) (lf 13624729795) (lf 13624729795)) (node (lf 132507192058031) (lf 87967910199328) (lf 132507192058031) (lf 132507192058031)) (lf 900822189115768890))) (node (node (node (lf 1122437) (lf 131953475846196) (lf 1122437) (lf 1122437)) (node (lf 32438747504683) (lf 8855337977568157040698) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 828747003226963980) (lf 1695823) (lf 1695823)) (node (lf 3178761) (lf 909823887121399856) (lf 3178761) (lf 3178761))) (node (node (lf 1433735) (lf 123159932829786) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 8855464086054305038408) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426865737) (lf 828753600833699860) (lf 66526426865737) (lf 66526426865737)) (lf 3342667)) (node (node (lf 50031738724379) (lf 9150593952646429409308) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581213) (lf 5682227753418909384712) (lf 1581213) (lf 1581213)) (node (lf 61029942616103) (lf 828753601236353050) (lf 61029942616103) (lf 61029942616103)) (lf 837755296490422283)) (node (node (lf 864779649745649808) (lf 9371954894725486215220) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15369674957) (lf 7969741112153366380552) (lf 15369674957) (lf 15369674957)) (node (lf 62129789796400) (lf 909828290805055524) (lf 62129789796400) (lf 62129789796400)) (lf 1080973871060746312))) (node (node (node (lf 1188959098322862084) (lf 105565599039546) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131685) (lf 9372062984415078187066) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843434569) (lf 7453223273088327909388) (lf 62127843434569) (lf 62127843434569)) (node (lf 3293455) (lf 972888582535184458) (lf 3293455) (lf 3293455))) (node (node (lf 5436219409) (lf 136354743648356) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 8855464088253328293964) (lf 3959857203) (lf 3959857203)) (node (lf 50033282596890) (lf 8781505944386189901844) (lf 50033282596890) (lf 50033282596890)) (lf 3252619)) (node (node (lf 8043618172539944263818) (lf 1008900880973873196) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140200686117051) (lf 6272559592575707807752) (lf 140200686117051) (lf 140200686117051)) (node (lf 62129454243941) (lf 6125057710773940551712) (lf 62129454243941) (lf 62129454243941)) (lf 1116987273641295883)) (node (node (lf 12013854883) (lf 1026926274868150326) (lf 12013854883) (lf 12013854883)) (node (lf 6912860231) (lf 855785093397463048) (lf 6912860231) (lf 6912860231)) (node (lf 2023635) (lf 855785095410728998) (lf 2023635) (lf 2023635)) (lf 1080990363735162982)))) (node (node (node (node (lf 286739) (lf 136349911810076) (lf 286739) (lf 286739)) (node (lf 15369281669) (lf 1144030862041055286) (lf 15369281669) (lf 15369281669)) (node (lf 14564270279) (lf 8781559980984648679432) (lf 14564270279) (lf 14564270279)) (node (lf 139654621749478) (lf 7010555475006696325162) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 80999653353768227677749252) (lf 131954281152576) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 1080969471202246720) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 891789697402585100) (lf 14295916691) (lf 14295916691)) (node (lf 3227941) (lf 8781560015069509140550) (lf 3227941) (lf 3227941))) (node (node (lf 12013756563) (lf 9371756723147742019612) (lf 12013756563) (lf 12013756563)) (node (lf 65425170161687) (lf 1035947768177016922) (lf 65425170161687) (lf 65425170161687)) (node (lf 6510280784) (lf 6494019608349008805910) (lf 6510280784) (lf 6510280784)) (lf 12886040640)) (node (node (lf 1302559) (lf 9372062976718496792620) (lf 1302559) (lf 1302559)) (node (lf 106115691389089) (lf 6493947543058389352456) (lf 106115691389089) (lf 106115691389089)) (node (lf 62129856929895) (lf 909828290536620064) (lf 62129856929895) (lf 62129856929895)) (lf 123154631229494))) (node (node (node (lf 1597603) (lf 139649520484396) (lf 1597603) (lf 1597603)) (node (lf 12416508041) (lf 7379562422871689527354) (lf 12416508041) (lf 12416508041)) (node (lf 120410416439491) (lf 7969660049559096819724) (lf 120410416439491) (lf 120410416439491)) (node (lf 17114783983) (lf 909820588586516522) (lf 17114783983) (lf 17114783983))) (node (node (lf 647199) (lf 126457528238156) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 9150539933640156676168) (lf 16040452263) (lf 16040452263)) (node (lf 64877092290630) (lf 6051252713483388846100) (lf 64877092290630) (lf 64877092290630)) (lf 3326257)) (node (node (lf 954848892909928580) (lf 9150449837458353291292) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819325099) (lf 9150666049822886068324) (lf 12819325099) (lf 12819325099)) (node (lf 15504007331) (lf 82470352060438) (lf 15504007331) (lf 15504007331)) (lf 15436177510)) (node (node (lf 1564831) (lf 8412616116499787612212) (lf 1564831) (lf 1564831)) (node (lf 15235375299) (lf 7305649318299359805448) (lf 15235375299) (lf 15235375299)) (node (lf 1144046262788341966) (lf 7305658340891777351716) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 102261695397899))) (node (node (node (lf 11074183301) (lf 12885426230) (lf 11074183301) (lf 11074183301)) (node (lf 58827831894059) (lf 9150539925943575281722) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 693631313797922828) (lf 5302214727) (lf 5302214727)) (node (lf 3293449) (lf 891817192172601406) (lf 3293449) (lf 3293449))) (node (node (lf 1695919) (lf 131956025983066) (lf 1695919) (lf 1695919)) (node (lf 12953460909) (lf 8855473093253559795784) (lf 12953460909) (lf 12953460909)) (node (lf 136903762026697) (lf 7453250299084138692628) (lf 136903762026697) (lf 136903762026697)) (lf 3293521)) (node (node (lf 85231410240267290920763402) (lf 1116978477548781596) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864793395117523100) (lf 6272523563778688778248) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 131407143526599) (lf 7010528444612839030810) (lf 131407143526599) (lf 131407143526599)) (lf 1008892087498440732)) (node (node (lf 1008911880453079184) (lf 954865381221548086) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1026937276964864194) (lf 7010528434717234380808) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 16175186096) (lf 891802891542118436) (lf 16175186096) (lf 16175186096)) (lf 1117004865827602443))) (node (node (node (lf 1188989885118226438) (lf 119859250413626) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 26391299309604) (lf 8412616123096857378880) (lf 26391299309604) (lf 26391299309604)) (node (lf 62128917192781) (lf 828755799320117260) (lf 62128917192781) (lf 62128917192781)) (node (lf 3162391) (lf 118759604682840) (lf 3162391) (lf 3162391))) (node (node (lf 10805715081) (lf 139653412798566) (lf 10805715081) (lf 10805715081)) (node (lf 12148170899) (lf 9150666036628746534988) (lf 12148170899) (lf 12148170899)) (node (lf 120410617757850) (lf 909808495569223700) (lf 120410617757850) (lf 120410617757850)) (lf 136348770959367)) (node (node (lf 18143888236557) (lf 9371783753541599313964) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299262110) (lf 666607517010395144) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 62129454243913) (lf 738678306798600224) (lf 62129454243913) (lf 62129454243913)) (lf 864790088797028363)) (node (node (lf 8338730055520019054755) (lf 1144019866924613686) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 972878683709308936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1728691) (lf 972878685722574886) (lf 1728691) (lf 1728691)) (lf 139647305891946)))) (node (node (node (node (lf 1138821) (lf 102266124582956) (lf 1138821) (lf 1138821)) (node (lf 10846928735012479320070) (lf 123152416636982) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 118760746303624) (lf 5534689831825006821388) (lf 118760746303624) (lf 118760746303624)) (node (lf 8121139304) (lf 855785095679164458) (lf 8121139304) (lf 8121139304))) (node (node (lf 112710479126669) (lf 116561655005256) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468971) (lf 7822338331533634011208) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 909804097522712588) (lf 1744981) (lf 1744981)) (node (lf 3260711) (lf 972886378143219782) (lf 3260711) (lf 3260711))) (node (node (lf 29139004465171) (lf 954848888547098652) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526453) (lf 1035951066711900256) (lf 12953526453) (lf 12953526453)) (node (lf 15101272225) (lf 7453277321781414592534) (lf 15101272225) (lf 15101272225)) (lf 13691347020)) (node (node (lf 2080595991) (lf 981883680853508148) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 693629114774667272) (lf 106115288670369) (lf 106115288670369)) (node (lf 69826572574799) (lf 855771897110446112) (lf 69826572574799) (lf 69826572574799)) (lf 126452897726518))) (node (node (node (lf 1409359877) (lf 109963242962996) (lf 1409359877) (lf 1409359877)) (node (lf 12416589961) (lf 9150449853951027707962) (lf 12416589961) (lf 12416589961)) (node (lf 981897982089117834) (lf 6051207673089068548108) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3187075) (lf 891813893100847152) (lf 3187075) (lf 3187075))) (node (node (lf 1187975) (lf 119860995244116) (lf 1187975) (lf 1187975)) (node (lf 62126769446959) (lf 981894677043822664) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510288981) (lf 7010483405318030360596) (lf 6510288981) (lf 6510288981)) (lf 3309887)) (node (node (lf 954862087519248516) (lf 8412616103305648078876) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015911211163) (lf 1117019159479009382) (lf 105015911211163) (lf 105015911211163)) (node (lf 6980149346) (lf 828750302701420570) (lf 6980149346) (lf 6980149346)) (lf 16644104312)) (node (node (lf 10625756950164884652048) (lf 9371846808334429126708) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15369609411) (lf 8781388844198808289288) (lf 15369609411) (lf 15369609411)) (node (lf 9372026984762097385646) (lf 7305676355290286866468) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 1116994971498381370))) (node (node (node (lf 188423) (lf 14630469686) (lf 188423) (lf 188423)) (node (lf 90068884532267570048622602) (lf 1008908578226700346) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695947) (lf 828750301761896460) (lf 1695947) (lf 1695947)) (node (lf 3244301) (lf 104465953521726) (lf 3244301) (lf 3244301))) (node (node (lf 2214731789) (lf 126458870415456) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607917) (lf 1117002666804592712) (lf 132504104607917) (lf 132504104607917)) (node (lf 136354476007636) (lf 891813891221798932) (lf 136354476007636) (lf 136354476007636)) (lf 3228009)) (node (node (lf 120407060603027) (lf 810742494550982700) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956091) (lf 7305541231908302716936) (lf 69823350956091) (lf 69823350956091)) (node (lf 135805726941351) (lf 7453277323980437848090) (lf 135805726941351) (lf 135805726941351)) (lf 810742494416699403)) (node (node (lf 2885984291) (lf 1035930175722176566) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276964814980) (lf 765686710423339016) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 974947) (lf 909817291662245924) (lf 974947) (lf 974947)) (lf 1117009265149542484))) (node (node (node (lf 1138699) (lf 12483117114) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 8265096213702441074752) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 765688909446594572) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3162395) (lf 7969885257028256448574) (lf 3162395) (lf 3162395))) (node (node (lf 1204243) (lf 136355548954736) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 1035944469642133588) (lf 1482805) (lf 1482805)) (node (lf 17114603727) (lf 1071938082557460500) (lf 17114603727) (lf 17114603727)) (lf 11543830572)) (node (node (lf 17594132414476) (lf 8043681230626878980140) (lf 17594132414476) (lf 17594132414476)) (node (lf 1144019871287591070) (lf 6124994647185017716744) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 66527500738633) (lf 7453232291282698944544) (lf 66527500738633) (lf 66527500738633)) (lf 981883684142137396)) (node (node (lf 55528894341157) (lf 1008916274136809526) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 7453340364479616499720) (lf 1646665) (lf 1646665)) (node (lf 8121147495) (lf 7453340380972290916390) (lf 8121147495) (lf 8121147495)) (lf 98966515908636)))) (node (node (node (node (lf 1204359) (lf 116559775957036) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 1080989262411497526) (lf 15503515811) (lf 15503515811)) (node (lf 58829979623499) (lf 6124985642184786214924) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712122552) (lf 972878685991010346) (lf 16712122552) (lf 16712122552))) (node (node (lf 7527046280383705464964) (lf 126457259802696) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 918844282260521032) (lf 11879702699) (lf 11879702699)) (node (lf 5704925204) (lf 6051225691885624573972) (lf 5704925204) (lf 5704925204)) (node (lf 3195179) (lf 972888577166475338) (lf 3195179) (lf 3195179))) (node (node (lf 46732801187861) (lf 1116978477548355612) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261812) (lf 9372063005305799114848) (lf 136352328261812) (lf 136352328261812)) (node (lf 7181475939) (lf 7453340372176197894166) (lf 7181475939) (lf 7181475939)) (lf 15033491552)) (node (node (lf 10805829783) (lf 1144013269854765108) (lf 10805829783) (lf 10805829783)) (node (lf 1630403) (lf 7305631303900850290696) (lf 1630403) (lf 1630403)) (node (lf 110621361578709332567638062) (lf 8781541979780278698016) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 136348770959414))) (node (node (node (lf 2483200005) (lf 123157382692916) (lf 2483200005) (lf 2483200005)) (node (lf 101166211170440) (lf 8043681238323460374586) (lf 101166211170440) (lf 101166211170440)) (node (lf 5167988748) (lf 7453160222693544607756) (lf 5167988748) (lf 5167988748)) (node (lf 3260675) (lf 7453376415266868084784) (lf 3260675) (lf 3260675))) (node (node (lf 1302667) (lf 14227947604) (lf 1302667) (lf 1302667)) (node (lf 11216124826914795126800) (lf 9150593976835685220424) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8120967257) (lf 7969714097152671875092) (lf 8120967257) (lf 8120967257)) (lf 3227975)) (node (node (lf 86871553228934) (lf 8855392004271011168284) (lf 86871553228934) (lf 86871553228934)) (node (lf 1532077) (lf 1144050653250650218) (lf 1532077) (lf 1532077)) (node (lf 15369789605) (lf 720660608143589402) (lf 15369789605) (lf 15369789605)) (lf 17046790270)) (node (node (lf 106113677893777) (lf 9150539922645040398388) (lf 106113677893777) (lf 106113677893777)) (node (lf 13758963845) (lf 7010510420318724866056) (lf 13758963845) (lf 13758963845)) (node (lf 62129856913457) (lf 7010555471708161441828) (lf 62129856913457) (lf 62129856913457)) (lf 105560230330379))) (node (node (node (lf 1237127) (lf 868406) (lf 1237127) (lf 1237127)) (node (lf 837765199746654346) (lf 9371972912422530613306) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1958095) (lf 720652911562194956) (lf 1958095) (lf 1958095)) (node (lf 3162383) (lf 972886383511928902) (lf 3162383) (lf 3162383))) (node (node (lf 3288473609) (lf 139653010145376) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607889) (lf 9372062992111659581512) (lf 132504104607889) (lf 132504104607889)) (node (lf 1794139) (lf 7305766418486741418004) (lf 1794139) (lf 1794139)) (lf 3244399)) (node (node (lf 120409073901723) (lf 864785690750533676) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576148511) (lf 5534689829625983565832) (lf 34638576148511) (lf 34638576148511)) (node (lf 1108016365720846502) (lf 7453376403172240179226) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 981879286095626284)) (node (node (lf 11476967587) (lf 918839882200645686) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 7305703361494888349704) (lf 56630151028807) (lf 56630151028807)) (node (lf 811059) (lf 7453250308979743342630) (lf 811059) (lf 811059)) (lf 1035953267949748324))) (node (node (node (lf 614411) (lf 109964048269376) (lf 614411) (lf 614411)) (node (lf 11879686309) (lf 9371900858127027437632) (lf 11879686309) (lf 11879686309)) (node (lf 1728595) (lf 792710507210866700) (lf 1728595) (lf 1728595)) (node (lf 3293467) (lf 909831585313407038) (lf 3293467) (lf 3293467))) (node (node (lf 5570256915) (lf 774704901438930972) (lf 5570256915) (lf 5570256915)) (node (lf 3557064724) (lf 1117009263874359380) (lf 3557064724) (lf 3557064724)) (node (lf 139653010899150) (lf 7453178242589612261398) (lf 139653010899150) (lf 139653010899150)) (lf 12080734260)) (node (node (lf 10805813403) (lf 9150539918246993887276) (lf 10805813403) (lf 10805813403)) (node (lf 4362584112) (lf 7305586267904576503816) (lf 4362584112) (lf 4362584112)) (node (lf 13282196226605860044872) (lf 7453250305681208459296) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 1116991671687872523)) (node (node (lf 12148056227) (lf 1117002666804314166) (lf 12148056227) (lf 12148056227)) (node (lf 57730333745223) (lf 8781505937789120135176) (lf 57730333745223) (lf 57730333745223)) (node (lf 1040503) (lf 891803991053746214) (lf 1040503) (lf 1040503)) (lf 109961632350236))))))
set_option maxRecDepth 524288 in
private def p28657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c37386eb0c961984354806b206302cc15f84671cf93e7e6a58d57189a354c02c829900f209a47cf502f9f5a0962816c5172057068c2834fdb9fb62f4a7d6cfad0cf93e7603d805905320c3468b8b811a2630fc06f832303b200d412c8f9d0d411ade36986b6a05337ac813c30d1a3540960cd8f2e8d8f1ae436350238dd219da810c07901b209b401e808ea03f1b9c375868f0d2a1aa40fd8219203b159c15f501b81f204ea80cc02d07ad04f60cf813ca02f067c0684f8b9f16096275cc0851d713c6e05985c11e35138627085e2a02b016410c46658cca02ca7e4c0591f91404e02c830d1ea940462438eba9edf12042f149239ede024a488c91106b2248a807c1d5042d403616580d0a017170423c5009861a3c82803c6bb0c8d40160b581c69f5f3ebc0dd50038736109a800c00500cd3d567aa80b29fff0a4c79046c38dd61b0a7fec085053e0342219c0870865197e02a80b30cbe1ba4323806b000a3c9216cc2d901a13fee1cb81c6886f021c21b4ff980c20a840684ff7861a3cba7fac45f0a113fce12c800f029d3fc630385e29fdf00d40494fed9f021a827f5c0df089e18f27f4c05507fa0fa27f3c6c908f13f9607685d48cd319a405944278b06109a7f1c35303693f867c086cc8c7b100c02a863c861f099c15e4309861e0c242f14fdf864a178a7eec65f016525b64b6897306c2257a78dcf1b05853c9679282189f970c347e54fdb81be3cba7ecc39f094e0f427e8c0551fa13f5e7c086aa87db0e7c1f64fd581ba3f4e02a806e9fa300e40334fcf81ba0a347974fcd86fa0b0a7e5c2991e5f01547ae86d30d32085c00780051e5d3d7602a864f0cea3d727aacf5504351ad637086b49f9303f40cb807d06460c340a78fb71eae19ea79cc01301663ce431c4fc78da61a927e2c1011f813f0e15285b89f83017c0d6813e9f2304047c84f6f9ede02ca7dfc66101653cee19180b31e76053a281c0b308f6140c32f4fbd854a17327ddcf8303693ee67c086569f6f03f409d42538646094a7dac48709c92b96585841f15c93ece03e82529f630d5c1bf4faf9eae1a1a7d6c6e10d453eae35286d30cb53ea604080ed05023de27d3c8451f4b22fc08f880a9e3302cc78c80689f473d5c3504fa18cce02ca772c2e705f91a7634e8ee505793e7e0ec8f759eea3c827cec6e70c96019a7cdc5ff0c593e662b486169f2f0bac1b083289e9f03ac7a74f9585ce0ca27c9c0e90c853c5e05c80bf1e2d3e4602f81ab02793e3e1c780ef038d3e3612a8f8b81663ce434f4f898dd21a727c3c37b05853e1637386949f071a1c7c0c6e70c953dee02c8f7a9eff142c0dc4f7d85ce0bea7acc69f1eb20afa76dc0431db53dee01b80668cab1bac32a4f1d9e3a0afa7bcc04b01353dde03e805903b23d9c7bac2550d263dce375869e9eab3d5434a4f7180b23d9a7b7c65f0dd2194a7a8c0d904da0afa321c0810082026a31bc6910d3218dc32186470d823d4235fc663016518f6059865f0cc618dc31e86470d7e3d467a8806a9edb1b9c35f4f6b8d223d9a7b4c6990da61b027b3c1d904313d960d58f6380be05027b0c0d1004a04fa7afc8eb11f216644784f5d80ce000c09d4f5b8caa3d6637586a89ea73d4c0594f578dce19c27aac6e70cc53d4e3328ed902751ab632186ac9ea3001c1f44f4f8102061478b466f8dd219ba7a6c057007203747a5c0671e9302cc78ccf190c8d3d1e370867c9e573cac3484f45832e04ea7a1c6e90d213d0637586789e7f115c28446bb8dd21aea79ec0b31e7719e479cc6eb0cc13cde34181b69e6b06d40598f190d05059e04181669e67040409e4f318ce61b8434b4f2f8276019c796c66f1e571ba4323466b8dd619aa791c0851e453b560438ed49e53190c34c4f278a3e1612792c6990166190c3334f238552097a790c1d9042d3c7e15e8f1d81663c6e3538f198dd2197a78bc04901353c562fe862a82d3020c0b44f1388b614221b9c5f50c2d0dc61b980cb06e13c462d186329e1f079c0f485f09e1b1824785c31d0c3d3c26267861c9e0f17d43164f0589021272781c60307c212ba780c1af06ea3bfe06785069dfb07840184efb8c0218b277cc1b307013bde30486329deb044408785f085bf070c28c42cd85be0b340684ef3805600b42984ef183da0aac12e4eef8552096a776c2a704b93bae266861c9dd312e4576c48109352bae00c802d07a109ee0ef827b04b52ba60438455074e10da573cae715d2159c2b98aec95d32bbc2b48aea95cf2ba4573856d15c930467748c1107f63012774cedf18260ffc6014ee7857e1a44772c6e90d4d3b8e05c80bd0a013b8622d81ad0a011ac637486b09dbf10141fc8c069dbb018c1f64edb80ba03bc03a4ed98dc219ca0f1c0c3019200c20f0c1e103c617c276bc06308aa0fb276ac457086d3b4e181812c9da3018c30e860b07e93b3e0778ecd833e071a765c5cd0baa3b261528ec788be0342762c1a30a01188e30586229d8703bc0e8c05d082a01d20e5c1d10172072a760c4d10c493afe30486209d7b03cc17045038dd21b2227fc503019a13fa75dc41f09c53ae6155825e9d6f079412d4eb5883e139a759c5591d4d3ac608881649d5f17ec30c4ead891a123c0184eab8c32176c17d45cb8576172a754c2eb06a60c9a753c1e5054e088a752c48709c52b8e236847115c5) (ReplayFast.packedGroup 6 0x3d9e02a819101be00dc0b680669e8b01647ff4f3381fa015c7a2469983221a62790c1a11f1d3bc63058f089ddf02147784eed810a3bb276bc0851ddd09ee042827a81470204051409f8102027a759c0611d6510c60438430886b021c21a422380c2088a131c08504c5096e042825a84bb021412e425f810a097a75bc0851d6d0986042826087df018c1f7407580ba01d204ec0810139026e040809a81430204050413f80be04fa758c0831d610596041816482c7020c0b143f180c60fc21f9c06307e53b4e305861c9d870e9c76b4ea7808e3b0a71dc0611d4d19f60c2867c8d3b38242268e028d231a7412a467781c606440ec807b051a016407d816d006e3dec32386e90c6a19dc34880130d3205447b38f210a4a12241928d2d8c0a178a033cfbb00cd1a9e5b6817116b11a960cf869f80be3cca34cc07b01f605b40a746979f8a333a34ac0df1ef519f60758081026a026a33cc0eb01020a1404d413d80be04f2035c06b0283017c0d681408ce71044714467180b21a8480f869e8ccf03dc080830f0cc7198c0b7816d1855198e62e81711975198611a8c668c870a3c321464b9b1e05b466c464381c60df415e450584aa1a7c35286eb0da61aa432d82bd011e0dec802446584d2099c63343f580be067c0a0430f80fa0664191902f029d02ce03e86890d0a1b8437586a30cf23fca035c06b016637dc71d8e231aba01ec18743ed9b9208d4728430f9ca20c3c0738e7c861f076414682351b9239fc13382550d3e1bac73e86a90b860afa059c0b31aae378c7098d1700f60c8c14c81d904b21a8410cc6e70ce20f72059c28f04320c3c1f68d531a2631d403d8199061a02cc6dc82351c3502ce06c805903aa09b401e82170d321a4436986e90cce196c35380b301260afc2318e2e87db0a3c03e81d907da33fc61f832304b21a8434f86e70dd61a3c34a86a91a3609a406c81d900b208d4684803d1ece0afc0fd85671a550fb618681d900fa016414783ed189a09a47ba43ed861a076403e8059051e0c8c81b430f851e377c6a58d0d18da01f40cc832301fa036413482570d3e1a9437586d30d5219fc0a7816b02de35dc07782bd06f6068c0e3421984320c3c6a98d13061a0f7433986e10d2e0a3c70d8059046a403c6dc430f851e0c3c67f830d03b201f402c8f210d2a1b9c350825504ce351411a8d58861f076403e8059051e0c8c12c86a10d3e1a9437386eb0da61a54354867f061e039c8048d28861f0c8c0cc8059051e3c84814830d07da08d46808d0906fa0c3a1f6cfdb01d2190c1328d2b057e170c69443dd833201641868fb68433352c10c836581ce380a10ccd0d01fa06646ef832300fa0a3c10c816b029e19f437086a304b2075c6d882351bd50866074828f0c8618ec132869f0dd61aa415f8e0700df170c701406b80d60d946fb8e3b1aba388c5fb8d1f1ca23a940374135868a071a037c19701be076403d828d00b20f746ca846502d605b4670813504aa1a8434f86e70dd6192c33086a9206201ba09ac0df03b20a3402c808104ca099c6e4804b0136028c05b80bd060639f410c86e70cc602cc2258e73026a01641f683f50c8e150c3748f6a826b00bc0168211078e04d21f6c06f07ee0fb210cc0590c961a54037821907ee0ff42a183f31ce5119607e819700f601640a8867b0cf21b9c375864b0cc21a1403780b3036e119473e43dd81fa065c06f81d900f60a3402c85051eee09542a186a10d3e1a9437386eb0da6192c330867f1ef63f44033806f016605446708dc900660fdc1ee844702d63b4c739801f005a0fba282c0eb01be01ec040826504ce3d3c6e48ce100963dec04d864702d61ba433b815086cb0d946f18ddf1786352c686807d0646066407e85051d4a0552359c62709fd076e0ed85e28c7701f4040825904ae075c1328f791b61141606f8055064601f4147867b0cfa1b9c370864b0d4614122cbc05500cd1416800825886cb01ac0408059053218ec814830d19fe345c5c08d1300f6066406f832303b20964350869f0d4a1b9c37586d30c961a3c34a86610d0a1aa4359867f043202cc2a184471f3a137c7cf8d0106fa3f341b282bd0b76165c313826504ce34b468485b7009602ec065809b0a0a05ac7bf4f9f833203ac0d18f9f06f6071c7edc07b02d606140a780fb19393e7e06f8299057a09947a78f7b19393e7603d815502a603dc00180fb02d63274024812d05ee0c0c684826703f118ee14c863b172a355c67f80df204918ee14c805900f640e40cc82991fb6384a160c1a30a2e0722035c06b0c763e746f18ddf1786352c636828f00fa0c8c02a80df033200d413482570d421a7c35286e70dd61b4c32586610d52196c0598fef011e05ac0b78d7705820dec0e585171c0a380c203806885830a3c16084631c053e761868f9d19fd18ee0358f9f00d601ec0cc863b1bc6377c5e18d0d18da0a3c191805504d2095c35086e70ce23eda819c517039518ee0cc807b00b20a648198be11c26345c63e832303b203f406a803504b21a8434f86e70dd618ec34a866100260874059903d87320f942a184471c7e40ee03183f4a0670a6402c807b206640e619181d9206f096435086e70d2a3c8281ac1a30a1140ce14c81991fb73f6c689406b9bee38ec6ae8e2317ee347c6448059051a01ec0ec80df032e00d413482550d42)) (q (ReplayFast.packedGroup 6 0x38c81782350a0a3d641338cc51bae1a642a383211bb219e631883708a0b0a2c02c80e300fa06447b98fbf0d461a247ee816d036e11a47ff436580de076403e806b06a20d9406f86790d2219e41b2806f00d6141405d80df03b20a2c8348feca0d7165c01a8c82a0d3068406f828b071e419432385971fa600d4833cc930812325a832c1d91f12418e12c906186420dba7f6cc8304d200d47f6505f8812324a82dc0df03b20a2c37282551eb21a842b78fea8a0b01bc0ec836500d60684282867920b6320a282c0df051601f413480350a09416e0d0838f039e071c1a0834b06e20c7c65dc6090a2e187233cc67906ca32ec82d8d8ea0bb150c81d505ba0a241546b550598c62142282ac18b20a93eb60a78fad04b1415e190814ea0ab0c0c14286a8997719e41b290511ad6012c06f806f03b20164145807d00d632ec07d8695006e191c3248f890cd6095412c826520960c840b5814501361b7405d80b906f2368422686311b4919e61b2806f0cf201aa829c1e10421413e7c08068a03711741f946798342406c829804b20a20764145867d0cf233640b5904ea0a7406c6e3905181be0a2c1338feea0930764145904904ce3314827c0fb0d2a00dc826c6470c923e24335825920973df4090504981be07641458fef04aa33143508f810d293ffe6768dd301f63ffa823c63106e941166498fe91ba540e62258d98a06339a42a48e5a87cf142c0e7436586ca03641f38b59206208d46415031850e40e21f3c36501ce36841f3902504793f36067836e87cf01ac1f3823501ce39921f3c23b03123c821b2c06f03b201f4035835106ca0f9c348cc5d04d23f321f3c1d900b20a2c03e903116b209a437282550a863f1c32d86910d4a2e040cb8fa107ce111c6009043873e40ea348cb590d4e1a445b6503186a240c481c8235190609a40ec807d1f994106158903f88ba034281cc465105140c60ec807d06a209947e646918076023a1b2c06f00d60d943488ba1207240c41338828a073062c81bc34901d2012404e8075077604da348c1d900fa06840758f4f030a0994348837b038d0d960378365206e2e827acc28b1eb2095281bccbb01f63ffc818cd6b046a363a7ffc1d90516099c3728fff04a940be03e837b0d2209941a38f9286cb01ac1b2901b17d5409602580eb050a062404d501b871e406a80fc63105620dda80dc0eb0342403e0c481c69fff076414586a10d1e3f1c02c807d007e19c47ff436586ca09940c48f92a01317544784f339e8a3cc4799500385620342800c2b106dd0d96035836500dd3fce7f98e689fff00fc32081fb0a4a14da7f9c5c31cc93f7667785c319d90d960ec807d0d220d441c041db86420dec1b7406f86ca35dc071806b00de2f0c0ed8c6d04d205bc01a8fdc83b7076c6f54feb9f023f4a7aec19102da00dc03341db86a23fac6648f911a1a038c0ed826504ce36c418186a902d638147e98e031d4b10247034e0581fa064432390231d4a0542354c049026e04b4051802b078e08420edc04900aa038c0c8828b00fa38140ed800504aa1a847b98f810d523efc7e982bf08ce380a0edc28b0322038c7ae80fd0b2e191c8118f8902a2053c12a8607090e0c940ed4e058516038c7f78db1060605ac09b8ff31fa6129c702840b1c0d3fce145819101c63d743238f8904ae181c19283109fdf075c01c8fed84aa3fb42cb4feb81c606440b680fb006e165c3238649204619ac0a881230906138a037c36500dd3fa601e81d71f9f023c7d5825480df35dc0718deb051608d46d88e0704ce075c12a8f730d5201bc15f436580d60d946f5835118da3f3c6d880d904d20684145838f046a2f0c01a8fe90176380c703836f0642102412b8fed00d13fa601a80d904d2071c0b58fdd811e3f6e32b8f810b2d3f3e06c8269036201f40eb8fcd87021a421d2c3a5074617c27aecf5d1e663f1c76c82550c9a00142cb4fb78b2e3cb479943659bd60d945e180df00d606847db8fcd0cfa33227e6c38f01d606840e3816b1f9a3d8c6864fcd806e03ec0cb85970c8e1924337866b027604847ddc2e505f53ede06f828b0072099c0eb82550d423dcc7c0868f0d5201a40fd82bf0aea381a1b2cdeb051608d46d88e0704ce075c03782551ee61aa41b282be9f3f05c47bd4f9d9e921a527c7c46d08793dfe1fb84da8cfb012433e4f7b81f60c3a7b4c21b1ed20fa2348c28b0d21248e03c89229e4b01647924f5580b23d527bcc07f1fd518de02d86369e9b064c7a6430f852a0c3a129c07d04a53dde1478fcc884f01fc2134f7580fe400a76fc19320351bae0c98fce8dd3112c7f446e780f23fba372c2931eed1b8e2038ede80db0154036406980aa01a20a7c07b029d085e02c8216812701e4049425580fa09520a8c07b02a1055603d815487d3016c1f4408f80f2023a212c07f0849054e03d8152843b016410e421b80b2086a09dc0570275108e03f8422812301e4048409580f20252370c46f0879096603e825884af01f412b46d78dce1b5a347c6e70d1d19b6373866c8dbb1ba47ee46358dd218d236dc6e90db91ae635c86e48db31ae436d46d18d721b42369c6d30dc51a3636986d88d131b8434446398dd618e2322c6eb0d19004e32280128c831904009463f8c7e004a31cc639002518d631a801280cf037402a80669ed70c8c0cc829506c5) (ReplayFast.packedGroup 6 0x38c146823508ca3d64330816f1fd241142e18dd68cc3324c63382671eb2170c64b44698cc638fc234803b0cc111a60d88663032201ec0718c2b19da09a412a8f590d463dcc34484691f7d38fe1338fe9007e30aa33ec1d901c60a343398b590cc20764146826704aa19c464b467381c605bc1348fce8a0b01bc146847500d614146a98c4d1a7a076413480d904aa1a847e38f810cb619cc5ca803500d21b9c7ac846d1ac519ce11a8f211a8a05ac7f4450580de11d4035836518ea35fc2828bd30342036414686731ec6344a339c0350b2e191c1c781a100f601640cb86dd1c5e113480f8e328a0b036414682351e4236e40b581d504da00f404786570cb61a3c7c286ad03f6405415f85671c6101be6a5806f1bbd11d603584750a0a378c6ab8e1317c219cc6c1867d1c8d38a603d8cc581fa0a4c0ec80590b2e191c7a186dd0c6a40f47b8467d81ba064433e46958a1a06da33ec07b0cfa191c7e984091c9119f614980591e861b747b884470896150c8218e3e8ce7355c70986a90cfa345c66a80370ce518fe76c863e8ce701ec0cb838f01d606840408e4701c20a4c02c85970c8e419436e80c71f0d141623a806b0a0a377c5e98059051a037c34a8ccf1c5e3e446898d53032e01ec0408cc50ce6113405d80b91c6618c41c38376998b1b743238fd3081238c233ec1a10cf91a5671780df1aa601ec1468059010233146bf81911ece1a541bd864720461b7434c8673089a0c8405d80b9208e38ca662c0df1aa601ec1468059010203ac33986a91a26065c7ce46a983423d8a339d0090896018c7144505998a19cc23a806b0a0a2e546b18f651ac9141666280eb1d3e19cc03586a90a093a3683286469bb30e7c76e46a99dce3e4402480d320a23a2c7f98f650d5205ac04b8d2b1d3638147e983f707fa3f6474646a984ca064406980b901760164145807d0d521a2c31386311fba3762354c3030d513fce745826520a2374c181818b0d513fb601783d29dcf3b9c7f98f6581a602e405d828b0812170c7e986471eca193a74fc3651a793a6e0718e9b200210242038e9e9d37038c74e8e9b1c0a102c7e94e8b8322038c0ec8059051601f412a86e51fda1a847b985431f023efc7e9844707be0fdc1f98e8a9dcf19dc6764cc58ce611d40358351198a2e547738cab20a241546a24ee783b20a2c34a86471e863e2410b82591bab0bac1944cc59dce19cc2828dd50092012c6624fed851601f412a8f590d423dcc7c08fbf08ce3f4a662d051209205b46624dd59baa3fb482890551bad3fb67f6905aa00338147e94dd59baa3fce33b8cee9bab416c1328dd49dcf19cc0ec828b08ea01ac1b28b951a7a06841c781c70cfa05ac6558f63006e33fc07c9051209a1a52725c28d0a8e16fc77390148ce701bc6a5447580d619cc6f18e47010201740748f871aae01ec709829303b2392423a8d83032203947258f249f0f06bc7f94e4b835e3e1a23ac0e90082392403a83f71c260a4c0ec8d5700ba02040d0838f1e42073c0c2816b0a163d8c66a8d1701f6065c7d683211f0e1b947b882650d36027c36884391fe611d42de90011c953fce223844d01a20ac47254f878a8e152472590411c7d19ce0358f871bbe19cc7174f378dba3cda339c0e71aa601ec1468059008203a402e808100ea08d41fb8e311b72170c33982650136027c21c8ff31afe06447f39009835e40227f3c6dd1fcd4026223844d01a20ac47194ff382d607542e180e71aa60a340d0838f039e3d3c2858f63199e11f468980fb0d9a1b2c36781971f0a3d04356814f042e3aa4161467383aa0a3415f86ab1f0a40542a486729f0f3e1c6a58d6303b2039c11a8d651a8a170c81b4f8780ca1412678c1d900823fb40718ff31eb11a46020807506ca038c0c8806f03b20a2c03e86911e4a1044818469186ca01ac040805d19e205b403781d901c640bc0c8869101c60a2c12a8f590d461a24732846988d206da282c36500de01ac28280bb017203a460580e30322076402c828b00fa40247d08fc70d5a0964190868b06de0dec7c382c2a013113460790038c621a2e1bc833b06ed1416035806f06ca141434580810322076402c90030d931b2460550038092038c145807d1f423f1c12a8fed84ca062c04d46c9888e112c2268c01181e06bc03190028d173e44024900902d608d403a80e31fda0fdc040819103b2016434586c89fdb0764145800301fa342469582670ce20952364c0e3051601f47d086dd1f8e1a0c3648255036a099413382bb013e374c21c84788d1701740ec828b088e3fb412a82671ba611343458dd89fdb038c0c886a31e8e1a247f6503784ce3d62804d0371f253ffe0c886a31ee63d1c3448fbf1fdb05440db844709be142c0d785009fbb11342e08fa10da6167a678c44719da1134678868b835e400a282c19103b20a2c28280e916da302c0b680fb1f5a0c8405c80bb01c606441b7837906f606d43458f878b8218c4607468b817202ec145868b0d063d963568f8720c919e67b28b808a0b0764145850504aa099c13286791762012c6eac09b068e1a4644682bb201119e60d8804100ea08d46eb8dd30b86175420a8dd50a32143446d450585160164071807d03223dcc7df86a30d123d1c2828b6d181605b434c844d036a0c84607837b0cf114160ec828b0d423e147b886a31e8e))) (q (q (ReplayFast.packedGroup 6 0x22414981d902d605bc3318ba11b2a010c19182590d423d5c34783dd1a02199c119812d1ad60bdc01e826b03f104f60ec86b5027a2fdc7cf8fc916da1a945c0413d852619cc1f6829303b20c8c187825901ee1a847c2813d181d1ad6044829303b205ac0b88c6d17ee1a9c19182590d421a8c7ab86b507ba34347668b8098db352c14981d90646096435086a31f0a1ad46078ecf072e343466c4c0f846e40a47a24257848e0a4c0ec807d00b201ac12b8c6d0c7633245fb8b5917420c8c7e48081016609645c081b70d463dcc02f850b1e8e3efc0a9844709be06b477080d118020a942298c0e9993091c0358d4b03b20c3c7e480f71f82324e11b8d1a98db095c123829303b201ac6368bf716b20c8c1878fc904b203ec5c086a316da067c35a81851a1a071a636c257048e07646368c89061e3f2407b813d187d31b612b824700d608dc63681850d6339440ec830f01f6336212bc06b048e095c64986b1199235de11b8c82999318ec0b5829303b201f402c8f9304ca09547b98fbf1992352e11b8e5099930174040844701a20764149816b1f26099412a86a11f0a06b47a28237204d32661678f929927095c0b582470526076403e805918da2fdc5ac83230332020412c86a11ee63d5c7df83dd088e2e0402f901698db091c14981d900d631b4644832304b21a847ab83dd187e0e547674c6d852607647c9826504aa1a847ab82cf1d9e08dc72883dd1a350b1e0cc81971a3d095e0b5824700d60b1c12b86b196b20c0e14183e684af0a9414981d900b20c0c12b8c92860705ac181463b833206446ca43e782d63e4c04d8ba1009205b45b642c780d60b1c06581c686070b147c942c7858e0e5c6418f9317d5095e03e8c8919320c8c0cc844d1f15091e0358d4b1bbe0c0c5e1863b18da095c35883e71aee33240c880d5006a165c3238649204619540478247029e054c07f84e287cf01ac6a58303178618ec63682570d620a8c06a803501e60e440d08cc90162165c32486510caa1b44047826505c216ec7018ea507ce11ea664c06b1bbe0c0c31d8c6d04ae352c6648bc29acb147429d4d1781aa1982664c6b101aa19cc6d882311bd51ac60b5816f1aee03cc6b2469d852e1afa12bc303178618ec63680d51bbe352c6fb8e051a96377c1818bc30c7631b406a803500d6165c0b78d7701e605c4664816b1bee0664191829501aa015403d86470ca23e2435886dd0da2095c132808d0d3a343417085bb1c0e380c204847d0a16068c0e64d0d86f60e5c7b586a520511a76152869c8c7701ac076808106062f0c6a58ddf0c7635dc06e8d171c0a37dc1518d0d007200dc6d88cc903163ea2709c44d0db9343606e819100aa01ec033859706f6191c7c090231c26343407e8e3f829e38e61908e29835e0dba709c05f0356034422386bf052e0d947044e059b06191c2cb8003000a0c3a6c1c323052a408c7c48de3001e096268bc0ed02d605b466480490506026a31dcdeb1b060c0c5e1806b0c76061466480371c0a191c68b4e059a9603ec1cb8ddf2046378c6fb82a303421aa4686836f032e415a6f1c3230332053a6c1c16b0c7701ac0768d4b1bbe0c0c31d8df71acb0e446abc1a1038d18ee5e18fa91b6200e40768295064618ec3508f811a2f165c0708e0286070c0c6f54cf1835e0d9266ac2831f2533162868476860708dc035c30300d638e2348c54307dd01ae181806b1c35196e1d283d48a0b00d40b7806688eb116c81d4463851a151c2df859c86cb0ac4763406f88b60fca035c3031ab201bc0ec828d00d609a412a8fc70cb6036403e805906060d940c8816f1f42025473284631eb101ae181806b1ab111967e98fe108ed01ae1818c8306ca01bc181806b08ca2fac282869108e93256203850d1fa631f67c181b68d231a447328f651cd11a46282804901c639947458265013605ac7028fd307ee0ff472d867d873e19de22d8edc8a0b19dc66c44759f22346a232c475060601bc232836488eb03a4181869088cb03a4678430380d611d41818de31aae384c63e807b08ca360c0c880d70cfa2f8401a850519aa3e446628d168dd7035c326868906fe06d233ecc7d1bc60a4c6ab8d8302de035c33982351b8519ce1358fe888cb384c6ab8c7d08ca2f8406a80350a0a33547c88d17032e38a2282c17101f600d406a81d90526165c32386491f1219ac12a825904d6412a232ce13052631f411a8f211b8605ac1358fe901b6391a181c47500d601bc146850501c60c0c6a98c4d03b209a412a86a11f0211945ca8661806a165a232c0e31aa607641468c4d04d2095411a8d45007a19c46b2430388ca0c0c63a803502de0644071835100ce165c3238649204619ac3308ccf1f22344c07e86eb1d52053a330c0fb0d320484173832686070a340ec8303006a19ca181c67718563e448288c670606038c61f8677185641446338e8b192e0994330816b1c0a417c7e94661809e04b409b802b094e084464a83c108162282232c0e308ca31d45e9816f046a198401e8db88cc30a3411a8e311b720754136808f0cae196c3478f850d5a07ec80e901488d302ec05c836e88cb0764146805908ca19f42348b59170200ec7c88b6c88d3038c2348f91187e09a40b78fe9046a3422234c0e3036211a2232c1d9051a016423280fd00f6038c5ac826902de3ffc12a446583b2) (ReplayFast.packedGroup 6 0x3e4468980fd032e0e3415180ed046201246dc81d500723f447db86470c920c2c81186451c7e05ac04d826505fa07e217ccd53006e165c323902305f231d40b883e51a263edc185839c85f300dc2cb86490cd6191c8118d5301f608c46dc835f02420be41ce8d1307cb1aa46648d7f06421a621cec0370b2e191c81180fb06a2065c193814e86bf03b41c6816b02da355c6bf41ab8166386c0598247029201ac6a98e23035631d401a85970332016403d82990c8e1b747a18ff71a2608c46dc81d5202a0f9434b41ab9c4606ac6a943259e56085a0d5c0ed01020a640cc8ff71a26017c03d8059046236e471881d51fa2191c7a186dd202a111c2a38e33054a06b4068418b8bca187a0a4c0b300d62f4c07fc2371c3502ce123806b016603fc0a48d59071a08c46a282a305260e747e84149831606440c782a30526076403e805903560c9462e80350b2e191c7a18f891ee209642a1832102920de431a8631073236942a584751b310c960d583250316063c1518293072211820d5c3250316065c0c782a305260d7c242839120ca191c7e984e301da0204151840907fa34ac0d5902508b63732271d0251ba512160768081032202bc0c782a30526303c02f81ab06ca116c6d28da11b32152c1fe86371ee10d7e0c8818f05460a4c7e8864720ca0e446c743258316063c1518293071a41943238fd106be3f4a0c5c18b090a0c941a882b31906363c1bf8504890b062c19282a305260e440d08461a0ca191c835432585460e341188293064a0e7632381af20c90c967e88597006a319a0c5c32505260e7432381d91f12095413282590642193434484611b1e062c2718cd883170a8c0768049013605ac0da837b03160dba0d5c05f03560342230c39d0c8e0a4c0ec8f8904b20c84151838d1c51062e0c58f16873b3f442cb8fd3006e0d7c6e38fa9031633bc2048cec86bf08c46eb84091ba50c961518293072206847468fd1064a40946e343259fa206841c880ed01020a8c3478fd3088e034403182311b9a100c6eb40ff8166091c03580ff1aba0c941ce846106be191a230c66118990e7605980ff00d6091c1928c4d05260764339825504d635141188d58864b357419281951a7a0d7c3238fd10b2e351401b8fa9030a32aa1afc29303b23d0c7c48f4506be0962192cd5d064a34f46ac829303b20e7423086470c9a3d0c7c486891e8a3f8c12c44619fa208c46a2439d81da0a4c0b58fa91a8a3fbc1328389809a026a192cd5d05263fdc1fa8cfe862701a47dc8090858f0e246414145833e3fea09ccc3f1f3e327207fc0b3048e0a4c0ec807d00b201ac1638139064a066431d80ff191200d42cb86470c923d0c7c4866b1ee209640a281490d4a18d46708525024612141ce85491cfd03fe0cc863b0526076407f8f4f19c200dc1898596864b01ac12380b3058e0a4c0ec807d00b20c9433982590646322401a85970c8e19243268f430dba19543448f7107ca33843528d9502de02440db84611cf90f9681183e48ce70a4c03e80590d423dcc7c08f851f7e165c7e98f71088e00d41fb83df0a860fcc646432580d6091c05982c70d92394436481390ce60a4c0ec8fd10627191c7a18f891e8a3dc412c8605064a0c4a271c1d900fa016407d803702da165c32390230c6a054424484e28d930a4c0ec807d00b20c8c702825902d61a847b98fa91f023e147df8fd11fa63dc422383f707be150c1f98dcc87cb03ec0b8863502a214941f2848907390f8e0ec8c830d4a0e267cf8cd8858f0a4c0ec82c71a3e0c8c702825902d61a847c08fd10b2e342401a8388858f0a4c1638f2f061a394407e83e30ce708c46e443e385263cbc18681d900fa016401c8fd10c8e3d0c36e86351ee2111c1cc83e30a8640ec73943899f5230fa07fc26505023fbc6e440b3848e01ac059813d0526076407f80b901e203b40798b59174205bc0c8838917022fac7c88cc916da0c8407d8fac87130644151829303b203f47d6832106de0e345f540ff81fe19e45f5829307122d643338ba102de19cc1188bb08ccf0e340d083e7a00a194a1c4c38d01fa065c151829303b20e2471c8fac87130e341c48081032e0a4c0ec807d00b20f9c13282551ee61b247df4389832e0a8c0d0868f01021b2207fc0ff07120a4c11b866702de363a1c4c293072208dc1c48ecf02d6199e33982331b8d0e260d083910526401433986530ccd03fe07f8389192533260d582a3071a0dba1c4c0ff1aee01740d582a3010203442238293071206441b2845b1b4a36846cc854b1ee21a6c35c859d0b7a368a1c4c05d03560a8c04080d1088e0e243474c939aee324c11b8081181e01741518d8f035e0a4c03e805901a2111c347837b1e69324e0b58cd4981f06440cb8d0081ff03fc6bb839103123b3a347c29303b201f402c8fa11f8e418a07fc0ff02d6324c329c1a107220a8c14981d9032e03f412bd0611f5903fe0d082a31e42346c14981d900b2065c641805d00fa02047c980d104ca111c7c640b3848e0a4c0ec807d00b201ac07f80f101da03cc5ca8bf717422d6431d8c0b064605bc0598fad04b2360c0db80031ee6194c7df8461012103fe03580ff027b2e5411b8d5881ff091c14981d900d6095c09e863b07da1a3c5fb8323061e096407f86a31e8e138c0a9468f852619cc11982371b8d199e1198d0887db)) (q (ReplayFast.packedGroup 6 0x51c1968c4719f609a413583291aaa350418682251a8d386e70d87d28ea30d0c3a182eb0bf63df417e8e8b0c3207c408a8751096a12a42f585408fa71bec18b83471cfa1f4c12582eb0102009400b8085065a31bc0b8812f19991f4e71c87d29cfb38e43a64e499c9239f2745c1f71ef939f61a386f49ca30b6c2ea4e499c9239443c58df70f1a396e0a38fb49ca317ec25f86189c931314723c5f90c3138fe1068540994b32d4652816f18490c5e18b83450df538e62fd86609937315462c8323193538ce2b987289c6308241434e2f85ca0bf218bc709068e0c5a1c9c4510b421b4c7d0431787260c5a711c24b0f35386e6fb871c862f1bd418b8025002e04b462a8e0784961cc2702ccaf02de30726dfcc8b04d6372a64dc0810106326c62c4c7984d6099c63c4c6398c609a46df4cb3810e02042224ca38a3e14e262ac085194631540b78171196531566518081010a30840b68c549bef021c0418cf89bbf1bd437f811f0e35375e08a82fc9b8f147c125841f0b1534e612587ec99f3122c2774c9b9a720c3464d8cf902e630d269cc081010634cc6508173188534d6125832c994702040428083188a34d40b98ca28fb71f6c1b0878c996f00d41d5c44f075531660408083189331246e38cb702e23162624cc491a71374e01a80691f721b9a6e4c3530701329e01280bf027d313e0b9816d189d312665381731891371e0b6816f184d36c6026809e9b4b175c2ee84ae9b47166478a4d9584960c9a6c7c1eb03da17c26c1c07d05163e8213cc0ed04f2027a0d3c1a7066e058a0d0c0f3034203426bfc0f31aef068c0684277853e09dc0ef825a808b011403a4acf8aee15cc5674d6b8ada15c42b48ac69ac7147c29d4d5d9c7608f26acc2bb06fd354e0758c2c9a97099c7d94d45806a10ec0484d2b84d2023c7d58fb29a53065c07e814e99db00f46764d1f85460dba68dcfe108f1344e04282a901a1343607c80fd1831342602980309a03075c1358fb299ff0a2c0eb826704a933be229854507d133b621d826d01263d6c15f4ce18b820b0a0d2c1a519ab042409f43d988aa0f62667c1a7066e0aa41b74cc9866e3b5a64ec0ed013d326612585911c4d166e2cd8628992715bc1f08e92991b120425b849c9913147429c4c83863a189209bc10302c504c609b8019026131b62c8862a8b6f117c2db43d9874e0fba1e7c3cf003a0f6262ec04d088630fe1d083d0981f18742f2854096db122c254432b86ae0caa375c2db0b9d1b2625d849c8b1316442c446b58a5600c2358c5f50c311aa624e85d90c310b66295852900610b2616482d88d4316ac06841c1838206f4068469781e6071a33cc4b50c3119ce15d82708ccf047c0bc466189761862329c5f90ae61852325c2e7065918ee155863583be0972292c07f00fa1212282c5f30c31139e03d807909c706cc0bb44858a3e162a230c48309cd0fb602c86c11eda3ca435f800b20290f9e1cf840f1db90f96026809c87c70e8421b43ab8736100c1af43a988b6067418784eb038214021cec28f06fa3e8435b836286bf0fa48038068861f13ac758430b817a02ec2da43038b7a15142ce406786fa065403342f983360c3409d42c7807201a212bc4df0a01091e0168105020e40ec0a4c54f0aaa17c209cc3ab075217c2059c07d052a3cea035c0b3027201ac5e980e11c5d0516201854900da04f6795901481ff0c341ee8f31042d01ae03580ff027302cc09e80e11ac602cc09e80d501ba029c069824700d6052462e8139028a32240d083911f220f9c61f414583b20c8c12c86a11eae0f743528c3e827330ac07d8139191206841c882a3006e4194323906700d904e60ec8323061e09640b586a11eae0f7409c8145058d05260a480b3027a038406e806b1b420a0c7a741aba05239420a4c0b3027a091c035814901c203746d080a5014e034c1c881a10d5206ac80282a3034203ec1c881d904ad08661d283d0835706841c883e719390526059813d01c203746d080b3027a038405380d3048e01ac0ec8e7d19da0c8c07d8259061e1a840b58f5707ba34a40a28e64827b01ac09e80b301a6091c0358149043206ac17c8b5901ae2e845f58f910cce2e0217cc2371906036c7324219835608643538b5901ae2e843298678843308dc10c8c8301ae363a10cc23705460e440d082191d9e0d041b7421983420e4406990050ca6346a0d5c1ab01a608645d080e5181508660d083910d520f9c5c041ab835608dc6c780e51cc906ae0c48cd4829308640a482470166029c03582f91f8a06aa17cc2371ca207640538323061e096407b86a11f0a3d147e090268433052408a82470166029c069806b04320fb417c8d7716b10be603582470166034c0538149022a08640698302843305ac636821917d50526123806b0166034c05381490d62091c0ec806b0166034c0538149046e2fdc7bd8b6c8433051411b81ab83b22fdc5c0832307ba3e8c12c41498356192c0d58beb02d61ad40a48ecf19320f8c644414983b205246418f9304ca09543508e510432346a0d5c1ab046e2db40b68ba0835705ac0a2823702932fdc5c0830d1e6502ce123806b016605240d58e1b071a0a8c1a88d5305660be46678f911a26065c07e830b18ea00d42cb864720460d7c0a783210dd60dbc0d08d7e86bf0e340b5816f1afe03cc6ab430b999e) (ReplayFast.packedGroup 6 0x3f2a0c1c3870306018c6cd80630812367219acd250812349a0c1c3870aca018c05b806100be00541ee833502d605b40c184090de2312c6a4809d0136110c13e82851abe35446a1807f089233f41498f4c8307018c64781831ac10cd619a850b070e159406e803700c6017c3a78d25032631f23a7c3870aca0cd41ee850b01ba00dc031805f08121bc42cb864d0d1206dc0c9819119f91bc6031818319210f7619a8519070e159408a83f7018a008c00f8015011205cc3788341031a05a427984ed088a0f7420483d1099a1cdc1b9873a87bb018c02f8c3d1a490cd619a83870aca037401b80c7018a018c030805f0b2e191c33790230e9e37fc6928d6102da34a47ae83dd06420dec4914335870e018c0c18335191e1024648474f9d9e1c7a19ac56502e6060c3a78193070e037401b80c500c6018400f87611d9e37fc61e8163066a0cc47158e7505263fda61ec06100c637fc0c980dd018e03140108341069a0d1c12d8e2b05263fdc491c36f1ce91d860c980dd18f91d3e2b2806300be34646928c3d1d9e1d3a0c1c0c5016e007c00a81831246026a3a7c0c700c6017c01081730e9e0d041a6825b0ec23444134826b1a2a08c46834c0582e63012770c07d03b218e2602c0d701210e1e02e806318060e1c3718c04870f3b8428b805d00c6300c770850b17d215945cf80e500ba018c02f8b7f032603e40308bc1018e03147b081b70d0e1a147ab8f4105f22fd41c3836f06420cc434c8b929ec3018c02e817316ae031405b806300ba007c00a816b02da3d8404d4f218bce12a2770c05d00c60fdc7708f21180931f663e85969eff191c2cb409384da024a7b2c24b1d513cd62c983591e291c5602e8f650e2a3cd45f647159eca0ff438a4f6580ba018c5f48ecd9d9a397274bc06300ba3a5c3718f651ef6300a7b2c3ff0802304a74bce971f063dea74bc06300ba3a5a2b2cf651efe15947954f8783b23c92680c2931a013e0e20183fd1d413dfe2b28f7b1ec93dc61498f709ef7018c7484f6783363fda7b2c56500c601746088c0700c601746088c1500c6017460883f918253d865c98923867e058a1efc28d03aa09b4491809307be195c7c290149eb30dbc5fa4da59b4a153279dc5f90c293cd62018e6c9d9b102473045658aca129c7664f2b87fa100c7954e97982230522edc5db05f93a46748840708123a5a748ce9108163a4a2b2c06300ba1594385cb6b19d2102467545658e160ff42b2470b80ba1c2c5b74f338a4e1502795c4011d4115962018cf28ac315942f285609c6f031405b81ce9c33102c2008e609a7738641348e369897312c69d817118b5312e0b9816d18953b3e7958409080e3b3c1fb86fd00c6136c74b4f318bea18a2795c4bd00c63b3c02e8c0507ee3c8637e84da9e23075471c4ecf8dfa01741fd83fd07f23dfc60a4e9f8736108a5c3cb4916c62d0c0b78b6096933a7c5a48171170d3a7e0b9816d168d3a6e0fb853c8e2b018c02e8be907f62fc2385c06300ba2dc41fd8b6a86bf0044002835e8e03018c02f805d170a0fec5bf46fd9e223b3c74f8f2b07ee3c8425a871f0e161354235871506361bf438082e50a2206cc74d86f09e5f0b943c44f2b9e2212d438cc711099e2bb438c4f21863a3b3e767861e9e2f12047814f119d9e187210acfd10c8e085436e4ee780c6017420b4e9f9d9e3a7c30e4ee18e3e12f43884ecf819203147674edf8bfa164c3144ecf8c12141a766c01f002a3b1e097834b02653ac60e7834703913a961ac8efa9d3f12d4287871e9d370bec1e3872503ee0d3437b4e8d9cfa0f52395c72b07c21c4273ec06300c2392629385629c730a3479246378c6e4052711c1d51c3b0a6c80a4d2ba09e1b3233fc04101d201d232cc1e307dd13ae22e83ee811f033405e81ce801f13ac0b44003864609a4047814f0006003c695408f8cfe3d1c7e3865904a600140474d2b851634aa1d7c3af0be10876149821c9c37129c20b4d5583ca0972086c10d027d353620c85849a832104403811f117534e602f8f6099f7205404687f89937051c2724c6f8c12187261fc51f0a6d30d62eb86168fbb177429d47db8ad61f4e28e85368f1f15040298c3e88830234220478d8b1e148c2c244af80324062196c04d01450b3e6ee8deb0b0637ca0bbc119010202141678205050d04f609e806882331c2438284af02321bec1a386f5062e05dc0a380830102311c0468cb30e2d05de18b8ca702ee381c3c6417786c205dc279873e82ef0d4419683470fb618240bb85170c411e3606080bf010a385c1bc84f30e3904661a38119062e1da43aa8cb30fa2023469c8081010a31ba3c4c6050a46178a257ccb3095d1d463068f108e8b0d4431946ed85d60d846ca44af862e046425787690fba1bb472887f08ddb1f44042846f0fda092c70e463f8c0a14742f144af862e106c230c6090c3d106e06180bf0a0d0cb6060802704460926305861e82ef009400b8c9b068604b208ec46f0a1d046618b8ca7010e020c37d8e49068e0cb43a2878f0ea21e2c08c878d09e613bc3d0847f0bce17ac2fc84bb095e18a430a83db0a8a16342ae879882331e2c376808100ee0214041814708c232cc3c4808d0836311461a817902ee092408e81190c7e3b7a3a8cdf70f1a051c04280831c463532196c6fb194e0c5c1a387d30ea20bac04080831c36)))) (q (q (q (ReplayFast.packedGroup 6 0x107c45a50478bfe411a867cf33219e187a869c4d518dd43462c88ff2a19f014c29383d1073e089c2b150cd8bd2187a865c2bb0b8d432605e8506a18f0e84862c4570861430e2d485cc893312643c450c1843e158a85fc58d1e6138ae00d802f07a12bd6023823c95632bd42648ab09433286426189fe938b42fc53b49bb937626d44e284c3137d26ee4dd8e2b099226a24ddc9ad098e26ea85fc4c914d1281650284c713ed42f600a8710a17742ec25b84bf118542ee85e84bb217542f657984c1154d42ee25c8abea173148c2c78586a16f115c28350b5897e20fa859c4c111350bc617882f3006142c623885caa15f117c31950ad878e3492855c2f10a5617c2854c2270c3d40062fc9000a14f179c251861ca14b164460850a38ac6157c22e8edc9f9f02347e750a18b1a171a84ec2bb2139427e2b686f08b930aec2e4509d83660e1284dc03105e21c52803c1f7200d426684c85730af22b1284ccb290aee2b5284bc049013542562dc85d2a127033c066868a819310d4016801d005e032480e509196da0e8402883d2a11f14ac1008540840714ac1018540a11b07dc6b144e3811a138a845c6b1112542261ac837ea10f17a42b150858ba615841168416a08f411c31450838bee186221fc171087d42060fb8ca2a0633ef4818507f8a8241f611885d4a0f712d4637507985ba175283bc58d0ba51ad62a083cb0d6941d636b86be9f7b3ef42ea4fc38b9a3f0c2ea5073818a187a2eec5dd093541c616e80d0a0df0b742e9506da08e3fca806c2dd201941ae0d9883ea0d30d44826d04d06fd35960fb8d648933126417e50678c124196268861ca0c716347f9506183ee3eea1d7c3ad075d417e0f88f328b0b148c2cc8584a0b7050c2715057896a189282ac2b30ba909ce0468272a0a3023421f504f85ca40f2826c2b30b9d412e08f904985fa178424f50478b1a1732822c35106fd40f60f882faa06f0e9c22a8430a06311642dc502f8bea1982814c4b70d610b5e16b85d48ef312143bc502783662352812c0750479407e0438ead09520e840928030a03b021c1d08030a03303341bb50178366202a807c4db095140262b9857515ad401e2ba853ca00b040c09643df81b20f7a800c4c10c313ffe2648eae8f9300543e447b9802a1ee27fdc1151dc9032601180c89fe718047f7c3590c553fa62fd86169fc700b400e81328193032421b4fdd823e3b927ecc45905563f627bac1ed1ee93f66131802f086d3eae2938faa9f9f06cc0bd4fb78a3a159c29b4fad8a3a34b61728d2c9f473e8c57e4fab8c1615727d1c59315ed2be62c8859915f13e7e08f88108e770b4c2e946e38e761b8a7cec11f0ff91b2624086c89f23032c0e74f8d8b1e2bea7c5c4bf1c8d15361f0854c9f0716447984f7b86ae3e6a7bbc4b70935188625a86208d93047c3644f7583be15027b3c4bb1c8d127608f849c9ec3047c7174f5d896a2bb278ac5931e293d5e0ce80d09e5715cc1b94eed823e0bf258ac57116293b8608f88049d9f047c17f4773802a1dca766c4c3098a2b5a75bc575187d3a5e0d9851588e214520f2c1e5054e098a65fc11f036632fa748c11f09413a361a98f949c8306740e64e3785a61752715c4c3098a26d270ec4c51091000e1478002816706640594c9581c2325238fc0e10e3d31e62b486f098c731e46314ce181ce3382181c453060503fe14c80fe848f11741234b258bda2c921b2c08106c9024e01e80929ad701647704acf8ad22b3a0d0c2a30341094e14a825288a3038c7bb442788a2109a6b0c44f1ee9357e0d48334980b00ec6024d518ace32226a4c1af203d1b9e06a86e6801f06a4007427b855209ea187c1a9061d350e1538eb69a530974155829f0ba534961d084309a2b152c1af4d1180f601f43254d0788be0aac068458b8a46162a67ec61d0aba31f622d83e6987b07dc1394c158bce1882608c5ff0c512e0e3058f0a964b0ce419f8eee8627035418946378bda158a1afc35f0c6d08760ec821c95a715cc2b68b2095a315d42b7857916492b265648ad30b1e2b62564c5930b222b32491c8a50ada227a39dc73b18211b8e39d8c130dc630523a7c9af1552047c49b473b9e563a42395c5670aea15cc5684725959235ac561400f8222003a1b2c05d01d20d9238fc4070a1a11ea09bc1a9026d1c562f883a50e0314bc01846fd83ca3bb22d8c1dd044516be2d780cf0b61140e2e185028def01ec07e81971e711bc62fb86168acb0b942f140218a96387200ac05f00ba0054010870117050086010801500be0ff42018d2e895b120c24d40159d2e0fdc00a850b09b6005428586fc802b3a5c38a802107ee008c00a871f095a186c2668e8d0e5512b61fb8e970e6e13642b28e97096a00841e384ad0e4a15dc30a456580420fdc0318061004600541e9872b095a158473e858d0c1a18a439d43878d26405219ac4ed02c909ee197827a83073ecc7e38d8280430e1c0318ecd00423dec1c34021870e060c0108335071e145c71b4335866a018c03085651c023a4c7218e79051a03847b3456580c601842048dff1c8239d414680df1ecd0cd6031805f0669031e15d8384818b08c42a040218aca0e5c03180c7018a02dc01081c706820d3412d82310dee10246e78c8f0de238aa37bc0631ba238b464886f184d61bda2b2c397018a02dc80743dd8336) (ReplayFast.packedGroup 6 0x33ae67983fd19d53cf626f8164857b3f5c15e4f1b8a920d7a78cc39b089e0fa2773c08d105938fe00c8e3e82c706a40b14e6f8d5a1142733c2911e35397e14983869c7f00b41e94e1f805e00b417a83a49ad7064c7d7813a9ab7011c03a84150a311a5607286949a3b010c0994cfd81de073a670cf631f8202e400c8074998b11541d3903a87db0fb41f4800d00223c9265bc89311be06cc4084c8587f2331218ac05700b20c521c3cd6b070d319e2d1855c83170c6c106818b0a8131760de836e8a7315cc29c44c59046131440f4bef81de072250cc0532039281663784b50a211cde122826b18cd108e1ca81c6812b0e6c227805b00fe065c3348fbf0d8e3dcc32a84231f66051c04a471981ce402a388c0551e3104260848d5e802b00543888ee70e6e12d400a87188e6f12d4723873693db084411e49bb81be01a23e6c4b51c8d1f2617385e286230bac1a983108f730a446704365835e0d92049c0d90125085602c821487bf016c1ef4671851a19c21c9c07f07251e9e02b8f52873b06541ce478f8c1633f23c2c05115d604ba3b9c2091e651a8602180748cb308842af455780a20f421c1c2bb070514fe2d486a089a70a946bf42618a4e38fa011c34b069a008c1a08e510b9a163426983c704c1134e3dc87c9002a1f343d385f506ae18aa130c02304c232cc2ea82dd09b22fba130c023078e42f413044c38106021c2774261a11e0d0427f82610046423c1e58e51076e134c249815709de317407b816b1d86137418f83710a7e130c50c8ea5099114fe7358d5b1c3e321472f8e55089601ec0cc8de3052a036c02d8f3c89a700c454a81e38106020405a80bf223106f616585a70ba5008e1a6802282ff150429483d080471754011834105ba05fc799852707720f346d881f1040208cc1128231037a078c85185e70952061c28c41e3a256428c2f384a90ee60494536901f03c63b7437189bb21661f2a0dec2dd1b62008c1a084b5094e136c28b89ec82ff134c0118341040214fc0bf8125094a1e120bfc17f096a008c1dc84d3041e080416584a9091e155a0bfc4d300460ee411982310f1e0b74107809f044a08041a0912b05b605fc09284a703c6196469289ba82ff027c1b8816b13da06f40bf8f630a2e34722abc1e30aad1e3e26981f105b61dcc118822504660804107834122560b2c16e802307721e3c25a8a6d0186155a3c7c773013e1e3c09284a70cb240744dd478f813e27b404785578b721732269c2cb05ba0b6c0118541079a14ac111831f00ea08fa011c0230ba908662ab85f080470b7426983410432083c29f8233044a08c41e8878f0052008c1cf8a05096a2fbe28c81bd1d9528166d8912b09b226ea4f6c18d02862814358887d11ea20bc4f6884a938b0d5c42649bb9cde397c70f8c8517de399c6f7844f0806152406a829306bd134e26985d48f0b0bd488e44d395d60d0416e8db1043207c4107853f040208cc11889bb07a21e3c17a839f074a183c2a184d3190a39bc7338e5f17de39ac06d8cb684330b6c1658f330a8217b42f2852b0432088c0238784937726ec7dd84c88f0b0c7c11f47738ee600547dd8784899313244e24f9181763e4254ac0510265299e5338a949b8714ac2a0426f849609ba6dcc26706fd319e6338dc304d236e2896cc631c1e31c41368db492bb0d641ab895ca2570a7c12f5129853e096a7e4cac10b9d34766ad8def1c3e39547e48d1c940b21ec4798849105a27b6125864a84ab160c12a44c9940a13244f65101817244027bac2b10b71263e7ba898e94cf299c1a98a2ca24f0d5c1c051258926055c891d0c509dd39f6243848115e127fe2f48e7d05e127b64f989f7098a27fa193c32713d944867578a00a22b0d5c4e650b3897e42ca1bac0bb01720dd26d1c3571b453dd659f824b14cd2c7e1fd840917d12c1e17682ef00612b0605d80bd0b7128de157822293db28dc1b089ec9563394c2868d8a950b3dd41314a73a22a2242536cead006204942544a19960e2b0455849c594322832261c9c514e629f42618a84938b271426384c514d92c1e56f8b0709862c7a560c4c7098a2b0288fc35310f9436e25b90daa23b183c2f8511b94620d844f0432786b20d5c4ed410786ae0c9a082c105020e17c288cc1cf0319445e1ab8f14a22b12ec441511388b6105a214c44507c610a476a51118976207a260c4bb09822ab2887c4bb0982225a886c8c309722292885c385221306c428c5107817602e41bb50718a3213dc0e040458482011411d46158ad62ce21b5c5a30ea213dc2e9836b20e114e629c86148a9b163c2a65105a0c227ca881c60b20c9440605e850886330c6430f50ff8a3e15922e3c5670b1e171a87eceaf0d62288a380c2e51d5e12d46eb84a88a5b14b438050c18a5e430287dc4bb1171177e0fb82fb0bbe14ea651c1ff041600c22ebc2b1055a158229cc5d70a71171e65185c704ce439a0c1c28b030543e62d185cca1ef3eec50650f59ab220b2879c4cf18dd43c687285009fe30b947f850ef83ee3542876c4b715d9176e2ed862ca1d73e6c47450e99f762142850c2bb1ab20d448508ef6a1cf147c2c350e588be3bda81fc063207d438e0178494a1c307dc17d4cf982b233e286fc2e5090e3fc286ec31b08c1436e25e8896a1b312e444d50b7a16e13ba67ec52719f9435e2c685c8a1ab)) (q (ReplayFast.packedGroup 6 0x160c5ff46a78182009c111808717ee2e045e18ca9061a1e621c3c0c1017e1a2a129c16f036d000e00187390c1600a400b841b220627b2102c35917cd000e2a180ff04a61d4410280030fc61fb43f88575070e0e4e1a2833b02310e1e3f182f70f860e1c19f87b700b6021c0408077010a020c3cf8ca706a62d545fb8b9116fa2f3c227839b01fa09441f486bd0c7200f46b143878f861fc406080b5002e009c17087690422402c15d8baa80071184001831786760c5a001c46105ee1d443068543018202fc05a8081004a005c013813f070e0d0419f81c7025a0b841088be50726000c6318c590e81000e5f28393010e020c14a8003172a2dcc0cd86f680072f941c98295010e02040cc86f716b22f8435380028def2f941c9805b00ee113c1cd86bf1eda0fa41fd873717c50e1e05f8025027e0bdc2a1808700ee021404186f7045608c43848387171a2f4c5e78bb117722ea40cc844f03aa0a647924387810e0204041878716aa2fdc5c88b7d177e2eb41cd80fd0526076401e83868f0f021c041832317162e545b9844f07360c343ca879d0aea28d237bc54301062f941c986f717ba2e3c19187088def150c5f28393017e009409f80b50102005c04187370f0e440c77881cf026606346ef8b5f16c22d8c5a18b69032e1bda3c3c7c70f521e1c3dd85c306a62fe239bc029002e0fdc1fd873713db3bac1ea4737817e02d40408083039e2fe45ad8b971746066437bc16f00050e4e02d808700ee02140418b8d17a62f3c5e5844f0736066414786bf1eda0fa41fd8bd4840b1d44102846106361bfa102c7e30fda1e0419e81770fe215d42a187c301060cf43db805b010e020403b80850f3e329c1a98b5517ee2e445be8bcf089e0e6c07e824b04a20fa43b486bd040a18e401e8bac84a7094c23087ed010e02145e68beb0c62160c5f9425381fe094c1c98367062d0e4e39b86270a86016c06080bf016a009404280831a021bdc1b789ed044e08ac09f86310682071c5c48b8d17962f645ba829107252e260eb8b89176e2eac5ba8297072716fc1c94d0193da08ac5f2c08117ca2d440738b5a97cb036406d8be2976302040428b4f01b62f5237bc7370736113c02d80bf01020094042808317622e345a786310ac22f641138ba9045600f409f8bcb16f20a4437b4bb1976227b62b085a3018202fc05a8017004e0c6c1b7833f05c227b25d8c081010a089c115828717622d445d5826b0df52ec604086fb04d2099c5a54737810e02040428b5917a61cdc1138bb1045609ac14386fa8e6f18c42b042538fda18c404080850ac2089c11582870ed2094c39b858316bb2d3c5d4826d17951cde5ae8be504da2eda129c087010202145ac873717a503fe07f825301062e4c0428bd1018202d47ac8d010c62168c5fa87f106461edc19d833f0f860b843b482bb17bd3d667ac84c32007030c05f85089ee70c8c5fa4f59818202fc2f78d012006020c5c9808517a22fd419c83230f6d34060428bd1010e300460485830fd9094e305861f010a2f440408b830636094c115822717be0a1c5d782670df5094e2a18083172602145e880c1017e005c0138bc103b23dc43498f731a022ebc1088265067e094c7ac4d01810a2f440ec8083172602045ab80c1017e09ac680825306423d6207fc0c1004e1cbc8a39145063a088c5e08547181202145e881d9017e009409f8b7f01062e4c07f8d4917e9451e0438c010fda021c04084450052005c3e883d7083e37dc3ec514588c2030c06080270b72088c8a1cc090a8e2f028a0c0c3018231bc76985b89f5702145e88087180230242c187ed1f561f927d4cfa90ba944fe1ec8444a27b00bc01682f4a27700b42488fb982c613ba174c2e9022e0bf2373cfb90dcd44e64188855023e1fe289bc4ed1d8944d627488d6a2670a3480a5131914615cc44e4145806e0512897c84903ee239a895c56711cd44762d585ce9d43134c2e64e6781ce399a274cea111aa43e446d84e9223a2372274c4e921f2236c75088d50636216441f912b0aea226c77886071172120487f88d8a25723647508c3f11a913a6895912e875b0eb42748436826f04dc277512f88c223723a2c58d0e8944ae75088d521f2236c88ec57322393fb600d8feca17b037c7e84ea19d420f1c45c83bd217a434c46e50bd89763abc42c4ea1a17a23748958ea0a17b3a846378ef1096a2bb445c4ea1a1f2236c4558527113611b488c88231d4215e446e878f170616342e488869d43149c88c8823115643e446d889b08da3a8446e8b830b96221a750c8ab21f2236c44d846d0c22136c44d90bd1d4144ae42c85fb0c3212ec1e088b8a23b3fa442c511984121502269c45f09a542f61fb90b29ed30c7c11d454d8ade153269bc05500ae016c5bf4b75832e06445ba42bd857a3f42623cf691a6e311a290c26d0022001c349864503f6148429b4f6982e6311a621c17302da310a546ce4f0a92379a1f6c54907d928d62a482991ed127a65468a3506c227a268ac4531a29407e06a80689d1f065407286689c13117c2d94cb98556098a658c573187d32a66548dfd0a8a3822654c5490a8e3a3a650cca11851315e62b8c1e994332e40b78ca898af32840b78cb0988f315c0b68c469a6f05c469b500b8fc61da40fb87809faf00a41e94faf81fa05427a9c45709da10ca679c4df0191) (ReplayFast.packedGroup 6 0x254389424f802e0094096824f04a331bc06080bf0102020c37a873f19061c141bb870f06b23122127c017004a04b404080830dea041c2018713099e134438d8c8d0e4508167028c9e835731446988171195d025620181068117030c05f8df7099a140203bc17118a5000e0018077011602541198f32812b149c88c81ab067602547998225049d06ae29381ab223204620d5c527018202fc1b79119012b030405a82e11e661d4411884e10f3e1f0c10287f2811701dc00180c1010202140138223011602541c982510f2a0d9c0d58231070e158c210857b04d61d643ad879b0eb915ee5d78549174d10865e8854917710e1e3ca80850f5a1e643de87e50ec6092c1a98bce86cf02541288795000601dc04580c3018216e435e86a71f55094600180770726022c042808304a21ea419c85e90bda41ca128c003016a030404a807707260d0419e808b004e088c05f8025002e0ddc0d58231025a071c3978081010a020c2b183670a922f445d7825116d50d9e040808501062ee45d38b6504a309ac5a487408357000c03b808b0182009c11184610fd22ef42a48be8812b000c03b808b0186030405f834522320b4c2f285b3067e0dbc31986bd0ef61ef2045c233046e0acc1c985410bda1794045861f018202fc1b7802704461e7c3e187b70fd20d4c546408b818202fc042808306720d441bb846106fe1f0a03bc003018202fc045809504a201dc0d583670d1506ae128833d018202fc1bb81ab0182009c111879f0f02413c7b441839a763202083cc4b194101de001879d011602541288107064203040138223017e021c03b8025010a020c09f8be5070e1d8c210818317be2f845e58b8f17762dec227829303b2065c79241839a6e000c299808700ee021404182b504d20aec0c18b8d17a62de42bd8197089e41d2210c087010201dc0428083169e2d645ab8b4716a22d345a281d9089e065c71c4387810210841c3856396ae15245a6442197be15245dd43879a6e030c060808700ee021404181830a8a15245dc8bc317162ddc5e482690516113c0cb85b30b763c720c1cd37010e02140418c0117a22e4c5e08b7f05260764134819701fa1d947d981830d4610847a3815484a3030405f836f068a1e52083c0c1004e0254111808b067a041c1b387830ee20b9481e823c820f0e1c04540958116000c06080bf012a093c3ce87870d161e541b387c30eba11841138106849f030405f8e490c1a1a2a04ac0030a4e022c1a880c1017e0dec1bb860d0aba158c2d1879d012a08bc23087f11ab21da204ac0030116030405f837b06ee149c306855d0b461e741b7833d09c20252083c081010a02ce5ae80b31696099c5a840b384d209ac5d54095810202143cf87810fe21da415d8bcb16a209ac7dd408b8006021c0408077010a020c1c980b3020e1bbc3cf87ed0f861ea439b8ca70f6e1dac1a98b91179e2d545fb8bdd16fa093c125825101b2113c1cd819701fa02543328f39083e3d1c04581508e6f0204042833f0e6e1da47998227179a2d4c1348bda8f53000c3e1879f0182021401380830fd2088c3cd87b7067a0ce43c085ed0f43413c2a0479b8ed60d4c2a48bbe820f000c0598393018603043cd84e10f7a1af40838ef68f37000c3cd84e11dee030c06081068f37000c05980c3018213842dc86bd0b9e1dea35ec0c1018616e401382230d7a450a3bdc0c1018616e43f387eb0f321f942c8835917fd1a9e35386bd0fc91dae042808317a23dcc5c946bd8a921af2270c5270c16158c8548f32820f17542d940b3820e02cc0d5c7a908c102ce05987c5194e021c04280830ed60d5c3d0879b05d618040c587c7046a08a4827861f03561df430586f704961ddc3bd8d4f0a4613823e3c081010a44b23cdc081010a1e6c1258c711c1e09b46da82351c2d1e863ce86fa8ed71e843e3879d0ed51f1e7b287ee8f8b1f1438447a9816a005c3d440b38f8a0e4c05987a48f8b021404183390bd217b430f87bb846a1502059c3930f061e743e0875d049602d400b80b30f5308d403a8415181d02ce3e080c301820214230861f0f8a182c1b080b30f79041e0608027020e088c3c3c2291e65041e3ce876907261f0c3f6879f0f0e1fa429387370ac61edc30682eb0496041c3f947878f86021404187a90f0e0d4c3db83390bda15023d4c1f1041a3eec3c0479d8102021471840ff9bca1524722400381fe000a3c3c081010a2a3411a878681ff03fc39c4795818202fc08c836e8f0f0a1c89687688c6f17a431b47378ac202140418339164a421a0e8c2370ba903fe05a801701fe074463746f7810e020c2f384ee81ff021c04180ff0bce13bc80140ff8c3a02d400b81d0816716e42cc8e268007000c07f80b30d7a15243ef87990fca1bdc19e877b067e41843b146f7818202fc1bc86a68d7b030406185b90182009c11180871786021437b40b38182009c1118087010a02cc35e8bc30def1bdc5e485450fc902ce05986bd8a921cba059c025017e03040138223016604fc5bb40b38182009c11180871786113c0408b4d01062e2c0428bb900b6030c05f807701fa065c3188bbf052a0c8c2558bc70166140426f81551e8e199406d8bc48167145c5e28b9d01b605bc05946a7994e03040138223018602142dc86a70d7a1bdc2a487990fd60d843d646f79772160c5e446bd979e))) (q (q (ReplayFast.packedGroup 6 0x112c2268c290ab230ca056c0f3183630b406980bd017200e403e871f18520ff40cf864d0d121d2c0568295052e309c61986311a92141c1bd81bb8a1606ea3a5c0551e9a1b7460b81910e951c7e0798c1b185a02f401c8c310812067c2a186470ca23d0c36887a9183e15646198c310b7a1c7c3d6c3e7185d1ea60eb829320291e96619879d871a35220edc28b04ce0af40ed8fb28f373f4c5a14799984a089c60e478b8a4a30723c3c05d01e20342085c0a9015e112c224844d185230ac6198087198a134c0858c22874b0e946844783831e064c0c88c1719aa30623bec54918611dd601c819f81c201a20ccc00301de01743ba800d00220e6c615877d08b206642a48c1f055e35da0ccc0ef00ba112c2558c17033e069469c84d319e230641578c23184e066460f80e71c711dd63ba877d9866001c3bd477581de1d94225877507d215242558c1f182e0abc0cf845f1a711dd600180ef00ba1b04794845f0ee91dee611823718491dde07385c308f51dd60d180d105120aac1578c21183e07643b8c54920291dae0038c308ecb0ff41fc8b431d4e30ba3b1c2ab08b210c40178263067e09721d6c45707591d7e05384788ebb01f47c347199842333c60c46df81ce0a6c1fe8d1488c713b457443778a8e3dc434d86b908c6160c1bb8c2a88c7118c357c44d1859097e2a3857f00fa01ec0058c211832392c19b82a904ca097a2bfc28d1e4a3c440ec8c1d04f63082292c23518490dde616800718522ba40c784ed1832065c7b18c16827b0004005813c8217150c0d1845b00c6156460f8c31051a000c1bb80d1185a03bc5a184090a4a042c615452580fe112432f410b83463d8c08543779862156460f828d0a860aac2d68c2100fa07647b88f250d361b441bb838b985a11247618c2a86ef068c22d83f70a0e142c61685c3089211f4615810d887240da085cc170ab2307c0318c310006134c611828d185a039c0868c270336042a086c1a3056218c41c583768217309c2ac8c1f0742068c22b810b07322d0c2088edc821704fc086810b02910e667fb8c16860704fc60b42298c4e141a003c3990f7215141fd82910b82039c225805b000e0fa43608f6d0d1a1b4c2be857f0606168429286bf06b63c1a003c00d0b820a4407385450896016c00386df0d7e16842ff835b0c59001e00880070b820a440738399057e09942a283fb1f023e1403490151686307c1148c1d04ce1bf4610439987f6112c35586af1eda1b44677871907320e6c21c90c518551d66611829101ce0ff468a8c1f0eb21d6e1138c248eb3308c618854507fa170422580e7183a00e4034864f0ca21a34368857f1f1611ea3a6c44b18591d2e0d28c188e8716f4616474185d6365239bcc4719490c9e19387310e6a31e4533473593d229841a98a268e63288c545835314bd0c9e193872918f21cbe39789e706c228ca397c35906ae2752394c9e906b20d5c4eb472392da25744b5835312dd1c76331911f11251c5e2d882428cc7198c432470f864e299a37dc0dd03691bde37b826b04ce30ea37bcc3704d23412262c4c51059198633088c48ddf207c3fa811f10251af6225850d07f211ea353c0f90f4d1a8e06a8dd28d1703842038d2b08f5198e4e2884e8cc33e7c42545db86b244522bdca0f14a20d4c53f449f86620dd2210c0f10727011c03a4317803600bc1ea41c38bd6179c6334119810e021404183390bde13ba04ac4c30e39000e001834b0129000e0018095862e1bfa001c11903860d9c19e80950726000c3848367018202fc1b78c5906a61c12001c1c31bee1d347b38002872702543a58c55067a1e941a4839304961f021c9c3430eb9070e65983170232009400b8393025a070a1c9ccb306921c7437a86fb067a0e4c703870887270cf438b808701020214041808d18ea311420f81470f61070e3bb87430eea1df420f81c2862f0bdc08c8003004a005c18b8df7072605ac09681c308420f1c1dd87290aee1c4a210c71d0e2e107c39841c3810e02040418663038634f40b98c4c8727046404080830dea063408a83411dca1c221c3c4cb0a310c5e08c82f7002e00940998081010606346ef82fd0bc20b9424f878a8387021c04080830cc632aa08cc3930e6a046400185730af21ca41de871282330e4c0d880bf016a04640e3834d0e6a1bec063870e823304640e1857b062e10841c980031bbe0f0439a85790e250c5e00b8025084204640e1812d070e0c5c1ca8081184a021c66c8085199a33443ce82690eca1d7c20f881c8af70e4c39a8e330005046605f80b5039e07241a283410231158e26584a887270e4c0d885d505660e143874421817e02d404a834b038d0e1e05f80b5070e0e4c0e3438780060e1c0e184f31bee1cfc2108ea50e1d10862fa86610f150e1e05f80b5068e073a1b3cdf7004a005c76340038e72000c061802907ce3b42128c26b04d2330a0bbc1471ba9025619e81768007000c39c80bf01860c6c230861f0dee1422045c31b0491000e001873907260204012801701060254128818d068204540998387011631ba128c393017e02d40e78cbb04a218743058366870f1bfc387873f0e120d5c2ed436786821c3c39f87090e5e368c39842518052005c05f80b5039e1334268824f99660f4204ac393017e02d40e38017004a04b41278ddf0102020c12884cf0dea) (ReplayFast.packedGroup 6 0x10dc615425f8dfa029461484530292307c2a98c17032e01ec02b80ad1f423ca412f8c230f1600841bb8b4284bf154c60b8149183e30940528c2908a6065c056807b00ae3e84794854b0462388c60e41498056052412f80df184609ee150822284bf052412f8553182e065c03d80a5185202b413d8c33184a08bc6188b430a8a18f213dc149005628da12fc0a5185200ac2298a37186505260a48c30829f02946148553182e01ec0cb80f7015a12ac61780571f421adc7df8f41073a0d8c0a78c1b06f605ac8194229814a30a42a98c1700f6065c07b80ad095630bc02b8fa10d6e3efc7a08de306463dac0b5839d06f640cc60d4149814a30a43a686fd0a86154c60b819700f6029461480ad184a08bc31e8b42814b154c60b8057015a0524114854305aa029460f8559186630c412f8c1900f6065c37e8fa10d5a1b4c13d8c270f7a308c2df82c305f30d642d0427b8aa6305c02b82d50452029460f825f1832065c056807b0dfa3e843698c310ab230cc1108543005a006400f8025057a1d0c13d82f10aa2124c2d0845b0c4e142213dc3790c4e168422d86b901a2034c334425f821e04442a840a584be2d0c11485430292154c60b802d061a09ec6138c25014a064c0cb8c1b1832116c1c78ccf18423dc47a186470fcd09ee2a98c1702920c3461380ad0452150c16a8c2505f2308c1c68c2d0f861d746108ccf183201ec79281d504f6307217cc25f16860b541148543015a00b406f82f908ba3b741fb813d0cbd0be606f82d50aa6305c0a4830d184e1ec4619425f8292154c60b83a9071608a416a8553182e066460d8193185a1f0c2a18c25046e08d46118c1d18623c4412f807b186630642aa854f1de90b5616a8b430292154c60b82f90753309c186838b8e96307a17cc2d51686111c00f8025057a0be406882b10d5e30ca17cc07307150b5616a80a9088e00b43f342d580ca111c0a48553182e007c3238f43185a11340858c3305aa307c18682f9184e30943ce80f485f308a42a181490aa6305c00f82bd061a3dc46138d13184108a60168474843b19347e9414988b600b476e83f702923b643268411168608a460f821d1846037c7e942d5889a0b5210ec21d0d5e0b52114c4111686052476c864d0cea3ca41fb80ad05f208a461180a9043908a61fb80ad045201a217cc9bb0453001410b414987ee154c60b802d057a0be4613896d014a02bc0c98197183630640cc810f02222d0c1d48c1f207608a40a48d53057f0afc6194229843a308c056802d057a40ec2a18149043630cc34d85c10da21ae423d85a10a1608a21d4c2ad075125b62a98c1701ee04ea17cc553182e03dc0cd813a843b154c60b80f712da0a9415082a3053e30cc60f8c27184230c42a3821d1e5219d417c496d8aa6305c05680f7003e009415e80d10f0e034c0798c2d1686306c0c9813b0f4e3b64000864d00d2102461843a9804a007c15e80d10aa6305c0168193032e306c60c83a9021e25b24e2c7bd183d0b5616a8c3292db154481d495d8cf63e140ec87eb861a085a3c5c0df0a963c443c547e79fa60fdc76e47b184be30c215fc2bf18611bf63e18c2c8ab7151c6184553857a3d8a2a8c5530ab617c2197c32104c50b5601687b0815b0b540568c3305221f02056c45f05aa0a2400f802500560af4068832f04c630841458c230aa202b43cc455185ba16ca197c0250512007c16a802d003200ac178832f0433088c2a88218865f00b4012801f00320bc416a82bd0926044482c833f0dfa0ce216acc1f05320a4c6138c21065e307c1468c23057a009414487e70532309c00f80d1052630840158ed705aa0dba3f3cc1f05361f9622f8c328dd3150c2ac86e918511f1e2558141182d11f61fb850d0f8630c42e1810d08f90a5e06e806884ab0a5c12a42bd985a1f0c15e87c716850af661687e7089230ac3f28c29057a30bc209c4131d850af615e8c1f185a06bc61381ad182e0c340d18c1b035234343e1850d12da35aa3f3c7e7035e309a3f3cc2d0f861fac4ae87e692df007403a496d86fa1dea4aec2bd183e30b43e1895d031e0a64809495d80f606a460c47ef8da211da3e1c0e101ca1f0a3f5c5430fca30a43e38b4308221f9461480cd07e51f963f287e7835a305a3f2cc2d08960af460f818f0346306c07281af0352309c60c8d0d05320c3403d87a68fc70fcc61447df9b1e098a3e3c2bd183e063c0d681af182e1f167e58c2681bf038c06f87c3983606645a142c385220b0a15ec1af0e960af40d18c1a8f831ef461142bd8f7a032c6118b43184e0df414780dd0eb6307415e826504ce355461047bd84563092161c5bf05851eb63d68c2886ef1b740028f7e857f018c00180d11a260ab41518c21183e308c03e81d9057e037c1bb8e388f6315643d4c45d20751e0e116876b18451d2e1178c2483333a9c6178047186203bc03a8411185a0664614471f87ee0fca15fc0030a92151c61490411865067e1538c2100fa0a8461182af1866015c14480cf0196039c22685c10cd23efc35c8f410b3a16842c186271856142426f84ed183234341918154815b01f42ac8c2900b630c406980bd017202ec05a80ad168603bc3c38c2d1836308c22585c30516099c3c18f1c815b15646148c3101a600e420180690c8e193c05686ad18460a2c13382bf0b8630b2056cc2d015a)) (q (ReplayFast.packedGroup 6 0x1745a18fd30eca101c0558c2880bf001c06980bd00ba2d0c02a86dd0d7e3d2c3238f85000a3f4c80a83f707c2150c3f14033801230941c6800d004301f403d8718801b154c60b800701e6306c0c98c2d01a602f402e8b4300aa1b743238fd300420ff43d640098aa6305c00380d300ba2d0c613819b014a1f0400380d300ba2d0c2a98c17184e066c0528553182e309c0cd805d16860024005c033007230740ee8007017602dc05a805d1686007c1118543006240741cf8c2b18523de461840098aa6305c613819b00ba2d0c02a800701a63d2c6138553182e00040058009183a00343238f430fd61d6c60f400d800e034c02e859716850026159805d03e208f40038c2700c6306c6a9807d184238ec2a1805d168600340048553182e066c00380d31fa2017c323864f0d761b6c35686e9186630c42df82f90f71018e02e8b4300f6306403f8c2b0002007c033816b1abd018628b815480bf04ec7968fd08043101c7e9400780be30a422d805f185201745a180070aa6305c0cd8c2700c20af40cb8c190106018c67882be800f053c610808500c2017c61480630042001c60f828d00ba2d0c06f8055057a0e7c08786bf00fe30ac22a80d1055630cc0888543027a067e1fb8ec28223001c60f855b0e59043e02f8c2902223b74088806100be30a40108007183e037c22a8c2b00fe0fc42a1810f0afe309a0a7cc2d00c2017c6148021000e307c146805d1686037c02a82bd00fa07643ae8d830d7e150c7e386d3073e04441ec84eb07de30ac61980cf0b06170473382590b3e0dec1ab868f184d044602e8b4300420fdc088413f8326306a087c0610042001c60f828d01be007c15e814f1ea901866168021000e307c14680df00ba2d0c2a9810f184e017c6148063089a11246198c2b010e33c202fcc2d0042001c60f828d00ba2d0c06f83fd08961df41af4007800e0abc6198021185a0ab4613801f057a1dac61481490a8604fc60b819b033d001e6168061057a30c400180d11862097c01080070fc900866118c31138a008400182bd0a8e15246198c29054a40fa010c05d1686086402f806100c6305c37e8c1f1852100c10d8797061a309c6128231183a00e4034864700421e9210dcc250432086c03180610f3a158210dc05d1686018460f805f0dfa309c14c810e84330864619805d16860af410d82a1183e158413b8ffd18421bf47b88f430c8e3f4c02e8b43081602aa150c003057a3fe422d8c29044a307437e82a08437086c4e242a180ba2d0c01c83ab08ae30aa10dc219186601745a182bd053609dc7fe8c210dfa3dc47a18647054230a4229821a85431c7c02e879a84ef0a6c02e8b43088e1bf410d825f88b630a210dc40306bd086600182bd1d91066614886be80bb1dec02e8c2c829f0c34181405d8716007c15e8303051a037c61881991836064c02e8c2908960fec1f6405d829e0174055cc7d185d017605581991836064c61885c301be000c02e84050cfa01cc10c844d089230cc6158cf108fa309c73786ce84330a3402c850281570a34618807f0156002c61583a708aa086461784050eee1b347c2905d2029086603f84131855053e15e850b029e01fc03d8c2b1832115c2768500829f066460d81930a4a066460d850d185e037c6188c1d03aa053c63e8c28829f112c2a48e388293116c82140219e861aec010801119dd044606f8fea821f305c0cd8398815b069c60c40a59f96307a00fc02d014a30a40a48c19003e111c2278218803f1bf40528c290aa6305c2558c2f021e307c0a48c19003e009405681930336306c61381990a2e08a45a18c33022230b436f8c231afe0e4404741118a2e02ec067902d1d8a0da40ab8e40815b086c0878c1f0222309c0528c290efa043c60f81491832154c60b8057015a00ac3ae8f251842075419b8cc9199e307413b826506f63c7c6114111814a30a42a98c17021e307c186811104be30cc0a7877d015a043c7aa8c1e84bf043c60f80a5185202b42a58f550437052460c802d00fe30ac0ddc457037504460a48c19005a033c088807f043330ac0ddc4ed086d04460878c1f0aa6305c02b80ad0d7e3e140888c3305563d146104111814a30a4056854b0435043e08782a718420abc619807d015a0a8461180df0aa6305c02b82ad184e066c33486c704321b7434180cf057a044460d837d033606ec2804219829230640528c2909be13b46b08c2a8223043c1538c2100fa02b41508c2301be154c60b8057055a309c0cd86690d8e0abc61980cf029230640528c29095630bc28b81551d8a30ac26f8d60821f052460c8111021e00ac10c8c2d04be2d0c0528c290f7a1d6210cc2191865097e0528783185108a622f86312059055622b9136829f052460c802d005601f403f8c21185611641318161086d05260528c290e9a097c6198149184e18c401282c318460ac400f82bd01be08a40688553182e065c03d8057015a03dc7df8f4106f20c840aa84df220105261618c230292307c2a98c17061a053a161c25f1866052460f8553182e065c03d80a5185202b407b86fd185a112c61287a7061a1e74613422984be1f920a7c2b101be00ac1618229029e0cbc61042c3814a1d3461442b181be097c6198149183e154c60b8197014a30a405680f7005a033c15882ab184e3084186832312ba08a40aa844f09be) (ReplayFast.packedGroup 6 0x130478684c1087a053454c8a9709062a7c51d860913e21b1c54e85a30586140e281856108b604fa363c2eb0f1105360a684c1090241ec24d44c189822a5c54c8483153628ec5518a9f0a3e1b1c2f182eb13e1130626086fb1549130621e86df09822abc63c90f9155513062418ebb15ae130425646df9552120c75d8ac4887b225444c9011087a1afc556443d8dbe10f40a6caa520222ab20a5c14b029a3ce221ec7170e3210f455c8ad515b6147c20f8483093630fc75a84850c263f7a21ec719087a2aec6588ab6887b1c6437b8639083e10f479346f7987e1bdc56b443d8b7a10f238ccac5156a120c75d4717948a29045238cb114911bf62c78f268df73d9c55d46f7986a14da374c02b21c51b7e5518aa1153615cc30b86c78bf627c235fd07b09591af641b81f711391ae648681f7126d1ade0d9889a833b06740be81c68a9b148c2a646b5896a3aba357ceeb099a3c8234dce891bf6152473d468f86a636e4754467583f23a22331cac51b2a25e22c1c161069d08167448e7f0b063892027c105094a013a0eec52b03ba15020d5c1ab0409197e32f817102de32f232fc00102da317a31eca650aea292231cd0991656402459e461581063d5a0d5c1ab02e605b462045a1873e104405e8edc8927039c0728d808523113414885c10b4112462f88493092200c22f0c6330a11167e22685c108f5165e637857f896a04722afc1a30a31156e5818e911391156625381308aab12ec460439d810a341a103c207073a24a22a9c4bb1381153e406811f108d14b642a84bb10c5094612880008a4b134c3194259a16622920fcc25903f114862ea844501da11f2281c5e90bda157a23ec3890889117605e80cd038d115622c843288a712f42438f0288470d344074413828e0e9a205c0931eb63d421f7c5db14950fb600b8fd687c7051c7cb4135869a03bc09a43dd8bf2185a103c39d122107f60fe820700610e761ce893106c2244a1ecc8b7023e20f21d5c8c3101e047c42443a981ba0f721d3c3531ba90e761ab835312410e661cc8d850b7e36a21ccc5c30b7a362214cc1b31b910a5614c82951bb90afe15f88d88723236c44781b310190e3e7668b18871b07c47be438b82da449a1bec72f0e610de61ab8f9486ef0d847cd40d78322035a1b4c0e50d790d8e216913a86bf064c37d4337889e3a7a197c4090ee90ca622d902c864700d480f40d981b233b2181d10f22190be6761844485d31c5c120425381d60f92027c04f1df9035e06b825285ab01341d0844307a50b2e09481250a590b0e0888750857f405c44642bd8bc20ca2158c4710a1d0ab63058f33044e3922155d043082d0a9e26684a88543164c2e2429b899a320a13bc0ed0851026604c842882eb047c0ba425f879e0f54026844484b3096459c8599167909662c88593166d07e659d8b410b1e2cfa02cc1d500b209b401e80790d26148432a86450c72408417481f88453023413a421b850e0cfc65c42199d42175210bd0db21b222e20a4c4a70291022604486f7187107965588e5483b744f409c413380a2129c575813283b30ab411141cd83b2397a0dfc4cd0c49069e2ba857315bd066e318845f1ee906660c981b682f303cc21141558c0636920a7c45707c505260288fe307a9022604486f71a0609b4687413f82723b7209ec01b005604ba088c2ad1c51043e015802f1c561ad41ea410b901222f408f884281c7359c629826b1ae1037e1a9836114e902de05a80bf039902be12590b8815b012404e40ab8aee3cea004c00915a202ac2bb8571164502ae5688b2f0a662b4430a40a588de1712033c2cb2239018e143833f1fb21112005c00b18fe31a41338c7680bb017446e84b71185017e0d4816880bb12fc87d403385261d72010c1af0a0d007e0718198801b198c38e835906c2219a005c00b1c2a09ac6e2400b84da09a46de40098e4a2b3c3958ada800f110c6d840018002307c3de805d000e002a000cc2500020a64613829b18660a343ce8c22800f000400380f318460a3c61382911866002461487c7045230ba004c001051630841488c33051a3acc60f4001800e02dc00080090216354a004c05d0012002e07a8006801300040578553182e001c069805d16861abc6168c330012307c612879d0f8900263a68c29089a30cc2ac81488003154c60b800b027e001c00580630c8e3e242a98c17032e30640048001183e00840068c2301a602ec02e8b43003e0af402f8c2100661e6202fc1a7037e333a019c1d703b5002e0048001183e00840068c23000e034c02e8b4300aa002c7a5402180fa01ec6108c19066e0792000c0090aa6305c00380d3017601745a1801f057a017c60e81d50002191c3268f890d1230940198c2303b63084010837b071e306c0c986fb1e9a05ac03d80ac804301745a182bd00be30740ea800701a602ec00480010c8e3d0c10b8f890066308c0ed8c21202a154c60b8021199e08540cb8c1880bf00242a98c17000e034c02e8b4300aa019c1bd80010c8e193405286891836064c37d86dd00f605e2000c00701a601745a1859700c6000402f40a5871e3092033c033184600242a98c17000e01745a1802100be064c60d8d5300c6191c7a1806718521b7c6a48c3280cf001c05e80b7016a007c029839f0062074c80a85432085018e0038553182e064c60d8d5301a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x149c1e683b913fe169c30687c30be2087c14c4213922640041618611034e1c7c2fc872b0c1a1f0c1098869062221fa489d0010fce0b0c30881a7078e1c7c4b089fd13ba24544f882bb20be08a238fc3430e3e1f9c80089330bf6184416181a70a4e000c395860d09ee186425a83b909f23b742ae85ad01a2071428c472b9266169e80082c30b4e21144d98f83136d169e3f390010c220b0c0d383b9079a149c2d3471f926617ec30c90010fce184416181a70a4e0f341dc872b0b4f1c7c38042c385863ccc10687e705863ccc49a85cd0b4e18d44894935858643e480087e7078e3ccc0f8833b126a3eec422895b136e1bb44d049358c22008c4b0891513e21c4e82a822885870b0c309893520020264428887f121a1c4a49ad00106760af2499d00110a124ae0d8811502f50b0e80082c28e3f000c2f3871e924b11ac2204923963e2fb42018e5c9227000c1dc83cd21f218440118f330b9a16941a789ff0f7a24440ad8d490671244600187c0921b0d64316490393ce246477c8a1491b3184485d86188fd7387c1e847e7a21e391a3f2c6ed14b51f8e27b81c700e60aaa3e3c92311451f1605e82e08f87149c724839f21451f0638c85d48f7b083c10080308f73117c7e146798cf212a23d8c40307f62dba3d6c3030c311e9e3ce8a828f4b12fc25d8a768f3b20240d988d68f370f3416c41059de604123bec5cd0efa14823ccc4bb11791e5e2e690310a411e2e2b489c3130a3a2c52a47838aee2c523bec58d1a991dee5728b20826f122c09b47779a8207dc3774775817243223b5c5a50ab9049e09581268ecb141c0d484ee859717ac16584a884ef09dc2ea475d80a212a23add10907011d6600182190a311cc60298af48e4b12ec46241c183821462389c8e90aee229a35ec58d0c551ae625f88de8c2f117c15280d08bb712fc46d4127824e00c221ec4bb11750fbe081812e86e7164405242bd90a20af41bb886885871ac404c9120857b026445341a7a2620dcc04c8a011fd2026456581a715b9037e15e89dd057a037c51742bd87de0d4c2ed8a0081330af43048f0b05860af430480991dd60d0443f889b18de12d439287fe85870b0c15e889d10d243743988836858738dc16142bd914a0af419d8851087a17ec12c8618887b227415e88690c2e10f435c86bd0e260bac870471389e626aa35ec4f313e91ae61a2881a887b227421e88690c2e0af41a286bd0e261ae40a382eb1a6a438442246b9921a1ae47dd47139cb6245235ece5b1205185e1a182bc887b0d1c15ec8a510fe0af430b843d0586226c1a0875b0ffd10f621e8617913a0b0c15e85f90e2602847cc889e857b0b0c15e8a6f18f243e453842bd8c2e0b0c44e88690d7a206c1a687ff0eba0d3415e87fe8d7b20dc35e8f7c8c2f1d6430b82c310fe22743aec89b0eb73be463c83510ea2227a30bc759113a0b0c15ec5f910d2185c2b484f3113e0af444c475986961ffa1d3c24b21cd0b0e45183a7058622745c18fb7113d13067048632874f0e9c63782c39146227416188a4874f21fc04c84c1099a12d41d3889b0e4b06cc28844c1896a22742608724874f0e9c3ff474f82260f24018474d858a0b44068474b81760abc812416989f205a23a1c6091dd51cc67be81f710350e9e1a5834d074e20da397ce1f07a5130626088a48e5712fc4d647259e76229238fc299043e428a38ec23f090608ea210c23f084208ea241c0f100e904fe89e813e86d7120c3ff40a189f20daa027c0ed0141005600a804e873b00541ce4615802a1852248c0150921149600a852483fb00540fe42cb802a0b2a10cc01504311c6600a900c821f005408743a5802a0e9238bc01514310b6600a82d88a7f005429f44d3802a134a38ac01520391bee00a8a6c86d700541b546f7802a2c1a363c01519450bc600a82f08cc7005484d4653802a1c5231fc0151afd176600a8d12834300540d041c1802a07022b0c01519e10b3600a82cc89cb005476540d1802a0342018c01500610a6600a8eac8133225c04c82990ffe20dc08f8e2f10a1120e08f88368533437414c40998682026214ccf67114905d600a9070813302640ba84f321a505d604c817509e62a9c7c58aae82eb05d485d849b0bb2186414c443d9f162af2209c1b314090e9e40d86bd21d10b261258586853343b455f417589e602620a6c0ed0889026632986091e1602645528a3d155229a40a68933082627ca0a6c34b069a1b1c4d44099887a139404c8561029a43e40ba8a6b126a2acc14c89f482eb120c0ba8c9b125505d624182c90c7e051c1d3814713ee264c0d981748c7f243449c863f12290b264d7874f1c5e27e20a6c9251342047c71789cc813313940a6843d09ee15841a78015196613e416485d1013214fa2b0d0dd0ca5139621e834b069a1394331856109061bdc745848321f225ec4b0863f85ce18fa37bd0f91362264c17587891089198e53789af13f20b9c1a9866289cb290451f89a121f2120c521851d1a5a273215ec1470ea20d4415e84e48ca7194c1818e47155d0aa61318cb9055218ca36fc5a320d21d42329c303095a391c55d456193563a2c4bb443d887a3c3421e8561154a28f45548a6921ba26a43298933069a1b1e88289748ca7051c74689f28ac310f435f8898898315cc451443d914a227445183030ca50b0e2b983dc829b) (ReplayFast.packedGroup 6 0xef43b983c5014604c418a81c302363e9c37788a920a2107c7c183d909e619820e1c11f000238bc0e1438784261dcc0d383bd078a028c1c38eaf15da245a1c3c131070e3abc213c1c300010e1e08f8386862b02842aa8e4684270c542b98d4104260c542b9843c84271aa40508eaf0425046e21381a70782046a213c42704e20bea213c2fb0ae63abc42d441d9d5e21821f5ceaf10610e1e7578854870b3d9c41d435b8976200218ac0a1062a0d6c7b389bc86b73abc1ad84bb127d0d6e7b088c0862b266c50586c912390c4642382b585ca23c4472851f05690bee72380a10bb508a6050822885e7164459342c38006179c860829884e723a442d8359111109c62b984bf11a908a621e85730aa9084e5058573140d07ce2f585ed035a044a050ce37014107063948734814308a40d381c103e6084c1a580a08427000c265806702e902860d381f304520f0405083411c8e12fc109422983e6070405081a71ca209c41e0822884e3132c1c384f90fc508a60508f8b11aa15a446b42138f1623520f9c1c10006430c08d81dd8baa13e438c415b85e60db40ad833880ef041c2a48c57188601dc69941c181421ee42e641bd958241ba08bc2db048609042d882af0b9d028605081bd068215c408b41bd834e02840e0800303ba132c0de41dd81420d2c0d381c11c8e02841e081f30d720d0425a8613216a07747728f7d022a12a423f87c90a6a0df431641dd90e60774830881683e70d1c05041dd897e274a0e2c3c307621bda0e0c0a10236069c0018e47096a06f60de81c10b4a0fac842411b8c22017472340a1a1f2028208bc751035e3172050c117023602840e28931120a24844a88f65067a24a20e2c1c5023641b43fc41c5822e1ff408dc11b022e02840e28e47067a12d4006875a838b046c0e284b50eb1071608b908a8237028419e811a838733ec429411b822e046c0e281c30566077465b800d0701077683b8ff2838b046c08b800d1df221620e1d08906fe0e141a981b314b1046e08b81a70386213c2fd800d0a52046a0e1c1c50566070c0068efb023507160e285fb0f4a18620e2c9ef13ca40a44f041c392be272c4f5824b04e202341dd89de823728e44f789730e822a4208bc3430143069c05083bd21f23ccc0f883f70a8616ec299857d0daa1b0c08b88450236070c48781c512160d6478341c5a1f2243c47e884506761bb448441c3834e02841e083bd21f23ccc0f883f70a8616ec299857d0daa1b0c08b8845023617ec72885d5056618640ee85532112256208dc995120e255c4cf905104e6107c20e84271e61045e0d380a11e6607c487c83c1022e3eec48b902f1241045e0d380a11e6607c41de83c11f7607c42ea82b31d9e258c1148a028143045c0e280a112161b7c0e281170142242c48385fb121a243a050c117038a000c08d85a30ea202841a88f8b209a269a08dc1a706220b0c08b81c50236000c0e18219070d070e7c589c71d4a269a08dc003132a255c4c8808d02361d4405083511df2266208dc99f0d6212d40e183871256046a0e2c117034e0b0c0f985fb0c32071485a41f3838a070e7c58998822f045c16181f30426069c00182fb125a070c752894c85f7069c00181c30bf64184482890d1201084e08b81a7058607147c5880483e7045c22041c38142070c380411b96da0e1c2af8563206a3c4c2f385eb0ed5045e0d382c304260b942fd83110a8616ec1fb835b0afa186434682fd096a045408b811b062a0bec5b6848903e62092244c8ad11c61c9c464864109123aea1adc2e50bf60bec29a82b5898e178a109c2c30006084c15a875101420d4448181a70bbe257c2d3838083871d440d781c309160ae61f58500856b084c16185430b76069c1fb86790afa288c4b48a1d0f261e444f386d90bea1ad41c28381056a0ae41ad859b0cd11ad60d881b3070e285233cc2130586069c2ef895f12d6169c1c282b3217e174a2d3c1b103660e1c4b345718b461baa109c1a70586071418885711f1628520e2c2db0006132c1c3855f037a174c0e282128ae320540fb85711efa0cec4ec457183ee0b6c17f8eab022a12d45b6885320ee3c9c20f88568a5341dc31544c986b21d6a220c9191236423447f40a18ea206bc0508c5c8623069c1dd82c39ca243e47b388550586270475289a485873d9c42a8fbb1ece2154172877705f9077630c84bb0e2626e20d3c1a70586077422042c38af207742b881a711d5077600181a705860774188908f041a15042f58529113e17dc26481270cf1132630887ac86230774161833d057907761618349069607740d383111c8d07760ee83c70b4e15c42bb81a703ba0f1c50d86b50eb107760ee861109b21d620eec1dd0bf623620eec571034e184426481dc8b4f15c42bb81a714363ffc3c144418c221f1a161c2c3200220da161c441058624cc38085eb0f411106220856920020b0c56289f905ca1e24263c47f0e01110680081a7113d0c462b88405101222bc22088268587443c18881a70ae20b0c26388bc86233abc0d3908313f50b0e2b881a71d5e07765768a08834f069c3b981dc8427169406841dda002069c19f82bc834f084c1a590010c221f9c10982c3034e000c42885fb0c3212d41e683b90df6169c30681dd0f85084e80082c30426184413081a68427084c489900100061f9c1618611034e)) (q (ReplayFast.packedGroup 6 0xf1c0958697001a14a403784a70a9d1a5e3ba80748b3f0df425f855484b31c3c00440ab81163ccc1a1833d057a0dc426d825901563952237c46f0b6a11bc312834b0b3d16d6866830688df0cf41a5846f060e17bc17790c71f7213fa237c343067a0dc40ba870f08de3ccc2da446f82ea16bc0fc8e8508de2b8c5498b411fe628aa2dac3cf067a0d2c26d869709fd14de2da85368e27230c25688d081ff03fc7264675819e406229bc08506e21fb43b487b70fe61fc43878c98898f15ac29b43db9cf63a141fe8bfe8503023c816411b8cea2be47d140af898e02bc08d828121a20f6a382c5470a8a37d2380c18b0e1e07e426e90bb1d0d19c652e8b33144219c44c446fb8fba126a37bc2a505c10a061408a0e8ceb2c147c68b0085f72b0c56382fb13f23cd453745b197fa3a0c1fe8e788013002433a42eb82ea1c3c17544c7898e2bf22bdcd950b6115562bd911b06ae0d644e7427b848609ec11f42eb94ba288459582eb0aa91ade3b4824b0f6d19c63768b2a8aab29746ca89888a731adc4bf443d95c611ba217c3b51f7210bc6924385870a146220ec1f1041a19c420e8555087a3cac392441d883a14e487e46eb91e621ec47b882d193223ea36fcf9b10f91b6602e8e548dab0c446c546c991ba06cc44845778a9a3962296c5770a591b1e430885d1e2a219235cc0cb0c320ba235bcaff1b2a293a2bcc5af02ea1c3c0fc8e588aef15e42bb88e481570df4055870e8a9f153c35ace8117f60ff473b46b182ea17ea354c7050e7e0ddc3844697a12204da2eec371039600342ee8c491022202c3fd86ed0ff119e60ba867190f6218c1758175001a20b443d8d9511e519a606f837d038218f46444383801a05d4416880f11ee237444881b30705196635b887e8c83033c3e2463d838215ac1be4619819602e417046138f3a222a2fdc8f311a221ec47388b51b8e20b20bbca2b12a62c4c0bb8a6485e7163c17943e387c62cca2fac98d167a299451586ed1681177640a881706ee20ba212cacd15aa3c5456c406b884a01aa2edd01b0dc5171e4c38a1f16621f9459445b1931215d44c645ad8c7a29721f1c94b161a29741f18a208ae315c451445a7861a217a2cfc4a70f09166e6d383fd1b39164601683d488df2b6c551846f157d15f6451889508de226a1d2c60f074911b62be88db08da22aa2b8cb3f129e298c1f18b108aa715c45de452d8a5a23da294c529114109662a982588afb11ac23888b28aa742cc2a945738ae6151c2a48e628ae737a42a28df28ae337a42b6c3fd1bd915a602883d4825f00b400e812e839302ec06581c88ac738d41498e0a8a5314a44514535924614d22a9c4bd11b9153e70c8bed07f22fa202cc1d500b244ca2a6cac9114514d65f88e6d07fa3982296c57511cd14a644f881b0b8e227228ac56f11c113262358aee898f2bdc78a8b0086c3145450b8b1714ae0d8458d44bf8bba14da25dc5190abe1a5a138c8e504e22382259c48b07be0e84277422984522db224cc5a30a050e2e89a88de86f30de41c58ee4891f3d3c28c448d855e18ca1b0c3611e29122617782ed08ff0edc1e580308883121c696427784ee139221fc4ed03523cfa1efc48b22450f767ce888287b7282c50489cf222e283a1e1cb2916423cd459643878a9e2302057c97114f629e40578a30870b157c0e34381a0d61fda1adc3e11c590c5650f8a1b04e22872188c807204e2222073c0e70b3d043e013810e853f039414f4309805a449217dc09915950b2e01e83de8587075433842b588063c6a087c01b021d0a7e2258c8484e3180c2a6423b8bde123c24686c7060d08a61dd84da8237046c5054213876a0f2437b41ef896a146402e41a787860ec409382990ac505d605083dc8147087c11d823f03de0a7c03982e08143069c05180a10782391c308852c814302842b9885b014717ec30c80a1042609c40d38229042602842b68573056a028c47088e302ea3e0c47442b58142069c11482130ae60eec1a188e3058613cc2b988c9202222b20bac00309960b2c30682b50cb205d2161c8e3111243444744229842608a4757421384260f040d342138426184402e8eae85032c045288a7f1eca2602109c1a70426028c14080a10bf60f0430c84b50ee6184488882df14e644240634281834e0f0414042b58996000c2d68174850302842b687991d5d084e0d383c1041a3abc79980a10ada1e6208dcafd160a25f43768a4c8143028443080a1062a084c08d834b0bf20c42109c1a707820c520e1c2811939046e1ad80a10236069c1e085551d5d046e0508861034e0c5417d80a1099617e408d88f111ca223c28f84c911f213cc28c855f119e06c40e38487070201cc18481c30965046e1a180a3834e046c05183c10709046e051811b0ae6210208dc0a30142211a051c11b042615cc2b680a3034e028430883c115a6252450d83bb1c5e1c04573847f09162c2c3bd843f1d69046e10985730146046c0d384cb0786184400183c110b61c047dd82c3053207c4208821f047e08f418f83970a31084e05081a7014617e41e082b506b5028e05182130ada0e1c504810b1c5d0e1e2b6885d1ec22022109c0a1118202842fc80a306b623ac10988f086b70284430421385ca126430c41c387b6105a051c38706b604c41098773034e0ef41e280a30386215471781a70426) (ReplayFast.packedGroup 6 0xb7e25a82df00b90d8631483608707197c69f865f189e32b218dc4a106362c0a0fec1fd050d0df62cc862886c32cfc4c7836116750d8e847847e86c3148c2c3426b84d63842193c5151139094638a844480030004128826d1995051e0a38f94863729f45798aaf1d2e250218ac43d163a132456d430b802e00a41ea4307819603342dc43019fc23f4a17dce790a9637e2046c08d083e325a0a5c07b02950bce1da874e85db0a943a542eb8012414a15ed13d075d0ae60b084b2854f005c38c4261879a00c212cc6e71a2d090e06f83e1038108ee3748f0e841b0b642484027804e00a429841e58b460792105d0d511a1070e1258d950e8a161a025c04b0385079630686330aba06bc15c41c59b1e0aa2060c6070c062892004c33d0011022e2ba84be8013002404580c0837f30fc47940c1868605d41a481c48013002418d84610181002619e834b01820d241a1800902ea07940df84f3029e14820dfc1bf112107fe88982aa82bb02d403a40098696096400490dd02ba0d0c1758175022a0d24121415da1ba0a9c0ba82eb02ba05e602e826082bb05d412c8df716da0af425984db03e207fc106820b04760ec401885d502ba05e2175c4f3054f096423082a6857b0c1c2f782ed095205dc26d42a782ea087a138c97f15c202344a0423b91ce08ec29e426195da230a12cc34904b1076611181d90919096618d817506860cf40e24243912220b445a880f1f9e23720dfc1bf11ed08ee47b912b11d908e62c780a484433ae47918632843f22d4109c8d1202223ca0f2c89111ba203c0d38ef8839b0dbc26041c590f620b443188911eca23ca0dfc1a721e906f60d48166834f21ec1a98862831711b42be4179a1861c620b1c251198104f641688630e8223ca09bc17510f504be6758b70825705d44764127967e439c59940c186920d0c004831b067a19e2057c74d047902ae364880e8147406c2e640738a920732004c00906920d2c0558073015e1e5c05140af841a15042f683068147028c1a4834b065a01cc1a1833d015e12bc0958ec102c61772057c0ab01460304039860f07620cf435481c504760c1c2f881ff0a61028e0558009014602bc1e78e2b041a09ea057c0090156028c1a58073067a02bc1f68fed1c7e08ec13d87171f72049c0df84fe824f002405580af07da028c7f6827b1c7e0c041d240af841a0f34097407381560d0c19e837106960c140938179015e0f04847817502ee09ec38780730db102be1a5805106920024182812720f2026c0bc80ab06860cf41b880af027a05dc13d85d5082201cc1169129001a3954262818b1b7e3892057c34b0012049c0bc80ab06860cf41b884a7015e0c9c09b84110baa08b472b818b8396079454687a71b1504de055812702f21294182823f04f6183c7874127801202ac1828051024e04be847907900ea09ea093c34b025e01440558009024e06f403a4127894e0cf415e8051060a02ac0048349069641e413d809b1fda44fc37140c1899e1892055c343067a022c05540af8baa132c25d40a3808e41e403a400980120d0c19e8371024e3b042bc83430696002409380731d820d2419e80a3083a3b04060407380e610541c240a380123b041a4833d06860ec405781c5034e14bc0ff80a2824f00241a4833d0686049c045861f0c4a179c20a800d026d05e631284cf01160d2c182813d02ef105413d412786860cf41a4834b0705028e1a183070146049a09bc6b90d8e13fc85b81431baa1b7a060c1750e1e0dc411f82430442350c06082e082570d0c19e80ab869219e2004c00906860cf406f80ab06e20e3a004c0ab06860cf41a4834b026e07c4106820b001205e403783cf07aa0e84312812b06e212d40bb8f93088905de2d783db02361bec0bb4009826e083418280ab00120cf41a18179099a305415341798b5e05d41b88258826f04dc2da8009026e062c1a581bf025d05de13888e2826f02ac1a1833d06e215e2055c33d0156098415e40ab8686022c1a4833d015607c410682ea81830c2c37540af82ea0304061853681570d0c045833d02ea1c3c1a4837106963ccc05580af026e0c1c2f782e305de3ee42b883e3187e15ec2d64137879e0d2c19e856906c615c41f18c3f0aea05da057c3a107aa011c76184d906061ad2055cf330012022c1a580ab067a05d41a4834b015e0c1c2f782ef1f7217ec39c8212815f0cf41a4834b026e129c358848f088902ae04383a1015e129c0558edb0a3102be04383070426431a055c4a7024e157c28c821f02f208e2004c343067a0d241a5800903e20c140ff820d041602ac659837d01160d8433482f3015e415c37d42f386e216bc2e382fb1cb20bcc18a83c3150d0d8614c84a9096a00341b0438f8b5e15da1b0c37103961b5429d8d630a3a2cd415f836108490df61a48009041a0cf41a181f105d705d438782eb1f362cca175c53d0c72358c17540ab801208341e7833d0696002410681ff04160fb414c83d31c7e10bc27f400988de32cc0558307091202ac18382e308de32cc109837d0b5e17a419e834302ea0dc41c7861f00110e3e06f870f0c7a18842cf437d867a0d0c0ba834901163ccc15e85f50ce21c3c2ba8539187e0e3c25f412b86fa18f42aa84b9097d02ae05585af068605d4095833d06e20d2c380812f825e15a2095c0ab08de0d0c19e83710692))) (q (q (ReplayFast.packedGroup 6 0x11ea0e7c0b5008a37bc0e78d731db610446f486a50371073e02180b5008a442203ac41100e903f681b8dea808703f46f7821d042e37b4021850d1ae6068c14f80b5039e105a10ecded008603f46f7850d1ae60a7c22d821d2055010e02186a51a16010c07e8def095637a41cf845b08ea13a48154043853e35cc16f8043051e342a16fcded1ae6014410b83f7177a0d7c1ed82df18d50f6e07280b5015a0dfe21c84431bd61124232435f977a37b46b9821707ee05ac148835f18d50a4607280350646192432686550d1202446a280d708720a421afc16b177a03f46f78ded0302351c0c88c9486ab1a9468542df853e0fbc2aa8804839f2fbc0e78c8305bd010e08080431d8d0a3e0c980fd1bde37b414f8009026234740b581030d2a351c294821d9d7e017200fc0b5003e0a3c6f985611bcd05467f58bbc81fb37b40a88d7306aa0874685800901f9087610b8415177a03941fb829f09ae118410e84ff09be064c0b58f470d123ebc1af8d4706f60564780800d1bcd0d5614f80c882a3085c1fb80b5082a0b046f68bbd01c205ac0c2817d18d6351c01a83230c8e192481186550122351421c8deb0696131407e80f71a16065c6798150866f19643ff4217866e0a7c10b8dee866f0a7c26a42b78b9a118422f82491f850a7e15b8de9073e0a7c33b431b880a37c215bc4a7048309046f7429f894e37bc6f680b5053e104415b831b0a1a35cc0d18eb0863705d446e42b78c4607fa14fc4a71bde37a4120c4ab1f8a342a0dcc4ab1a1506d61ff8df082a706246b940fd82021312074c44d09a637ca069c0b5008b1054023871d04660112064c009026102d612080e9016a02f405d80d31ae618fc6f080c9177a0f6c2a686a281d711246f540e99bda10e419b40d381922ef401a80eb1bde0f6c6f6850d052e192432686510caa1a2436880d71a8e034c21c843b0369034e1ed8ded01a602e4602809108ee331c224831a819303242d08de8819303a4635807901de35cc0788de101d637bc6f680d302a610e421d8deb0742032421a84df1a8e05bc0c881b902a203dc07e8fc11a1506e6225805b0a1a1a047a390230da219943418369056e06e20a9cded01de35cc0748c6b01d637bc05c829f0d9619546028cc709561a7c68540eb81d610540788de107b637b46f885c30baa228a075c0eb18d637b463e8de9089602f405d80b5177a054c6b9863f1bc215f421c80eb18d637b419bc43b218e37aa0a9cc6b177a00d46f6844b07b6034c0d8855b01ea195c33d86870d8a1b3415983230c8e054c23b80d7087210ec148cd47036b3d4c6f5415380f237b4225805b01a6142c77184df052210ec6f584ed1a8e05bc0c881b502a61b741aa837e8523034c05c8c0501220cdc21140eb87b603a40758bbd1ae63f546f68c7d1bd203ac6b980ed1bc2112c1ed80d3017a191c32786510db61ab4368857b08f6142c6f884511bce008431386311be615cc148457b81da37842bd8dec84830904635457d87b637b40698df10646170c68d455b87b6156a2bdc5c31be1090607680e90481156e7c083228aab05bc6a341a5834a351a2a6c26504da09a46d686351bb90f6e6f680bd07ee0f6c6f783f91bb237a2211ccc706370c6c6f543db817a0f9c6f68de907f637c219acd47034a342a18dc16b02de351c081833481271a8c049826504d236b431d8ddc860722e40d9880085db18247148632840f16bc73841c18346073a08dc60b09b1037e1a680090ee638dc10483bd040644641e385e507960d1419f806f063604c4181861f0c3a12d417683db06e2037c45183870236337c67283fb19c5046e576855481bf0dc400481310236081c21181c10ade037a211cce719be16fc2a6840319a608dc5b44207821615bc1b5411b86e204c408d835b001a3a2208dc37119ee108c672858f0236081c748884487b70f6c0ec80bb058a4092211c37103823392176c5af05da0f6a181c34d078e04c426c8303084615f467a4423814223b4211857b0ade156a18dc773077a0d1488c85e5078e0d3471b80090262085c26a861d0636042c84183aa863733d4050831a8b0f17641ce85e08afb0e1c1d5909f021515ee19f8423136a2abc7ee8a488af305d41d545718c0a15c22bbc87b11f6449c44845718bfa28b21b5c36b112d15a648f811f1419157e2678f5d117d15760048844886b13b421a44c5894e2a5218fc4b7107d058e0b18009063e089c26286091b860762262c009098a153e42088430ace211a29ec4a307a914e61c08a0482c705d429c40018002058a29cc009063a212229bc07d0d3912ee25d853708060fec5d145379b3610245cf452f802e00a41e845298d0a3d0407e81510a2b137c27f44eb9cd210ec64344c998fa0ab2262c22b0ba9057600b815c8977166c5d2448f8a6a2292246c00d1cad1226178833888ff249c4aa8fb1125d10f602983c1087911be004831e88db13ac2e6443d83be0024108442f877a008a09fc13f1db9092e416824b10f5109637481e0827304e423a411182223bda20ec40907f62fd200cc0190b210fc605d80b906de43c21f1c2a31ded0f6e30484f903990f0e5c3838307fa041a1d7c3f307e202f44b743a5a25e20b21ccc02b003208421adc3870cc2164c0854085818600a481d8003010a1fa43e5835b071f1adc3f643858732369c6d585c11b0d) (ReplayFast.packedGroup 6 0x22e30385d50b9a16347f782db1069016e25a805a80d30d64418405586f601544228eb7106d015641a8ef122060152025c835009620ca02bc3e7055901463c7884100a220dc41d84b90116015a028d103107e20ec18f80510a2101860ba884880b720fc02d8f8b1091016e02a883f1096304408e858d00af17344234055907e2814028c04b10660d041c0404b907e20ec0258f7b10960144502404b9c3a012a028c381069a204c4228f651061012e1f58848808b00bc00e82108087182c86740418a461664164403b8bee15c201ace0b1d46152c74940259c1a152474a401f803e35cc01284391bda015c6f5843b18d60624129402580762ef401a83f7004a331c01b8ded01c201a432886d100ae37ac2248df1003e35cc23c81a3012100d601a839f1dba116c01a403b806a02d40214035803e35cc1fa8de9003e35cc05a8d0b095637bc160816b02a600ec635401f80ae37ac00f84491bd9007e00f8def006a0fdc33e809c806b01846f980451bce065400f8def00ae37ac03f8025198e02d40208bbd006e037414b80550c9a0a54344839d006a14346f6404180c237cc05a80451bce012c02d8041052a0e740d68d0b003e37bc255805080b7016c028c0931bd101060308df308be01146f38195003e37bc02b8deb00fe009466380b51f421ab40288c6b0102010404f816b02da026c6a382650352034415286431bc1027e0ca80571bd601fc36e86830d2a37b2030c06100a231aa02ac055013d02760da8de880c3007c04e80611bd902760228de7053a065402b8deb00fe0094663809d177a015401b80dd013f3d2414b409d808a379c14e801f1bde024c6f4805b1bda065402b8deb00fe02d4072850d1d1e3cdc368816b01d60f92049c4110cf9012e0728dec808b007c6f780571bd6009466380b51bda0144072850d18d602042b08df3008a2ef401b8407052e1a2c32386510b8201347c486d11bc203ac04f8279009609946ee8dad03ae0952022c01f1bde37b405a805118d602042b08df300c214340228de900ae37ac1cd8df10b7a33bc7b686cd06d1011605a80810ac237cc0d7845b008a034414482a31bc2039c2e086cf0da616741cf84110d21018618d8dee808b015c05a8365035e1764167401f816a007c63e8de9008a15b45de401f804a331c0698bbd006e037403486510da2191c811866f1f02015c6f58c7d1bd2113c02d807f1bda0144635804d00c2342c07c819302761b7400f81a9035e351c6f3835d0d3101860288c6b009a37b463e8de9004a331c0698bbd006e037403486470ca21b447c081ad003e06440d2401f8102015c6f5844f07361aec1f4805b00fe02d436e8289003e03446f0845f1be614dc2ca8ddd00c211e2048c003016a170c2de8de10c2e37ca03ac76509fd018621c827880af015c0128cc700ea31ac01d817302e235cc0308d4680eb013405a8443013a0d346d84057a18e015c2218c6a80af015c0128cc7007605c42318d4680af37a46f78025198e00ec0b581711a8e04240dc4051804a331c0b9803b804a331c03a8ded004a331c01d80511bde02b41d080c900ae2ef41898323087219243358123092e024411f8053082e0f42048c025198e00ec6f680511bde02b40648057177a04341894057815a015c0488439218e02b2048cded1bd2112c0288def015a032406d8025198e00ec04886570cba19b43688093024503261fc819f1bd102b60288def1bda036c0128cc7007637ac21d80910cae19b4091831b004a331c01d8ded1bde37ac21d80db012219743688449012712dc23b40519bda036c0128cc70076034c5de80511bd63f6c6a2405181a62ef40128cc7007601442a983130872431a03ac0f901f60cd202bc4111d8501462078ec28093175411985408087011c03a4035804a331c0d681a30352342c6b98d4702da0662012c0251bd20324120402580a202d410b8ded006a31ac0128043087210ec07e4043819237bc20383230ca21b4432686890c92195406a80490086142c23b844d089237cc6f58d5f010e024c6a38de101ae03a46b94035819237bc6f68035177a0384203830100ad00d602880b500e900961cf80490086142c05a802518d602b46f680350ced015e0248ded016a02b40648def0086142c070840701d500d61fb8411177a03841bf40258202342c0818d47032e01ec02b8025073e010c28580b50cee0fdc2088bbd1be237b406a8323006a191c0b78d730346116c12380d11be60a2470940c982a205f406484a7073e0be42ab417d894e02d40249097069204c20a8c0b5008601240be8bbd0a1637a40648ded0aa6112c07084a7030210e423b81510d99060607080490086142c05a83e50aae31ac1d083231bd6194421d87ee8193010c2658049019105f635084cb019101260be8c6b030a35cc0c08d47032205ac021850b1bda03940db86871f0201240e78bbd0aa63f520e7c0491bd202d40228240809305f46358049016a073c10bc0751779073e0be8c6b030a35cc0c08d470322010c285816b1bda03940db86871f02073c7ea40eb8872110c0758476839f37b42048df082fb010c0b5850b039e2ef40be8d731bda0a4428c8c7d0aa505f60e7816b008605f46a38355177a142c6f68df1006b065c01a80d508120c4c19184390876191c3288deb20461b447d784df086611542238df30b7a)) (q (ReplayFast.packedGroup 6 0x3fc2c6858f0f1e227a07fc8510012016c8278153030a0644453860901fe05f440d8773040607620bec185032a146c2a040ff82a6061407f881b032a148c0be889e832b002402d8153030a06444538c6f096a0b24434819506820f1c3ff8e91112d06560c888a710a2062443f800900b6065427990df113106562dd818b0b9103fe0ca818910fe16ec0a98191114e18240c287730406227c03780ff058a411426040ff847a19fc10d80fe832b054c0c28191114e18240c4887f05660aec11e881b0cfe080c143833f055106460c4887f10a2064486888a2832306440c28851031221fc7f9858d0b32173c44f82311e6506460c2800900b621440a9861f0bca1e820c4c1531e162e0c1a28609113e206c45385230b320b2419d8868830b06141a28099114e21fc0c488a321a221420c4c099114e21fc0c2873b20c621420c2c89d0012016c40d81f721d1027604e90c483030e8c29e416989e605a2060c5f9018105fe35e85cc82fb182c3e1417188c2081a0b7c4fb01ad05b60fb82bb04ea0bfc0b980c682c7182c30f84c91da505564148eb71055054e0ba88a481430284476415182a238dc26787cd11e6133c3e6800907820e946b188e682a31f3426783bb116a132c46e857f11ed04ee1a2889082130cec44840e990c60024717805a813b035476a408b81160d04048c8751e5e2132045c8091e5e1fe2030c00900b7015403481751e1a212202ac06100d2012c04e808b00a2016c1e08ef11082153c02a405b80a201a441a8c6f09a202440844051809620dc0288841078e016c421883b106e01a463784b51e2d016e41b805101262102028c069009602742ba8054809701a4025884102ea21247868051107e20c441a88450a3e14e41a683410a76204c3478832809703a4034805b108e43e4421804b0de22122074c04b01422122025c6ff00d2016c42390f9004620e42e68461108a012c2d483b9202220f427e83df02763c3471b81630e3203a41848582827701a402d88470046012c2e6858d21f2210c1e0883707c231bc25a815480b701a42dd81751092182402d83c11dd6049c41b818b00de324c42141278782024a02dc83902ea2124093806908c20c7441a805b18dd049e0348c6f0c121334832883b1dd220da091c60b1dd504362688c828097012c034c0691095012e41f8f0d009501a682381751092211c0348b831dbe210a034c83500d23e6a028cf0d00a1024e293860b0a821f0c113824880ab05d44248f0d00aa05d44248093096a133425f883a812705d4424883522160aec409833f1066024c42591171da6210a049c17518de212202ac1751092182430e883f02ea212425a8055099e0ac441b4055812205d44248055106e133c0494055907e1fdc41a84b51d2d01460868843106a1d0c02a80510b46211a086c7db106e419c63c8848821314e441f40e9a11e1cc401840238212008c074851909e217547e1810d1e66130c1128c7d0bce3922086c02309e213d43e0410989e6008a07ec36b07c2042a06dc94f128a107c49e4043841623ca011c009211e008c2e685d51c6e117c1528d2901b616e47999103078a07c41d98043017e06a40d7848902ea2124075cf7d10f5036e01185cd20f213e4317906501d5010e07e80c30a11008e01180e90a31008e01185cd08be175406d84cd056e010c1188fc302fe13e415340238baa0b742e6802309f203aa042c1750109008e84785d505a634a42e6845f1ca200247fa80231f8606a40d78f33044a31f41a78637067103f688084e481b7036c079c4f309f232cc13b40db81d2146406d85cd056e3ef422f80570b71036e21780f31e6603f406d80df0796026a080c569133903f60798f33088a115c7e140f381d232cc7d4844508520e840dd845709ea03542ea84e5056609fc1668375069e05d43878305189211fa074c0f301d208642ea8081010e000c659823102ea1f442758e6c811b000c3b487550fda1f4404687d881e7173428b9141043103a60748517181d03ae29f8cb302ea1fb43e890110fb103a62ea80e9072e11ba074c5cd1e66066c2ea8e5101e63ccc0d880e9060e071c1a081750aed03a62a082d31dde17942f682a501e616a429281a312221854710833902ea0e3a073c8b51dce203a06ac34101a7039c1d680d3067e0cf406a8045037610ac07580e901f3014c17540eb83be34a2073c33f0a41035619f80d3040234a406a83ad0a4103561db80d3041e130c17880d506c5034e19f80d30a820f2c2f585ed0bca14ac69484c3041a03560b084ef067210ac07340d381aa034a06dc0ed1f91035606a842b09da036c074c0870bd20ce4073c1af0f81036e06a84ed085a10ac04380db0f8206bc19c848902ea17b42ea83bf008e428c76e822b0c3e123a06dc42b010e3f0c06bc4fd0f81035619f80d31a5207b40f583ad01aa173431785f081ab0cfc06983ad1a5210ac12285cd1f8616346c781750be6182c314812681a7111419f83411fca11f2064c5ff090212dc2888f050a1e18a4316819501ca113414e86a7096102d677488b6815b16c420e8e7508062fe204fc083055e117c11180d103d2079c2f8862f15810276423808b8baa20c40ba884901160b6c87c8843108a148c04983bb078e20dc2638840812720fc025c83500960d0429c40918682012a045c5cd0dfe022c42585a903b9) (ReplayFast.packedGroup 6 0x2aa03fc8f300fe022c1258ea910c501fe41682bb0012016c04988b501aa0bfc063827502e601fa06ac8f303e23ccc1de88ed01fe163c2b790ca812720b4479807d11a2107c06381b11f1e22941e081ef0e2501fe1a0880e80fb024c47d807d01ce230c06a81370012016c1a08e91101d01f603e807f078e239a075c341026d035604988fb0012016c06a8ffb09e602d45b640e789e6017206ac09311f613cc0bc407f80fe01f604988fb09e6002403e805a80ff024c47d84f30012016c03f80d501160b9c6eb822881ab035429983bb033e06fa03fc5330012016c03f834101d60d341d2407f8012024c47d84f306f611bc03f4093812623dc47990d110c502ae3b988ec8127024c09b800906f6035445a812d0046237471b882d0682203c07380ab09c605ec0a184b3075504b60498137025a0cfc416412d91ce002402d81f71f76218a049c357027a002402d834d06f2203a03fc131039602ac0d0407d91ba01f487688c280fb0bdc05a821f09162db4259875d022a040c0968159032901ee5518abb20222b5a03cc19101fd012e1d0809c808305d403f804100961be2020c04100f606e2020c079008201f4339870320c2024a020c0090082015203dc4e70e41012e03d8009067e012c016407b80f61cf20dcc1b90de501fe020870c80f7010403d807d067e06ec19f804100fe01ec03e81c706560d243b741c786921db203fc33f00fe01f468881c7090a1eaa0e3c33f038e34443d980410f46073c01184e710e1071e03f807d0b12071a0e7c1b9008201ec03e874706561d220e3c041067e01ec03e81bb8f5e0cac3df41b98012016c1a08d110e0d024e39380230e6501060dd81b906760102025cd1100b501060048707008201fc03e8d110ef22112020c04100f601f4325804a80830d1439e83bd00f601f4049872d0c9621140208756837306e41a38752837306e4004877e837301ec03c83450ece199c0dc87d483770024786877f067634443da41b980fe01e403e8c3d0fc241441e387ce81b71cdc06d893b127a251c2358e64836b11bc0e58d93035b05d405541a59efa016a0d0c3ab1969067e29680fe833718c42e641998a4e07920cbc30f0eba4014254419580b63b94045419180de1b8a0c4c1a10a4905fe29f80d10c660a8c2e8417d854a0f8a0aac1a319f904d63fa88190366208a088c111089240e2088cd9b089e3682056c47101fd024614581d71a95022e0888135011621c4016887d012221dc00480ac826b0f1c1de81350116135209ac155026d022e43b802d10fa024461f88730046429443c402d811621e40168871004604464398091187e21da045c08b01fe0444774886c8223022c016887109e621bc09b80910012121c02d811110d60f1c4398e9b00c504464378ebb10ed022e016887120ce04da016c02d0ff604dc045841310cd022e7868136805b21dc045802d10e9022e09b813510e61e3c87c858d069a21e40458816814b03fc23885c481170244052808b0221051e0fb805a8117024409b90b11706219a016c189005a022c437411181fe0ef4435408b8a1604dc088901110d500b629181370c121c24301808b028e00bc016813510e6083417183b91ede21b2045c08b031104d61a68817012242041a5805a811705ac2858091079a21b40be886b011608e443c408b8902150c09a808b00b5051e285817f0312051c29581370c12122c0f08540831306241a688168313002443980912102016a0bfc543026e1824384803106120d3440b817d10e614c4248817f05de016a0bfc091210105f609b8111877a0f1c86940918e1202440888873078203fc0be88750ade21e4011887108a621bc0bf816f10f90616184834e82ff05f443a884d10ee18141be417d82fa21e487c904710f905f609b80910c163bac438811110e60f1c43583c101fe11ac29391191706205c43390d70f1d04460488137022221e42ba856701fe21d40a88b83109a31bc4338ea510f9044609b817d01fe15ac43a860b17062134303817f0b460444281417f90fa0034316417d826e02440a8815598de189443e831d001a3e6a048c00900b621dc4368481026e2bb425a861d0c1602420a3d0ed10d904d60118871026e182418c88670696104c3fd41238baa3b0488184d1046e07fa05ac15109b502b605680b5187e21ca05ac0ad06ee30fc42d40ad815a07c43139047016a0dcc6088f331ebd02d685288b2815b016c8238f7d10f20dcc435406382aa018c1a2833f06e20cfc279834d0c120d4407f857518de3bac25a80b5097e21b40a3880080c705540318461068a0cfc07f85750919018e0aa8345067e10e407f857505ee0d340318135001a2ff412c8c8b04fa0a0c1428e251c7a372c85e86471f1233fc05681230262339433085ff18d902b603780ac826b0bdc2998ef721ca13e42798609067e3bac185874d0032387c12f82d51fb207f2031c33f068a10e407f867f046a08dc670822f05f204d400684f300c63bda09acdcb1cf238f46458d211bf20b2c0c78193026a365a0aac0ff02aa03fc71b8185104e028c2b583e11cc20c740bf882f0c1205f4637417f90322054301835902fd061671b860b1da605f677584b502a72bb440f40ff9142054c0c281890322229c07f88a30046173487c8e371136163444f881b0a460b244348341066e281207fc18502a6)))) (q (q (q (ReplayFast.packedGroup 6 0x1f6467807d01d701fc442407d80fa231c40180eb03663a9489389d080fb231c40180ed00fe22140d98ef906b201f446784710a2503b6401807f13c62844509909d067e2592075c07d097a3a5a03fc17500fe320c07584cd116e120464184b500c2127440140eb8d6604b2050c5490141036e0ea8325058d034e5c180e8819304bc3d8870a818300244228fa500122114717885e811b182407440138da2004a02ec08d00ba1412046c60900fd0176304805c810b08ec0ec40359e1a03a2012c0250069020e00487ea8097116400482bd086d00560118e370106003c7868c6f096a058c00a804a8107008c041841b0eea1392041c0cd02c63f0a02bc0570d3501ee45c8ee11dc9009601285470a8a37fa033c1a909c9015e38282fa802b019c00490c318de1184308807b09aa015c83c907f0a36016c38d88bd002a1104075407b98de01ec2af84d480f7002402d80670012430c63784b500f641e400a836703c6377c250407b98de12d4304807b03e2150428d8e91095a208404288028097012c2308c6f001e008c26a907f0a360ef4004805b10be20543048083010b0d04084808a8107002489c8131065a109a025c1750012003c476804b141a267451485230182120478287c902020d044ed404b95da012a03dc0091f76016a025c00f001205d401188b9029e26fc4bf8aff14fa150417285230f1217ac2f281091cfa293c1a0804b01a613bc4a0827120b5013e861817e809306a419c401589fa0342007c5d507820f1c1dc90c3086205b40118009001e005424584ef09b6065a00ac00f00920f1c01185cd0b4605b400a84db0bb603c4350401582ea01ea007c0c90b9a168c1dc816d0682003c0948125010a0b6400a8540801f05e41e3804f001e0632027c0ed1b61003e011816d00920d04007900e8093002472883c702da0ee406490c3086205e40418049091613bc0ac834f06660f34855820c80930f1c861816d077210c476e8179011a05d4041807b078e0ee486184310046013c0ba85cd1f7a036c29a81bd00921e1c2958eef02b60982041c0811bee05d404141798046032486185cd0b4605b47288189016e0d04042408d9ca205b4237408381060634046416d81923944011861d02da05e42a084a703c617343cd85a90baa1c640d481f282f341f4230416d8046032430e8e51039643e4784806f08c20f1c004834f079a429c2ac832d215634a483e85410baa08dc16e85cd01fe05b404183c30de905b616c815b0a7d032630685e507820f1c1dc854108da05b43048175019201ea0b6c5e5077215041e38e51001237dc3de8159857206120a7c1f1001243dc4df40c98baa08cc118853480830104064414980821c4209dc041042904de0208fe68027010400940e789ee161a010c6750041017e313807d07ee039c09d819502f201bc304800902b214cc30e861f046e0b7409b84cd038212ec0a4814f02f6017c23e85cd0682064202fc3f70a6638fc6d8816d0682017c0c641378c4e039c299807d07ee04dc07983ce82f309241158178832b189c2ea80e6832316340c8851d104206544cb8e8b13a1065683088450592268a0c8ca53161e0e9c4c1417b910a06cc46341378c4e04da0bcc609093105b63ed894282b3189c71b80e6827b1f7c37482628277189c096413791a601f41fb90d2825b3c3446940e7919e01f42ba8c3f119901f6073807d119d02660fb86fa80fb234c0ba812d013204dc2ea82db00f904de3048f090c3a12d457688b6825b394444c80eb804603ac30483c11cfa2c247bb8af081d703ac03e410985ce070a075c00900b623340118f090332232c45b84810c06148c2b2885680fb01f454040e791a6039c074c17500fd039e07386091e162214004805b18de12d400480e9005a215c772835301d635641a6882081d303a41a080eb87b2200a074cf05116d039e87980fe816b09a41368db680ff010c00480e701d6122c03f841909de02d45b68197022a33e40ca407f8086237403f88b5018e1b8447b40c781d2239c4798009018e0e946b140eb80fe087a074c07d11220d1c1a2880f105a01fc45a80e7008623741e0892501fd03562b580fe818f01f416b8890808703a4416807f01aa010c063880f20a222d2074c07d0275039e063880f0012016c4618f6110c5035600480d511ee008c0738e370749039e06a88f70046239c6b188f281ab13cc47d90a511e5031e03e8347112101fe03e8891068e002402d807f1c5e218a055c0091dca016a03fc07d1122002402d83ab078e239c03f808b1d160d14416407f821201f603e88d111e601fc473851f0012016c2438ff110c501fe055807f11ee002402d837b0046237406388b5069a203c0e583c7118604c41de84dd217632fa063c07d042502ae03e882d018e22d402180ab20a2203a055c34100fa031c02188f30012016c045824b01563df42c588e703e23ccc47640c791e620b4004805b018e0d0404582e7034e3652063c00900b6031c473880f20960f1c46140c791e601fc47b851f01560d043be40ab905a002402d80939d16022a03fc8f30012016c03f88e70156024c41683a5057605b413780eb101d02ae479807d11a2404445a409391e601fc47385bb001203a41a683ab0776067c61f407f801201fc04980ab032a0cfc03f40ab869a0f1c1d5409380fe23cc03e80430f1a) (ReplayFast.packedGroup 6 0x3440c781a9014e11d400e8d3701ee12bc21c807b02d600cc0998073002600140728b9d03aa2e6a002c005002204dc23c86cd0d9619b436b86c300d609345eb8b671752014c0fa8120806716ec02e80e9002a01c40168035025a0fc400490f90c12011430e84b509aa021411e817d05da03442d485010352029c23a801d095e10e403d816b031e012c1fb81c10282088401c80e1006500e6058803f0022001403686470d7600e405480dd07d2369c2a48d78807300e406381108163366c06e80c6814f03a430480091c3d0076074805d006a01c4304812d21f202140048015008a08f40be82ed0b5214040d4818f0c3a1354068804b07ee0fc40e08141096a088401685bb08ea125400e85f105ea006c0e983d7087201ec0b58013014e00cc01f80c71b3500fe00980a71fa6191c7a180390162113c74e87711c0500ce21c80e9006a182430e81411a6e0174038812d21f202140048015008a08f40be82ed0b5214040c784d500960fdc25a8221005a16ec019844b007100ce21c83f70b7600cc7008daf1bfa0cbc2248d1a806710e41fb85bb006602c422480db1b9900ce09b847905261b347168db71f020cba009cd370025007607480350c1218740a090f908ea34dc096805d09aa01c40428009002a011411e817d05da16a428081a9031e034402583f707e20704110802d0b76007429883d703a610e40838013826601cc0098b9f17a22f040728293026d004e0098c0d17a62e845e1854901ca00ca009c39b027a2e745c58ba716ca039407d803f002611e209ec39b027a15245d28bd717322dc404580e50526052c01f8bb4827b3c643608f6d1e521b343af901480e72f545e28c0b172e2dbc5d98c1318060e6c07d803f00e504ce0998c0b089e300a099c44b08923002083c5bb00ba03a400a8071005a00d409683f1001243e430480450c3a12d426a8085047a05f417680d10b5214040d48475003a0f5c21c807b02d614c40e9818f00960fdc0e081410442029c01c80b10222031c22584491b9a37f406dcd2301b60c340cd8e72818f3f4c32686890a1e06da053c0a701c2037465e8da71b3605146bc40398072031c1808478818f376c6dd8db31b9e0a4c15a403980720b1c0a4864f0ca21a34368847900b6158c02981f7090e126c40f407b87ee07041c4807b020e2e1c0d583830896038468d82c680f7002403d87fd140a12b41814045884a01141cc82f50a62031a097c0e90c12074430f412da1f203a43048f0901fe01c40168015020a12d471b8487011604b478188e0825b002402d8f031d16209a082cc6f01d1035e1888d63057d0346304801521f2002408284c480e303a403886091e12035c00a816f002e00a41eb407b80b601ec438407181d2182430e80e91c6e13ec27e80711dee1e542e982cd1a3d01c687c80e90c120494245812901ae13f42d584fb1bee00540688e3701f2002438c807082533c3c0ec4071847a01c4397412580ba135206bc4fb1966035a084cdb718ca09a46e04101849203a202ec00101d1013e1b6805d009d03d60ab802c81e705d41b040ed82ea0c52064c17503f1025e0ba8780810705d43cf406382ea1d52029c1750b0101460ba87d6809b122c01640198d1e3df2000cc6f09a20144266800100321824026834101050066000805118de13440048133099a2bac28b80530319000663784d1099a014463e851709ee13e400c8609012e3c2c05d832d0a5e0f3c00a8009026638ac07f860901921e1c2308235045e1f0c12e80630002002c085856f070d032600a80ff0c1203d423080ed04561f0a04bcc6f0a2e01442688019099a31f46ad86091e160f3c00a80ff09c203b2028c01900a202ec0648389012d03263048c6f099a13440048341012e01340648e1f07a9032602880bb18de133428b8d5b18fa05f4279860900121384042823d00b60e34045409789e610a2028ccb309ee13e427980d100a2025c214405188c231bc00484cd020204c42688cb309f213dc06880190c1203cc064867f046e08d4117807118fa043c32d825d0c6e0142064c0ff026231f40648d41070e1bbc803805a820331bc26880ff099a00642798609002a31f42308f0b099203b433f842881db002409880c9070e042c377805b0ade42841ee40e78e6208f40c082ea80c73ba440f405389e606a40b4834102c900666378063050a018c2798609099a109426880e7079e014c00c825081cf0824031c06305a231bc03184f709a2133407380170052093a073c17d09f20342031c60900c60a1c07684f309f2039a076cc6f00c60a1c26680bb09e6182419f813c81d71afc400406398de134403184cd0cfe0f3c27986090ee6021411e40df8c12002409f406398de099471b833f069a037c004805b01163b9402d84cd09a235040318386818f12542f84051850e01440638001104a018c41540c79a820e1c08590ef0ddd01fe41287d3104d01f6279802c803b006c00e853080870694045402d805a22141a38042805b00b4030405f8ade03fa016c05f00fa234c42b88cd1042010c7b28341005901f602f882100fa07dc7dd885680fb233407488c910ae005486888ce80bf0d3402140558682022a021c00900fe0154442817500be010c40188571d4a234c63784cd209622da02fc07d018e0054075805f119103ae42b88d31d4a03aa063c175018e)) (q (ReplayFast.packedGroup 6 0x220a099c02306e104be0118a88825b008c170412b80460dba093c0230395048601188808237008c444411980461ff208bc023111d044e01188868223008c446410d8046224a085c023151d0426011888a820f008c42741038046206207fc4cd01d103ee7058da71a5e0ea474140f79da603a2079c03d04da1a4c7c286450d5607ec01c8f5081db008c32040e581a62002024c02305010006074802300023b0423080b5099e002402d80211ca600341a081cb0262364466d8cb722720d641ee4001800239ac0728e5d009239b2072c06f01d2188c000c00101d23a9c5f68461065202da000c0e9004603b407280f3000201dc07b806f1cba01ec33f8393031a127c1a082431ca503de07480ed01ca336c004824901fa01bc72e40f389aa03b6074810100de3974266846100f603ae3ba839281cb03a4072824900dd039672e80e900460024230807b0d42129c0988341001a11a472940e1a1e603a2019c02308ba068c01940dd8d5e03a2069c035004603a406988c51106104c45c40d381d2000401a8a0f00122704172866105f900d642a80231d4a220a011c0e9063a037406980db00c21204011886511de0b94054402381d203740698347190612d400480350046042c78240239dbe008a06ec023006a034c06d88bd1dbe2312011ce51006a23040118347001200d41c38c8d11b5036e23080e881531e2447a40a389023eb2041c0e90492028c730403581d20c7401a4073824e03a201ac0e9190600d4267867f00e500d61a2803480e703a464184cf0492032201ac03500e603a45c18c83099e20ac00282db0ba6020c560839280e703a401a8c83099e2e0c14d85bb00e63c2c1e386090316209c054882e80e703a42dd8c83099e0a6c25a88271046025c01f80ad00e500d672880e9006a0f1c64184cf0686016c5c180e901ae118406d8e9b11c23b7c47440db9d36239206bc0d711ca035447540d780720c9a01ac03501d2320c7538347053607245c1839505d1020e0748b83010500d60748c83099e0d1c5c1806f094e0a6c25a80351ca2062c06880d7007e23ac46b811d115d035e6748c8f02e6366a068c809101a3b7c40840c980de032405bc07b016e3982064c07b17d1031e40a81f710b5031619f83410269030603d8e60817f349c0298d2e816f013c72e407d80fa3f3412b40b58c4a03a2059c1431f2902c60658efe8153017c15040a7890217fc2f1409f896e027a050c03f00be01ca04fc039097d026e01f8e9280fb095c857851480f701ec025807117d901ee03d8bf080af4314016403b82063cf2011c0e9068e043414d8b83063a00240118131004b33740378cd700e2336a011c025068e002489c803b00460b5c6a0805b20c21bba01dc347001200942bc80011706042c18e803b06b60e1c02f8170807700241a38025021a15e2017c02f1b36369c0258ba2805f00bc0298071174900be5cf804f1b39009614d80e880070f041c980bd046a42b411780bb079a120c33f8a850f763ccc01282870bca0fcc2d9834701d20bb4001846900161c8c7128df9040a015c372402587820e4c05e87bb0bca0f341dc815d211e00c414c90ad004a040c01680e9017a02e47758256804b0f041c980bb046a02f479985b30f76179405c80251dd63c2c1768506804b0f041c980bd046a0f3405c87bb0bca026c01784830cfe02ec5428287078e3ccc2d983f3045e04ac01280ed00fa032401d80f281370f041e6809b0726057416c85ed0bd602e47b1811281371eec1e08393017a02e40748eeb08c2141a001c61d07820e4c07783cd0cfe0ee400184a7031a050c84780311f6a03d200dd0e50036032c12b4097905600e4412400f8166012c0074087803a198a042c31100720e42041c31d022d020602684a880ff216c06a885c80f7014c736407789b2046c30f4073881a03fa038c3fb01fd01b623380fe80d70fe407f406388e603fa029c3fd01fd014620080fe809f102407f404b880603fa024c3ff01fd011620380fe807f0f8407f40398aea03fa019c4df0a1100be26f8166805b13bc016402982be00b2013c4fd0059007e27d802c803b0584016401b800a130200bc00102a9004e0d4809e8023001484a400f8212003c639826718f5003e05a826a800b001471b808d0baa003c11b8010801f01741a090c30baa0cec00b82dd00260e240074013a186173487c8012802f02dc0c4400f801e004630f80e8801f0cec23785d5001e17b4062800900ba0cec1a090f9002e03fc0378010802f002402e83410ab2003c2ea85ed018a12d416e85cd21f217bc09484cf081e18c400b853f00ce13f401680c10036002402d80eb1d2201dc45e401b8012016c075807f1d22420445d4017817e0464878401189760c4409a814701ad003e007801b1a5243e486185d50022005c0148081010e03a4013861d0be2111425183d680231c641b68048801f006c694805d0682003c2ea82dd0022013c03383388037423c2ea805d068243e416e82db0272007400d822d046e187c0d681b50396007c0508d8c803700bc00d8fed07ae054420b401d80360d0404d802f013a1112009c2ab0bb603fa008c009002a003c04b808300a23d8403140059c6e04bc07486090c3a12d400490f9002a01c409680450442021402e803507e200b42dd823d09aa05040e0817d07ee0bb42d4804b0a02) (ReplayFast.packedGroup 6 0x2e0a8806f000600bc0b58197007e017c0c58e92800700041a08159001612a40018042801703fc09340078682000601080090002006c0a54001800e0174274800b00e6001c02e8021024e0234004801700160f0409f8005004e000401740278016001c02e80210012023400b83c1027e00140b58031032e02b404d401b800e002c00b8005011a44641048203003617ac0ec8001012a009c0574031800e0014010805d02d6002c1e0805f00e6065a010c0210016001c002834d078e0f0402e86270062062c41188db0716017c2e540318042002c1a683c70062214c045881d1eca22c2018c021000e00141a6806102da2184012c08b003220aa010c00700ba001400583c7020a12d40898121023a045a005c0090016016a00bc0cf019a04ac0ad400b802e001c004808d1c3e00e402383d3004200942a1800500ba0504082867f00d605742418393008a020c25184a7017206248608035038a01f401882f301ea050c0058085050e022c04b82e701c602248968d350b4d00e6003808d002e00840228025000a0174017808b09d2012c319858d007202940b588e5069a3a2c4154039805e001402e8085069a025c024803911c6216c7b2811a8097001c2eb8631031d012674588e4808b001c22d80de80170a1c005813518c235ec6c380591add00d62f6913d2145008600b8021000e001402e8035028200240468e1f02b20f4c0948731008e05f41a68171025a062406b818b01f6304a01ac007000a02341a68159079200d41758129047a05f40bf81848043001c0828141096a005c037800500ba02340ac8129006a049c01780d702e6065c0b58021007e35440508193180e3804056806d00c604ec42c4035800e00140468393017602e40c2401b800e023402e807d035e006a00bc0e1000f001c00b850b0069001e0038151002e142c28a8081022a02ac0454007802e142c3ba8393008a01fc00b850b009604cc01784a7001a022c02480071f36058a003c00900d21454026877500ce02cc016834d000d019e3ba841b031a10fc22280670315012e00481db0ced012673a8e8300962fe2022c0170a16051c2f3813d095201e43ba86a0802f0034051804501fe037400b8042808b028c0998049004a000c03780eb0089028e05180b181fe1462051cf9b11bd015e1c281971f6e05ca028c00b026900ce019859910bd00ce01985990ab900ce75280330b32164c2c6810b0e76040a019d0610b323a9409c8ea50b26166400a810a8007000c25485e7028d005e00184a90bce057a001c3b1004a11d41d884a500a2005c077816f0006061c01940038776015a000c0030001023e0b48000810708bc000407f828a000203dc237000101ae11a800080a3386c021c0251db601e2012c0250a2e03da007c00f001500960128035811e40aa012c0f7096a06c428884e8804302fc5c240118292054445c4001828200040088021020202d40a881f1002a036c004802500b6034417f811f01a5009600881f100120d040214021816a009426a8001002a0f1c01a401180020404010908f04f6004421040218002040405a908f02ed004611180bb0725000601280110202000401080b110b10086823802100ee014431385670b2601ac73840118002004442d80519d4a046a008c0b502a20004080801100fe0354010cea5021100460088001020200946c980b502a2189c037802100a2398472b819706820662028c0b502a201bc01f8e60802302d475380b502a20094080808f07e6064400880d70181004605a815107e602dc05a815107e6004416e839300f60142000c0db004a028c46f80c5007e23a406a808311f202b400040a38012016c05a815101b6031446288e901462192062c0db020223ba058c04110a901de752811680cb04bc50f8ea5166100de7528858806b02d40a8818b0001009603b80b5029201bc05a80ff001202c4012805d0cc203140a4850b00ca032403480fd17d2393c01b8161032a36343b0811f0069032601280b1016a03fc0a4800901fa3462032c0b501fe00240588025018a052407e80b5029201740328e4f02c20142012c009016a03fc058813102920092062c009016a03fc058813102920174012866122720d640bc805a816302c406280b5029201dc1d7805d072600040b08e4f00e2395a062c0b5029201dc1d7867f01fe01741c980bb01e20d341a081670332060c062825a80ef02d407f814900ed02c605a80ff029201dc064406b816216da028c39317d1011602880e9008a01ac5fa405197f239d40288e8081d32fec0298e76818b0c5c100810e8047008c062407d804601f2042c0230109006e00d80e881bf037c074417d82fa03a20ccc0230485065e0118612802b005407441958046355a010c023004106460118f90802f008c00b80e88247048c0744135804604d20c7c02305da03a20c4c02308d1061601181cc8303008c139417f804618620bdc0230ded05e601183dc82eb008c15f417380460c420b8c0231d7905be011819c82db165c074416b80460e420b4c2ad01d10036011800c82cf008c39141659dd603a20b1c023196d05860119106811f008c047415fa0ca03a20add0e501d1056685380e882af303c07441559de203a20a7cef701d1052e011834e8293134407441478c3a03a20a2c61b01d104f630580e88273008c54341378046))) (q (q (ReplayFast.packedGroup 5 0xe0008125020900060058155002603346ec80130002000c003833f02fd001e00980cd001604f40b28159000a001c6928074800f001c000833f076a0274290400380020cfc00b80030016055409e8165002600bc05c80cb000e05641c4801f026a003c6c7825c802f004c05c800b02aa0e4a009c00b02aa005c0ae800b003a0564009813d00020ed41e4866300560bc400d8f6305e6021c0b28256802f00840ac801d001604f41e38001067e03e400b800702ca0554001802f02e60184042813503ee376c6e880531769006e0108159003a002c09e83c700020cfc07c83c902aa001c1da80170006030c06780bd01da198c1c98389005600bc12e801a8043056400e800b027a0f1c000833f0792051c0aa83b5002e376406180bd01da0bc41c9855101cd007600581550cfa000419f801d003f0564005813d011e03e200ec01d00e6002a00ec017000e002c09e816502aa000c0008e3f07da0074017817300c20214011818b03ee376a00ec00b027a056402386530016020c31b401b800e002c09e816502aa02140284017801604f400281650b9a16942834013801604f425381468017000c058800b00f6002c009806b0cfe006c1f980070002007c0cb801d007e37446488e4304da005a00fc00b002601ac33f801b07e6000c01080271ada36146cd8c5f0106007a013c00b002601ac33f801b07e6000c000832100e2316c6b48d81092600f413685c3010635d4161828d03aa024420580d91c9635f421c8d990ec6367a010c00b002601ac33f801b07e6000c6ce8d871ade31840418d7b007e016200fcd79051a07540798770803b017c06a816b002a05ca00dc013001602f41c9401382a2002c03d81050782001c00180010026006c010833f003a015c00f4021867a000200fc05b00ca3594415401d800e054400580130036041403d83c10006065c1c2898b00b6177c032401b82a204142d7401380f61752005c01b00de007c1e3801d002600041a0800a803f004c00d800301ae002402d802f00020cfc1a081351d3605ca00ec01b00f1004e00980050a29006e00981590002054425483b10556105c06687a9068200ec2e68151020a051c84985e900020cfc19c80ed087a357200bc33f0269004e00380030026116c00f845f002e00bc0b18197007e00cc74c8e95009e302200bc15103fd004e0ac8013005a005c6928cc50832001c00183bb005e058c0cb858502e9005e0ac8013005a331420c8007000a041400583c7020a05440028007000600bc0b5819702ea1bf40b9401380020cfc0038159012a007401483311abe141c0a78013011a0014082800b06c603e411e814d02f5) (ReplayFast.packedGroup 4 0x29c005800500b638dc830882e800f0054007805b0002001c7dd81f7069a207a00ac00f0016001400688e9023600cc7f9400f801a216c0058e3700b6177c40a400d802a002e00080090016005c007800d118a120400c886500b60b943b980a911dd003600080090016003c00d801f00b60034003802122724122010c00705ca3bb4868880a801b0d04045800d05ce3a9440a8d9510bd007e0078009003e00041a68ea52271007e00b820902ae0d3425a8f05000d006602d8865000220bc46280191ec2022c1a08810801f005c005801f067e0434083800d0ee618040078108803f0024005810d00b6041c0008103026e3d8408c81110dda015200bc00900b6007c08d8017020607dc7dd8106803f007c00bc34d002d007e00b800b0012015402d8f7d018e3a9400c882e803b181c24090ff11e9006e00588f900ee218200bc009002e016c8258006802f002c408811900273a943fc400f806618aa005c105096a002c57680068017000408284b500162bb409b400b80020414001834101160024005805b096a003c1a6801306a635640a9401385ce205487083bd10b5003e00581050682022c25a805d001e214c0b68858801f0d4c6ac834d1046047440e400b8002002402e88c111b632341c3811710c2002402d834d06820092003c00101c9)) (q (ReplayFast.packedGroup 3 0x175415988e91f62022a001c00b1c6e003c00a801701ee12d4001805b01323a9440a40158016004c1a0800500b6024c41740038006004c000800b00b6003c00d8e370682006475281f71efa005200ccea50031006e0078ea50035005e0108003000e005c0078ea5003d0086003802111c2001402e8627000e23ac04f838a8043001c42e80211d4a003a010c00711dd000600088c4803f0004504401b8002281a00cc00112c5005e0008afa802b00044e740138002016c009904b01a5004e0058005001e004c408400f801e016c000817905fa0b94083400f82360d041a6805b0126040a003c0150a3a016c00782e5000e) (q (ReplayFast.packedGroup 2 0x1646b8001801600340078017000a001c00a80010012016c00980f711dd005e0068005002d0056006800f002a00060058005208e000200bc18121d5004e00580050026005400e8864802b3a9402040138006002c0028149006e237a007c009001d001e004800680070024006800300160014009800f0682) (ReplayFast.packedGroup 0 0xc000800501ee3d740084005800e000c00281230015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28657 : (runProg 6 (evenMask 217) (s28657,get4 s28657 0) p28657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h84 h91 h94 h98 h104 h107 h110 h111 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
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
  have good : Claims4 f s28657 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4741 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z894 84),(R Z5453 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1827,Z6863,Z1827,Z1827⟩,⟨(R u57 Z3031 57),(R Z7616 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4827 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,Z5630,Z1114,Z1114⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6994 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3449,(R Z7787 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z415 65),Z4924,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u94 Z1319 94),(R Z5785 u117 117),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u111 (R Z2449 u107 107) 111),Z7196,(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,(R (R (R Z3990 u12 12) u76 76) u91 91)⟩,⟨⟨Z683,Z5276,Z683,Z683⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6758,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2692 u20 20),Z7437,(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z4308⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4776 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z950 84),(R Z5497 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1885,Z6889,Z1885,Z1885⟩,⟨(R (R Z3120 u122 122) u128 128),(R (R Z7650 u28 28) u116 116),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z297,(R (R (R Z4845 u12 12) u76 76) u117 117),Z297,Z297⟩,⟨(R u71 Z1161 71),Z5660,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),Z7055,(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3521,(R (R Z7844 u104 104) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R Z461 u12 12),(R Z4965 u91 91),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1447,(R Z5853 u117 117),Z1447,Z1447⟩,⟨(R u57 Z2515 57),(R Z7263 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R (R Z4023 u12 12) u76 76)⟩,⟨⟨(R u71 Z739 71),Z5328,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z6787,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2850,(R Z7474 u104 104),Z2850,Z2850⟩,(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4793 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5526,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),Z6918,(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166)⟩,⟨Z3325,(R Z7713 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4865 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1206,Z5692,Z1206,Z1206⟩,⟨(R u43 Z2250 43),Z7083,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3649⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5019,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5872,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7310 u28 28),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z4056⟩,⟨⟨Z799,Z5381,Z799,Z799⟩,⟨(R u98 Z1752 98),Z6811,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2888,Z7515,Z2888,Z2888⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1074 u117 117),Z5580,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2032,(R Z6944 u116 116),Z2032,Z2032⟩,⟨Z3384,(R (R Z7752 u28 28) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4889 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1232,Z5715,Z1232,Z1232⟩,⟨Z2313,Z7139,Z2313,Z2313⟩,Z3823⟩,⟨⟨Z644,(R Z5210 u91 91),Z644,Z644⟩,⟨Z1566,Z6732,Z1566,Z1566⟩,⟨(R Z2662 u116 116),(R Z7378 u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4226⟩,⟨⟨(R u65 Z845 65),(R Z5433 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u43 Z1773 43),Z6833,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u57 Z2947 57),(R Z7578 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4687⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4746 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z903 84),(R Z5468 u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1837,Z6868,Z1837,Z1837⟩,⟨(R u121 Z3045 121),Z7622,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z247,(R (R Z4832 u12 12) u76 76),Z247,Z247⟩,⟨Z1129,Z5640,Z1129,Z1129⟩,⟨(R u57 Z2100 57),Z7003,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3472,(R Z7796 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z424 65),Z4938,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1353,Z5821,Z1353,Z1353⟩,⟨(R u111 (R Z2453 u107 107) 111),Z7209,(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨(R u94 Z692 94),Z5301,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u94 Z1634 94),Z6765,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7443,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z999 84),(R (R Z5504 u91 91) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1898,Z6894,Z1898,Z1898⟩,⟨(R (R (R (R Z3232 u47 47) u61 61) u64 64) u191 191),Z7667,(R (R (R (R Z3232 u47 47) u61 61) u64 64) u191 191),(R (R (R (R Z3232 u47 47) u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4849 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),Z5666,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7061,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3546⟩,⟨⟨Z484,Z4978,Z484,Z484⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5857 u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2541 121),(R Z7278 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4028 u12 12) u76 76)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z5353,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u65 Z1700 65),Z6794,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2859,(R Z7482 u104 104),Z2859,Z2859⟩,Z4376⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4797 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1028,Z5530,Z1028,Z1028⟩,⟨(R u7 Z1981 7),Z6923,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3352,(R Z7721 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4877 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1212,Z5696,Z1212,Z1212⟩,⟨Z2259,Z7101,Z2259,Z2259⟩,Z3689⟩,⟨⟨Z611,Z5042,Z611,Z611⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6716,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2623,Z7325,Z2623,Z2623⟩,Z4071⟩,⟨⟨(R Z806 u76 76),Z5415,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u98 Z1756 98),Z6817,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7533,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,Z4506⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4814 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1079,Z5588,Z1079,Z1079⟩,⟨Z2038,(R Z6957 u116 116),Z2038,Z2038⟩,⟨Z3390,(R (R Z7757 u28 28) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4893 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1245 57),Z5741,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u111 Z2332 111),(R Z7153 u104 104),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3866⟩,⟨⟨Z651,(R Z5216 u91 91),Z651,Z651⟩,⟨Z1588,Z6739,Z1588,Z1588⟩,⟨Z2668,Z7404,Z2668,Z2668⟩,Z4248⟩,⟨⟨(R u65 Z853 65),(R Z5438 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,(R Z6841 u28 28),Z1788,Z1788⟩,⟨(R u121 Z2957 121),(R Z7590 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4750 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z915,(R Z5481 u91 91),Z915,Z915⟩,⟨(R u98 Z1848 98),(R Z6874 u104 104),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z3071,Z7636,Z3071,Z3071⟩⟩,⟨⟨Z269,(R (R Z4836 u12 12) u76 76),Z269,Z269⟩,⟨(R u7 Z1139 7),(R Z5649 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),(R Z7020 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3498,(R Z7823 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z431 65),(R Z4952 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5833 u117 117),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),Z7231,(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176)⟩,(R (R Z4002 u12 12) u76 76)⟩,⟨⟨(R u7 Z707 7),(R Z5314 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1640,Z6770,Z1640,Z1640⟩,⟨Z2827,(R (R Z7448 u28 28) u104 104),Z2827,Z2827⟩,(R Z4345 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4784 u12 12) u76 76) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1007 84),Z5511,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1920 u117 117),(R Z6899 u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u111 Z3257 111),(R Z7676 u116 116),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),Z5671,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R u43 Z2212 43) u47 47) u171 171),Z7069,(R (R (R u43 Z2212 43) u47 47) u171 171),(R (R (R u43 Z2212 43) u47 47) u171 171)⟩,Z3606⟩,⟨⟨(R Z489 u76 76),Z4990,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u94 Z1476 94),Z5861,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2556 u117 117),Z7293,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R (R (R Z4036 u12 12) u76 76) u117 117)⟩,⟨⟨Z758,Z5358,Z758,Z758⟩,⟨(R u98 Z1740 98),Z6800,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R Z2873 u117 117),Z7495,(R Z2873 u117 117),(R Z2873 u117 117)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R (R Z4801 u12 12) u76 76) u91 91),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1041,Z5550,Z1041,Z1041⟩,⟨(R u7 Z1993 7),Z6932,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3359,(R Z7735 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4881 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1220 84),Z5700,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2285,(R Z7118 u28 28),Z2285,Z2285⟩,Z3696⟩,⟨⟨Z621,(R Z5053 u117 117),Z621,Z621⟩,⟨Z1553,Z6720,Z1553,Z1553⟩,⟨Z2652,Z7336,Z2652,Z2652⟩,Z4100⟩,⟨⟨(R Z810 u76 76),(R Z5423 u91 91),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u98 Z1760 98),Z6822,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z7550 u116 116),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,Z4548⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4819 u12 12) u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5593,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2047,Z6973,Z2047,Z2047⟩,⟨Z3425,(R (R Z7768 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4898 u12 12) u76 76) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),Z5766,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2429 111),Z7162,(R u111 Z2429 111),(R u111 Z2429 111)⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨Z657,Z5237,Z657,Z657⟩,⟨(R Z1601 u91 91),(R Z6746 u116 116),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2674,Z7411,Z2674,Z2674⟩,Z4264⟩,⟨⟨Z864,(R Z5443 u91 91),Z864,Z864⟩,⟨(R Z1815 u107 107),(R (R Z6846 u28 28) u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7595 u28 28) u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4771 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),(R Z5492 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,Z6885,Z1871,Z1871⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7645 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z289,(R (R Z4841 u12 12) u76 76),Z289,Z289⟩,⟨(R u7 Z1146 7),Z5655,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2140,Z7026,Z2140,Z2140⟩,⟨Z3505,(R Z7832 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z447,(R Z4960 u91 91),Z447,Z447⟩,⟨Z1433,(R Z5848 u117 117),Z1433,Z1433⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z7250 u28 28),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),(R Z5320 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,(R Z6777 u116 116),Z1659,Z1659⟩,⟨Z2836,Z7468,Z2836,Z2836⟩,(R Z4352 u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4788 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1017 84),Z5520,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1924,Z6905,Z1924,Z1924⟩,⟨Z3319,(R Z7691 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4861 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1196,Z5684,Z1196,Z1196⟩,⟨(R u43 Z2244 43),Z7075,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3613⟩,⟨⟨Z493,Z4997,Z493,Z493⟩,⟨(R Z1499 u125 125),Z5866,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7298,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R (R Z4044 u12 12) u76 76)⟩,⟨⟨Z782,Z5363,Z782,Z782⟩,⟨(R u98 Z1746 98),Z6806,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R Z2877 u117 117),Z7506,(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z4422⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,Z5571,Z1049,Z1049⟩,⟨(R u71 Z2019 71),Z6937,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3376,(R Z7740 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1224,(R Z5704 u117 117),Z1224,Z1224⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7131 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3799⟩,⟨⟨Z635,Z5195,Z635,Z635⟩,⟨Z1560,Z6725,Z1560,Z1560⟩,⟨Z2658,(R Z7356 u28 28),Z2658,Z2658⟩,(R Z4196 u91 91)⟩,⟨⟨(R u1 Z823 1),(R (R Z5427 u91 91) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1764 98),Z6828,(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R u57 Z2940 57),Z7556,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4644⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4823 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,Z5612,Z1105,Z1105⟩,⟨Z2053,Z6983,Z2053,Z2053⟩,⟨Z3443,(R Z7780 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4902 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1296,Z5780,Z1296,Z1296⟩,⟨(R u111 Z2437 111),Z7173,(R u111 Z2437 111),(R u111 Z2437 111)⟩,(R (R Z3983 u12 12) u76 76)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5252,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1605 u91 91),Z6752,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2683,(R Z7418 u104 104),Z2683,Z2683⟩,Z4291⟩,⟨⟨(R Z885 u20 20),(R Z5448 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1823,(R Z6851 u104 104),Z1823,Z1823⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7603 u116 116),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩,(R (R (R Z4736 u12 12) u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4743 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,(R Z5454 u91 91),Z897,Z897⟩,⟨Z1828,(R Z6864 u104 104),Z1828,Z1828⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7618 u104 104),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4828 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u94 Z1116 94),Z5633,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u57 Z2089 57),(R Z6995 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3469,(R (R Z7789 u104 104) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z418 65),Z4925,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,Z5786,Z1328,Z1328⟩,⟨(R u111 (R Z2450 u107 107) 111),Z7203,(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,(R (R (R Z3991 u12 12) u76 76) u91 91)⟩,⟨⟨(R u94 Z686 94),Z5287,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6759 u104 104),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2735,Z7438,Z2735,Z2735⟩,(R Z4320 u91 91)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4777 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z969 u91 91),(R Z5498 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1893,Z6890,Z1893,Z1893⟩,⟨(R (R Z3121 u116 116) u122 122),Z7654,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z298,(R (R Z4846 u12 12) u76 76),Z298,Z298⟩,⟨(R u71 Z1163 71),Z5661,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u98 Z2164 98),Z7056,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3522,(R (R Z7848 u104 104) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R Z462 u12 12),Z4966,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1461,Z5854,Z1461,Z1461⟩,⟨(R u57 Z2518 57),Z7272,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z5332,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z6788 u104 104),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2856,(R Z7477 u116 116),Z2856,Z2856⟩,Z4371⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4794 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5527,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u98 Z1957 98),Z6919,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z3326,(R Z7716 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4866 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1207 u20 20),Z5693,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2253,Z7084,Z2253,Z2253⟩,Z3663⟩,⟨⟨Z599,Z5031,Z599,Z599⟩,⟨(R u126 (R u94 Z1539 94) 126),Z6713,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨Z2613,Z7313,Z2613,Z2613⟩,Z4060⟩,⟨⟨Z800,Z5398,Z800,Z800⟩,⟨(R u98 Z1753 98),Z6812,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2897,Z7516,Z2897,Z2897⟩,Z4464⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4811 u12 12) u76 76) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1075 u117 117),(R Z5582 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2033,Z6950,Z2033,Z2033⟩,⟨Z3385,(R Z7753 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,Z5736,Z1235,Z1235⟩,⟨(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R Z7140 u104 104),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173)⟩,Z3824⟩,⟨⟨Z646,(R Z5212 u91 91),Z646,Z646⟩,⟨Z1574,Z6733,Z1574,Z1574⟩,⟨(R Z2663 u116 116),(R Z7383 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4236⟩,⟨⟨(R u65 Z847 65),(R Z5435 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u43 Z1776 43),(R Z6834 u104 104),(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7582,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z904 84),(R Z5470 u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1838,(R Z6869 u104 104),Z1838,Z1838⟩,⟨(R u121 Z3046 121),(R (R Z7625 u104 104) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z265,(R (R Z4833 u12 12) u76 76),Z265,Z265⟩,⟨(R u7 Z1132 7),Z5642,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),(R Z7007 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3473,(R Z7818 u104 104),Z3473,Z3473⟩⟩,⟨⟨(R u65 Z427 65),Z4939,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1355,Z5823,Z1355,Z1355⟩,⟨Z2454,(R Z7217 u28 28),Z2454,Z2454⟩,(R (R Z3998 u12 12) u76 76)⟩,⟨⟨(R u94 Z695 94),Z5304,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u94 Z1635 94),Z6766,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7444 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4332 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4781 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1001 84),(R Z5506 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1899,Z6895,Z1899,Z1899⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7668 u104 104),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4852 u12 12) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1171 71),Z5667,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2198 43),Z7062,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3547⟩,⟨⟨Z486,Z4979,Z486,Z486⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5858 u117 117),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2542 121),(R Z7281 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R u71 Z748 71),Z5355,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z6795,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2860,(R Z7488 u116 116),Z2860,Z2860⟩,Z4399⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4798 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,Z5531,Z1032,Z1032⟩,⟨(R u7 Z1984 7),Z6925,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3353,Z7722,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4878 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1215 84),Z5697,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2279,Z7107,Z2279,Z2279⟩,Z3690⟩,⟨⟨Z615,Z5045,Z615,Z615⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6717,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2632,Z7326,Z2632,Z2632⟩,Z4072⟩,⟨⟨(R Z807 u76 76),(R Z5418 u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u98 Z1757 98),Z6818,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7537 u116 116),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,Z4508⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4815 u12 12) u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1082,Z5590,Z1082,Z1082⟩,⟨Z2041,(R Z6961 u28 28),Z2041,Z2041⟩,⟨Z3413,(R (R Z7759 u28 28) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4895 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),Z5744,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2334 111),(R Z7156 u116 116),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3868⟩,⟨⟨Z652,(R Z5221 u91 91),Z652,Z652⟩,⟨Z1594,Z6741,Z1594,Z1594⟩,⟨Z2669,Z7405,Z2669,Z2669⟩,Z4252⟩,⟨⟨(R u65 Z854 65),(R (R Z5439 u91 91) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1797,(R Z6842 u28 28),Z1797,Z1797⟩,⟨(R u121 Z2961 121),(R Z7591 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4768 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R Z5485 u91 91),Z917,Z917⟩,⟨Z1853,(R (R Z6876 u104 104) u116 116),Z1853,Z1853⟩,⟨Z3079,Z7637,Z3079,Z3079⟩⟩,⟨⟨Z270,(R (R Z4837 u12 12) u76 76),Z270,Z270⟩,⟨(R u7 Z1141 7),Z5650,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),(R Z7022 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3500,(R (R Z7825 u104 104) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z436,(R Z4953 u91 91),Z436,Z436⟩,⟨(R (R Z1364 u28 28) u155 155),Z5835,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),Z7232,(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176)⟩,(R (R Z4004 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),(R Z5315 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u94 Z1644 94),Z6772,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2830,(R (R Z7451 u28 28) u116 116),Z2830,Z2830⟩,(R Z4347 u91 91)⟩⟩,⟨⟨⟨Z35,(R (R Z4785 u12 12) u76 76),Z35,Z35⟩,⟨(R u84 Z1008 84),Z5515,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1921 u117 117),Z6900,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7677,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4856 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,Z5680,Z1182,Z1182⟩,⟨(R (R (R u43 Z2215 43) u47 47) u171 171),Z7070,(R (R (R u43 Z2215 43) u47 47) u171 171),(R (R (R u43 Z2215 43) u47 47) u171 171)⟩,Z3608⟩,⟨⟨(R Z490 u76 76),Z4992,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u94 Z1479 94),Z5862,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2560,Z7294,Z2560,Z2560⟩,(R (R Z4039 u12 12) u76 76)⟩,⟨⟨Z774,Z5360,Z774,Z774⟩,⟨(R u98 Z1741 98),(R Z6801 u104 104),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R Z2874 u117 117),(R Z7496 u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4411⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z4802 u12 12) u76 76) u91 91),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1044,Z5561,Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z6933,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3372,(R (R Z7736 u28 28) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z334,(R (R Z4882 u12 12) u76 76),Z334,Z334⟩,⟨(R u84 Z1221 84),Z5701,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2289 u107 107),Z7119,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3756⟩,⟨⟨Z623,Z5054,Z623,Z623⟩,⟨Z1554,(R Z6721 u28 28),Z1554,Z1554⟩,⟨Z2655,Z7337,Z2655,Z2655⟩,Z4115⟩,⟨⟨Z811,(R Z5424 u91 91),Z811,Z811⟩,⟨(R u98 Z1761 98),Z6823,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7552 u104 104),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4820 u12 12) u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5596,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2049,Z6975,Z2049,Z2049⟩,⟨Z3427,Z7776,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1280 121),Z5772,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2430 111),(R (R Z7165 u104 104) u116 116),(R u111 Z2430 111),(R u111 Z2430 111)⟩,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨Z663,Z5246,Z663,Z663⟩,⟨(R Z1602 u91 91),Z6748,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2677,(R Z7413 u28 28),Z2677,Z2677⟩,Z4266⟩,⟨⟨Z869,(R Z5444 u91 91),Z869,Z869⟩,⟨(R Z1816 u107 107),(R Z6847 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z3018,(R Z7596 u28 28),Z3018,Z3018⟩,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4772 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z942 u20 20),(R Z5494 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1876,Z6886,Z1876,Z1876⟩,⟨Z3107,(R Z7646 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z294,(R (R Z4842 u12 12) u76 76),Z294,Z294⟩,⟨(R u7 Z1148 7),Z5657,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),Z7037,(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3506,(R Z7833 u104 104),Z3506,Z3506⟩⟩,⟨⟨Z457,(R (R Z4962 u91 91) u117 117),Z457,Z457⟩,⟨(R u84 Z1435 84),(R Z5849 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2507,(R Z7251 u28 28),Z2507,Z2507⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z5324 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z6779,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2839,(R Z7469 u104 104),Z2839,Z2839⟩,(R (R Z4356 u91 91) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4789 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5521,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1928,Z6906,Z1928,Z1928⟩,⟨Z3321,Z7699,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4862 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1197,Z5685,Z1197,Z1197⟩,⟨(R u43 Z2245 43),Z7076,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3642⟩,⟨⟨(R Z514 u12 12),Z5000,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5868,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),Z7300,(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178)⟩,(R (R Z4046 u12 12) u76 76)⟩,⟨⟨(R Z783 u12 12),Z5375,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u98 Z1749 98),Z6807,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2878,(R Z7507 u104 104),Z2878,Z2878⟩,Z4424⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,Z5574,Z1070,Z1070⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6939,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z3378,(R Z7748 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4886 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1226 84),Z5705,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z7132 u28 28) u104 104),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3800⟩,⟨⟨Z637,Z5196,Z637,Z637⟩,⟨Z1563,(R Z6726 u104 104),Z1563,Z1563⟩,⟨Z2659,(R Z7358 u28 28),Z2659,Z2659⟩,Z4200⟩,⟨⟨(R u1 Z830 1),(R Z5429 u91 91),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1765,(R Z6829 u28 28),Z1765,Z1765⟩,⟨(R u57 Z2941 57),(R (R Z7559 u104 104) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4648⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4824 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u94 Z1107 94),Z5614,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2055,Z6985,Z2055,Z2055⟩,⟨Z3445,Z7781,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4903 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5782,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u111 Z2441 111),(R Z7178 u28 28),(R u111 Z2441 111),(R u111 Z2441 111)⟩,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5253,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1606,Z6753,Z1606,Z1606⟩,⟨(R Z2688 u20 20),(R Z7421 u116 116),(R Z2688 u20 20),(R Z2688 u20 20)⟩,Z4296⟩,⟨⟨(R Z887 u20 20),(R Z5449 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1824,Z6852,Z1824,Z1824⟩,⟨(R u57 Z3022 57),Z7604,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4737 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4744 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z901 84),(R Z5466 u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1835,Z6865,Z1835,Z1835⟩,⟨(R u57 Z3033 57),Z7619,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4830 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u94 Z1119 94),Z5636,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u57 Z2091 57),(R Z6997 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3470,(R Z7790 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z421 65),Z4936,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u94 Z1331 94),Z5787,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u111 Z2451 111),Z7204,(R u111 Z2451 111),(R u111 Z2451 111)⟩,(R (R (R Z3992 u12 12) u76 76) u91 91)⟩,⟨⟨Z689,Z5293,Z689,Z689⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6762 u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7439 u104 104),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4778 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z997 84),(R Z5501 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1894,(R Z6891 u28 28),Z1894,Z1894⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7658 u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4847 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),Z5664,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u98 Z2171 98),(R Z7058 u28 28),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3524⟩,⟨⟨Z473,Z4967,Z473,Z473⟩,⟨Z1464,Z5855,Z1464,Z1464⟩,⟨(R u57 Z2521 57),(R Z7273 u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩,(R (R Z4026 u12 12) u76 76)⟩,⟨⟨(R u71 Z742 71),Z5342,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z6791 u116 116),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2857,Z7478,Z2857,Z2857⟩,Z4372⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4795 u12 12) u76 76) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,(R Z5528 u117 117),Z1023,Z1023⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z6920,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨Z3327,Z7717,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4867 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1209 84),(R Z5694 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2254,Z7089,Z2254,Z2254⟩,Z3665⟩,⟨⟨Z602,Z5034,Z602,Z602⟩,⟨(R u126 (R u94 Z1541 94) 126),Z6714,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨Z2619,Z7314,Z2619,Z2619⟩,(R Z4064 u91 91)⟩,⟨⟨Z804,Z5401,Z804,Z804⟩,⟨(R u98 Z1754 98),(R Z6813 u104 104),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7520 u116 116),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,Z4468⟩⟩,⟨⟨⟨Z141,(R (R (R Z4812 u12 12) u76 76) u91 91),Z141,Z141⟩,⟨Z1076,Z5584,Z1076,Z1076⟩,⟨Z2035,Z6952,Z2035,Z2035⟩,⟨Z3386,(R (R Z7754 u28 28) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4891 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),Z5738,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R Z7143 u116 116),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173)⟩,Z3825⟩,⟨⟨Z647,(R Z5214 u91 91),Z647,Z647⟩,⟨Z1577,Z6735,Z1577,Z1577⟩,⟨(R Z2664 u116 116),(R Z7386 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u65 Z849 65),(R Z5436 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1777,Z6838,Z1777,Z1777⟩,⟨(R u121 Z2955 121),Z7587,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4696 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4748 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z905 84),(R Z5471 u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1839 u34 34) u164 164),(R Z6872 u116 116),(R (R Z1839 u34 34) u164 164),(R (R Z1839 u34 34) u164 164)⟩,⟨(R u121 Z3055 121),(R Z7626 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z267,(R (R (R Z4834 u12 12) u76 76) u117 117),Z267,Z267⟩,⟨(R u7 Z1135 7),Z5646,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z7016,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3489,(R Z7821 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z428 65),Z4940,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,Z5826,Z1358,Z1358⟩,⟨Z2472,Z7221,Z2472,Z2472⟩,(R (R Z3999 u12 12) u76 76)⟩,⟨⟨(R Z700 u110 110),Z5310,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1637,Z6767,Z1637,Z1637⟩,⟨Z2825,(R Z7446 u28 28),Z2825,Z2825⟩,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4782 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1002 84),(R Z5508 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1902,(R Z6896 u104 104),Z1902,Z1902⟩,⟨(R (R (R (R Z3234 u47 47) u61 61) u64 64) u191 191),(R Z7671 u116 116),(R (R (R (R Z3234 u47 47) u61 61) u64 64) u191 191),(R (R (R (R Z3234 u47 47) u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4853 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),(R Z5668 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2209 43),(R Z7063 u104 104),(R u43 Z2209 43),(R u43 Z2209 43)⟩,Z3550⟩,⟨⟨(R Z487 u76 76),Z4985,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5859 u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2547 121),Z7282,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z5356,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u65 Z1703 65),Z6797,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2869,(R Z7491 u28 28),Z2869,Z2869⟩,Z4404⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z4799 u12 12) u76 76) u91 91),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1036,Z5548,Z1036,Z1036⟩,⟨(R u7 Z1987 7),Z6926,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3355,(R Z7732 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1217,(R Z5698 u117 117),Z1217,Z1217⟩,⟨Z2280,(R Z7108 u28 28),Z2280,Z2280⟩,Z3691⟩,⟨⟨Z618,Z5046,Z618,Z618⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6718,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R Z2634 u179 179),(R Z7333 u28 28),(R Z2634 u179 179),(R Z2634 u179 179)⟩,Z4084⟩,⟨⟨Z808,(R Z5419 u91 91),Z808,Z808⟩,⟨(R u98 Z1758 98),(R Z6819 u28 28),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),Z7546,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,Z4510⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4816 u12 12) u76 76),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1088,Z5591,Z1088,Z1088⟩,⟨Z2042,Z6965,Z2042,Z2042⟩,⟨Z3415,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4896 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1270 121),Z5745,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2336 111),(R Z7158 u104 104),(R u111 Z2336 111),(R u111 Z2336 111)⟩,(R Z3914 u91 91)⟩,⟨⟨Z653,Z5222,Z653,Z653⟩,⟨Z1595,Z6742,Z1595,Z1595⟩,⟨Z2671,(R Z7406 u104 104),Z2671,Z2671⟩,Z4259⟩,⟨⟨(R u65 Z856 65),(R Z5441 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1813 u107 107),(R (R Z6843 u28 28) u104 104),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2962 121),(R (R Z7592 u28 28) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4716 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4769 u12 12) u76 76) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,(R Z5488 u91 91),Z935,Z935⟩,⟨(R u98 Z1859 98),(R Z6879 u116 116),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7641 u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z271,(R (R Z4838 u12 12) u76 76),Z271,Z271⟩,⟨(R u7 Z1143 7),Z5652,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2131 u107 107),Z7023,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3501,(R Z7826 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z440,(R Z4954 u91 91),Z440,Z440⟩,⟨(R (R Z1365 u28 28) u155 155),Z5838,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7241,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,(R (R Z4006 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),(R Z5316 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u94 Z1646 94),Z6773,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2832,Z7455,Z2832,Z2832⟩,(R Z4348 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4786 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1010 84),Z5516,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1922 u117 117),Z6901,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3317,(R (R Z7680 u104 104) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4857 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1184,Z5681,Z1184,Z1184⟩,⟨Z2242,(R Z7072 u28 28),Z2242,Z2242⟩,Z3610⟩,⟨⟨Z491,Z4994,Z491,Z491⟩,⟨(R u94 Z1481 94),(R Z5863 u117 117),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2564,Z7295,Z2564,Z2564⟩,(R (R Z4040 u12 12) u76 76)⟩,⟨⟨(R Z779 u12 12),Z5361,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u98 Z1743 98),(R Z6804 u116 116),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R Z2875 u117 117),Z7503,(R Z2875 u117 117),(R Z2875 u117 117)⟩,Z4415⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4803 u12 12) u76 76) u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,Z5567,Z1046,Z1046⟩,⟨(R u71 Z2016 71),Z6934,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3373,(R Z7737 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4883 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,(R Z5702 u117 117),Z1222,Z1222⟩,⟨(R (R Z2290 u76 76) u107 107),Z7122,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3794⟩,⟨⟨Z625,Z5056,Z625,Z625⟩,⟨Z1555,Z6722,Z1555,Z1555⟩,⟨Z2656,(R Z7343 u28 28),Z2656,Z2656⟩,Z4116⟩,⟨⟨(R u1 Z814 1),(R Z5425 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1762 98),(R Z6824 u104 104),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z7553,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩,Z4583⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4821 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5597,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2051,Z6976,Z2051,Z2051⟩,⟨Z3428,(R Z7777 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R Z386 u104 104),(R (R (R Z4900 u12 12) u76 76) u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1282 u91 91),Z5773,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u111 Z2431 111),(R Z7168 u116 116),(R u111 Z2431 111),(R u111 Z2431 111)⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5248,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1603,Z6749,Z1603,Z1603⟩,⟨Z2678,Z7416,Z2678,Z2678⟩,Z4272⟩,⟨⟨Z873,(R Z5446 u91 91),Z873,Z873⟩,⟨(R Z1817 u107 107),Z6849,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z3019 57),Z7598,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4734 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4773 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,(R (R Z5495 u91 91) u117 117),Z943,Z943⟩,⟨Z1877,Z6887,Z1877,Z1877⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z7647 u28 28) u104 104),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z295,(R (R Z4843 u12 12) u76 76),Z295,Z295⟩,⟨(R u7 Z1149 7),Z5658,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7047,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3517,(R (R Z7835 u104 104) u116 116),Z3517,Z3517⟩⟩,⟨⟨Z458,(R Z4963 u91 91),Z458,Z458⟩,⟨(R u84 Z1438 84),Z5850,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2509 57),(R Z7253 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨(R u71 Z733 71),(R Z5325 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1680 u34 34) u161 161),Z6780,(R (R Z1680 u34 34) u161 161),(R (R Z1680 u34 34) u161 161)⟩,⟨Z2848,(R Z7472 u116 116),Z2848,Z2848⟩,(R Z4360 u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4791 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5522,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),Z6910,(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166)⟩,⟨Z3322,(R Z7703 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4863 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),Z5687,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u43 Z2247 43),(R Z7077 u104 104),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3644⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5010,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5869 u117 117),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),Z7301,(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178)⟩,(R (R Z4047 u12 12) u76 76)⟩,⟨⟨Z788,Z5379,Z788,Z788⟩,⟨(R u98 Z1750 98),(R Z6808 u28 28),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2884,(R Z7510 u116 116),Z2884,Z2884⟩,Z4452⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1072 u117 117),Z5575,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2022 71),Z6940,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3380,(R (R Z7749 u28 28) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4887 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1227 84),Z5706,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2294 u76 76),(R (R Z7135 u28 28) u116 116),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3818⟩,⟨⟨Z638,(R Z5208 u91 91),Z638,Z638⟩,⟨Z1564,Z6730,Z1564,Z1564⟩,⟨(R Z2660 u116 116),Z7364,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4204⟩,⟨⟨(R u65 Z840 65),(R Z5431 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u43 Z1770 43),Z6830,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u57 Z2945 57),(R Z7568 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4668⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4825 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u94 Z1110 94),Z5615,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2056,Z6986,Z2056,Z2056⟩,⟨Z3446,(R Z7782 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z398 1),Z4921,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5783 u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u111 Z2443 111),Z7181,(R u111 Z2443 111),(R u111 Z2443 111)⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨Z679,Z5274,Z679,Z679⟩,⟨Z1614,Z6755,Z1614,Z1614⟩,⟨(R Z2689 u20 20),Z7427,(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R Z4300 u117 117)⟩,⟨⟨(R u84 Z891 84),(R Z5451 u91 91),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1825,(R Z6854 u116 116),Z1825,Z1825⟩,⟨(R u57 Z3029 57),Z7612,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4738 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4745 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z902 84),(R Z5467 u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1836,(R Z6867 u116 116),Z1836,Z1836⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z7621 u116 116),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4831 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5639 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R (R Z6999 u28 28) u116 116),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3471,Z7793,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z422 65),(R Z4937 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1338 u122 122),Z5788,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u111 (R Z2452 u107 107) 111),Z7208,(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,(R (R Z3995 u12 12) u76 76)⟩,⟨⟨(R u94 Z690 94),Z5300,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u94 Z1633 94),Z6764,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7442 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4324 u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4779 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z998 84),(R Z5502 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1897,Z6892,Z1897,Z1897⟩,⟨Z3211,Z7659,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4848 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),Z5665,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u98 Z2177 98),Z7059,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3545⟩,⟨⟨Z476,Z4977,Z476,Z476⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5856,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2535 121),(R Z7276 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4027 u12 12) u76 76)⟩,⟨⟨(R u71 Z745 71),Z5345,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),Z6793,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2858,(R (R Z7481 u104 104) u116 116),Z2858,Z2858⟩,Z4374⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4796 u12 12) u76 76),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1025,Z5529,Z1025,Z1025⟩,⟨Z1977,(R Z6922 u28 28),Z1977,Z1977⟩,⟨Z3351,(R Z7718 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4876 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1210,Z5695,Z1210,Z1210⟩,⟨Z2256,(R Z7097 u28 28),Z2256,Z2256⟩,Z3670⟩,⟨⟨Z609,Z5040,Z609,Z609⟩,⟨(R u126 (R u94 Z1542 94) 126),Z6715,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2620,(R Z7322 u28 28),Z2620,Z2620⟩,Z4067⟩,⟨⟨(R Z805 u76 76),Z5402,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u98 Z1755 98),Z6814,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7525 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,Z4504⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4813 u12 12) u76 76),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1077,Z5586,Z1077,Z1077⟩,⟨Z2036,Z6953,Z2036,Z2036⟩,⟨Z3388,(R Z7755 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4892 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),Z5740,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7144,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3854⟩,⟨⟨Z649,(R Z5215 u91 91),Z649,Z649⟩,⟨Z1583,Z6736,Z1583,Z1583⟩,⟨Z2667,Z7398,Z2667,Z2667⟩,Z4247⟩,⟨⟨(R u65 Z851 65),(R Z5437 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u43 Z1782 43),(R Z6839 u28 28),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u121 Z2956 121),(R Z7588 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4700⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4749 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z906 84),(R Z5472 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u98 Z1846 98),Z6873,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R Z3069 u91 91) u107 107),Z7634,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z268,(R (R Z4835 u12 12) u76 76),Z268,Z268⟩,⟨(R u7 Z1137 7),(R Z5647 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R Z7017 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3491,Z7822,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z430 65),Z4951,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1360,(R Z5828 u117 117),Z1360,Z1360⟩,⟨(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),Z7227,(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176)⟩,(R (R Z4000 u12 12) u76 76)⟩,⟨⟨Z705,Z5312,Z705,Z705⟩,⟨Z1638,Z6768,Z1638,Z1638⟩,⟨Z2826,(R Z7447 u28 28),Z2826,Z2826⟩,(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4783 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1004 84),Z5509,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1908,Z6897,Z1908,Z1908⟩,⟨(R u111 Z3254 111),(R Z7673 u104 104),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4854 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),Z5670,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R u43 Z2210 43) u47 47) u171 171),Z7068,(R (R (R u43 Z2210 43) u47 47) u171 171),(R (R (R u43 Z2210 43) u47 47) u171 171)⟩,Z3551⟩,⟨⟨(R Z488 u76 76),Z4989,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u94 Z1475 94),Z5860,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u121 Z2548 121),(R (R Z7285 u104 104) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4032 u12 12) u76 76)⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z5357,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u65 Z1704 65),Z6799,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2872 u117 117),Z7494,(R Z2872 u117 117),(R Z2872 u117 117)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4800 u12 12) u76 76) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1038,Z5549,Z1038,Z1038⟩,⟨(R u7 Z1990 7),(R Z6927 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3357,(R Z7734 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4880 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1219 84),Z5699,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2282,Z7112,Z2282,Z2282⟩,Z3694⟩,⟨⟨Z620,(R Z5052 u117 117),Z620,Z620⟩,⟨(R u94 Z1547 94),Z6719,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2651,Z7334,Z2651,Z2651⟩,Z4094⟩,⟨⟨(R Z809 u76 76),(R Z5421 u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u98 Z1759 98),Z6820,(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7547 u104 104),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,Z4547⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4818 u12 12) u76 76),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5592,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2044,(R Z6972 u28 28),Z2044,Z2044⟩,⟨Z3422,(R (R Z7764 u28 28) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4897 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1271 121),Z5750,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7161 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3966⟩,⟨⟨Z654,Z5234,Z654,Z654⟩,⟨(R Z1600 u91 91),(R Z6743 u104 104),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2672,(R Z7409 u116 116),Z2672,Z2672⟩,Z4263⟩,⟨⟨Z859,(R Z5442 u91 91),Z859,Z859⟩,⟨Z1814,(R Z6844 u28 28),Z1814,Z1814⟩,⟨(R u121 Z2963 121),(R Z7593 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4720 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4770 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z938 u20 20),(R (R Z5490 u91 91) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6884,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7643 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z288,(R (R Z4839 u12 12) u76 76),Z288,Z288⟩,⟨(R u7 Z1145 7),Z5653,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,(R Z7025 u116 116),Z2136,Z2136⟩,⟨Z3503,(R Z7828 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z446,(R Z4956 u91 91),Z446,Z446⟩,⟨(R u84 Z1431 84),(R Z5843 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u111 Z2487 111),Z7242,(R u111 Z2487 111),(R u111 Z2487 111)⟩,(R (R Z4008 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z5319 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,(R Z6774 u104 104),Z1649,Z1649⟩,⟨Z2833,(R Z7459 u116 116),Z2833,Z2833⟩,(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4787 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1013 84),Z5519,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1923 u117 117),Z6903,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3318,(R Z7690 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4860 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1191,(R Z5683 u117 117),Z1191,Z1191⟩,⟨(R u43 Z2243 43),Z7073,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3611⟩,⟨⟨(R Z492 u76 76),Z4996,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1487,(R Z5864 u117 117),Z1487,Z1487⟩,⟨(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R Z7297 u28 28),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178)⟩,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨(R Z780 u12 12),Z5362,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u98 Z1744 98),Z6805,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2876,Z7505,Z2876,Z2876⟩,Z4416⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4805 u12 12) u76 76) u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,(R Z5568 u117 117),Z1047,Z1047⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z6936 u28 28),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z3375,(R (R Z7739 u28 28) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4884 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1223,(R Z5703 u117 117),Z1223,Z1223⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7130 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3795⟩,⟨⟨Z632,(R Z5193 u91 91),Z632,Z632⟩,⟨Z1557,Z6724,Z1557,Z1557⟩,⟨Z2657,Z7347,Z2657,Z2657⟩,Z4191⟩,⟨⟨(R u1 Z817 1),(R Z5426 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1763 98),(R Z6827 u116 116),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R u57 Z2939 57),(R Z7555 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4584⟩⟩,⟨⟨⟨Z194,(R (R (R Z4822 u12 12) u76 76) u117 117),Z194,Z194⟩,⟨Z1103,Z5610,Z1103,Z1103⟩,⟨Z2052,(R Z6980 u116 116),Z2052,Z2052⟩,⟨Z3441,Z7778,Z3441,Z3441⟩⟩,⟨⟨Z387,(R (R Z4901 u12 12) u76 76),Z387,Z387⟩,⟨Z1288,(R Z5779 u117 117),Z1288,Z1288⟩,⟨(R u111 Z2435 111),(R Z7172 u116 116),(R u111 Z2435 111),(R u111 Z2435 111)⟩,(R (R Z3982 u12 12) u76 76)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5250,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1604 u91 91),Z6751,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2680,Z7417,Z2680,Z2680⟩,Z4284⟩,⟨⟨Z882,(R Z5447 u91 91),Z882,Z882⟩,⟨Z1818,Z6850,Z1818,Z1818⟩,⟨(R u57 Z3020 57),Z7599,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4735 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4774 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z947 84),(R Z5496 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1879,Z6888,Z1879,Z1879⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7648 u28 28),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z296,(R (R Z4844 u12 12) u76 76),Z296,Z296⟩,⟨(R u71 Z1158 71),(R Z5659 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),Z7054,(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3519,(R Z7838 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z459,(R Z4964 u91 91),Z459,Z459⟩,⟨(R (R Z1443 u76 76) u91 91),Z5852,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u57 Z2512 57),Z7259,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R u71 Z736 71),(R Z5326 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z6786,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2849,Z7473,Z2849,Z2849⟩,(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4792 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5524,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),Z6911,(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166)⟩,⟨Z3323,Z7712,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1205 u20 20),Z5691,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u43 Z2248 43),Z7078,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3645⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5018,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5871 u117 117),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u98 Z2596 98),(R Z7302 u104 104),(R u98 Z2596 98),(R u98 Z2596 98)⟩,(R (R Z4048 u12 12) u76 76)⟩,⟨⟨Z798,Z5380,Z798,Z798⟩,⟨(R u98 Z1751 98),Z6809,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2885,Z7513,Z2885,Z2885⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z4809 u12 12) u76 76) u91 91) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1073 u117 117),Z5576,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z6941 u104 104),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z3382,(R Z7750 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4888 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1228,Z5707,Z1228,Z1228⟩,⟨Z2295,Z7138,Z2295,Z2295⟩,Z3821⟩,⟨⟨Z641,(R Z5209 u91 91),Z641,Z641⟩,⟨Z1565,Z6731,Z1565,Z1565⟩,⟨(R Z2661 u116 116),Z7377,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4224⟩,⟨⟨(R u65 Z843 65),(R Z5432 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,Z6832,Z1771,Z1771⟩,⟨(R u57 Z2946 57),Z7572,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4676⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4826 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u94 Z1113 94),Z5616,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2083,(R Z6990 u116 116),Z2083,Z2083⟩,⟨Z3447,(R Z7785 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z405 1),(R Z4922 u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5784 u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u111 (R Z2448 u107 107) 111),Z7182,(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨(R u94 Z681 94),Z5275,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6757,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2691 u20 20),Z7428,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z4307⟩,⟨⟨(R u84 Z892 84),(R Z5452 u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1826,Z6855,Z1826,Z1826⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z7613 u104 104),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩,(R (R Z4739 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28657 ok28657)
