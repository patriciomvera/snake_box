import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s30440 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109964048203787) (lf 57349) (lf 57349)) (node (lf 11879637157) (lf 9150449851752004452406) (lf 11879637157) (lf 11879637157)) (node (lf 14564270217) (lf 134702523662358) (lf 14564270217) (lf 14564270217)) (lf 62129856897071)) (node (node (lf 352267) (lf 1116987275789402156) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 119859653066816) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 138001058676774) (lf 5839167571) (lf 5839167571)) (lf 2056427)) (node (node (lf 10182981046450943836164) (lf 13423050780) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651826838) (lf 8855464092651374805076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 630578717441228808) (lf 120410684874907) (lf 120410684874907)) (lf 3326241)) (node (node (lf 4228112407) (lf 119858310889516) (lf 4228112407) (lf 4228112407)) (node (lf 140750441873584) (lf 1103473177297993736) (lf 140750441873584) (lf 140750441873584)) (node (lf 16040911075) (lf 828753601236353050) (lf 16040911075) (lf 16040911075)) (lf 3187075))) (node (node (node (lf 1597573) (lf 136352864600075) (lf 1597573) (lf 1597573)) (node (lf 12416589961) (lf 119858981978166) (lf 12416589961) (lf 12416589961)) (node (lf 129207314784459) (lf 138001058578458) (lf 129207314784459) (lf 129207314784459)) (lf 7584210993)) (node (node (lf 95118293049477) (lf 136352864862328) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751766673) (lf 1053958874459881556) (lf 106114751766673) (lf 106114751766673)) (node (lf 48384216432660) (lf 138001997414442) (lf 48384216432660) (lf 48384216432660)) (lf 3162371)) (node (node (lf 119309428007063) (lf 123155772080156) (lf 119309428007063) (lf 119309428007063)) (node (lf 9150449853405433594008) (lf 15435874390) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1008928926708908190) (lf 76967961591820) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211569)) (node (node (lf 1297089473536073758) (lf 9150449850652492824628) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 1613893) (lf 1130522262853320712) (lf 1613893) (lf 1613893)) (node (lf 16711999717) (lf 828759099599880230) (lf 16711999717) (lf 16711999717)) (lf 136349643530360))) (node (node (node (lf 1409392645) (lf 704523) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 981894682412531770) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 138000520839200) (lf 130305886871693) (lf 130305886871693)) (lf 2007251)) (node (node (lf 1302673) (lf 1053968766843306086) (lf 1302673) (lf 1302673)) (node (lf 12148170899) (lf 1117024662405972080) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882133) (lf 134702926594110) (lf 66526426882133) (lf 66526426882133)) (lf 3178765)) (node (node (lf 102815008792731) (lf 8264952087519248678956) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356244511) (lf 8634103170363527299168) (lf 35738356244511) (lf 35738356244511)) (node (lf 1859683) (lf 7010456379322219577356) (lf 1859683) (lf 1859683)) (lf 3162439)) (node (node (lf 55528894275589) (lf 8265096207105371308084) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377247941) (lf 134702523580428) (lf 125908377247941) (lf 125908377247941)) (node (lf 1117024664420122824) (lf 1071957878195994672) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 1053936877918584843))) (node (node (node (lf 1122439) (lf 15435874315) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 8855473085556978401338) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 134702523777060) (lf 7449731143) (lf 7449731143)) (lf 8121147495)) (node (node (lf 96766755176584) (lf 8486313007608072929308) (lf 96766755176584) (lf 96766755176584)) (node (lf 34638307680295) (lf 126457528238156) (lf 34638307680295) (lf 34638307680295)) (node (lf 1117015867454554312) (lf 1130525565012131902) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3326229)) (node (node (lf 17594132414484) (lf 1117002670294368300) (lf 17594132414484) (lf 17594132414484)) (node (lf 864796144299262110) (lf 131956831289446) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 55531914428452) (lf 104457765650452) (lf 55531914428452) (lf 55531914428452)) (lf 3178841)) (node (node (lf 99517413499013) (lf 9150593965840568942644) (lf 99517413499013) (lf 99517413499013)) (node (lf 127007083520195) (lf 16443179028) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175177963) (lf 8191327254005001420868) (lf 16175177963) (lf 16175177963)) (lf 1053941275965161483)))) (node (node (node (node (lf 548869) (lf 112163608911948) (lf 548869) (lf 548869)) (node (lf 12416589991) (lf 8486421108292781178934) (lf 12416589991) (lf 12416589991)) (node (lf 50032947060803) (lf 1130514567211335702) (lf 50032947060803) (lf 50032947060803)) (lf 13503521126143398363182)) (node (node (lf 1663115) (lf 12215058486) (lf 1663115) (lf 1663115)) (node (lf 11216124835161333678124) (lf 125357211287616) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14698586323) (lf 1130512369261789222) (lf 14698586323) (lf 14698586323)) (lf 2056429)) (node (node (lf 47832447049751) (lf 112160655638556) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107974297) (lf 128657088397396) (lf 101717107974297) (lf 101717107974297)) (node (lf 1126020317460381850) (lf 738665108498317320) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3162407)) (node (node (lf 12819095707) (lf 8634103141776224976940) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 1103478674856214536) (lf 5033746499) (lf 5033746499)) (node (lf 16040911015) (lf 8191210137324945391642) (lf 16040911015) (lf 16040911015)) (lf 85772108652572))) (node (node (node (lf 1597575) (lf 1053954470104891403) (lf 1597575) (lf 1597575)) (node (lf 828759099600830600) (lf 8855464076158700388406) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8043708269824413548682) (lf 1130512368456482842) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16175194289)) (node (node (lf 7526974222789667537028) (lf 1053958871238656084) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174817457) (lf 1638486) (lf 16174817457) (lf 16174817457)) (node (lf 134154714497220) (lf 138003608223786) (lf 134154714497220) (lf 134154714497220)) (lf 3252619)) (node (node (lf 118759605084310) (lf 9150611967044938924060) (lf 118759605084310) (lf 118759605084310)) (node (lf 32439015923739) (lf 16107044950) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610177917086) (lf 792710503452540940) (lf 122610177917086) (lf 122610177917086)) (lf 3326257)) (node (node (lf 2885984291) (lf 1026930678283665460) (lf 2885984291) (lf 2885984291)) (node (lf 11953868503918561476612) (lf 1130534357481406472) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16175128777) (lf 909828290939273254) (lf 16175128777) (lf 16175128777)) (lf 1008892087498440732))) (node (node (node (lf 4630683653) (lf 1080983766665396314) (lf 4630683653) (lf 4630683653)) (node (lf 24741830492172) (lf 112162668904506) (lf 24741830492172) (lf 24741830492172)) (node (lf 129756131049612) (lf 134703328296992) (lf 129756131049612) (lf 129756131049612)) (lf 2023635)) (node (node (lf 1433739) (lf 16107372656) (lf 1433739) (lf 1433739)) (node (lf 12550824099) (lf 8634031101774372962380) (lf 12550824099) (lf 12550824099)) (node (lf 1549304248956297302) (lf 138001998348358) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3293453)) (node (node (lf 120409073901723) (lf 98967589650476) (lf 120409073901723) (lf 120409073901723)) (node (lf 96111964126363120197550110) (lf 128657893703776) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181492323) (lf 828753600296828940) (lf 7181492323) (lf 7181492323)) (lf 3293511)) (node (node (lf 10773348927599370608644) (lf 1008905279020646452) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 8412670172896167502018) (lf 1130514566540247052) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 58830516477995) (lf 999903583229689918) (lf 58830516477995) (lf 58830516477995)) (lf 11543085063))) (node (node (node (lf 1122313) (lf 16107044875) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 9150666026733141884986) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 1103489671851704356) (lf 16040714443) (lf 16040714443)) (lf 7986798647)) (node (node (lf 1812127763) (lf 8043600157037493141532) (lf 1812127763) (lf 1812127763)) (node (lf 65424633159703) (lf 136353133035596) (lf 65424633159703) (lf 65424633159703)) (node (lf 1117015867454455960) (lf 1130525565414785092) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3293463)) (node (node (lf 10537353356) (lf 9150503889449974857772) (lf 10537353356) (lf 10537353356)) (node (lf 35738356162593) (lf 136355548954736) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369543845) (lf 999903577189629972) (lf 15369543845) (lf 15369543845)) (lf 3342681)) (node (node (lf 8412526040113556504708) (lf 125356405981236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 138002265882644) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16175177957) (lf 837769595577647158)))) (node (node (node (node (lf 548875) (lf 13422477323) (lf 548875) (lf 548875)) (node (lf 1515687) (lf 8265096208204882935862) (lf 1515687) (lf 1515687)) (node (lf 99739700883462732043010058) (lf 137999044313114) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407411994831)) (node (node (lf 9887652997285959254020) (lf 1116994972370796602) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 106114751783085) (lf 136352327729216) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 1103512761730449446) (lf 14698569875) (lf 14698569875)) (lf 140754267570412)) (node (node (lf 84023517546408279781031942) (lf 116558702215196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526453) (lf 1053962166686400598) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034767) (lf 855785093397463048) (lf 53332690034767) (lf 53332690034767)) (lf 3309863)) (node (node (lf 14966841503) (lf 128654404042796) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 1103486371437723656) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 130854232637472) (lf 131407143526567) (lf 131407143526567)) (lf 102264783069242))) (node (node (node (lf 1597587) (lf 1008922873824018516) (lf 1597587) (lf 1597587)) (node (lf 58827831894059) (lf 128655075131446) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058124478159274122) (lf 1130525562596212762) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 974899)) (node (node (lf 385035) (lf 125354526933078) (lf 385035) (lf 385035)) (node (lf 3959857203) (lf 1035953272043389028) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 138001058758704) (lf 48934106488855) (lf 48934106488855)) (lf 3318163)) (node (node (lf 50029725442067) (lf 9150638988642703196188) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015911276699) (lf 125358956118106) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338081) (lf 891789696731086860) (lf 6510338081) (lf 6510338081)) (lf 3277119)) (node (node (lf 6644129827) (lf 13423247412) (lf 6644129827) (lf 6644129827)) (node (lf 117111478853827) (lf 1103466580496564236) (lf 117111478853827) (lf 117111478853827)) (node (lf 16175112393) (lf 7969849215037097885734) (lf 16175112393) (lf 16175112393)) (lf 819749699509993516))) (node (node (node (lf 13221568645) (lf 1080987063388209159) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 12482953274) (lf 130303739076749) (lf 130303739076749)) (node (lf 647243) (lf 138002265882656) (lf 647243) (lf 647243)) (lf 1859795)) (node (node (lf 1695879) (lf 7822194192156302082076) (lf 1695879) (lf 1695879)) (node (lf 3557179412) (lf 119860458373196) (lf 3557179412) (lf 3557179412)) (node (lf 123709622493337) (lf 134705074077790) (lf 123709622493337) (lf 123709622493337)) (lf 3244303)) (node (node (lf 8043618172539944263818) (lf 7084387488397454164012) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405495) (lf 9150639028225121796196) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369789603) (lf 8191210129628363997196) (lf 15369789603) (lf 15369789603)) (lf 3244363)) (node (node (lf 99517413499043) (lf 12080300084) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172895966150788) (lf 137999044263956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 58830449360938) (lf 999917876880851032) (lf 58830449360938) (lf 58830449360938)) (lf 109963242799115))) (node (node (node (lf 17716813830) (lf 16644137080) (lf 17716813830) (lf 17716813830)) (node (lf 7449600047) (lf 8265060184905422045248) (lf 7449600047) (lf 7449600047)) (node (lf 1071978770998051014) (lf 1130525563267301412) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16577781943)) (node (node (lf 14161207443) (lf 102265050841116) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 14227783764) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909905947) (lf 1130525565549002822) (lf 52232909905947) (lf 52232909905947)) (lf 3244315)) (node (node (lf 1302559) (lf 8634031084182186917932) (lf 1302559) (lf 1302559)) (node (lf 4362469408) (lf 1103464381204840456) (lf 4362469408) (lf 4362469408)) (node (lf 61029808365607) (lf 909828289865531414) (lf 61029808365607) (lf 61029808365607)) (lf 3318163)) (node (node (lf 10847144907794593103878) (lf 9150666023434607001652) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490512069) (lf 134700240994326) (lf 13490512069) (lf 13490512069)) (lf 15906676909) (lf 981884783653765174)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126457260073062) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450149) (lf 116560447045686) (lf 1450149) (lf 1450149)) (node (lf 120410416455883) (lf 137999044395034) (lf 120410416455883) (lf 120410416455883)) (lf 1080995317913600174)) (node (node (lf 112709673787525) (lf 123158725328992) (lf 112709673787525) (lf 112709673787525)) (node (lf 132504104607919) (lf 1117004871196672076) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933972254741) (lf 16845832234) (lf 48933972254741) (lf 48933972254741)) (lf 17248952545)) (node (node (lf 819742003801809030) (lf 9150566931048665137180) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16711622837) (lf 15033172054) (lf 16711622837) (lf 16711622837)) (node (lf 105784551419033653416149022) (lf 1071957875511640072) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244331)) (node (node (lf 53330676293661) (lf 8264961099116549947444) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 1130512367248523272) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 972878685588357156) (lf 131407143297191) (lf 131407143297191)) (lf 125354526933003))) (node (node (node (lf 872488965) (lf 119856096297046) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 900825491073138746) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 134701314785312) (lf 42336231399437) (lf 42336231399437)) (lf 64877763379250)) (node (node (lf 647215) (lf 1035947771264024666) (lf 647215) (lf 647215)) (node (lf 92484965266054652776169490) (lf 1080990367828803686) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 52232641372183) (lf 1130514568956166192) (lf 52232641372183) (lf 52232641372183)) (lf 3227913)) (node (node (lf 85231410240267290920763402) (lf 6715425585324827770924) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1126004372998078618) (lf 8855491117547673960538) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101313240) (lf 1071933684510261260) (lf 15101313240) (lf 15101313240)) (lf 3195205)) (node (node (lf 1351717) (lf 8633995059783214399540) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 1130493675819008012) (lf 117111747322053) (lf 117111747322053)) (node (lf 16712081609) (lf 122058139484202) (lf 16712081609) (lf 16712081609)) (lf 954857684640038923))) (node (node (node (lf 73735) (lf 1117018060974129252) (lf 73735) (lf 73735)) (node (lf 129753983254668) (lf 123157785346106) (lf 129753983254668) (lf 129753983254668)) (node (lf 5302214727) (lf 138004682096672) (lf 5302214727) (lf 5302214727)) (lf 2040053)) (node (node (lf 7600842271574581133446) (lf 9150359765465805717532) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 134152768102578) (lf 123158993305676) (lf 134152768102578) (lf 134152768102578)) (node (lf 136904298930377) (lf 1130511271360757822) (lf 136904298930377) (lf 136904298930377)) (lf 3178773)) (node (node (lf 18143888236565) (lf 9150449846254446313516) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911309471) (lf 136354743648356) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772442787) (lf 101165404733460) (lf 15772442787) (lf 15772442787)) (lf 3244369)) (node (node (lf 11611185285) (lf 119858847760436) (lf 11611185285) (lf 11611185285)) (node (lf 12027736546106338197510) (lf 137999849668628) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1126030764565946594) (lf 8191246185913173721150) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 981883680853491723))) (node (node (node (lf 13490135177) (lf 10470227996) (lf 13490135177) (lf 13490135177)) (node (lf 12819226791) (lf 8634031095177303195712) (lf 12819226791) (lf 12819226791)) (node (lf 184725470298188) (lf 137999849701414) (lf 184725470298188) (lf 184725470298188)) (lf 8121139288)) (node (node (lf 46732801122323) (lf 918844285615964188) (lf 46732801122323) (lf 46732801122323)) (node (lf 7010591510958326464662) (lf 8855446078252865290324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51683154083866) (lf 1103503968992739416) (lf 51683154083866) (lf 51683154083866)) (lf 3178785)) (node (node (lf 6375612447) (lf 1053936877918928940) (lf 6375612447) (lf 6375612447)) (node (lf 106115624272048) (lf 134699301470216) (lf 106115624272048) (lf 106115624272048)) (node (lf 61029808136231) (lf 84665214173210) (lf 61029808136231) (lf 61029808136231)) (lf 3244399)) (node (node (lf 12282290339) (lf 8043618185729653817398) (lf 12282290339) (lf 12282290339)) (node (lf 13490512009) (lf 1130494776001740822) (lf 13490512009) (lf 13490512009)) (lf 62129856929895) (lf 981886982677020730))))) (node (node (node (node (node (lf 90117) (lf 954868683179196480) (lf 90117) (lf 90117)) (node (lf 12416508069) (lf 105565330604086) (lf 12416508069) (lf 12416508069)) (node (lf 972888033719779464) (lf 138001058545686) (lf 972888033719779464) (lf 972888033719779464)) (lf 61030076833871)) (node (node (lf 614411) (lf 11543969836) (lf 614411) (lf 614411)) (node (lf 62126769446959) (lf 9150593972437638709312) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107603027) (lf 1103486373450989606) (lf 6107603027) (lf 6107603027)) (lf 2056411)) (node (node (lf 10182981059645083369476) (lf 7822338307344378200092) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653868811560468630) (lf 125358553464916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868874) (lf 6493884492663606050824) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3195173)) (node (node (lf 6375596055) (lf 8634085127377715462188) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 1130494775062216712) (lf 1597507) (lf 1597507)) (node (lf 15504007367) (lf 101165404864538) (lf 15504007367) (lf 15504007367)) (lf 3219847))) (node (node (node (lf 1138823) (lf 1638535) (lf 1138823) (lf 1138823)) (node (lf 1515697) (lf 9150593966940080570422) (lf 1515697) (lf 1515697)) (node (lf 120410416439491) (lf 1130507970409906202) (lf 120410416439491) (lf 120410416439491)) (lf 7584202800)) (node (node (lf 112711552835717) (lf 1638552) (lf 112711552835717) (lf 112711552835717)) (node (lf 132504104607917) (lf 14228717652) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307530437) (lf 138002265882666) (lf 119311307530437) (lf 119311307530437)) (lf 3187075)) (node (node (lf 119309428007049) (lf 8486529180390187106332) (lf 119309428007049) (lf 119309428007049)) (node (lf 1531963) (lf 1117021358502264918) (lf 1531963) (lf 1531963)) (node (lf 123160269373598) (lf 738667307118788620) (lf 123160269373598) (lf 123160269373598)) (lf 3244337)) (node (node (lf 1297089473536073756) (lf 105565196386356) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 55530505150531) (lf 1103503963624030216) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504023753) (lf 855785095410728998) (lf 15504023753) (lf 15504023753)) (lf 1245323))) (node (node (node (lf 2483134469) (lf 1138774) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 1026930678686318650) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 16443179040) (lf 130305886822541) (lf 130305886822541)) (lf 2007219)) (node (node (lf 1433745) (lf 1117021360649863274) (lf 1433745) (lf 1433745)) (node (lf 12550856883) (lf 16107765872) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769431) (lf 138001461477438) (lf 66526963769431) (lf 66526963769431)) (lf 3195149)) (node (node (lf 102814874558611) (lf 8412526040109193527340) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356211759) (lf 9150612004428334268512) (lf 35738356211759) (lf 35738356211759)) (node (lf 6913040483) (lf 76968632778764) (lf 6913040483) (lf 6913040483)) (lf 3211591)) (node (node (lf 10773132750418740527108) (lf 8634031088580233429044) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747289221) (lf 138001058463756) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925227) (lf 891817192172601406) (lf 1925227) (lf 1925227)) (lf 1053936880133685292))) (node (node (node (lf 1237127) (lf 1080992560946429959) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 126456320278586) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 138001058660388) (lf 7449862223) (lf 7449862223)) (lf 8121147479)) (node (node (lf 1204243) (lf 8633886960198017777692) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 9150639015030982262860) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008925627771322520) (lf 1130534361105285182) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3162391)) (node (node (lf 17594132414476) (lf 13423181868) (lf 17594132414476) (lf 17594132414476)) (node (lf 864796144030826654) (lf 136354877866086) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778552356) (lf 118753161642004) (lf 6778552356) (lf 6778552356)) (lf 3211609)) (node (node (lf 125906229502117) (lf 123157382692916) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007486189767) (lf 16845832212) (lf 127007486189767) (lf 127007486189767)) (lf 15906726117) (lf 1080962874132037643)))) (node (node (node (node (lf 155655) (lf 116561655423060) (lf 155655) (lf 155655)) (node (lf 11879637129) (lf 9150503894947532996662) (lf 11879637129) (lf 11879637129)) (node (lf 58829979623499) (lf 1130525562327777302) (lf 58829979623499) (lf 58829979623499)) (lf 13503516619794991923246)) (node (node (lf 1155085) (lf 918836588766134330) (lf 1155085) (lf 1155085)) (node (lf 1369155862660497452) (lf 126456722931776) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14295916739) (lf 1130514568285077542) (lf 14295916739) (lf 14295916739)) (lf 2105589)) (node (node (lf 10256632915856606773254) (lf 8412670146501176623132) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953526455) (lf 9150666041026793046100) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956382669815962) (lf 6493992579054663139336) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211559)) (node (node (lf 14966579355) (lf 9150611975841031946284) (lf 14966579355) (lf 14966579355)) (node (lf 6644359235) (lf 1130500272620437512) (lf 6644359235) (lf 6644359235)) (node (lf 16577781959) (lf 101166210138144) (lf 16577781959) (lf 16577781959)) (lf 94568201674796))) (node (node (node (lf 1204363) (lf 13690830859) (lf 1204363) (lf 1204363)) (node (lf 58827026571307) (lf 9150611981338590085174) (lf 58827026571307) (lf 58827026571307)) (node (lf 8634004080183119200394) (lf 1103492969715548186) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1153054011731837104)) (node (node (lf 7527046280383705464964) (lf 1117009266021957716) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607889) (lf 14631370842) (lf 132504104607889) (lf 132504104607889)) (node (lf 134154915848388) (lf 134706147213354) (lf 134154915848388) (lf 134154915848388)) (lf 3260675)) (node (node (lf 972878684850667656) (lf 125354795368476) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 34088820293674) (lf 16643981398) (lf 34088820293674) (lf 34088820293674)) (node (lf 1843297) (lf 101164465160204) (lf 1843297) (lf 1843297)) (lf 3277107)) (node (node (lf 3422855203) (lf 1053952276047937588) (lf 3422855203) (lf 3422855203)) (node (lf 11953940561512599404548) (lf 134699569807372) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1974503) (lf 972878685722574886) (lf 1974503) (lf 1974503)) (lf 1116978478823964700))) (node (node (node (lf 4630814725) (lf 14630469643) (lf 4630814725) (lf 4630814725)) (node (lf 26391299260428) (lf 116560715481146) (lf 26391299260428) (lf 26391299260428)) (node (lf 1062962225558880396) (lf 134703462531104) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2023603)) (node (node (lf 1695883) (lf 16644243576) (lf 1695883) (lf 1695883)) (node (lf 12550824083) (lf 9150539935839179931724) (lf 12550824083) (lf 12550824083)) (node (lf 1549304248956297300) (lf 134703731900490) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3326221)) (node (node (lf 120409073868947) (lf 8264961094718503436332) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732417495893935505438) (lf 9150666047623862812768) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504023779) (lf 972878683977744396) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 11611185315) (lf 1026919677798563892) (lf 11611185315) (lf 11611185315)) (node (lf 7822338331541218279556) (lf 1130525561656688652) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 60480320979018) (lf 1071961177267748926) (lf 60480320979018) (lf 60480320979018)) (lf 11543085067))) (node (node (node (lf 145136138895364) (lf 16643981319) (lf 145136138895364) (lf 145136138895364)) (node (lf 7449468971) (lf 131953878499386) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 1130512369127571492) (lf 14966972615) (lf 14966972615)) (lf 7986667575)) (node (node (lf 3422740499) (lf 9150404801462079504412) (lf 3422740499) (lf 3422740499)) (node (lf 105015777091751) (lf 1008922871206690900) (lf 105015777091751) (lf 105015777091751)) (node (lf 9150593986187708924056) (lf 1130534361507938372) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3326231)) (node (node (lf 1286298) (lf 112161729380396) (lf 1286298) (lf 1286298)) (node (lf 4362584112) (lf 1103458883646619656) (lf 4362584112) (lf 4362584112)) (node (lf 9003074083391570215076) (lf 1071961172301299732) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162463)) (node (node (lf 1368103) (lf 126455917625396) (lf 1368103) (lf 1368103)) (node (lf 1035941177416278150) (lf 138003608223764) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16175177933) (lf 918834388870463542)))) (node (node (node (node (lf 286739) (lf 119860190306394) (lf 286739) (lf 286739)) (node (lf 1368201) (lf 8486457137089800208438) (lf 1368201) (lf 1368201)) (node (lf 99740291179273090748661770) (lf 1103472078994309146) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407411994799)) (node (node (lf 9887797112474035109892) (lf 1116998270905679936) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 132503030849709) (lf 1008918480139583564) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 1130534359494672422) (lf 1744981) (lf 1744981)) (lf 17249018097)) (node (node (lf 100615985504407) (lf 1008892084881113116) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288703129) (lf 14630469718) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332690034719) (lf 891813890416492552) (lf 53332690034719) (lf 53332690034719)) (lf 3326247)) (node (node (lf 999903581552459926) (lf 9150666019036560490540) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14161584323) (lf 1130507969201946632) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 972885277557686304) (lf 127008828350631) (lf 127008828350631)) (lf 116558434197588))) (node (node (node (lf 1597603) (lf 1026937269984591883) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 9150666024534118629430) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 1130534358689366042) (lf 1679437) (lf 1679437)) (lf 811091)) (node (node (lf 253959) (lf 136349643374678) (lf 253959) (lf 253959)) (node (lf 3557187619) (lf 1053967670552903780) (lf 3557187619) (lf 3557187619)) (node (lf 52232641470535) (lf 1130507971886301232) (lf 52232641470535) (lf 52232641470535)) (lf 3350935)) (node (node (lf 50031738724379) (lf 128653330300956) (lf 50031738724379) (lf 50031738724379)) (node (lf 137451705688242) (lf 8634112174264247173210) (lf 137451705688242) (lf 137451705688242)) (node (lf 6510288929) (lf 909804095509004300) (lf 6510288929) (lf 6510288929)) (lf 3309887)) (node (node (lf 11208532131) (lf 7822338320538517733428) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 1130488178260787212) (lf 117111747289283) (lf 117111747289283)) (node (lf 1974501) (lf 8191210143922015158310) (lf 1974501) (lf 1974501)) (lf 837764098019508268))) (node (node (node (lf 11074117765) (lf 15033171979) (lf 11074117765) (lf 11074117765)) (node (lf 96768634421388) (lf 8265123232001670463546) (lf 96768634421388) (lf 96768634421388)) (node (lf 647239) (lf 134704670638112) (lf 647239) (lf 647239)) (lf 1859763)) (node (node (lf 1433759) (lf 8412490002516081475612) (lf 1433759) (lf 1433759)) (node (lf 29140413874196) (lf 8412724216084984234060) (lf 29140413874196) (lf 29140413874196)) (node (lf 136903762026697) (lf 138003608961118) (lf 136903762026697) (lf 136903762026697)) (lf 3260687)) (node (node (lf 8043618171440365453450) (lf 8043618180232095678508) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691405487) (lf 128658162139236) (lf 106115691405487) (lf 106115691405487)) (node (lf 15772475619) (lf 738675003700232212) (lf 15772475619) (lf 15772475619)) (lf 3342667)) (node (node (lf 125905692565667) (lf 8265123228703135580212) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167501956) (lf 16844587028) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407546245347) (lf 7969876249829001691198) (lf 131407546245347) (lf 131407546245347)) (lf 918833285130780683))) (node (node (node (lf 13490004101) (lf 109961633005596) (lf 13490004101) (lf 13490004101)) (node (lf 11879702695) (lf 8486421113790339317824) (lf 11879702695) (lf 11879702695)) (node (lf 7584096335) (lf 1103512761596231716) (lf 7584096335) (lf 7584096335)) (lf 2039929)) (node (node (lf 12013756563) (lf 8043645193033766928412) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 119860995244116) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 1130534361642156102) (lf 52232909840411) (lf 52232909840411)) (lf 3277083)) (node (node (lf 2214846491) (lf 9150539918246993887276) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 1130485978969063432) (lf 106115691389105) (lf 106115691389105)) (node (lf 56631493189671) (lf 972878684648833046) (lf 56631493189671) (lf 56631493189671)) (lf 3342687)) (node (node (lf 10847144912192639614982) (lf 131953475846196) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 110514274869385) (lf 137998775877654) (lf 110514274869385) (lf 110514274869385)) (lf 15906480301) (lf 1008906381418037302)))) (node (node (node (node (lf 1138821) (lf 128656283328618) (lf 1138821) (lf 1138821)) (node (lf 12416491657) (lf 981884780365398070) (lf 12416491657) (lf 12416491657)) (node (lf 129206509478091) (lf 1103478676064174106) (lf 129206509478091) (lf 129206509478091)) (lf 1080995317645164718)) (node (node (lf 95118293082253) (lf 125357748584548) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460909) (lf 13691846732) (lf 12953460909) (lf 12953460909)) (node (lf 48384216547396) (lf 134702925594666) (lf 48384216547396) (lf 48384216547396)) (lf 17248952513)) (node (node (lf 819742003734659206) (lf 8412724189696705167388) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136901614280857) (lf 1053967664244621398) (lf 136901614280857) (lf 136901614280857)) (node (lf 12913153249393756454942) (lf 8191210127429340741640) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260715)) (node (node (lf 1297071879269629980) (lf 9150404814656219037748) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 15235342531) (lf 1103492968507588616) (lf 15235342531) (lf 15235342531)) (node (lf 135805189808295) (lf 999900283352629284) (lf 135805189808295) (lf 135805189808295)) (lf 125354527252580))) (node (node (node (lf 1409359877) (lf 123151745466379) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 8043645209526441345082) (lf 1417261) (lf 1417261)) (node (lf 5167947789) (lf 137999849668640) (lf 5167947789) (lf 5167947789)) (lf 2023669)) (node (node (lf 9961593105864873558022) (lf 14630977626) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 12282405043) (lf 15436677222) (lf 12282405043) (lf 12282405043)) (node (lf 4353854988144777773078) (lf 1103500667773452336) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3260681)) (node (node (lf 85232590831888008332066826) (lf 7084360466799689891884) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 128657491050586) (lf 1564735) (lf 1564735)) (node (lf 140752589668568) (lf 6051225687487578062860) (lf 140752589668568) (lf 140752589668568)) (lf 3227973)) (node (node (lf 55528894275619) (lf 9150503893848021368884) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840344261) (lf 1130494775330652172) (lf 125907840344261) (lf 125907840344261)) (node (lf 2040049) (lf 130854232637482) (lf 2040049) (lf 2040049)) (lf 981879286095626284))) (node (node (node (lf 188423) (lf 15301640203) (lf 188423) (lf 188423)) (node (lf 1062946280693858444) (lf 9150611983537613340730) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989323) (lf 1130494776941264932) (lf 6375989323) (lf 6375989323)) (lf 2007269)) (node (node (lf 9731940489) (lf 94568469331996) (lf 9731940489) (lf 9731940489)) (node (lf 134152566751396) (lf 8634103159368411021388) (lf 134152566751396) (lf 134152566751396)) (node (lf 123709622395033) (lf 1130512370872401982) (lf 123709622395033) (lf 123709622395033)) (lf 3195157)) (node (node (lf 18143888236557) (lf 954873083708735532) (lf 18143888236557) (lf 18143888236557)) (node (lf 7084410014100092207262) (lf 8855491124144743727206) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1876069) (lf 855768595756695572) (lf 1876069) (lf 1876069)) (lf 3260753)) (node (node (lf 15369347237) (lf 8412724202890844700724) (lf 15369347237) (lf 15369347237)) (node (lf 12027736550504384708614) (lf 16844668948) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1126030764565946570) (lf 8191327250706466537534) (lf 1126030764565946570) (lf 1126030764565946570)) (lf 1008905281637974068))) (node (node (node (lf 7379382255801213173892) (lf 837764098891923500) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040452263) (lf 9150539929242110165056) (lf 16040452263) (lf 16040452263)) (node (lf 1513271053890732108) (lf 1103478676869480486) (lf 1513271053890732108) (lf 1513271053890732108)) (lf 991320)) (node (node (lf 29139004465157) (lf 954873082634993692) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651925158) (lf 9150593983432754987092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 50033282596890) (lf 1130534363252768862) (lf 50033282596890) (lf 50033282596890)) (lf 3211553)) (node (node (lf 2080595991) (lf 1116987273641639980) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620231119024) (lf 137997836353544) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 65427854647335) (lf 792718200034033690) (lf 65427854647335) (lf 65427854647335)) (lf 3285391)) (node (node (lf 12282355879) (lf 8633913996089433210934) (lf 12282355879) (lf 12282355879)) (node (lf 14564270277) (lf 137998775959574) (lf 14564270277) (lf 14564270277)) (lf 62129856929871) (lf 1053944576715079738))))) (node (node (node (node (node (lf 155653) (lf 1053947873035026439) (lf 155653) (lf 155653)) (node (lf 11208532105) (lf 109963377295414) (lf 11208532105) (lf 11208532105)) (node (lf 1663051) (lf 1130507970141470742) (lf 1663051) (lf 1663051)) (lf 110620845065368920025317422)) (node (node (lf 1155211) (lf 98966247751732) (lf 1155211) (lf 1155211)) (node (lf 62126769446957) (lf 123158187999296) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107619411) (lf 1130507971215212582) (lf 6107619411) (lf 6107619411)) (lf 2056379)) (node (node (lf 1237015) (lf 8633995046589074866204) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 9150621005030519259220) (lf 106115288719541) (lf 106115288719541)) (node (lf 1126021967331868826) (lf 828744803935240200) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3227941)) (node (node (lf 6375858207) (lf 9150593961442522431532) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 134699301552136) (lf 4765294659) (lf 4765294659)) (node (lf 16577847527) (lf 855785094605422618) (lf 16577847527) (lf 16577847527)) (lf 85772108619804))) (node (node (node (lf 1204359) (lf 1638539) (lf 1204359) (lf 1204359)) (node (lf 1450121) (lf 123157516910646) (lf 1450121) (lf 1450121)) (node (lf 129206509461699) (lf 1103489671180615706) (lf 129206509461699) (lf 129206509461699)) (lf 16175194349)) (node (node (lf 112711552966797) (lf 116558433796180) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030833297) (lf 123158724870230) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098997070630109380) (lf 138003205521450) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3195139)) (node (node (lf 101165338640520) (lf 8634103132980131954716) (lf 101165338640520) (lf 101165338640520)) (node (lf 34638576115739) (lf 15704342614) (lf 34638576115739) (lf 34638576115739)) (node (lf 1008928926708908190) (lf 747674506507747340) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260721)) (node (node (lf 1335331) (lf 918844287226576948) (lf 1335331) (lf 1335331)) (node (lf 55531042021443) (lf 1130525561388253192) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892581) (lf 882806693175001126) (lf 1892581) (lf 1892581)) (lf 819740903416971292))) (node (node (node (lf 4630618117) (lf 1008926169741606923) (lf 4630618117) (lf 4630618117)) (node (lf 26391299309604) (lf 13423296570) (lf 26391299309604) (lf 26391299309604)) (node (lf 129756131049668) (lf 16845832224) (lf 129756131049668) (lf 129756131049668)) (lf 2056439)) (node (node (lf 1695889) (lf 15704719466) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 16644636792) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 134703329247300) (lf 66526963769429) (lf 66526963769429)) (lf 3244301)) (node (node (lf 120407060603027) (lf 8633886968994110799916) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356211743) (lf 125359358771296) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181475939) (lf 101164465258508) (lf 7181475939) (lf 7181475939)) (lf 3227975)) (node (node (lf 10773348927599370608674) (lf 116560312827956) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125907840311429) (lf 1130507969470382092) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076801067) (lf 909831590682116158) (lf 61030076801067) (lf 61030076801067)) (lf 1080958476085461003))) (node (node (node (lf 1368199) (lf 1080992560946429963) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 8855491099955487916090) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 1103486373316771876) (lf 13893198023) (lf 13893198023)) (lf 8121147447)) (node (node (lf 1543675923) (lf 9150395794262824747036) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 128656551526476) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454554264) (lf 1130512371275055172) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3227927)) (node (node (lf 15944663597068) (lf 918828887755554860) (lf 15944663597068) (lf 15944663597068)) (node (lf 860289795624386718) (lf 131957099724906) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15906676933) (lf 122052099178516) (lf 15906676933) (lf 15906676933)) (lf 3227993)) (node (node (lf 125905692565637) (lf 8634103146174271488052) (lf 125905692565637) (lf 125905692565637)) (node (lf 927851487757353094) (lf 138001460477972) (lf 927851487757353094) (lf 927851487757353094)) (lf 15906726093) (lf 12080021511)))) (node (node (node (node (lf 155659) (lf 116561655005195) (lf 155659) (lf 155659)) (node (lf 1450151) (lf 112162400469046) (lf 1450151) (lf 1450151)) (node (lf 58829979639883) (lf 1130534358420930582) (lf 58829979639883) (lf 58829979639883)) (lf 132507192090831)) (node (node (lf 42333143932933) (lf 1008908581313708090) (lf 42333143932933) (lf 42333143932933)) (node (lf 11216124835161333678124) (lf 128655746220096) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14295916691) (lf 1103503965637296166) (lf 14295916691) (lf 14295916691)) (lf 2105581)) (node (node (lf 10256777031044682629126) (lf 8634031075386093895708) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416639129) (lf 136353669906516) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 828753600028393480) (lf 1826911) (lf 1826911)) (lf 3227943)) (node (node (lf 12819095703) (lf 125355869110316) (lf 12819095703) (lf 12819095703)) (node (lf 6644392003) (lf 134702523547656) (lf 6644392003) (lf 6644392003)) (node (lf 15503777959) (lf 108863999754272) (lf 15503777959) (lf 15503777959)) (lf 98966248153140))) (node (node (node (lf 1335435) (lf 116554004594699) (lf 1335435) (lf 1335435)) (node (lf 58826892337187) (lf 125356540198966) (lf 58826892337187) (lf 58826892337187)) (node (lf 8634058124478226456714) (lf 1130514567479771162) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 974947)) (node (node (lf 7527046286980976582794) (lf 14228324436) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466419) (lf 1117015866312949856) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 138004682096682) (lf 52232775721031) (lf 52232775721031)) (lf 3285391)) (node (node (lf 118759605084296) (lf 8634112140179386712092) (lf 118759605084296) (lf 118759605084296)) (node (lf 34088820293658) (lf 8634085152666482901082) (lf 34088820293658) (lf 34088820293658)) (node (lf 6510338137) (lf 855760899175251980) (lf 6510338137) (lf 6510338137)) (lf 3162431)) (node (node (lf 2886000675) (lf 1080973873812209716) (lf 2886000675) (lf 2886000675)) (node (lf 11953940565911115702276) (lf 137998104690700) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 2040039) (lf 999900283486847014) (lf 2040039) (lf 2040039)) (lf 10469212171))) (node (node (node (lf 9463472261) (lf 1026943867054456843) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 981886979388653626) (lf 97318390243469) (lf 97318390243469)) (node (lf 129756131000460) (lf 138001997414432) (lf 129756131000460) (lf 129756131000460)) (lf 2056419)) (node (node (lf 1302663) (lf 6641602571436743295004) (lf 1302663) (lf 1302663)) (node (lf 1482805) (lf 116561923440716) (lf 1482805) (lf 1482805)) (node (lf 123709622493385) (lf 138002266783818) (lf 123709622493385) (lf 123709622493385)) (lf 3162383)) (node (node (lf 6862900449933387776138) (lf 9150404810258172526636) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732417495893667069982) (lf 131956428636256) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15772459235) (lf 999900281742016524) (lf 15772459235) (lf 15772459235)) (lf 3162443)) (node (node (lf 12148056227) (lf 1053941275965440052) (lf 12148056227) (lf 12148056227)) (node (lf 8412634141899923931268) (lf 1130534357749841932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 60480320978986) (lf 909835988728627270) (lf 60480320978986) (lf 60480320978986)) (lf 11543863340))) (node (node (node (lf 145136138895364) (lf 16644104312) (lf 145136138895364) (lf 145136138895364)) (node (lf 4228243495) (lf 136351925076026) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 1130514568150859812) (lf 16040714439) (lf 16040714439)) (lf 16712130791)) (node (node (lf 10403111059) (lf 7527109337371195686940) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 1080980466318360660) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 1103492972668338246) (lf 1794139) (lf 1794139)) (lf 3162395)) (node (node (lf 10537353356) (lf 954857684774584364) (lf 10537353356) (lf 10537353356)) (node (lf 4362584096) (lf 134699301371912) (lf 4362584096) (lf 4362584096)) (node (lf 1892455) (lf 999917870841004052) (lf 1892455) (lf 1892455)) (lf 3244383)) (node (node (lf 56628540203047) (lf 9150639001836842729524) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035941177349128326) (lf 138004682096660) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16175177901) (lf 954863185889493046)))) (node (node (node (node (lf 548883) (lf 123158725189728) (lf 548883) (lf 548883)) (node (lf 12416589989) (lf 8634031089679745056822) (lf 12416589989) (lf 12416589989)) (node (lf 99740291233317385855918090) (lf 1130493676758532122) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1080995317913796814)) (node (node (lf 9887797121270128132100) (lf 116561655562324) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953460911) (lf 1035940077903855692) (lf 12953460911) (lf 12953460911)) (node (lf 48933972369477) (lf 138000520839210) (lf 48933972369477) (lf 48933972369477)) (lf 17249018081)) (node (node (lf 711652314142883974) (lf 1053928081825906716) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 136902151184565) (lf 1053965465221333078) (lf 136902151184565) (lf 136902151184565)) (node (lf 52232909938767) (lf 909828288926007304) (lf 52232909938767) (lf 52232909938767)) (lf 3162411)) (node (node (lf 35736342749213) (lf 136350985551916) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235326147) (lf 1103489669972656136) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941383) (lf 999906875724562464) (lf 135805726941383) (lf 135805726941383)) (lf 116558433779723))) (node (node (node (lf 7158066364012550996100) (lf 1053958870097805396) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 131953610063926) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167996997) (lf 134701180551200) (lf 5167996997) (lf 5167996997)) (lf 811059)) (node (node (lf 385055) (lf 1245270) (lf 385055) (lf 385055)) (node (lf 3557187603) (lf 1080989268317175908) (lf 3557187603) (lf 3557187603)) (node (lf 47834326425623) (lf 1103489672657010736) (lf 47834326425623) (lf 47834326425623)) (lf 3178761)) (node (node (lf 50031738740763) (lf 9150666010240467468316) (lf 50031738740763) (lf 50031738740763)) (node (lf 137451705688218) (lf 8855473103149164445786) (lf 137451705688218) (lf 137451705688218)) (node (lf 141302345490649) (lf 972854491231715340) (lf 141302345490649) (lf 141302345490649)) (lf 3350935)) (node (node (lf 12013838499) (lf 918833285802065972) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 134699569905676) (lf 125907840311491) (lf 125907840311491)) (node (lf 2040037) (lf 108863999754282) (lf 2040037) (lf 2040037)) (lf 109962706640940))) (node (node (node (lf 13221601413) (lf 1053967664244621323) (lf 13221601413) (lf 13221601413)) (node (lf 129754184655012) (lf 8634058113476532584506) (lf 129754184655012) (lf 129754184655012)) (node (lf 778319) (lf 134705073340448) (lf 778319) (lf 778319)) (lf 1728691)) (node (node (lf 1695903) (lf 8486276978811053899804) (lf 1695903) (lf 1695903)) (node (lf 3557064724) (lf 8634085144969901506636) (lf 3557064724) (lf 3557064724)) (node (lf 119311307448473) (lf 134706147819630) (lf 119311307448473) (lf 119311307448473)) (lf 3293455)) (node (node (lf 8043618172539877081226) (lf 9150422824656682041388) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405471) (lf 9150666049822886068324) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007363) (lf 84665214124052) (lf 15504007363) (lf 15504007363)) (lf 3178833)) (node (node (lf 125906229436579) (lf 8634058110177997701172) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 137999715434516) (lf 1630279) (lf 1630279)) (node (lf 131407411962059) (lf 8781532989073698357310) (lf 131407411962059) (lf 131407411962059)) (lf 954862082686615563))) (node (node (node (lf 10268844169) (lf 954848893110747164) (lf 10268844169) (lf 10268844169)) (node (lf 12819243183) (lf 9150503900445091135552) (lf 12819243183) (lf 12819243183)) (node (lf 7584096333) (lf 1130534359360454692) (lf 7584096333) (lf 7584096333)) (lf 8121139288)) (node (node (lf 14161240211) (lf 9150449837458353291292) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 8412724220483030745172) (lf 105015642742935) (lf 105015642742935)) (node (lf 50033349713947) (lf 1130525565817438282) (lf 50033349713947) (lf 50033349713947)) (lf 3293467)) (node (node (lf 2214846487) (lf 116559775957036) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744825) (lf 1103466580228128776) (lf 141300197744825) (lf 141300197744825)) (node (lf 65428391780423) (lf 999900282413105174) (lf 65428391780423) (lf 65428391780423)) (lf 3162479)) (node (node (lf 10847144912193109417990) (lf 136351522422836) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14564270279) (lf 1130493676490096662) (lf 14564270279) (lf 14564270279)) (lf 8855504637150434525356) (lf 1053942377691824182)))) (node (node (node (node (lf 1204357) (lf 128656283090955) (lf 1204357) (lf 1204357)) (node (lf 1515685) (lf 1008906378532274230) (lf 1515685) (lf 1515685)) (node (lf 120410282221763) (lf 1130500273828397082) (lf 120410282221763) (lf 120410282221763)) (lf 1076488969238724782)) (node (node (lf 112710479126669) (lf 126457260212326) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686289) (lf 116561655021652) (lf 11879686289) (lf 11879686289)) (node (lf 48384216547348) (lf 138001460477994) (lf 48384216547348) (lf 48384216547348)) (lf 17248821441)) (node (node (lf 101715094462601) (lf 8634085118581622439964) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526425) (lf 1117018059967332438) (lf 12953526425) (lf 12953526425)) (node (lf 12913153249393488019486) (lf 675616911396077580) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3309867)) (node (node (lf 1297089471455674396) (lf 100067638165556) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 14161633475) (lf 1130514566271811592) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 7969849213937586257956) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 128653061865483))) (node (node (node (lf 2483101701) (lf 126452897726550) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 8633941019886220738618) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336164282380) (lf 16844668960) (lf 42336164282380) (lf 42336164282380)) (lf 2056437)) (node (node (lf 1187979) (lf 1117015863091724384) (lf 1187979) (lf 1187979)) (node (lf 12550840499) (lf 1080992566852059242) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 1130525564072607792) (lf 1777753) (lf 1777753)) (lf 3293449)) (node (node (lf 85232590957989897477251082) (lf 7527082324569524437036) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244535) (lf 131956025983066) (lf 35738356244535) (lf 35738356244535)) (node (lf 17181712606) (lf 693631311247785996) (lf 17181712606) (lf 17181712606)) (lf 3260741)) (node (node (lf 55528894341157) (lf 112162266251316) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377215173) (lf 137998104870924) (lf 125908377215173) (lf 125908377215173)) (node (lf 1974473) (lf 999903577189629994) (lf 1974473) (lf 1974473)) (lf 1008900880973791243))) (node (node (node (lf 319495) (lf 1053968763756265479) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 137999715483684) (lf 7449731147) (lf 7449731147)) (lf 2007253)) (node (node (lf 11879456909) (lf 900818891990007836) (lf 11879456909) (lf 11879456909)) (node (lf 134152768102564) (lf 125358016593996) (lf 134152768102564) (lf 134152768102564)) (node (lf 136904298930329) (lf 1130514569895690302) (lf 136904298930329) (lf 136904298930329)) (lf 3227925)) (node (node (lf 15944730714125) (lf 109962706206764) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299327662) (lf 128658296356966) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6778798148) (lf 2818834452) (lf 6778798148) (lf 6778798148)) (lf 3293521)) (node (node (lf 12148056197) (lf 8634085131775761973300) (lf 12148056197) (lf 12148056197)) (node (lf 12027736550504854511622) (lf 134701985955860) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1126029664987136202) (lf 8781623061066245931070) (lf 1126029664987136202) (lf 1126029664987136202)) (lf 1008905279020367883))) (node (node (node (lf 106507) (lf 109962706747436) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 116561118134336) (lf 16040583343) (lf 16040583343)) (node (lf 184725470445646) (lf 1130500274633703462) (lf 184725470445646) (lf 184725470445646)) (lf 17249018073)) (node (node (lf 46732801187861) (lf 1026930676673052700) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 123159530176596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 630578715964833800) (lf 122610245066907) (lf 122610245066907)) (lf 3244321)) (node (node (lf 4228112411) (lf 11543429164) (lf 4228112411) (lf 4228112411)) (node (lf 140750441922744) (lf 1103472077786349576) (lf 140750441922744) (lf 140750441922744)) (node (lf 531485236082262086) (lf 101165404782618) (lf 531485236082262086) (lf 531485236082262086)) (lf 3309935)) (node (node (lf 15503646887) (lf 102266795671606) (lf 15503646887) (lf 15503646887)) (node (lf 119310502109321) (lf 1103478675795738646) (lf 119310502109321) (lf 119310502109321)) (lf 62129856929839) (lf 1116994971498381370))))) (node (node (node (node (node (lf 286725) (lf 12885426187) (lf 286725) (lf 286725)) (node (lf 1368229) (lf 13423263798) (lf 1368229) (lf 1368229)) (node (lf 50033081294923) (lf 1130512368188047382) (lf 50033081294923) (lf 50033081294923)) (lf 13503521126143666798638)) (node (node (lf 1269899) (lf 12080840756) (lf 1269899) (lf 1269899)) (node (lf 1369129474381430828) (lf 9150611986836148224064) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5839151123) (lf 1130511269750145062) (lf 5839151123) (lf 5839151123)) (lf 2105595)) (node (node (lf 47832446984211) (lf 9150503880653881835548) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416639157) (lf 126458065109076) (lf 12416639157) (lf 12416639157)) (node (lf 1126021967331803290) (lf 101164196823048) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3309861)) (node (node (lf 10671579287) (lf 123156845821996) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 137997836435464) (lf 5033730115) (lf 5033730115)) (node (lf 16040911047) (lf 909828290133966874) (lf 16040911047) (lf 16040911047)) (lf 85772107743243))) (node (node (node (lf 1335431) (lf 981896878281670732) (lf 1335431) (lf 1335431)) (node (lf 1515657) (lf 8486529194683838267446) (lf 1515657) (lf 1515657)) (node (lf 129207314768067) (lf 1130511268944838682) (lf 129207314768067) (lf 129207314768067)) (lf 17248952559)) (node (node (lf 6346382602072256233604) (lf 1008922874964869204) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460881) (lf 136352864600150) (lf 12953460881) (lf 12953460881)) (node (lf 134154915848402) (lf 134705073340458) (lf 134154915848402) (lf 134154915848402)) (lf 3219847)) (node (node (lf 118757524684936) (lf 8855464061865049227292) (lf 118757524684936) (lf 118757524684936)) (node (lf 34638576050203) (lf 1117024657037197398) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269275294) (lf 76968632680460) (lf 123160269275294) (lf 123160269275294)) (lf 3309873)) (node (node (lf 2617548835) (lf 109963243077684) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 1103512759717183496) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712081639) (lf 891813892429758502) (lf 16712081639) (lf 16712081639)) (lf 954848891969896476))) (node (node (node (lf 2483200005) (lf 1053962168901124186) (lf 2483200005) (lf 2483200005)) (node (lf 26391299309580) (lf 8043699252721969889338) (lf 26391299309580) (lf 26391299309580)) (node (lf 112713499443340) (lf 138001460477984) (lf 112713499443340) (lf 112713499443340)) (lf 2023651)) (node (node (lf 1302667) (lf 1117024659184746608) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 8043735291414593568844) (lf 12282388627) (lf 12282388627)) (node (lf 1549291054346977364) (lf 134703463465030) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3260685)) (node (node (lf 120409073885339) (lf 9150395803058917769260) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576148527) (lf 126458870415456) (lf 34638576148527) (lf 34638576148527)) (node (lf 6778806339) (lf 855760899175350284) (lf 6778806339) (lf 6778806339)) (lf 3260743)) (node (node (lf 10773348923200854310916) (lf 981883680853770292) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182341) (lf 1130512367516958732) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076604459) (lf 972881985465417790) (lf 61030076604459) (lf 61030076604459)) (lf 1116987274916986924))) (node (node (node (lf 1630343) (lf 1117021359777448042) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 128655343566906) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 1130507971080994852) (lf 14966972619) (lf 14966972619)) (lf 7986798679)) (node (node (lf 1812111379) (lf 98966515908636) (lf 1812111379) (lf 1812111379)) (node (lf 65425170161703) (lf 9150666036628746534988) (lf 65425170161703) (lf 65425170161703)) (node (lf 1117012018828214424) (lf 1103503967650562116) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 3277079)) (node (node (lf 17594132365324) (lf 8633995055385167888428) (lf 17594132365324) (lf 17594132365324)) (node (lf 1581121) (lf 136355146301546) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 101166210138132) (lf 15906676901) (lf 15906676901)) (lf 3277145)) (node (node (lf 125906229436549) (lf 9150611980239078457396) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486430125394151096454) (lf 138001997414420) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906726061) (lf 12080021515)))) (node (node (node (node (lf 286731) (lf 13422878806) (lf 286731) (lf 286731)) (node (lf 12416508041) (lf 954863182332723254) (lf 12416508041) (lf 12416508041)) (node (lf 58829979607107) (lf 134700509429786) (lf 58829979607107) (lf 58829979607107)) (lf 132507192090799)) (node (node (lf 42334217805837) (lf 1080966175351767098) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369155863667154990) (lf 131954281152576) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14698569923) (lf 1130525563401519142) (lf 14698569923) (lf 14698569923)) (lf 2007277)) (node (node (lf 10256777044239291965446) (lf 9150539909450900865052) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 136901614297241) (lf 1008926169741606998) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332690034775) (lf 792708304429465608) (lf 53332690034775) (lf 53332690034775)) (lf 3260711)) (node (node (lf 14966579351) (lf 9150638997438796218412) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 138001058430984) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 111063023042592) (lf 131407143526599) (lf 131407143526599)) (lf 98966248185908))) (node (node (node (lf 1335443) (lf 116557561380948) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 126456051843126) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058123378647646346) (lf 1103503964831989786) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 974931)) (node (node (lf 7527046286980775231620) (lf 123155503644758) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 15034024032) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 134702523875376) (lf 52232775720983) (lf 52232775720983)) (lf 3293443)) (node (node (lf 1269787) (lf 126454307012636) (lf 1269787) (lf 1269787)) (node (lf 32438948806682) (lf 123159932829786) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332690018337) (lf 882782497342128140) (lf 53332690018337) (lf 53332690018337)) (lf 3244351)) (node (node (lf 3422904355) (lf 1117002670831239220) (lf 3422904355) (lf 3422904355)) (node (lf 112713432342723) (lf 1130485979237498892) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892553) (lf 1071957877524906022) (lf 1892553) (lf 1892553)) (lf 10470121500))) (node (node (node (lf 11074084997) (lf 1053965465221333003) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 1008908577555529786) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 134703730999328) (lf 1695823) (lf 1695823)) (lf 2056371)) (node (node (lf 1433735) (lf 7527046286976412385308) (lf 1433735) (lf 1433735)) (node (lf 3557179428) (lf 13690912844) (lf 3557179428) (lf 3557179428)) (node (lf 136904298930389) (lf 134704671424600) (lf 136904298930389) (lf 136904298930389)) (lf 3211535)) (node (node (lf 8043492070650799079562) (lf 100067101294636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732412989545260630046) (lf 136354475212896) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789635) (lf 1071957875780075532) (lf 15369789635) (lf 15369789635)) (lf 3195211)) (node (node (lf 15369281699) (lf 1116991671688151092) (lf 15369281699) (lf 15369281699)) (node (lf 8412670170696942895236) (lf 137998775795732) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 60480320782378) (lf 1071967774337515594) (lf 60480320782378) (lf 60480320782378)) (lf 819754097556504628))) (node (node (node (lf 145136138895364) (lf 16643981323) (lf 145136138895364) (lf 145136138895364)) (node (lf 7449468967) (lf 13423345728) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 1103503965503078436) (lf 16040845519) (lf 16040845519)) (lf 16712130743)) (node (node (lf 12013723795) (lf 8043618171436002656284) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 1117009263874195540) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232909905995) (lf 1130514570432561222) (lf 52232909905995) (lf 52232909905995)) (lf 3195163)) (node (node (lf 1286284) (lf 8265096202707324796972) (lf 1286284) (lf 1286284)) (node (lf 35738289045536) (lf 137997836255240) (lf 35738289045536) (lf 35738289045536)) (node (lf 61029808365639) (lf 828753600967917590) (lf 61029808365639) (lf 61029808365639)) (lf 3277151)) (node (node (lf 10846928735012479320070) (lf 128654940913716) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119310502125765) (lf 1130488178931875862) (lf 119310502125765) (lf 119310502125765)) (lf 15906676941) (lf 100064886964278)))) (node (node (node (node (lf 548899) (lf 125357748158475) (lf 548899) (lf 548899)) (node (lf 11879620745) (lf 9150539923744552026166) (lf 11879620745) (lf 11879620745)) (node (lf 99740291233317385788735498) (lf 1130494776270176282) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1080995317913796782)) (node (node (lf 95117487743109) (lf 13423018070) (lf 95117487743109) (lf 95117487743109)) (node (lf 16174686383) (lf 1053954476413370444) (lf 16174686383) (lf 16174686383)) (node (lf 46734814781461) (lf 16443179050) (lf 46734814781461) (lf 46734814781461)) (lf 17249018049)) (node (node (lf 819738705199775878) (lf 1116978477548617756) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416622745) (lf 1080987063388209238) (lf 12416622745) (lf 12416622745)) (node (lf 12913153249393756520526) (lf 972878683709308936) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3195179)) (node (node (lf 53330676293663) (lf 7822239241346715402292) (lf 53330676293663) (lf 53330676293663)) (node (lf 13624729795) (lf 1103490769484300296) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 828753601907441700) (lf 135805726941351) (lf 135805726941351)) (lf 119856968712203))) (node (node (node (lf 1089541) (lf 1117009263874179083) (lf 1089541) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 136351656640566) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5167996941) (lf 137999715434528) (lf 5167996941) (lf 5167996941)) (lf 679987)) (node (node (lf 647199) (lf 1026940572009267290) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 15302459492) (lf 3959873587) (lf 3959873587)) (node (lf 65427317907527) (lf 1130512369932877872) (lf 65427317907527) (lf 65427317907527)) (lf 3211529)) (node (node (lf 50031738707987) (lf 136349911810076) (lf 50031738707987) (lf 50031738707987)) (node (lf 137451504287898) (lf 126458467762266) (lf 137451504287898) (lf 137451504287898)) (node (lf 140752589668568) (lf 999876089398591500) (lf 140752589668568) (lf 140752589668568)) (lf 3178821)) (node (node (lf 1017911383462019235) (lf 8265060178308352278580) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 125908377182403) (lf 137998104789004) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876169) (lf 118759604551722) (lf 1876169) (lf 1876169)) (lf 918828887084204043))) (node (node (node (lf 13221798021) (lf 1080989262411497483) (lf 13221798021) (lf 13221798021)) (node (lf 129754184654988) (lf 119859250413626) (lf 129754184654988) (lf 129754184654988)) (node (lf 909391) (lf 138003608223776) (lf 909391) (lf 909391)) (lf 9224480056518695862450)) (node (node (lf 1695919) (lf 8633850931400998748188) (lf 1695919) (lf 1695919)) (node (lf 1098979476296319140) (lf 9150593979034708475980) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136903762026649) (lf 138004682702958) (lf 136903762026649) (lf 136903762026649)) (lf 3326223)) (node (node (lf 1286173) (lf 102266124582956) (lf 1286173) (lf 1286173)) (node (lf 105015911309487) (lf 131956697071716) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772442819) (lf 792718200033984532) (lf 15772442819) (lf 15772442819)) (lf 3211601)) (node (node (lf 12148121765) (lf 9150566944242804670516) (lf 12148121765) (lf 12148121765)) (node (lf 12027664488512300269574) (lf 134701314785300) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9224444023324234498250) (lf 7969885257028256448574) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 98961818288139))) (node (node (node (lf 13490069641) (lf 1053928084913078300) (lf 13490069641) (lf 13490069641)) (node (lf 16040468655) (lf 8412670166292385923136) (lf 16040468655) (lf 16040468655)) (node (lf 184724396556364) (lf 134701314818086) (lf 184724396556364) (lf 184724396556364)) (lf 991350)) (node (node (lf 29139004465171) (lf 105563585773596) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802505322647) (lf 8634085149367948017748) (lf 135802505322647) (lf 135802505322647)) (node (lf 51683154083914) (lf 1130534361910591562) (lf 51683154083914) (lf 51683154083914)) (lf 3326235)) (node (node (lf 4228128799) (lf 981879282807259180) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744817) (lf 1130488177992351752) (lf 141300197744817) (lf 141300197744817)) (node (lf 65428391780391) (lf 738675003700281370) (lf 65428391780391) (lf 65428391780391)) (lf 3211631)) (node (node (lf 88859811120685952352403462) (lf 7084387493895012302902) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125705) (lf 1103473178237517846) (lf 119310502125705) (lf 119310502125705)) (lf 1957999) (lf 918836587893719098)))) (node (node (node (node (lf 1335429) (lf 136352864723064) (lf 1335429) (lf 1335429)) (node (lf 1351817) (lf 12214517814) (lf 1351817) (lf 1351817)) (node (lf 129206375243971) (lf 134702523695130) (lf 129206375243971) (lf 129206375243971)) (lf 1974385)) (node (node (lf 112711552868493) (lf 131954818351216) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686381) (lf 1008922878186094676) (lf 16174686381) (lf 16174686381)) (node (lf 46734747664404) (lf 138001863180330) (lf 46734747664404) (lf 46734747664404)) (lf 1157561459784024256)) (node (node (lf 119307280507017) (lf 9150593952646429409308) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711688377) (lf 15301640278) (lf 16711688377) (lf 16711688377)) (node (lf 123160269373646) (lf 693631310173995020) (lf 123160269373646) (lf 123160269373646)) (lf 3178801)) (node (node (lf 10625756967207516225564) (lf 8265006135112823734324) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8338874188302428700867) (lf 1103500665089097736) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175128805) (lf 101166210170918) (lf 16175128805) (lf 16175128805)) (lf 128653062135914))) (node (node (node (lf 4630585349) (lf 136348502523990) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 105565599039546) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 134701985955872) (lf 112713566560397) (lf 112713566560397)) (lf 2007267)) (node (node (lf 1187975) (lf 15033630816) (lf 1187975) (lf 1187975)) (node (lf 12148170915) (lf 15705112682) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348821) (lf 1130534360165761072) (lf 53332287348821) (lf 53332287348821)) (lf 3326217)) (node (node (lf 85232590957989897410068490) (lf 810742496698466348) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244527) (lf 136354072559706) (lf 35738356244527) (lf 35738356244527)) (node (lf 17181712600) (lf 828747003226963980) (lf 17181712600) (lf 17181712600)) (lf 3342661)) (node (node (lf 55528357404677) (lf 954862082821095476) (lf 55528357404677) (lf 55528357404677)) (node (lf 117111478853765) (lf 1130500272888872972) (lf 117111478853765) (lf 117111478853765)) (node (lf 2040009) (lf 1071961172301299754) (lf 2040009) (lf 2040009)) (lf 1035922481624170540))) (node (node (node (lf 581639) (lf 1117019160485757030) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 8634112156672061128762) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 1130500274499485732) (lf 6375989319) (lf 6375989319)) (lf 2007221)) (node (node (lf 11879456905) (lf 7527082315773431414812) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 9150621000632472748108) (lf 1499191) (lf 1499191)) (node (lf 136903761928345) (lf 1130522266477199422) (lf 136903761928345) (lf 136903761928345)) (lf 3277077)) (node (node (lf 18143888187405) (lf 1026930677746794540) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144299327646) (lf 9150666050922397696102) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6778798116) (lf 12348293140) (lf 6778798116) (lf 6778798116)) (lf 3342673)) (node (node (lf 15369412773) (lf 8855446060660679245876) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821735768159698950) (lf 138000520839188) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1126030764498763978) (lf 8781650082664010203198) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 1026919677798285323))) (node (node (node (lf 221195) (lf 94568201240620) (lf 221195) (lf 221195)) (node (lf 1071961176731410598) (lf 8265123235300205346880) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1728595) (lf 134702523793446) (lf 1728595) (lf 1728595)) (lf 9445854497302812229816)) (node (node (lf 10182836931262867980292) (lf 1053952274437324828) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076626847213796245654) (lf 8634103163766457532500) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 6051162634893771505672) (lf 122610245001371) (lf 122610245001371)) (lf 3277089)) (node (node (lf 6375596059) (lf 8265123224305089069100) (lf 6375596059) (lf 6375596059)) (node (lf 140750441922736) (lf 1130493675550572552) (lf 140750441922736) (lf 140750441922736)) (node (lf 531485236082262054) (lf 855768595756744730) (lf 531485236082262054) (lf 531485236082262054)) (lf 3252619)) (node (node (lf 8486322024707295297670) (lf 900825490804703286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490495625) (lf 1130500273559961622) (lf 13490495625) (lf 13490495625)) (lf 62129856897103) (lf 12483387450))))))
set_option maxRecDepth 524288 in
private def p30440 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20460c4e5584f21a1c3428e791ca93a76631823d19313a463c086e29cf30d7c0b88191031a0624747808104d63a445fa8c15186e31c42318e791d3705645ea4e9186be3a3c1358081031a06440b88e9117fe32f42318e991d362e2a73cc05b1cf13a6e1078cb09d33016c01e8e9780d63a5605d8e439c861ad2748c35f1d1e06340c88171047a08447484e9389720442748c26b01023a4438f86a30d9a300c669805b08c602ea748c26b0c420a2a747c211193139963bd86f29c571a1c34280c11c6d0d7e344835f1c56095405e820119ad395e2b683de84031a141b982eb06b902f672b8e2b18ea324c0d3805d0402021405e86851d1e32fc13a8cad0102099c732836506c20b7c1b981ef0e1a1dfc71d86d101b2113c05d4e65995a099c040805d0d0a064467d8e3f01761b44354870d1ca20b7c732835c9d1f38ac1af868905020952726c26100ba1a1405d8e490da20d9c354835d0e1a0b7c0f74e2b84020d7c11d8685049a32b465f808104be39340b88191031a33ec6068e3f00b602ec36886a90e1a38ac6498e491ca20d9c16f835c9c5739340b8820106be32b4040824d197e097c0c88cfb1c7e0634606805b01761b34351871f04760a1c34283671c560d72726c20106be093434386851c9a09e472ac36506c20bac1c04e4d98b208041af824d197e3a3c5d48cad1926017412f808104761a1472a8e4d06ba0d9c39247cd8f9a1c22737c17b02153936100835f049a32fc65681ad04be0b7c7378e4c9d1f086c66b4e8b8f021c22730c6870d0a0d94730836084032f341af8e8b18b201f43448cad04b23a3c0c8818d031233ec6068c3302b6016c71f8e551cee02ec133820119253a3e1af8e8b04ea1a1473283609d1b1e0c3774e8b8d12095a05ec35f0d121a1406080c306c20a8412b835f0d0a03040618361054232fc1b38e39018a02f411d86870d061a0404f80db085a31641c08ba919ee395417580590106324c13087249d13119c2944e878f021d02742c45300be05fc05d86cd0da21a8c35487550e8a11dc28783d69d071bbc740c7830d9d0d7e1af8cd69cff1be40ce4e7781d2016c73b4e7d8d0a0d8406c8367089e39ee0cd80bb1c861be2739c6850d06054604381509c77193c322806300ca0bfc71d435f995a1a141af8cbf06e60d7416f82ed05d63034649805b035a099c10a822103de31d45d48709007a39c635186b500d50d7e656835f047a31d411f8bcd00a6021412f8e710d0a1a0c62c8e5504362ea47398157014e030471c815105be0bb41758c33181a324c0748e6b835a39aa739c0591caa097c0408e73032206340c48cfb181a30cc71f8e7981d202ec73bc6cd0d9e1b4435186a70d521be437786e5033a04ec287810c9ce71a141b2836105d60d9c7398c929ceb06247194e7186be32b434280c3019209e413a8c93197e08f411f8c75179a014c05381571ce20d741b38c591ce6086c5d44e739caa01740cd86fd0d521ae40384e71995a0d7c13a8cbf047a31d413c8c93035a097416f82ed181a086c5d48c591cdf01740f787090d461ad472a8e6b1cdb00140354e6b80ba042c734c1ef1ccf1b9c731c77b0e1d397e085806b11071b8c3e6c7810d691f2637d86ad8f061b6a1afc6831302395c65680810d0a1a043e487cd12ae26441188e5f06be0d9c73180d704ea32fc3568c5886bf1a141ae835f0d0a397c1b0827906ba193c32282ff061a220a72fc6830d0206440c6818919f6303461984f319ee385c72f8cf29cc7398c732c37319ad398e1b38cad0d0a255c340899104621f2472b8081197e398c0c88cfb1c7e3922731c6850d0e0d94730c30b0701397e25c897c9c0702247014e5d8d621c4272dc5450b95396638880bb0d621b52725c6850d06392a72bcc591cab05c4342868302e605d46198c0d1ca7021c72540b3816a02cc728c1ad03dd393e2948cfa9c9b0d7c6064e4b81da0552724c2871c8f02ec722c71f1c871e0436647258d061a04143871f0d461b3405d845108a638f2356c6850d060a1c38f87250d461ab436686ff017638fc67d85250a56067c0ab8e4102a230ca720c15917d938fe341868108be116c71eccf31c2e33da71dc685019a033c1b24e398d0a030406183649c6f0e041b04e35897a19d2719c6850d0638c604381549c5f11ac2944e2d8cc219da715c2eb19ad0d7e1768cd686bb0d7c069835c9c531a14340827d0c3a03541b04e278cc219d2710c65f1c413896140836a8cf3130c33c4e2389021272710c2bb05b1387e0c8836101ae149a18dc659057a0c6c16c4e1d890a13e270dc19906d90cd6342833485330aac14c80d88c4b18943484e198bde0f042224df3872e37ca70bc08908ca0e5c2184e158e12384e3c0871e866f1a1419b4e11818203142904e0f88d6063c290472d8f021cb2706c06707c9382e3bd86e68b07160c2c586569c130af416b4e078196034401a4e0580ce11941f24e0388ce10c2700c46f01b137fe228847a8ed71e043b54dfd8d021a145334dfb88ee37e63a08df78f021d526fac2770c3537ce0448465085137c65ce84f31749148e34e86908a3f148c06a851e9bdf079c0ea80349bdb102c27b4b17881613ea57cc0f5029d2bb65768af909822c5a576c4c3098a2bb26f5c6650cf137a6245848d0069379e33c8631059d37962878de3890a13da122c2850489) (ReplayFast.packedGroup 6 0x87461b4ed5835a017476a4e4d8d0a0c74186835c85c706b402e82650d0a1a0472680bb047a1b44354870d1ca20b7c171835d06220b3c4f74ef38ef2391c1af845d0106392c1328c3d1de6089c5c34ef382ea3a6410e8c5c9de305d40bd8c108ef3391c1af82891c962fec34486810b8e08745fa82550ef13bb6390828a9c8f39541448ebe977308f45dc4a659caa29946404e39807601aa532c35f1caa392c63c85c70d121a0410e825518b61de611e89908aef05d4113821d17063a6462d4571991615e467742898ef20634761835f1c96099472a86890d0e1a0c3408e791c7215c477582891916385c7668c8908c215dc2fc862b14c91b0e3c186c294cb1a143418b3d14d608bc09a86a79c8e0a2a2bbce4b06be18841af8e550d021a0c70b8c8908c23b3472582650d121a1c353828b0e3e1a8c2bb862b16711a9e11e8c5b043a3202144c35f1caa063476187790ae23bac71c8e790511180e11e8c6d043a3332144c35f035a017472582650d0a299430182350e2a1c5c35186a70e3e1c2c72882df06ba0d9c31082888c070d7c30185f91c961a2434386850d0618ac59e8a6b026a3932532c35f1c96099434486870d0a18ac22b862114ca08bc5354a65835a017434286830d022ce45328eed026a1a8c05d871f0da20a3c35483670e1a0d74777c2df1ca13bae3418681182e30b42bc8e17185115c671c818d1d8639e47258e5506be1a2434386810b8e15c460b8eeb047a305410e8eef0c562d92777c6870d020a141c08a8c9dd706b402e82651dab1a1411a87150e2e1a8c353871f0e16394416f835d06ce0a1a2b8c35f1c7206343bc8e550ae2171c76a8c8f1dbe32242ba856f0b8e3baa2bbc6cd0e2a08dc09a80ba8ae30d7c71c85c70ef215dc2b88eeb9dd613d431c83291bf93bb63668715017604d411c4eeb8d061a0459d4ed58d061a0476a4e39831a3b0c73c877906be392c1328e550d0a1a0c3408c79183201742bc8ca11c2e3b7c6518ca908ba05fc27980bb0d9a1b3c36886a30d4e1aa438f874f0e1a38e40f782df06ba0d9c1478ee98bf22cea71cc6810d0615e46508e17194611743448687002e105c2fc862b16792d8602980a68ef30634761835f1c96099472a86830d022d8470b8edf0ef231e46548c191946118c041805d031a3b7c654868502fe38e405d8e490da20d9c354835d0e1a0b7c0fa4e39831a3b7c65484f302fe020c02e80bb0476020c02e86850d9e1b4435386a90dde1d3c38681f503e20b7c00980171c720d9409d84110192055c219808f015a2ef2773c08100ba06b476382351dcb1c2c754c7830e2d1de61af8e551c962d840c686210ef12176754870c8ef33b7c76182651dca11742e386050ef21aa4386885d191e218e02e8ec690bb1a0c34088630b5621747738b3290c71a0c340886316723b9e76384f3182d3b960408edf0d021a0c70b8ec304ca30b46458cf500ba3b1c231817f1cb13b7e2358ec096bb1a0476f822f16b92d863448e550c8a19342ce835f1c961a1c315862116c13b8e0b9815b0176024c770c6cd0f021b02491c05501552386042804d014d235646a88e1037a248a76fc68514c53b7622e846119dd3b6e3a586b381761acc36b46b18e121c4435186b10d6a1d247504ed98d522cd636880ba94c3099434286831cf230646508b8708c2188459a8a61026a3b5e05d86cd0da21a8c35486b50e8a3a86750806e9da71dfc3a24ed18e221dc43a44b5b8d0a1a045ad8a61045e0a2a766c05d00be3222765c08104ca1a14341868108ae18845ad8b3514c208bc145871f0d461b3438480bb1d8e04d460b4ec7835a07c275fc6870d0a193c32282ff1d7b0e041ae43df871212e41ef4e4b86be3b1c72a8c7d04de392c0b8818d0312307403f8ebc9c973afc72a8c7d06be3b3464a8ed101ae3b4c7258eca9da706b4137805d0d061a047618c1d1da607c42bc8cb71c2e32e42e38ec1197a3b562798b3a9da73b0c60e8ec704de017438686a90da202ec0bf8ec119793b4672a8c7d06be3afc64a81ad010a3b34763826f00ba1a1434186810c9e1934322836106ca0c2c16f8e3b1c560bfc0f780d91d861c3460e86a90da202ec0bf8cbd08d6119c2ce8cb7197215e42e38a5f026a2cca767c57907b13b360408c949d973b1c1378ebd996208741138ebc9d9301747288c949c9702147254ebf86be3b1c72a8c7d04de01743428bbf00fa325475f8ecb1d9202ec1b280c91c9731040b98175183a392c5ff4ecb835a01f4137805d0d061a0436786d10d4e1aa438b870d03e215e465b8e171972171c11a824118be08746584ebf9caa31f464a81ad177e0d7c763826f00ba0b7c0f7870d0d521b4475f8ec980fa05c405d4ebf98fa32540d6826f00ba0b7c0f7870d0d521b445df807d1d8e3afc05d4ec78d061a0422e84611d8b32e470b8cb69d7f3afc7618c1d02e63102761c0871c953b0634185289d7f2ffc0ba8c409d7b317c5c58e9917fd3aee70b8cf09d731b940854e7581c603a473a8c189d6f30a470b8c2c9d6b01ac002810a851b0a3405d4eb381220a1c36187218f061c82758ceab01753a9e75380ba9d5f1dfc3724ead8972300a755c6e51d531dfc3684ea78da6382c0854e55840e3952146c6d5051a1c9e35887269d4b3a8c618818317dd3a8e0bd817f18153a8600483d89d3f171c6044e7980fe)) (q (ReplayFast.packedGroup 6 0x42c08780e30a1e054c0ab819c9e9305c406380590d061a14085819b01c63d227a3cf471d86062c6058f4d03123014136817100b23d3c05d86cd0f021ad471c8bce9e9f02045fd4f4d8d061a0422d845f1812385c6034f47831201641728f0d00d61ad43c086cd0dc63d1c7a5c26719393d260ab81529e8f06240c58ce102e20164341868117ca039408684b919b6385c66e808308b602ea7a2ccb305ca2ffa787c68504ea3c3a7a1cdfd14793a0600c80bb1d021a9238ec7710e393cfe79f8c329e83018c0c781149e7f0c9c656473b8efe1cea3a5c7350e951aa6340844f0d52324c79ec2771e7718a430c4ee19dc202ea79cc6cf01753a0e19380bb1d0604e26fbc0bb08fa37dc3664f37992a0c9c6594bc382ae056c4548bc29e6b2d6c0cd4f3380b23cca5eac03900762f545d688a917bd3cce048806d1e632ae43624f2f81d2042a796c4850a1e13e2795c08104653ca676181249e4f01640ba819b02163c9675786fc9e271dec38d453b897a14ea5b0c75f0e6a1b2a454c08501ba09345b046b38d661d7a43bc8a901fa21da776c7710d5d390e721806c9dcf1a141b9835c9c6f1b5405d4e1398463b0c60247c39d86308231ec2b105a10ba631e8f1305d238dc7618e131966301402d8c4702ea1f0c06980d50316338464e86810102097c7768ce30c32187430f856d0d4e3b9c22f8c850b32336a776c4631e4d1f0e7618e13180a311c0ba805b19661f0c34186810d0a05540188c9d1dda3c946718f27089e11742188cdc9e4f097c04080bb0d9e330c3c18717042208d40d68c849e4b311c60286870d023c1c237846d19c214f466d853109722c52791c5ab0c393bb66598c9d04be020434080d71e4609ec6428ee7035a15b411a86150e2e187c7764f2384fe3c761088cc29e37330c1138b929c53080c6614e139d861a1c7098e2906fe3c7a714c64f0c8a1a2418182fd0406095478e4e138c9e19143448f1d1bfa0c0c71482fc9bfb0d9c78d8dfc8e2b1c5470982869e3f1a043428f1e9e430ac41974e3785d23c4c343837f1c6d3c7e78d8a3c8f871a24340808504ae1f0a71bce3718213c4602e8e51183138de7898c1d05d2308c340836915190ba678982e91c6e3072714c20304a90ba6785864f0c8a3b0c788818905d238a417f4f138c7a3c4a78cc37318413c4e7898f0b0c9e1914340868513220a6c1ae8361031a088c10682fe9e2737f432786451e32308c78e829b1e36088c7894f1d8d02264278dc6811e360cf45464f1b8d0228c278cc2231d861a0478c829b13213c663408a8d0c9e191417e8dfd0d02330c19e8a308c7b18f46fe4f179986080c1048c67047a32ca788c6851e163c3e0c483648c7b18f419d8f11065e0adc60c8ec31e1d3c563108b649e27083417d4f119e223c4c10e8c209e27305411e8c1d04463082788c33b0d023c4419e8a8d1e261a1c111837e9e271a1c1be4f119d860cec787c64f0c8a1a0451882fd04220c0a31ec63d0c9e1a0419682b7056228c44f7830705b13b0e0c38ec29e1b00ec5f24f0b84fa3c2613a82888db71b6c3c186b69dfb0ac41964ebd9832171c6164e93890618e26f8cdf116ed38de77e82810d0e1a1475e8efd1d260a04144827d0c9e1914343868505fe063471b4f078d023bfa782c25f04c231e2749c2811c530a2434383811c5139d602d8ca9194239d40c18e929c531a141ae81fd1c511a8e22f845b0d453c0e342818d05da0d92780c0db11c13bf677e827d0d020ba406a8eff8c3a16ac30c42e98d0a0ba2146c6810c2e187430f844f05193bf614082889df731440ba8c089df30ac41674ef19de22fbc0b98bf29deb05c461e817302ea30647618bfa9de708d476ac0bb1d021c5a5dcc7810e292d7e5af8bb917793afe34186811946385c6504e7190ba3942725c77f0e192dfe0858bfa96bf090c11f8c5c96b71bf455cc77f0d71230602e8e388ef3171c64546a98d061a0422e84610d47322c70b8c888aef016c05d8eab02210b8e34184b90a52323a144c2e31caa1de4645835f1c960a2475f8c7901021a043418e17191211845fc82650aee30ea171c2891caa3afc10e82e285d30d84185836485c70174171877906be392c13286830d02089c1748e1718da2e740d3803d0d461aa414585f916b51aa602e87230d521ae403546a3847a328a174c22700ba0a241af8e4b04ca395434486870c9a19142ce88c10d4631ac5bf84610af218ac3108ab90d6216fc0fa8b5f05d219da5adc1f11ce21c22351c35f1c9a0b8c34486870d4617e431588c88d47392c0d38e550c8a19342ce805d06be09940f887090d461ad45ad8b991c8f00f40354b5d872211325adc35f08c21c24351871f0d620d7c72582650d121a1c315862116b62e1a460c05d04ca2fd45b98c07034e11842bc86b103e10b8e17187791caa0d7c34186810c9a19146518e170b3a230463c4a6581aa0d92460cc990d021a0c70b8e4d194215e446042e38ef20b8c6668e5505c60d7c7258c810c8a193434086831c2e16741328cc90af22d7477342e381021de4144835f1c96099472a86830d020b8c6458bf91876385c2bb846119110b8e725821d01021de4144835f04ca1a0c3408ed5047a2fd46368ef51c2e05d4635846105c51de61af8ef30b8e1de47238a6508ba020c725826505c605d476a823d1de93bde3408a8c9deb) (ReplayFast.packedGroup 6 0x64c0c8810f03e6035406986810512187430c8c8f0d0e161c2d4853d191214c425c8aa483e73d6c5e1819102e201640d0819b02ae07cc37186e70f021dec35a871f0da61c3c03580370006001c01c85ff0a6232f22ffc17101aa030406980c70d020984143828f017607c411d861f0bfe029c30c8bcc83e705c40cd81a10d0e1a140f982df06ba2f0c1c08191020e01645f58c3118c604340728bd097d706440b880e902b204345f58c638d06143c72688ba978707cc16f819102e23b9c6698bc318c61aa435c877f0dfa316e29881a09787041c610807f02e201645e18c991cee099c22a80ba8d5301647234193821e041c0b8805903261aa45278c5b184632cc0748f2f1e4e1b8c0ab815b0f022f1435a806d115200f46334c5b82e2064c7ab86a98326041c0878c1701d21aa479343e5864e0d220c9c105020e064c08783e5182e32143548c5a9d732ae43914c5b820e305c0b888f1064e31e2478c0e900fe316c09c43e582e2016434382e519860f940ab8eb903360dfc37e877f0d7201b401e821518cd0f9608382e5184601fc7b4810502e20304063805907ca00dc01c803d007e2f146338cd9014e02a4454823b087e3d1466e826108a23922087c105020e05c406080c700b21a141b3810f05be0d7447882e5184601fc75c8f6907ca00dc01c803d007e2f146338cd9015222a421f8f4519ba09842288f6b9d2a01c21f2c107184603a403f81050326035406680c700b21a0c343868100da1ad43c086a100320e0c218851f19ba14fc1c3838919b2336c1f783e49ed306b464e4eb982e2055c75c8f65833a3d6e37e8f498efe1ae46434eb9820e1a1416f835d020a064c3418bd8990f01640384c5b8d061bbc3c186fb033a2f66295851e91e30d9c342810f05be0d740838c85067a05ac0838c170d0a23c4354c15917b1043e083817100b2043c0f98c1700fe3cbc37186e70f021dec35a86d30d5202ec6438e4718b5321e02c806b00722eec4548f0518f91aa63518c8f032232141b486a918f9293e1308e5e821f043c0f9c05902e2293c79786e30f021ad4373877b0e1e05c406a80d300b21a0472f806b04ce09bc00381f30ada18746564a4f820e05c472f82671831043e083816d02ae04140b880d5018e01643418681182e01fc0748f2f0dc61b9c37287810ef61dfc35a86d30de204e409d810f191610b421f8c87036700fc036410f80fe05c4327864509e6323c0c88303190a37f419f840d0175041e0c5810f020e3d9464741079eb6062c0d9859918d6041a2ccc6870102020c61e8ebf097214f4298883a820f06cc0838f5b031606240b88059149e32742cc80bb0da20f6c3bf80051d71166661e80d501a61a1c3408271195a18742cc853d194214c425c8b18949f041c7ad818902e2016452780051e1a042c1348eb09d33016474b4e4384d2097c6594a4f83663d6c09782e9031606240b880d501a6016434386810d0a0f6c05d826904d608c46238ce30c3a166429e8cdb0e8314c425c8a4e87b7016472141b3820e3d6c0c5818902e201646708c571952020413481b301761b3436887810efe1be43728f4906d2334c1048cbc8367062c34186811ed233d470b845319e1041e7ad810f031606240b880d501a6033406380590d061a0416f81b3191e33846548cd3010209a41018c71007a06a474c806b0d6a1e043a086a11ed233d470b843119e200cc1c181ff003215b408383da9ed30354069868108b211746788cfb1ecf166430e41b3821e06cc7b2cc79021e3d8c3518189190a05c402c808104d23a5a7b1c03b17b11a8e34186810d4506ce0d98c6b88c63d3c71f41b398d600f40d98f618e821e047afc6b51ebb01640354e5784e232b2635c1b30e8a1dfc368818902e201647ae82031cae319c0408c6a9ebb06cc3a2877f0da206240b88c99040e0204633805918d709a405d43df86d20a3a0d9cf5b03660f7c10380d5018e0164341868118da385c2188c6b070612e41eb4e579932080c62e43df9eb601640c482df0366395c1ef8e8e9caf035406980cd018e1a0c3408cdd1c2e10c466d8033070612e472b81fe87bf02047ad81711eb906ce7ad812f05d206240b880830366171c64e82711932080c74c8c5c83670b7c7ad80591ebe06cc2b683df1ec21664635820319913d8663a820319ad06ce06a80d3019a1a040ff861d036631d27afc0831eb606240b880d501a61a047af861d010601642b683df0b32336c7ae8ca09ebf338c6568f5d84d23a627adc10f025e0ba40c581891d8605c402c8bf9180a302c7a68bfb010209a405d86d10efe1d147ad82df1eba30242e38f4f18193d7606a80d3019a031c02c86830d02385c2188c0700660e0c0ff856d07b13d6e761818b18163d340c48c05021e2fe45fd826917e605c402c808101761b4c3bd8731069a0da4601820917fd3d66298847c9e9f035406986811e8f162430e410f83160624761817100b23d1c0878c05181609b47a68f4f01761b443bf870d1ca22fea087cf4702e2043c7abc26d1cbd3ad67288c3c9cbf016437487710e2207bc00980071cbd1ba602c86bd0dd23ad242ec4631c7d07ae42e81f4821f3d1c76181890c9e19140f58303031601643418f0d188e338403586bb0ef6043c5104f558c5231627a9c68314413d466288e171899043e37f86e702e2031c02c86830d0a))) (q (q (ReplayFast.packedGroup 6 0x3b5a087c327147d041e0838105021e39546238c3d18220c9c08781050d121a146228203186e095411e8956869b12e42bb410f820a03540698681021e186472a834d06d23c721a6c10f020a035434080d30c323954343837f069a1ae45f581071cf205c402c8725020e39e40b880591c921a042fd8a8c8d730a1477b82850d0a28fc082822f1d1d0d36343810501aa1a04069810f0c3239541bf834d151e0da478b8c9c869b041406a868101a6043c30c8e5517d61a1c1bf8a8f06d2338c22b81071cf205c402c86a6821f04141a6810f1caa2fac35c48f19dba33cc22c8cf68d73187c35c88f08e47056c1b488f68d73016401e806b0d721dfc391828b07be08f464e48f1820a041c0b88c6b031e38a45fa8c67182a3a6c62e832711e138a6103810498e31b3405d4c6b98e2080c6694c05800e01ba4a8c369064e25421a6c10518d6187c08381051cf205c402c810f1caa2fac05d834d0d9a1e0438f83df1c512fae721826319390d3605d86a70d9a1e0438f83df193a08f4633410f9e9e0416083817101aa034c02c8681021e0d340c68c050c32187c7208105182e30ec6428c8f0d4601fc05d86cd0f021c7c5f583df18f92fae6318c04820b30140878059020a391462b8c63197a0da45f581ad1951391672080d501a61a04602861d0ada041c0b880591c8a3adc7abce7918323d460d68dfc9d6f1a0c340845b08be3ada722ce4101aa034c3408c050c3a15b40b880590d0601fc7228f4d1bfa116c22f8f509e9b06b461e4e4580fe041472080d50d02034c60286190c3e05c402c8c631eae3d3405d83691c8a0a3a7abc0d501a61a0430e845b08be3d4c1b48beb035a3afa7a9c587196d3d360838c051eae01fc2fb80d50d02034c30c8f531c8205c402c86b31e993d5e6318c1c9ea73d546204f4d81aa1a040698c050c323b9e30f8f589cef0c9c52941059c8203540698681180a18742b6834d031a043c082817100b2384c7b48ce100fe11546fe4e41869a0634720826d1e9539061a6818d190a09a463c4c05869a06346028e3f9c7e09bc1388c849c7f324c1368ce2980b0d340c6810f180a31646718cfb195a041c619807f02e2016471f80bb0d9e1e0c37780d5018e1a0c34083271c8204e409e801509e633dc70b842d19e610cc7424c05869a063408781070d061a046028c8f19c230c465483271cee11742308ebb9d7633d273bcca9035a041c618807f02e2035406380590d061a0405d86cf0da21e0c3bf87170e8a08e42e38cf51c2e10c467883831d9d3016231810702e2035406380590d061a0460282e91cf2306475e80bb0b8e385c21886d11dd630a41c1877f0e8a0f62602cc05187a118c0b8805900fe02ec368877f0e8a301473b86d30ef61dbc77384f319453b9e0b885310a3512ce25986389cef035406380590d061a042028431070631e47678ebe9cb315e47634c05818e03543418681069a0634231817100b201fc05d86d30ef61cc460284310706385c368877f0e8a396461d8ecf189939661a68681018e1a0c06a818d08c605c402c807f01761b4c3bd8731180a10b421986cd0f021d5472c4e638a62296272cc53108ed30160b886830d0239346028cdc9c9b1a0c3408685064e295c1a78a6709e613c42e28c8b05cf0b9c17086388dc7171c52a434d820a2fec082810f18163d345fc834d020e2fbc03f817101aa034c02c868104ce1b8c606861d1c8f15b46fece5903e11b8e0828bf904ce043c6058f4d020e2fbc34186810dc63024602c4f30e5f171c59d46e3820e2fbc03f817101aa031c02c86830d02385c2188c07070615e476d83d88bff1a0479d410f820a063c0c88c0517e6043c601836904462ffa087c105031e2fe41a6810717de01fc0c88c0504da05c406a80d300b21a0c340810f03e215b430e8c0d0af2301c70b8c0908ba02ec36787830e2e2fec19385c704710d360d68bfa821f063c082810717de2fe40c88c0504da05c4386877f0e5e2fec193834a820b05c402c810f0bfe0414371826d05ca0d3475a870d0efe30f439783e497872f0c0fa434d84da041c0b88f110e1a1dfc397834c8dc71b8c0878c4698c7035434080d31e752fae13080d501a61a0430e86190ada187c0f88bc39c2a0a3a371c10f18c6315c08285ff020e30443718bc301aa034c02c8681188a0dcc6208beb18b2187430c856d0c3e0a3c391877f0e1a3b1c61e4beb8bee0a22082c10f020e04146318beb1821318e0c88c4697d7043c0828c5706ce17fc3718f4b1ed203a403f817101aa034c02c86830d02115405d86cd0d9e1b443c087830efe1ad435286ef0e9e1c340f8856d0c3a338c2bc8cdb1c2e3374279813b02ae2fac62dc00900dd2fae06080c700b200642088037007210cc0548bc48dc717fc087868506ba0b7c3718bc384ce30f2371c05901d22f0c628845b00fe05c43714bc382e21a0c3408e17189a12e40888c3d0dce099c7318e50820b17fc0878105020e193c322833b05ca0c0c7a98dfd18220b941368bc297a306b4193823b04652f0e03f8bc3189a05c402c84530dc52f0e03f817100b21a0c3408e1718a21034371c0bb0da21dfc3868eb48bff043c61d41f38d061a147a9833d14ad064e3418a80821f043c0c981f30bfe1b8c16f8ee719011b8e087819303e606446478107182e05c402c8f2f0dc61e0437c8c5a8bff) (ReplayFast.packedGroup 6 0x21740bf807f00b232b463c8c9d04de0aac76c8ce88557008c6568c7904de3d6c05680890d061a0406b82aa99d31b94082868506ca0b7c73a8bfb1e0632622e2c50f14a10c9602c81b319d50b9e01182e71eb613c465686870d121a14192820d0c56171464a432590ba01fc0bf80591c8202ec368877f0e8a32b419281070adf15bc1c5c5750c710b9e01182e719590d3e2bc85fa85cf008c42e807f02fe0cec71f805901761b443bf87450c8a1a0434180ad1c2e19342ce84f10d0a3d6c63c857914c60c94083c05917920f741c58106815b008c279885d02fe01fc02c82e704ba02ec369877b0e62328c0568f0b19b902b62798cf70d0e1a243428327015a09cc67440ad89e602b467b42e789e6008c67b84f110ba05fc03f810500b21a14651826b01761b3c36886d30f061dfc3bd87170dca1c3439882e7069e33741b282df1cd50d3e193834e99d318ac65c85c58c4229aa1a7c6870d0a14f47318c5085cf09ac082868519160b9c66e836505be248a173cc8b035a09ac0bf807f064e08e41a785c505cd248e02c8e50815b05fc1358e4c80471a0c34080ad0046022470b8469085a10c4678843307060e44674803f12453c1e55c8718924701fc02c84531246097413e8ce102fa3a5a491c4530d02186430e861f0ada11e46fc8bc8804702b467a84f5004601fc02c84511246097413d827d191e338465481ad02fa02ec36786d10f061dfc38b870d047239442e482e69247248c7834e15851e38547284e2b88a201641c483d8979301641ec4923815a33d406580c508da33c45e48ce11952248c7158ea29d0b394438486b118d71e042b6871f18d6185a491c685020a0d841b280ad19ea0e24228802300fe01643408e8507b215b430b861f1246097c65e8ed786e6334a491c45101761b3436787810f061d5438b89229d0b0b7c67a845100fe01643a287470efe1dec36886e70176099c6478e6b85ea3cbc7b64bc9815a11b46788389018a032c228802300fe0164340817d195209a405d86cd0d9e1b443c087830efe1d5438b874507b215b430b861f124711e4219840b086a10dc11b8ce91796033e11d8922815b02b413e825d01ae032427986830d02033c7b38cdd055710b4218843307063dea067c0ad04f6097406b80c909e213cc0bf802300fe1a0c34080cf0556385c216843108660e0c5e4856d0c2a187c0bf807f00b2115471dc0bb0d9a1e04602c75508f12f260bf807f00b211547bd8f5119110aae02c8c8b08aa06b405d8dfd0d9e1b443c1877f0e2e1c3411c81ef0a920b9a067c0ad019e0aaa056c0ad1e0d2926082868506ca0b7c65c858904be39ac64548ff85320dcc71d40ad804602b4279846d08d233bc7bf8ed6815b3df46028269149213cc0bf802300fe01643408f6d01d2115405d86cd0d9e1b443c087830efe1ad43aa86ef0e2e1d143868139015a186430e861f0ada2f2467788f719160b940d681f6815b032c06288ff015a08ca602c4f30d061a0465182ab011211a4014843092a308fc4a84a4980c6008c15582691efa13cc0bf807f00b21a0422a80bb0d9a1b443c0877f0eaa1d143868a490c32187430f856d179233bc47b8ec719152f2622a805908fa143c1ee4a4980fe13cc0bf805908aa02ec36787830e2e1bbc36687810d6a032c06288ff046602b4736813891ff016460240ad82ae1a2411d88ff014e02b402a844491ff1a2434284491792023c52442ab89e63de475f4023826604dc15580231d0a09f447f8ce09d0b302c082868511fe33841b2836105be0d9c7938c5698d7187c1474023804601fc341868118d60224234842d086210cc1c18f8104ba09f47428f669f0331ac7bec4691e0d31ae01184f3055604dc09981050d0a3db466e827d06ca0d8416f83671e4e3142011c4f30d061a041938f7d004600a40688c6a85570aac47f8ce104fa38ae7818cd291ff0c9c65442ab8d0a018c7be88ff1ece09f408283611e0613cc3408f7f011211a406c8619055638aa47fc4f300c63df47c086830d023dfc0448469085a10c4219838311fe09747bd48ff8d121a042798f7f01121a0c234842d08620e4422683830866018c082861901b2187404e85a902663dec11888fe9eff337413e8f7e9f03018c08286830d121a04651808908d210b42188c9d072209f4781844d01b203747154f7f9e0633327bec3271eb60c9c7bcc4f3020a1a0c344868119460224234842d086210cc1c18391089a3de47bdc07f1d093de612e826301b2037464a4f77864e295a7bac68317f632a47b9c4b916251ae634286b89ee3080464c46d78dae02ea7b7c3270d021a142e38a669edb302c2798c089ed33da4134826b19b623dc6714f69993a328447b8e409e9f39047a74e3d8d061a0471e4f678d061a0466d8ce11c2e13cc66e4f5b9d7e13cc6544f4f993a09ac6714e29886238a41c88cd89e2f10cc2164ef7987a05645ed4edd886611da25bc0590219041e25b8638820b04141068106806f016401b806e9daf1a0c3428a5714a213cc74dc4b918113a3e1748ebd1865395e2e384169c8b0cf40cd4e4184d2395a714c6cd0f021ad46fbc059036531ae2188ca298bb14c46fb4c1597b211f2546c20119a5255e55c875891ef1a047b3472584d20c9c00a8017027e103c11c4107820e04141088cb08d7312e45284107820a3d3c08345fb80b2)) (q (ReplayFast.packedGroup 6 0x164340868504fa0d841b286190c3a0d9c16f861f0ada161c7a98bc31911008e0118683020a06bc2944e59825e1a140b98ef1188e33ce17a836499d31a0c3408c15811210c20d7c1af004611ac2378c1519b60a2408280d70d0a06bc011846b1ef230560d7802308de338c23386870d121a046798ce90c56305472a8cdd1966171c78a4c15804611bc343868919d218ac0d78ce319e609ac233846b089e01fc09780590c9a191434086850b3a39642e38c15017604d45334e5980b232e42b88eca982b1b443bf87450d9a1e043aa86831c5615e460a8c7c99d308340d7802319e6119c06b81050d0a39646748cdd06c20dcc6664ce9804611bc322846b0c9a16740d78ce301ae041434086850b8e297c2bc8ce89cb306bc011846f19c633cc1358467089e035c03f810500b21a1409a80bb0da21dfc3a2870d1db206b42bc8e2b03ee39ac66e4cf3804611bc0d78cf31cb2395464e4e59804611bc343868919e618ac0d78ce308d604bc32686450b3a2982723c26504de31f2530c05900d2325463c857914c133ce0d780d7020a1a1464e8cd786c20dcc64c4c5b85ca27ee2e389fa97b3019413980d8835f1a0c01181051d1206ba528c0890d061a042188391005210b4344827314a203620d7c023020a1a0c0d7844f0a5123de13d88f6947b0da451e42378d023cf2038c07116b606820d7ccd70046041434181af046e3dbc7314a6b8d022f62301c2730bfd13d602c8e46871711ac2378cf2835f335c11b8f6f035e17dc193820d14d632e20d8c05918b506be11b83d519ae09a403f817d00b202ec36787830e2e06bc64585711ea106be2fb864507aa19342ce832704d201fc340868509ea171c11c8a5f036206bc1c5423780461a04301823719ee11bc5ecc27b1e8d180e5ec8cd704d201fc0be805901761b3c3c18717064e39646458cb9035a180c1194bd999ae09a403f817d00b202ec36687810eaa008c08286830d02397c139823719ee11bc30c85250c3e14ac23e423799ae09a403f817d00b202ec36787830e2e1b343c087550d6a0c9c01181050d061a043428bd90866102c21b80370ff608dc294823b018a11bc0558bcc9cbf008c3408e5919ee11bc79e4e5999ae09a403f817d00b202ec36787830e2e1b343c08755064e008c082868317b2102c11c8529035a11bc6494bd98d062f6423b4cd78046335c34181051d11335e01181050bf6335c72c827102fa008c03f805901761b343c087551cbe1a0c1068c95182b188460a4ea1820a3b0272fce591cbe008a731ce2f19dd397e138807f02fa016405d86d10efe1d140828683194631e472f8e2f1941397e2bc8e2a9cb3008c2fd8cac99af3b7c4784c4d85ca397a546c26304da31f22fdc683020a041e2378528815b0b942bb40238d061a0401180ad020e385c67885fb0c0e338414b85c599f61714135846100fe01640d685791bf9181e03f817d064e33ec3038cbd14d71a1c34486850c4218ac53546078d021a0c70b8cfb19e21184135805901761b343c086b50da21dfc3a2820d19f633c42308059191e15e475045fb815a32a2278c57914bd041e0568cf5020e13c467045c5991e2a3472a44f1804602b414482ab820a1a1413a8ed706c10a5e0b98c56820f008c0568cfb1ede32a2056c2ab004602b4083829719c609ac42e817f00fe016405d86cd0da21b543c0877f0ee21d543a2877d09e239546598f670adf1884192860689e3008c42e807f02fe0aac0568107052e338c135805901761b443bf87450d9a1e043aa84f10d021a0c70b86870d0a299c626832581120164341868105ce17e419242e781120164341868105cd13c603f817f04d613c4099832904e6016405d86cd0f021be434086831c2e04142e2856f0bf50c9623e84790a1e10cc1eb8383085d0a5e0bf807f064e09a442e805901761b3436887810efe1d543a2820d052e1a043428a670d06385c044885d00b21a1c344862b14d617e43108cb705cf2f241ee83830a1e3b7421742978422335a083c023015a0aac083829701121a0c34080d708620e0c12e885d02fe01fc02c80bb0da21dfc3a28f090046338c02c8f671d9e321214bc6830d02385c19d832704fe1914326859d0d021a141738a6314ce17e414b8a6a820f0aac01183250d021a0c0568e17020e398c42e807f02fe338c135805901761b443bf870d1cb20a246424e638512336a083c02310ba01fc0bf82ab064a338c135805901761b343c087550c8a1a0434180ad1c2e19342ce86870d0a041c5318a670bf23dec626cc4d0a7a398a7bdc5791eb230ea083c07f02fe09ac02c80bb09e204cc19481071db13de666d836106e63322083c6cd0f021be408281070b8b17142988c4c9db304143428ce9990a33a41b041078da21dfc3a28579020d39ae16f83648b8b1a1466d836106ce067c6264325804602b4155817f00fe0c9c134832510ba016405d86cd0f021d542e24e4d8722294606e844c8b8b1a1434086450d06385c326859d14c62174340868514ce17e42e2847c864b324c0d682690d021a0c044885d00b202ec36686cf0f021e0c35a871704660b9c65f8325047e0e445e6843f085d0b9e1118cd68557041434282e705563d6c64e827906ca0d8416f82f506ce2fec61e80e909723c9c0998a5099d30dcc6404ce386be338a155c2e70d021a0c0568e170046) (ReplayFast.packedGroup 6 0x1a0c3408c0319c63a8430c88ff0546211c11787ba8b8b0d3c14b81050c061714535860719c23b7c66d46078046041434185290d061a043428cf1195233ec70b83270dc633d22e2c07f00b20d3c14b82730c063da405d80230d061a042e288270e5d180e1a78297004601fc08280591992180c7a780bb0d9e1e0c3a78607193a338c72b8a5119b9181e36787830e9e04143418529004601fc67d8ca90c0e395c67a46038c060a5a664c34f004601fc02c86830d0217147a780bb0d9e1e0c3a78827193a338c72b8cdd011238a2413c6d30ef61dbc0118e6c8bff10dc41345c5852e09cc2ff834f852e09cc0828685069e0cec1b282011cb20b7c17a85c5175e0d7c601c07f00b2326413580bb0da21dfc3728f2f18052ebe2368cc8961f3c940d045c5869e0a5c08282730d0a0d9417a836106ce0cec72c8201004601fc02c8683161e0d7c5d785c508ce3ab413580bb0d9a1b3c3c087830df21d3c28f852b1cae06846284e578712395a760c3d7002a0e240888c089d5b3dc414b45c58b8a32a25d7c0231d5a1a0c5894b0f869e0a5c100846f19a60d3c14b810504e61a141b282f508de0cec72c802300fe01643418681161e2ebc05d8ea104622cea750c6830d0a295a5d7c469069e0a5c08282730d0a0d9417a833b1cb20164368877f0dca2ebc60480e91cef12e40864baf8da21dfc3a286cf0f061d3c36687810d6a0d3c14b810504e61a141b282f506c20314065802300fe016434083891c560f5c208856d097210cc21b8617006e2ebc15180aa961f1a1c29e8683187a2fec29884b9161d1cbe64e8cdb19c6385c3978cdc9cdb1a0c3428a570a360c9c2988c3c97a32f4466d4e6182fa05fc670434f869e32646618cd7804617de34186851eed0d3e104829685571b443bf87450d9e1e0c3778e2b1792398466e4297820a0a5c22784531d8233aa14bc297069e041476082aa852f0a5c1a7868504ea04141b0837305563b7c66442ab99ae1a1c29e85f70555335e08282750d0a0d841b98c448bef008c3418531165d0a5e1a7810504ea1a141b08373052e05cc6224297852e0d3c1af868504ea04141b08373190204141a782750d0a0d9416f807f00b209bc2bc81eb83d602ea14bc34f08de0a5c236868504ea04141b083730bee332214bc17f052d17de1a7868504ea04141b08373190211bc1a7868504ea04141b083730bee334a392c2671ca117de1a7807f0bee099c3428275020a335a2fbc10504ea1a141b282df00b202ec36686d10f021dfc3aa87450e1a17dc5e4801703ed17de2fb82750d0215b430b8ee71ea90f8e3408628869f0f8c1a7844f1d410d3e1a78c8507c604143418529004601fc235846f08ce336c6718cdd0af20e2471587251cd71d0c67bc7830e9d0d3e1a7844f08a6115c22882371c790d3e1f181050d060d3c2944bd5811210b25e3c05919ed0d3e0be83e3004601fc02c846b08de119c71f80bb0d9e1e0c3a7834f1912322c64983891cd50d3e03f817d00b202ec36787830e9e1c5c36687810d6a11bc235846700460d3c6778bc7036210421a7c07f02fa016405d86cf0f061bbc36687810d6a008c1a783270ae339b409f434f80fe05f41a78cac87c7008c03f80590d061a042b883e319d62f546708cdb02fe385c66e82371c7e338c05d86cd0d9e1e043c186b50e9e06c43924ceb8d061a0422a84511d752f561f18571004608dc71f8bd500fe05f402c80bb0d06008c3428e771eee1a0c369877b0ede1b3c3c1874f02fa008c03f8ca90a362aac2968cea9dbb11d459e4ceb9d7e329420883ef086a327a672c05901761b343c086b500de001c6fe42a5854a03621f1c57100461a0c34083e319b6385c2368cdd19c61cbc64e47259cae32721f1c44f0ae2008c03f805902fa1c9471f80bb19ca1a0434180231cee33ac59d8aab07c62cdc2fc85bd167933ae36787830e9e1bbc0be844f018a032c011807f1c7a32b42088327086610d421b813d19d62f340ab8055015139de36687810d6a06c2672c02317ab1a0c3428bd194ae0c9c650472582fa113c03f846908da33bc644826d01761b3c3c186ef0e2e1d3c5e384110e4a32825e3c26d018a032c03f8433086a10dc6728bc700aa32845e880aa8ae3008c341864d0c8a0f545ea82370b3a15c46428ed919c515c65ea82371c7e114c03f805902fa15c405d4e6b9cae31e22b8c453046e1b443bf87450d9e1e0c3a786cd0f021d5435a80230d061a047358571011210b42188433070611e47748bc88ae3114c1ea802300fe06c45e485710af2105c6478c3b0bf23d62735c6870a7a008c341868519f6316465685311ced33de1ea83d707ba0e0c1c48ce90ae233da5eac3d500461a0c326864517aa3384642817f1cd6338c2ce8ed98af22cda735c0d708a601fc02c868108d2337473586291c5539ae3a2877f0da23d2c05d4bd588a60a0403f805902fa39ac71f80bb0d9a1e0435a812f00b201b40b5803d17a93b5e02c86cf0da21e0c3bf86ef0e8a39841eb4e6b82fa114c03f80591cd602ec767c2691d9709b463c4e6b88d2035c22986810d9e1b443c1877f0dde1d147308bc90c5315b431486169cc7034432786451cc6046c08a812105f5398e0be807f01c604fc09d83271ded39860be802300fe00541c4813f064e328a72fcce304fa04147304bc381763aac08641af820a)))) (q (q (q (ReplayFast.packedGroup 6 0x8c08280590d061a144238c2d19ea3b0c0aa8c0901c639da520c02308de209c234844f019604143418685108e30b467a8c8b10933b0c0aa8c0901c60d36172834c8b8b008c0828849183217140438e7314822f64526c0dd02dd29060118c191d862fec5ed803b05d20164234846f08da328c6548ca113f3103c036c4b900da0f5c74386b4909308dc011846908de11b463c8ca11946209c136844f04ee211e01182e908161de2413c181030a302c7618c308ef3020c02c86810e9e02ec2b686cd0c2e1e0430f8c048e9f01640418edb1c551b8e6428ce30d06193432286810b3a336c2bc8b328bf7016470a457186d228ea1a7c52919c1064e0f9819285571a0c3408eba84030c3417d40cf8ef2324a011c02308a6115c2288ceb0bf638f205ec32705ca27e201bc6830d023b12011c201019e0a2410086870d12033c3158023017a1eec0678f4f00fe0164011803704021a1c344862b017a0d3c0be80bb0d9e1e0c37786cd0f021ad409782aa869f1a0c3408ce319b632743108e17104d0aae79f8570819f00dc0828685019e09f41b282ab14d60bac5d742ab84020aac1a78f05035d0d3e082868504fa0d9416f807f00b211bc2368c8919e209840bf80bb1ce23282155ccb708da23dc0d788471929033e01b80230d061a140678a6b08da2f42067c037017a041434180cf069e00dc05e80cf004601fc02c86830d020aac66d8c851c2e098466e8c9d017606b436784f50f06187430a86ef0e9e0324061861f0d4e08ec11f823d178a319c02980ab014e10cc0ab8415045e04f2155c0230d061a147bb8037017a098c15580cf804601fc02c868101ae11bc2368e611912336c13680bb0d9a1b443c0877f0e3e1c34067856d0c2e187c14781f305be394465040cf991201647638ca0817b08040118a40806f080401186830c9a1914343868907aa033c31580371caa02f42ce87bb1db231f201bc037020a1a0c1a780cf1e9e008c10086870d1218ac520803700fe0164341868101761b3436787810f061d543a786e319c632743108e57109211e478b8cdc8dc7033c7a7807f00b202ec36787830dde1b343c086b50046080434386890c56290437183270ae11b8e34186e28f7718843dd40cf806e008c3418681019e09f430c861d0b522aaa067c03714d60414341834f040201fc02c80cf1c863daa067c201019e29345468261190929360678037055701fc02c80bb0da21dfc38686cf0f061bbc36687810e3e1ad4011868118f23274672806f0ada00140038615027e07bc30f833d051d033e1008c94806f080401186830d0e1a2434080cf006e39543158a41055605f47308ce3193a119c310882799ba171c59c42ab8046080406780371caa1a1c344862b14823d3c03f80590d0602ec36686cf0f021e0c35a86ef104e15c419382ab19c515c6011807f00b215c2520c6830d0a3cdc52b48278d0e1a243158683192a1b8e65682ab8c422cf201bc0cf01ae0414342846f006e39846798ea2806f11a423780cf01ae0804011810500b21a0c3408685006e0d841b2836705be0bac17a82ab0dc6097c3018b1104622932371c20100fe016405d86d10efe1d143728ec10c06334c4138e9a8c0732f425c8bfe85570f546548ca317f60e2473a84b90dd61d2c1eb403788d211bc06280d701960804011807f00b21a043718e4301761b3436782ab0f021e0c2b686b50eaa1bbc30b80370c3e11f423c84330c0633d46708437064e2f2c09e81570151180e01186830a5a335c66f8cdd086a180c66c46e388d211bc100802300fe01643418c9d195232546518263071202ec3678ed70f0612b43a78ca5082210d464f860387f62aaa067c20100461a1c34480cf0c561cbc301817d19c61eec31086e319651eee3418b3c8dc7016463e86e30af21ac2301c201019e0a24067860304021cbc01187bb0bee32123ddc07f00b202ec36787830dde1b343c086b5004604bc672806f0af200146718f3f027d1cbe71f8e470179180e100812f019e0f54322864d0b3a1a1c344862b14c232b2067c0d70402041402c86810d0a11bc06780b502fe39846478cbd06c20d941b382df1d0a32a2067c46f01ae080403f810500b21a14067836505be180c6478cbd04c202ec738872e8c07080430187bb12473c14423c26718f91eee301810501ae1a14067836505be0d841b38469040201fc02c80bb0da21dfc3a2870d0f76209c4918c8a904f01fc02c80bb0da21dfc3a286cf0f061d3c01183891c56105c2b6828d851a08bc75047bb81ae016465c838907ae32c425c8f0317fd180e34280d7020a033c1b08367040201fc301472f81ae1a14082836106ce180a371c10501ae1a141b282df1d9231f2301c0590d02325463c82610176339463586cc819f11bc06b802300fe1a0c3408685019e323c670826d19ca32a42b683270c2e16f452040cf819e180a303c5490b99033e23480c501ae032c100807f00b21a0472180bb0d9a0aac3c0856d0eaa185c30f847919ae10cc66e8cb3086e10d43538bc5019e3362301c4690402008c03f810500b2325464e826301761b3c76b8783097212b43778bfb052f398c6524201820a0a5c10085c5889e114c22b84511c7a23dc5288cee84030a5c1398105040205f472c434f8a523982100c5c51d5a0a5c08282730d0a0d9417a82df06c2080419d834f0046) (ReplayFast.packedGroup 6 0x1a140aa802500622a3417084ef07da10b40d6808100b215b427a8ec708b61c44605877105ca1ba2277cc4d180d0b866268bfa851b2a3401181050d0630b460b8529004630640d682e90b92020c60e80590d061a04342882718623adc6fe80bb09ea1b4430a877f0c3e1c343538e51045e19a41708a5709de18e20f9c0cf14d6033c0f98ec305c601b4546828d191610b66268c0885c7008c08286830a52209a146c38908b2020c54686830d0a021c082815501c63b0c02c80bb0d9a1b3c36887810f061dfc35a86a50dca1c34146842d17f20b8c086442d8d061a14043810502aa038c7618059035a006401d8bcf05ca3942146cbdb118231e20f9c0cf004630b4535806d0046307408286830a52008c60b8c19035a1164041826305d2016434186810d0a209c05d8dfd0d9a15b43c086150e3e1d5430f828b045e11e42058a56819f01b40118059089e11bc236882705ce033c6778be701061712067c06d0d0a035c0658683020a033c0aa802f1d8603440f9858905190b9e7218beb19290a36327864503fe084417e41f38d0a032c341810500da033c0aa80e31d86008c2378827089e01645468b33010202ec36687810d6a07cc64588c117d107ce1c4844f00da2a34011846f104e016434280d701961a0c08280cf02aa3b0c0718b33010202ec368877f0e8a193c322830305d2294452083d70ada07cc1468602819f008c237882708da113c06b80590d0230746168c311852098c041874f017615b436686170f02187c3aa8f59182101b601182e9020a016434186810d0a01b40678c231c26338c04381551e1a00c4173808104d6171c66e8431089e119c67081831d2d0b9e64e80cf80da041434186890d02033c1738273149a211c044842d086239345ec42e7819e008c08286830d021a1417386e70112385c2188c2900620552373c2e700da38fc06781050d06193c32288471d86293418185290d061a14043810502aa038c761802305d2016441388f114c23afc6458c09035a0b944fe810b045e1b9c4a7877b05261c3c51a85f903ed29863418685010e04140aa80e31d86008c1748059010611742e38c7916fe2fea478c023104e1a0c3428087020a05540718ec300b232b467d8b3901022174758438b8da602ea173c0cf020a1a0c294864500da19341ea859d1c7e033c011810500b21a0c340882705ce1014044843100620e0c7198c331dd611841ec88611db50b9e03683d511e2008c4138e3f019e0ba408280590d06193c322868514c2021c76181550606038c1c582e7010202ec368877f0e8a1b945e38b3909723a7a530c3d511e2008c6198c17185a15e43a74a4d8d061a14526484780463a3a238cbfb1e4e30f21c5c6450c9a0f542ce8849108d033e1068023019e0e2c413806d1c7e11c21c5c02305d204141c58edf08ce32842e38cee88e3113c065810500b21a0c340868514c23b0c0aa80e308e2101470b8ebf1912301c0408b7f85ca3a9a238c44f00460ba402c8b33010202ec368877f0dca2ce42e38c8b08e2302259cc059181a11c46494b33889e01646518c7917f6020c17280bb1d562dfa530c02305d21a0c3408c291866385c75e4a51889e01643a78ca317d227e604085c580763a5a067c06d0b8a0834056c68501961a0c082815501c63b0c01182e90c9e191418180ad08ce033c3bcc181181a3024192c5c717f5033e720844f00460ba402c83251092020405d86d10efe1b9406780590af23034238c2e502150c961ea86450c9a1674227874f19161de460440ad9d86193c322830307aa19342ce86850d02032c341810502aa39040718031089e008c1748059104e11c4217843305ce02b47ba808101761b343c0875508f211dc29883250bf23162192c683166d0b9e1ea86450c9a167467d8c8f181615e43bc40ad9c82008c174805905ce212404080bb0d9a1b443c0877f0eaa1d1423b83250a1e30340568c92909332b42bc8c7885cf0f54322864d0b3a390402c884701020b9a423cc7917f61de61728a2e8b8b08340118c3307aa0ba4341864d0c8a167460b85791d7a119c59b80231866305c2bc83d50c8a19342ce8271089e0164413847118622184173c0bb0d9a1b443c0877f0eaa1d14173406d80460414341868504ee171461180871ce6055401288470046384c7868059089e11a4237846d19ba338466d838900d917162e282368c531a0c3448087010a02245d984490bfe30b22e2c5c5004611bc413846d089e0164650808104d202ec36687810d6a29422e2c02308de11a42e286830c5230b467a8ec31ee63022314c629004611bc413844f01a2032c13b810500b21a0c34287791d86055401780e3109215b4715874f0e8e09a43bd8ca917f61b9c73b48498c9e19140ff820905f91de6011846f104e113c06280cb04ee1a0460c82690ef21d3c2198435086e15b46138bb30c2e015414f80aa8c53008c237882708d2113c06581050d061a143148c8b194630b467a826d01022122314c02308de209c2278ecf04ee1a04314874e8b8b09dc01181050d061a142e28c23010e39cc0aa8025108e008c7098f0d05d20164227846908de11b466e8ce113f2336a526c0871ce605540128847949a03622e2c237004611bc413846d08d2113c06585c504d2020413b805901761b3436887810efe1ad4372884714a3016471c8be6908f)) (q (ReplayFast.packedGroup 6 0x4161128b9281670b7c01181931be2088466684f319a501b6227846d1d9a02ec368877f0e1a01b47888c1680db113c2368ecd01761b443bf870d08de193c322806d05f639446428c8b191e13cc0c9406d889e11b476680bb0da21dfc38686cf0f061bbc237802300da0c9c059822103de2e0a059c013035a04fc64584f3191d01be343822306f901b60118221172500de369877b0ede1b3c3c186ef089e32746518c19194232a461e84f30a621464256829680471a14082803700de008c13c836106ca0d9c16f82f500da02cc77881af08ce2932059c06d004608ac01b406d806e008c082868504f20d9417583610d0e0e04036803700460414342827906ca0bd416f836106ce293415581af08de0d7a036c03700460414342827906ca0bd40378ea50366211a011c037020a1a0c3408685016602240118155006210c406b846706c20d941b382df035d008e0118c1900da008c60e8c17016600dc144806f016a00dc08286810d0a09f4234836106ca18641b382df0c3e17ea059c0b300da00dc118828885c71dec36f42ab80de008c1748ef50b8e3bea118c037020a1a0c342827d06c20d941b382df020e06be3418685010e04140aa80e31ce6055c761806f035e3c9c0c18c56835f2fcc0bc8c0a816701b40118c17183a008c616806f016a00dc08286810d0a211c60c827d06c20d941b382df0bf602cc30f87110c32185c3b8846d0ada1d247158c28815b11bc11b406f806e02b403781af045710b472a41af806e02b403781050d0a09e41b282f505be0d841b380890d0606bc7398155069e29340ab80e308d211c4135835e835f041401b81af00df02b404481050d061a04342806d00de0554018843101ae113c234872f055501be056806d006e008c60b8c1d04c201bc14440ad806e02b4082868504f20d9417a82eb06c21a1c17183810d061a141ed8087020a05540718e7302ae00dc1b282df06c20d9c01182e900d21a1c5268f2908e205bc135823104560d7c43d846f014a0a8c29e888b111e11d444643db8d0a00dc082836100460ba434088471832097c118822b183a0f6c30c88ff05461eca1edcc1117de1a1c342846f08da30c429e874118510b8e01b80ad020a1a1413c836505d60d8434382e307020d3e3418685010e04140aa80e31ce6055c01b827906ca0bd416f836106ce019402c8a4d08e2031422780811cfa02ec5e9803b07b50b8e01b80ad020a06be342827906ca0bac0118c20815b00dc08286830c9e191434280ad04ba0d841b2836705be06bc0438ec31ce6055417f815701c60dcc4918470835f1a1401b810504ba0d840118c1704c23c6460e40ad80da00dc14482e3089e1a0c34280ad010e04140aa80e31ce6055c01b8ec300da1a0413e861d06c20d941b382df08e206bc22c8a4918110b8e01b80ad1e160aae3418685010e04140aa80e31ce6055c761803700b20d841b2836705be11c404080bb0d9a1b443c0877f0df21b940cd810b17e502b603680370676008c6168c17015a117472f40ad804630b40418037020a016434280bb0da2211c60c877f04fa1c34777836480db00dc01181050c9e1914342827506c20d941b987c305fd00de011810500b21a0c340868500da00dc6118cb31c26021c0aa8031015a3374218842f089e11a42338433193a3d3c6718ce10102060c067c603017502b601180371c2601b478682e9010602b46428c9d05ce171c67180cf1d32060c67081b388de29aa067c44f08b223dc66d40ad804600dc70980ad02ea311a056c06d006e32cc341810517ca230435a87810d9a098404180590176113c22d834e806f01b401181050d06033c05682e7085a0b8c34086831c2e02242028023020a016434386890d0a06cc71e803718523afc0aa8081006210c4217844f08ce10cc05d862b05561b3431087bb0f022ca43aa850f08f506ce34086830112041402c8685036613bc7398155006210c4217844f08ce10cc27a856f0c0602ec0408bfb0b3232a2301c6cd0f021d542e4c62108f115be02c8cad13f22fb227ac15700460ba465e8bff0c062f7c64a86b9007602041178f3312fa02945df44ef8046041402c868317de39e4619846101761b3436886d50f021dfc3b887550e8a1df42778ce907060f5c25c8529186106ce01180591d8639e4619846101761b3436886d50f021dfc3b886b50eaa1d143be84ef19d20e440d98c2689df008c6198461183a1a1c34484670c5630c42b787ba885b11a453540ad8d06033c0118105015a0b8e7448826815b01b454686810d06033c70b8023015a30a46448ec309dd02b603680cf151a01bc34086830112041434282e302aa00c40568430864b12e450f42e3951a01bc202802300b230cc60b8eeb08c23d5a037c6810d06385c011810500b211a46748031072238cc6138c291cf200fc03786b50f021b3422980ba819f008c17480cf108e3b0c3bc80cf0d060414720805905c62fa4651803b01020f6c05d844f10ba14a467a42e3819e1a0c0828e4100b2020c17180bb089e116c22e8e4e85c7008c17480590d9a1e0435a82e30b8e38e45ed42e38d9a1e0435a80591c722fb2170c36903350a361928c0c83e732e464a85c7197d033e0678a6b019e0b8c06781050d0614a40368a8d00b207cc63c8f63191e02043518e9683e701b406781f3051a021c76181050d06) (ReplayFast.packedGroup 6 0x3b0c0d78a8d046e021c341868502aa038c1468c3b186e2f4c17281a7008e07bc00c8eed0e210a36739815703022a3476181af04fe0da473d427f835e31f45ef8c5f1e8a069c7348230846f3b0c5f98bff17ea05dc1b48e49047a2fea119c0230d0e2e4c5c5826306fe08ca056c68100be201460380ad051908ce0418ec300462e2c5b98b7b00b606041b48b6f01ca08cc0c58ba508b602ec36686d10f021dfc37c86e50342042c08682df0a1e064a119c0231d862dcc02d80830d0639cc0ab819b0dfe1dec36980bb089e116c2948ba48463039408540bd804602f4104820b171d07ce01883d08367011c00c410580462e3a05ec023020a00dc11280bc835f016c02e8bf8817b04bc1748ec300462e0c5ce8b7b16e609b40bb82e5017a2ea42e38b86817b020c02e802308a202ec368877f0e1a02f40fb81ad170d02f613b83e2806f008c01b80bd16ee083c610410f80660f4205ec0bd1e3a00da05ec687017a0dfc34281af197231446518369021d06be01b80bd0d0e0dfc1098023171606bc0d98230817b00dc0118233006e008c0f980bd006e082c0118ba91ede2e1a05ec03704e61a0405e846f1e7502f601b8023017a08ce1058b9283e7082c5ce40bd806e082c19240b39daa08e2056c46d11ed00de01b8c210046089c5bb4037806e008c78d4037815a00dc546864f0c8a1a1c1bf82330166322c65c8c5100ba0da411b8cf5031e0c0c1558c08816708cc01b80ad0166063c327864506061a1c1bf8a8d0d021a140f9827f187630f462c8bf305ca02f213fc19302fa01fc1b48f1f081a0a3402d80bb0da61dec398827f0b8e31e4155c2e5140509fe0be8c93195a0b941f241f38d021a140f98f371e8508ce01b8233069d08de628817d00fe1a0c342885d01762a0451f86cd02661e0437c8531033d07c602e81f084671a1c01b837f015a2a340be807f0d1209fc1ed80b30462018411b808501b60364235862b1d9a0d3419382ab0d9e1e0c38b8233035a3dbc6494233846608e411e85c7043e31d21a6ccad187a0da43108a8e846f00dc056868706fe0f6c344868504ae05b411b835f006e02b4343837f07b605b411b81ad00ba2a340be807f069a1e0c36782aa869b0c9c03f87171ede08cc11f8bcc846f30f43918bbc8463008c340868517522e1c5bd85c7064e28f2059c0370d0e0dfc118834d035e2a3411b80b287b71a0434281f31e6e299a056c0ad01aa1a040698efe86bf30ec4a88bba84631a1c01b837f046102b601b80ad069f328c1938cb90d0e0dfc62883690d0a28fa1a6c6890d0a095c0b6834d064e0d3c1af84f318ae25445e5435f8d061a1451d895306d208fc5db434f8d061a146208bbf197a056c27988ee869b1a0c64a8bbd187a32a40ad836909e623ca0d7c0230d061a145c38b8b16f637c4193857081670c9c0598c8e815b02b463c8327006e31f434186870d0a0dfc61d8369147613cc0838c8e815b00dc0568a8d0d061a1c1bf81af020e08de02e817d00fe08c419381ad05561b3c3c18717046608ec11b42ab88a202ea11bc0db02d62382118c6870a7a1a0c64a8c3d19520da4279853114fd06be343803706fe1a0c344844902da041c34482570d061a1c342853d035e0c9c11b84f311de291c5298a3b12a6023c0cc8bb6835f1a1c29e8c95177a30f4654843706d214c453840ad80462e1c1938683020e08c201bc037015a318c74740ad835e02b40118b9d04423332056c64f0c8a0d3418182ab01590d3601b818f044a0c960118df10bee2e1a155cc63006d0a5e02e82e503d50a2626d853e846f1a145e58c5702b610dc47642318d0e14f401186830d0a37c45d28b7b0a62294a0d7c023020902b611280ac817b0c9c4fd40ad80462e1c19380bc80df12146f6406d9dc2025201bc64d0c8a1a04342803700da3a3c0be8e6119ba321464e8ce31dbe171c2ce8cdb0dc615e409a8a5e80db01b461180ad104d01b60568e60806f008c01b806d1d1e01bc082864f0c8a0c0c3428327035e322c60482e513f906be327864506060c9c11280bd80461a043428b8316e6316c5d4406f80da3a3c3278645006e0c0c3418c9d18f22fec172806f07aa38bc3418f5b144101be3268645194216744248a2e80db193c32280370606008c344827700da0ba46118c2d16ee305c5f7806101be0b94037846d01b202140d7862880df305c5f782e5015a30a41928c3080db00dc037806d00ce0f542368edf04ee193c32283030d061a2405e80df01b20214224823119ba3d9c2ff8bc484631a0c3408685064e1fa43fc87fb0fee3db420582e5191501b60368e79015a02f41188221198508c60568237064e113c7668ea11eda08c40748c8b19de0d3467a4231889e13cc7b68c8f01d22dfa05ec64f0c8a0c0c01186830d0a2e0c5b98b931be202f2037c2770c9e191418180230d061a243408b87193a328c63c8bfb00c2037c172806f08da036404287f50fe206be224840b0fd501be5fd8683015a328465484b909e6286a01bc06f006e06bc747422b852a03620d7c22500461a0c32686450d021a145c18b93173a2ea419385c714aa37c476f859d09e22e6201bc23700da00da059c4f31d4101be0118b8704423262036c06d04d2099c642406d9d96327201bc46d1d9a11bc2278e79004602ec01b806f00da02cc5bb8221184102ce23780230166))) (q (q (ReplayFast.packedGroup 6 0xd44599c2c306652be613a8364951f11bc6fa4a8d890212fc24e4a818a8618e253fc5430abd29c614d838094d70c6416c4a6786260b62530c6970d21297e244842c94af17843484a5588de186a529c6830d2129463498690949f01f404083d3837a09221e4c3c900420f4a526c055087e0e441e54a498ca611c2523c489094d29061d0843c947f0af419b4a3d8912103251dc2bd05b5280e052816e93fb0c4c16e49fb878210324fcc4c50ce927de0ef82dc92a71a6434849518d3214fa491c3c108e123fe260849c91ef15341f448f388420f9a478c14709dd23be34d82a9070123b634d869091c31274317867491830e842ae488f8aa2153c01a42a585260a92446c285048d222e07e816490f7130433a485d863a0e02424c6630ce9211e32e8690904f020c04087f8900b01fc03e87fb8332058a3fcc5450ba11fde24184fa8fd301743a48ed31cba2cd400781f08f87020c22e85f68f770e3c1f78e0c8f670154054478397aa2d7460a43498d861d0a048c15f012102f613183691c6e02f41a44781807e1dfe7b083d88efb0134054477b830e03b40a6472181221c840ce477986d205dc035477583020b94085470f8bc61c3a2cac18d02290aae2ac82aa8b1f163c2ca86568ee713b4294477187360e6432b476f810209a474140b3810209a419380b284670b941198e6703dd02ee05d8dc48ed3089468a47678a1e06723b2c1a70d521f340f7475f85760b5a3a9c4550bed1d3e031818d01b11d3601c843b0e8b3d7479880928e3b1794255435b84ce06b4040805d166a38dc725871d06b51d061358b3486c30d8439fc3630e730b0c19b435586aa036239ac1910e291cce30d86190e63154c255472f8a6611da395c38507ad183630680d88e4b15b40334723833a024c390c6c30df51c6623786e28e2f11ac0d9471584fa3802388c46b069d1c3e2a684aa8e1b17ec36247098bc212aa383cc8712ae11da382c5331ec91c0e5ad819c8dff0e3c2358e0c8de710ec04946ef87960f3c2f784488ddb14cc0ce46e985620caa128c2510d211b9e2fb8e7e8dcb126408046e384fa186a36fc38f03650d6e0f7823905be0c8c1ad43218cbe196419046dd870a0f6236ac5e704a91b4e13e83608da31d5423b46cf8bca1a42366cab91eb90ba6040823d03520ba235ccf071eb91ac61ca83930cad1abe13e83628d4b0abc16745ff838617fc38c43018086090c35242f985f2192c18046ab9da20f62038c05900e10ba612f82e88d4b01f475946a380ba37f20f5c05d03d51a8602f86b08d0f11547ac45998a1a16621efc26307bd19fe0418e568c9b01f4799423182ea08c225bc175096d19160ba8a4e8c53114c5e4413980fe04e20f7c05d03dd025603e8094846b020411a413b80fe04ea09fc07f027d0f6602f83d8812301f404844138106104a1ebc05f07ad0f7602f83dc827b01fc09e41f780ba07da0fac05d03e9044602d8110821b016c086410b80b6042a208c083082110560418414812701f40494239810208e220bc083082d180e3bf87648bff1dfc38245fb8efe1b722fbc78118e1140e3c085028bbf1e043ba45dd8f021d322edc7350ee5176639a87688baf1cd43af45718e6a1cfa2b7c7710ef915ae3b8870685731dec15c45198ef61d9a285c77b0dfd14163c185048a131e0c39c45078f061c0a15cc72b0571006635580188a0b1a9400c45038d420062035c05900d513d602e872489e303a402d8e6e85cf05cc1734429811210a2057c085015d02ae04280aa85b7197c16d442b811210aa217c089085d07fe34085d880cb01940ff44a78cba129a277c6830a0912ae34085dc89531a0c28344a58d0614221f3c6830a05019e03383e68237018c08d407b80c201ea054c0850151029e04280a6822b018c08a44718cb615aa218c65d095510b632e84a4881b197425443ed8d02176a1f5c6810bbd0fa634085d685b3197c16c42dd8cbe0b7216bc65f05ad0f9632c867e86731a1419c43338d0a0cca1f1c08715f1053e043814e829b021c0a64153810e054a1edc6830a150d7e03383e8869f019c1f5434d8cbe3822192c3971c09008e0118ba08607008c5c342fd80462e4a174c715046901ae79a806a85cf01fc0738159027101c629980708557155c01a411780c6045a08cc06302310a361318369050d09fe3908716846f17cc222423382fa01741728f2e820b01fc08241b380ce0fb2082c13f020a08e20d7c0c50a4d064e2f38256820b3c4c37940bd8ee21cca05dcda905ca35c2056c7350ea501b63c086ec806f02ec66680bb198600dc05e80bb020a020c097864f0c8a3b0c17e82e90d0e0dec0c9840d00da081417380ad05ce32c4622818100b60da474e8e48815b020c7618bf317fe08dc1b480ac80db00dc05d80bd020a087c036415580fa090c0218090817700dc05e80bb00462e741078c8b043631b40d38cdd151a3b0c604805b05ca07bc38487810e3e193c3228303197204bc17486870d0a0dfc628836913ee0a1c1178ca28177089c119406d8d0e0dfc76181af0c9e19141818233010604bc1748a8d03261034207840b046e0554060806d187630dc1728f4d1d6a1c443b886af17a603940d9406d83022a3476181af00da09fc1b480bb1c921b3411d878111c21be40ab819a80db01b41b48b5f1c9101b65df8c5f192a0904021806c82ab) (ReplayFast.packedGroup 6 0xf4c2f082470bc6215c3e885e70f8a06f412447bd80a607a2124c07d010209243e247bb97aa10ac244839108191ee62bc86a08f6f051c3ccc4ef0b9f195419b43d3848e1f4403e80810f3221942e785e907a621523ccc7d1048e1e6404180810b5621842a485d08f331edc3cc84330bea020c04085d10a921f523cec46b0f751e662f885ed104e215a2e7c8650bda1f02123c7d10b9e091c3db868d08ea1ef43ce853e8b9f1a343e887b70bc601f4041843d048e11d43de87d70bce14fc3cc85cf10661ee441b87df837a1fca3ebc7b7048e11d43de868d0fae14fa3cec2470f391e661d387988f3b207426d879c8f33205c26d87988fbb0e9c21e47d7897a13342678821109220423dec07d0102213c2f385e30f7a0f4c42647d3828e31e2123c247104e1f2c2f8885a8b9f13642678817074e2032123c0830102173c03e80810c42091a3dbc7b70bde20aa3dbc85b149e1edc2f385f30fa51ede3db85e50fad1f6616182fa8faf209c3e047d3904e20a23e8c7d30fa11f562d288608fa716dc3ef87d719161f8c041807d0fc21f4c23a87dd087a0e841d38a5f0fa91f5e3ec807f010613ec24287d68fc317bc2f287e094bf133452f4c8b8bc217a43f0c7e1104e1f7a081c499020532264418f5c8ef300ec3bc477f825a0462350c77f0d4132161d38ba0960b2aec2fc8abe95bf2c141d38ade8c9b00e4326471580c2036c38a4c7d8a6611f2468c1a704da07ba3bec0db0ef9233e46788d3074e234263cc48909dd31d634d862a98e30e1c21a841098db0cdc1b240678b0e019a60bc467182d0fa62f28557083e0fa2613c699184d185e01d8f5c8c2b185406b861698d701441ff807a98cf0abc31c4beb8af22faa631c6950d211c8e020872298bf1c2c0f74c5b89fe053a62cc1830972043262bca470795314625e867a988f087416d4c4589260f2a620c181183130f60af809292a717ac4a9472382be1c8a386c0410e1930ee328840c986f1a3429e464585ca1912619c243012907ae16f81ea98631a6429e46b38d6611ea616c1a703dd30a60de82d490c7099c4314c278bda1a42354c7030d51308e31882d0984316941e74c1d80fe3b8a60cc26d18991c360af870c982f13fc2924c11834e2fe2606c38908212ece0bd8bb29817120c24d4c09837a158a386c0930e1a04025c1cb831eb91dfe00b80070efd301e157879e86930d240494c058be21a423c0c3850f01300e75c828a819b03440668526822307dc733811083c717c40f18a4994920b5a5ffc6bb0e8e06c41eb4bf984c21a8a350c6a103e12fd63288655036d2fce0c3811f02292fbe0d38beb84de07c25f2c4770d9b1b343ac4bd3809a036c03d475188a210d420883a90e761d42033c46d00cd2f1e21f8bbd872210a241cc4f3027d1e4e27f8df28f1b06b435147858f0a1e4c07e878c89f304cc27c482f8d0a1a423ffc43109160f323fac5450ab90c261848e208fe7157c3f8c62d0ced1fbe2a1855c8fdb0b0416d45cb8bf215242e547eb8be6029412b41f3803a07ca398c0890e611ec614086228f4b367c6d485c71b5d094e3c480850536075c129478b83ae0b723c4c7ff0f161e24438479f8cd2152431c47898d2e1e2406480c706ca0df23c5c78917d61e2c3cf8bc90f361e943f987b10fda1fbc3dac66310f51ec634e865d17ca1fc40998085010e360c69f822f011e1fd436787ea8f5f0e9c2ae479f810a021c0b687af0f3e1ec43f68be50fe204cc79687ee8f631e7c3d88deb098620ba3d8cbe50cca1ec409987b48f632f9433287b10f6b19e441c47b19e5a210a3d0c4ab07d6178430d479f898a37ac26286750cc61fba3c7cd5f1ab2056c695478b8f621e245e3878b0cca19d425e812b00f21ed23c4c31f0f421e243c7879f063a1e2a3cfc29b010a1e7c12947cf899a10b23cfc1b9062219dc3328ef90f9d1e6e33286768f230abc16847898f121e3e18e87908f132f2418e8789063a006c188823b01120214016808717a608bc5de8bef17e61e7c3c7870f03d21e6c0de8d3a977b2f4c06480c7010a0c9c1b28bbc8813101c2048e8097e708fc120815f1af608546bb4bef810a021c68f823f0482355c10a8d5297db0224042844897a72f4c5f6815b02ba35725f6cbd3010a349c0ac8d4297d70324063808906ca00da5f4c4c511c12f9e20585ca97cb02240438bd897bf03f41684bdb83723be25ecc48909491e8618e87a08b03160432b432f845e0cba5e9c085010e34f46bc815f1aa90cb615b832c97a315142af4bcf810a021c5dfcbbf177b2ef46b0815d1a8d2efe5df8d7e979b197c348432d82660cb25e5c2b705a12f26042808702d92f1e01580c702352f162628dea97871314241849c977f356c0af8d40977b05640ad8d2c97770154055432b845e0caa5dbc57907b92ece0748b7e975f020c22d85f6958f126421a8ac68a3b14b428e4ba9975214b42998d94975337842988d92974b11b41a7404f809e01ea5d0c5450ac12e76142836a97333d841eb4b93847a3caa5c7c039086e024a5c5c6cd0d891b9602486e48db7126436d8f5c970f03940748d1e8db71b6c0804b838a0a1ada5bfc05b17852dee0d482411e552dde2aa86710cad2dce15085f3013e095a13fc25f050e09fc7954b6f84be06a411e823496bf18841474b5d830e03b408d424f849e2d6e06e80aa9673)) (q (ReplayFast.packedGroup 6 0x18ce2b08633122a126a3d7c5b303b61edc0b087af080a24240b3892a8f5f234c46787f48b6306f435244a1837a30a433d84991741059e1d387f9087a090464241618b66076c0b08167080a128407e8405090216c404787dd0bff2d442dc8ab28b6316ec571448192ce26241d3849f090225e2250c67301fa055c25085b1011e10f41d388368b6330a456d44a181fa259c4c483a7094213044bc4167880a1cfc2d889aa82c316cc2ff81db10621ebc07e8161120e023c527888b02ce04bc277853d08fe127429985bb1685058607e86990d361a4c3cc812f1116023c53a816115ad20c63d78405106203f4483808f087a0e9c29e8bb71689241e6148adc90631a643cc812f1116023c07e8bb705aa06f456947af931a293c4b545ff8b6617fc41885450f5e26f2418c9e70b7226a2046c08d0ff117fe2028831064627a44de808d874e396c135843d190a023c04681a90bfe2dea42dc2c306a20ce23ecc6710fb11cfe4a289e513720e9c047843c8547014c05441db8b761edc0ed89110e7e1edc0ed82a3138a29f4618885b055a0b3c0dc825505020dc40cc8afc90b7215c57e480b8f22288a29dc53b0cf5076e618873f0f6e0a8c0ed880a85471a6c15188e904aa095c02980a90186216a0edc29f03b5215e0cc8337066604bc19d87fb06de022c140825690171cfc3db840510ae202c5a0891d15aa27741d3863781fa18da405c80b1686246456b480b920e202c33d4907920e03f416a82d103720ab412c8337011604bc445490793b624644db48578e7e1edc4838c7116a227b4571893101fa0e9c42b84a0920f1cfc3db840518e226ec4948919120d26ee4dd8a87123229d24ddc199137603f40b08167025e022c19a82570676272a4ddc9e7137624661d3843d12322e82527c5450f5d272e140836e923306e4045825891ff321414f81b904a923de0dc82ce91db1a6441748e988d218aa43dc1b90ac518de31b849e906f2d4458d8c33124920d61d3849a90631fe42e889cb0c5a21ea401c39708ca10aa39fc7b700c316cc03041db83b60952149c391106d09460a7873e80c330c4030840504a20a4c57e47a7890a18e2149cc3d15e50946128806101aa30541c8868514a2101414987a711fe1a1452887a9089a20cc045880303120cdc1568a5f0a8a20c42418de50c72287c5954831944237ac59f48038f520cd4097880311fd202e2608912900720cc44587f711d237ac48c47a78f4e1ea6161835906651e9e3428a51149d0a4e03084050f4d09463428a5100c209443d48335066e0b0c1b1829304aa06e44018b0917a22c0a401c8f717a2297a3d4c68514a20184128814f05960ccc19d84050f4e2c8c14f8255037216f45e88ab68f4f2ea44f142518d0a1a6c151825504ae305c1288c150c8600c43c2c337054b0ccc0dac189029d0186044841d08321e640a58149036a196c4178699054a16c440a880b0cb6022420e84190f32052c0a482a50b6220bc34c868514a21e142708060854b0a9465c81d304a906d63cc8149029604bc20c841d011223b461887a9036a20c465b41b5811220d40da88030f4e32f466441b581120a9465c8255036a06e4199833b17a2242c70d8a76906b20d465b47a98f3230c40978cbf1992022c21f87a91066330a664c29f04ad330e3428a5100c216f42704cbf811210643cc81490296107465b4cbd81161fea65cc2a5006a028c12b4cb7854a095412b80a3039600d2476c4190d0a23b4321833306a6216e791885a965b16742e04b11965a130c5884a1f8cca287a659c3a1081932c65a28b1f1bca2cc2656c14f01aa3052652c3c3081932862618dea978b2cec2028bc4993f16ec5ac42d39c4e27aa068c2af05a500a601480d098c719646314c9d8d3214da64cc12f0fed32565288b6699270e843fa40d181a23052647c1331e41322e07e863c98f3061c076814e922b130448a4c71898a19ea611cc230ced316e6f28b28978b2d246f28b24926724cc5848bc5164921e607e887898a70a7c31548ff91fe2bf254ec4c3153930f66f28af091ff2cbc5a78b1911fe24825d4c9d91bca2742591cb231676120c5d448ff890623fa619c48111fd294632c8a50982f11a463a477f8efe04aa530c65914c12fce331867897d319d433189d0978b03f45464bb781fa2fa21ddc3bb08e123fe07e88fe97532ea407e893297532c9447f8b6696472bdc4868e1b14f12a9e07e879094bf2d645a28bc51459293e58488f796ce2d245e28a30878b0f14432c1e508e1218649a80fd1615216e1518c7490af12fc591483f81fa0b5241bc1db08e11e1626284bf107d018e31985d080c3018c03081270f0a20da0b0c19902c1215626284bf154d213e25f8896909b22ac3edc4c311491ea63ed87a9111620c2413c827107314b42998c54906f358c2988d6c8c6f18dc1684833897a14b42998ba909323592414cdeb1339209e629853119f1208626289f4903b063c08d476f82fa1dba059c17d0165040e02481028ea30e1c3a8451d88aa1472119c26d04651c560428714902f010c619481182fe20e2406c461176d024602080908cff116433f47f388a231c23f1c18b182d1f860c58c5a8faf010461e47d581da2fca3e8c1910d5d1f1618889f68463016c11847c18d061a140a980310d02054406a8c15031200da1e9c2bd066509262f188f6848f) (q (ReplayFast.packedGroup 6 0x64319836f0a26195423f8405093a13ec59f45138b662d642a28995053306f428941b5803218cc1b78609053206d42d3840c8eef37ac516463386de18cc37ac019085f10bc1c8839d081918ce319801906de151437a873f9182103237ac40508fe195419b812f09f616a633b8663162506d632a848d0b5206d419b4633803218242f5865d11d918261b784050b6632c22dcc6610cc62c822d4c6550916123465683388b4f17ac21f8cc88a6f194c199451399661582288c66115c10dbe00c836f0032122462884a6811f023c659843c893f0b0c1ab8332890309541d2c1b917a10dbe24484a711960c8e26a8ac484a313542534167897a129a030c057081900662dd801900c22c320b0c3630665018600c80608263121457740618b5638b4583401980321a3429e8060811b0e9c605406180c20dbc0b0801900c217ac2f685e9080a12045ea85a701aa035c202808d0262120c39f8b390b72258c0b38a0d180e2b82046c3a5168901860b080190bd617a40308161003217b42f485eb0c3e023207cc54518ce252a046c40509022f5406b80d5085e00c404683230b522ce452f813104a203e43194251930e059c56c41319302059c568408d8646055c128808d026218ca046c9bd011a27a200cc5bb00310dbe2dc8abe837f0e9c54b4019986200640df85b316a627bc4c88b670ff62d22030cb3b00c22d4a0dfc5b302c200645a9849f167601865b38b4915ca120c2628834803316ec2d98161003201841b786990a6e12f42d581bf05322d62030c0190d3205842888c5308d21e0c05280608a231a645ea829f11d112760978336837f101424e86750cc219940df8a2e893b389c59b40198b66006215cc1fd0fb103e626284831cb61fe41358e27093a13dc3fb80f90a22144c30481391d1a1dda00cc2b90032058420287e510621bd45ac8995037a1a943fb8859146d1bd6241861f0646216c72d87f9184609ac07c84f70fee118c0bf81390dea15bc716860890b72d1426286750cca1fdc5168859825e1ce2418cb2f167e2cc44c087fb898a06f46f347e593b227d449681bf858606fa2d4cbd501ae035420285a90e7f1fdc0978361066918ce5ac899502ce2ba22d4cad11662059c4c0448191b6252215cc1610572120424fc22d00c112062028bd5089e12045ac88ff15d1120630f832309022d1456c8b2f090620d42608b1889030e9411d84c50ff2396c1358e270c121ddc7548f2b0352379a1d2cb3115ba120c6f6850f163d0ae600c816111ce27a44ec89f513c6120c2628835137a08b614f87ea803316cc00c822d13de03f45a98c29132108b62d9816102ae018400c8b3b16a627bc572848301fa0e9c24f413181fa04c43c88c29145a2cc464c885a826326045e18986803316cc11681570262018400c8c9f17a206f442c42998f5e2652116c8d3003104c60b08bd5085e11a4018829901aa035c0ab8250803324540b0840500320d9c2408545123204c20dfcc99066d04c64ec899d09061fdc3328639025e0ab419b401982ae05841918405090218cc03085a912921fe411680810a8a27643f289eb09061fdc33088310c7204c45e887f5057206fc1d280188c67055c5ea842f01ae03540188251829e0942240c5b313d10946128833482c312040b085eb0bd217b434687b70c661cfc564890d12e2023c57f81bd04960a043cc812f02ca21dc6188af70ff6217453c473f8c6612040b085e916061ebc2f689748c672714240c1610bd617a42f684050f6e2384240892511c6235c3198904890317ac2f485ed120e1cfc07e8c2901fa1202483c9e501fa2c6c5468c3116812386202893d120e059c0b085e90f6e24ac48388e1127a023c445812f0f31241e0b087b7120e17ac484490791c224f40b085eb0bd203f4483493d82c224f452785eb0bda25aa49ec5e90bda2632470c8e10f6e05842f68405064617a42f588cd1286023449e48e1880a05842f585e911b726f40b389e882c316cc0b041db86e2076c12547dd867638920edc15f05a905860ed8161138a1f7458441618b6605822ffc4c1154914ee280865682c314ec3428c950a7605840ed85ff0f6e239c3d788da8bff1a145288b588a7705842ff86990a7517fe3db867b0982131448945d1828e05aa1b7c5bd136105860ed836f02c217442ff88e1126306f441f48e18b76263a2e8c0fd176e238425e84c1193a2c5214cc2a918e905860ed816106de03f449882990ba230a407e8791129d174614c80fd0f2228b214cc0fd080a0a6459c85d1185216ec4ac45d18586174442cc5bb13290a6607e84190d0a02244a2896712f2216c1a88a510292216414c837e92f316ec5434967858610144b385d181fa0b5416886350ba2090411e888b06d604bc19d833892cf16ec4c549458d321a4c5a18a8d163924c60ed836f11a703f4611436f93de0dbc46986990d2627d4496c9e3098a20a21b7c36f11a5246659c89a291a7234c48ac5bb13e9234e46985a98b5226c2469c8d313c614dc25e82d291a71314169436f8d36268c20289e90ff21e6409782c306660cec34c894913c606643fd823f06dd233e0de82ce906319a433b416182c22c242d9816103b620c241bc053015d20c64e287dd92ea2c0c3d7c1bd17a105863db81db02c2239c3d7890511ae18cc2d989248c6706f41d38633126215842a185a71259) (ReplayFast.packedGroup 6 0x3e40b383a500c6023c16188c481f30a642b083a500c6023c161842f063625bc4a5897f0cca120c07c431b915e24ca14cc3a50a8a018c04782c3057a0ab44cc89c10cca10bc74989d280c7023c32a806302ce0a62031c063011e0b0c15e83a5053213144e18a150b6225c214cc08f05860e940318deb1461018e250842f074a151404782c30caa018c33c8299125a12f4261887e80c70e9404782c3057a018c49f84c31271018e250842f074a023c16182bd0636159c0318828894312841d2808f05861ebc4a1892c89430e9404782c3057a0c6c41084a1109910be217808f8ff6023c3c147fb8636023c5a74525874214921b7c3b30819023e04783a506de1582047c3a50ac2130c25e808f10b624243fd887f92ba21fc476816b094e2594097847f162d1fee25e81bd128a2e822b0c67b0749023e1d288e31292130c49f89cd074a252442d88e30636253c031c5450986023c3fd87e511da0e844da80630ac1253e1d2894911c60c6c4104949874a238c5f449399bd624e2410c4c3104226fa4a1c4c3098a25b242dc90910b60e945f98b128cf3250c4a4867912ed252633d87af1621159e2b3867a928b0e8421849438cc6199450d493d839a077401a492d9bd6253a484c3a5121231c449644a1905237ac250894e925b2bcc19b812f1e5a2bc21d2c31b00320e945ac4925863a23ba1d2c31b074a2652217c655085d0e9618d8b6706360e943d789f492330af418882d8874b0c6c5b383a5147523c65b084768b9b2f44311823d0b9922be0de8ba109320b522e8c4c1115d12765ce88808637127418d80191689127618d8b490636127459c893d125a12762e8831b11e224641618b2f16322b64242840b0939246618d8925127923c618d89250ba224f4161868511e22a14597898716322464242849d893a13ea49ec987144a16c44f1491993c62d340de8918926716c4508492d857a0c5416c4925857a29aa48ec50f09ed246620282850496022c5d083a1088d0c6e18d80190ba205ac0978b1f1e5a2cc218dc91902d604bc2e8891d063624944ec8f2d13a124964928f2d0f5e2c92492c7af167524660b5812f0ba2246248ec97d1e5a260248cc8bb1e5a22d248ac4d7094d24362a2863891e317ac528442f828e10bc4784909828e0cda483c44102d924160de88ff859e18d42af45cd8a8a1732476c3b90ff123a60a38bd891cf17d434848e3988e0b6246bc4050889221618b82d8803316dc00c480988ce2f5200cc01910122a8a42ac6ad0e8520262da8809158921364cb8ca1137d206e3468380902b0c740964063881610f4296824100c613da409c483162d20266388aae8fb319943308a128fa715e45fc45e991a60cca05fc0bf0bd117fe2f48855153a2c322f4ca9f0bfe2d3a2cfc087066d0be633a82d38cca198451740bf90aa2132014c11505f1006601483c1076e0f1c00c82bd05b6075405f401980520f041de868505a617a400c859e85a700a43e983c7077a0edc1e082d3057a2f2416d81d511ae202440d88151026102c6f2880e8fa712243e98147094a119c3ec42d3803200a41de83c105a6167e4f189ad08ea2692169c01900520ef44f187fb0b3e0b4a3fdc9af0986269a2b3c9d70986271a1bac5490bf21732014c85b0b6a00a2047c4c3110900a621887fb0b6600a420686510caa05ac0478431097a00642b382db0cf627d2047c65b0d0a1a44238869f02de014c59c80ab16ba036c1ba8124805316cc047869f11c617bc00c8431081a13a45e484bd0ca2122c24685a3124611140148def05a70b4c4fa48e38bde10340b586511246087c59c8b5d043a04921bac37506652386055816e91b7021c19a48d791a600d40a18336817f2f240b7816b1776050c05f803491a70b241658034918b19d43318665143921de08087c90339006600c885b89121f4c0a3842f894a119c21785268fb30f041c8842a803300643ec4609811605ba00cc85b0d0a00643048ad1167e17a476e460990ee18244628acf08162cac59485cb0b422c82462cf2d118304bc0b546098c122d9243bc6850bd22ba45b3840b1bca2caa00cc0191c31216e11683bd106219ea42cc475158520c62618aa88ff3135421847e5897a10c23eccb49165e00643428783169e17a45a68e1915b2102c2e587d88bd317a45284783836a2c62292c47f0859006600c84670fc61494217c191066900661668018811f196c2f7882e80331f943e9808f003210144188019011e1f943c187d3080a10bc6f28b3f19422882217c7d30032101459485cb085e17bc1e087f908e206e435285a5145d1e0e3e984050f0620c62d088310b962cdc6f28b209063316c59e478396721e0a3f2c019011e1f9459c8405106216845a685cb168d20c65a7879b14491fee2db84e88ff319444fd47e58fa616d43c147d98b422d1a3c1c65b0d0a1a7c34885ef085d1bd626b843083b70a140ed45a7893219ea047cb490b4e023c4994633850a188a2d3c7b71789144e0de8a7e811f2f14244808f081a0e845a98c091321023e00c8bc50fa612242028513011e169c1de8abd0c1311d457245a7947a2f12289c48913f50dbe2618b24845b314421841b58cc619da00ccc31036a2f140da8019148e231426a8abe811f2b5448e808f130506d62dd8c3106de1bd431981b513c20dbc4eb84051bca273a0dac1b5045a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56c0ce48bf810e28fa458cd011a12090c68748a58bda294238ac3c118761c52432c031091e20e625289a507cd20ce2a6803105962524387833708d2052c214482781121c3a1e3c5f1078e21923f8c6d504b2037405445518aa2074c38a42b5856a03dc16846a988d21b8a217c6430d1e02142cf82570f110246048842f09321aa432d88b10e0b1fc42ae46a98cb222ca217c0910cba2292048c091063a12f4096831d0d16058e1128380812302440b141f184c207c20b1c4bd0d16196432e853f0bfd049e10e8b8c812301e425e8127025a0c34048821d02c616bc382842f0806209c2998079097a1a2c29f8913117d10be25e868b0a7e0fc4217893b189231a4673883902f21aa2382c4bd0d1614fc093865d07421264201842f10722baa0f9ce870e6d058e48d8079097a04b418680910b5e08741118163024e196c32e84030e0a063c41981f3023520ce4138433087e20cc5cd8b970a66114c6fd8976906700ec419853308a22f92419cced0a66114c5f2482780aa196c32e8c4b16f200ec7ae86b51d0e25dc4b683d1189d1c16345853f02ae209c45f4163897a049c345868f07e214fc21781630c161112217c6411c1e2d7430584a482c7055c320816307ce31e438281590a662dd46158c2f184a00ec22a842e8e0b19041f3865d18aa31246278c0f09e62b1a0b1c08b0c82200c6f984ef025e1b540b18659097a1a2c29f865b0cba197c382853313822bec57a87df12dd1c1625e868b0a7e055c32f849901fa20cc65a88cd13be0a144cf43d1887e0f42048c079097a04b4048816f0cb61964347865f16f22dac2d7821d0446057c5be825b171223541218e2d11b1024603c84bd025a0c340938b5d097a1a2c29f89cd00763d7435b86ad00f212f409686c30122039c07f86b500da05bc4858929176a05cc38249298c9a06f410e89c69217196c32c890b1251271e61a8ef905cd02466078bb1043a088c0488c130486306a1a4c977086e0d224b6c3831283114c1eb493b87e22e5248dc5bd0cb21974595893315e1242e32d865d1216131448d491382d604b4093830d16b92426024896c917f197432f8913139203f457547998f3222fa240c2810901233649d88cd0332250243bc18b12110ace15982d08603016412f838a804f0da41318300803f00cc0168027003e17a240bc0e502ea21da0e7c04d039d14ee342853b066d151e4e989c713950e8e121801700121c2c3618507102e071c2a383a30ab9275e183875e93a7057c4e547b988c21ee24e7c1770dad27364e68c0f02be2ec24e6c15d02b22ed24e5cd4502b234fa4e3c15d1af9270e13e8618937f03a408649bd88ce13fc5de49bb89da146a4dcc467177926de0ba806a935f13b40a749ad84da17da4d5c38908b20f624d4c0391eb9269e3328663140926960c5814c8233063c08c427f835208f413f49a382ea2c3c085499d8ae21b2a08ac0ed02291fa608c81170182007403d460b88ca0e5c0d940118fd20f6400880170d45118e231860a93331084252410f98063d7202bc057021e07a24cbc45108f1264602b81e8931f19d4316855e931b119c21449898d021794530498783be26024c1c42707cd0c161828e2093030c143af497f80ae238a394c28b08f2175c39449398076039c0ac813b12723d72462c183095e23124bcc45f0e5525de22c838907ad25d60738173027525c607687e08db700ec36d496d870a25ae24c83a892cf36ac1728dc692cb0cfc1b544bb8aa62522243c0e5090e12ea25bc461034e12da4aec1331e59256618e812a929f06e453f46478ca6191c17f494b8a6e25262f381fe924709945af43c58be60f1238ac5ef124519be0c88714861f19bc34a830f1291102604184088d57016c75340bd82ee02f225bc5790d562faa150c175118900165ff8e0b096e00540028b9885230a8414880d8929313741f2494589a2129a225c0d301aa18621b0c0850112112a0fcc087018e03241b088da839f036c05541b78aa2073c0fc82c5036d24fe0fc81b692733a3435b493389822aa22cbc5970cad1fb61e387ec912f225c548492d83ce22521dbc3b709161032471c08911c524260c883388953149c25448ef84ee07fa08ac18702291bce02286f291db0af416c48e3872200d2462c0e5021922ee2e38234873b0e742144131818204c245ac27d0c39213e4278994915f12e45d9489794da0cf451b4895909a0b6243fc671058e195a42dc81d0249213e5b3822f14d9213615f82c100691fb61db87ec858f0b1416380348fdb1fb416d82bf006920a642788948f3322ec28788b4816706b405942938b7219da066c54d0bce07fc0668293028e1e6419a827d03220d821aacbb90df103362a685e703fe12ac044865b109a0334149c2930bce029412c856908990a4e2a685e7095607fc234829308510d4e1a98354819b20a40a38799066a033439a484d8bce1a04291482981360a8412b4821836a2bc23fdc8ad098222d23d7cc9308611e0e44b84c115451ace0da879b141d19e634e853e8b9b199451a456796ba05aa2b0c6210d65128606180c106c510be21a8be4874b0e3c1af431b862223ba14cc27506c5059e18a837c8263031429440f98a8a319a047c4830261018e2fc85cc8033018c00c8b45074a018c00c8bf3163d018e04782ad057a018c07c89dd119e260a07cc08f0caa) (ReplayFast.packedGroup 6 0xd6c72e80ad09ea04643e28bcb13a908860f68d251a4e06b4227805d01da347c03f812301c6088469c846f08d234dc699817f07162cd43518e651da615cc2bd881112ee0ca42594221835a113c0768d1f02462fac2bc87130f1a1d2c0bf82211a6e0e242338d328443113c1ec411d9a6634e4227807f0246017436b80ad166a2ae476985c3049204642798d3708d634c42bc838907b104662278031003a105c20a8389070e10cc6988d2f079a0fcc088cc8719f902ce0768d1f01c6046408e8e65016611bc23482971a6d02ce08e8e65023203b468f81ed1a4a03c40778bad175602cc2b6858f1a62349c0be812301c600c40d683270f1a218c09f84590e1613b46998ea9182a170c11c40b3823a399408c80ed1a3e05f40f68d2501c600c40fb822105d634cc0598e031a4e13b408842eb8062046411089eb1a6203b468f807f024605f40f68d2500ba07dc36b80ad0712187400785c30ee6105a110c11901da347c0f68d25006203c40fb811d1cca038c69b8221052f34cc40883271a4d083e20b8389041d088668f80b309de3052059c05d0b8602cc693420f93d634c20fbc9eb03d7114c698411d823203b468f817d03da349402e807f01e203bc0918bad17560e2c22984511a6234cc2c7860a823334e410780ed1a3e01fc091817d03da349402e82210dae02b401881191a6e07dc2bc8d310c160d7c69983f109e61fcc6974119844200c438b8d311a5607b4692857900ba03b468f807f024605f459a8ab91da607ac08c811d0d4233f20f5c1ed1a4a15e40768d1f00fe048c0be81ea8443118422e89e6841f34e42b681f781da347c0be81ed1a4a048c69384570f1907b617880f101de00bc5d68bab00ca07b469885930b36195a0f6cbab175a03c4077802f00ca07b469c81f719fa08344e6420982e63482091c25d041e34e4017812304121624032420982460824694826305d5083e107812283db16442cb41239a4a099c69340d382f22792058c26b1175003e00784551a6e02c45028cfc8163003c2288d3301a634c40588d35021b0fdc19240b19392349400784551a6e0644696818f1a3a0b94690818b170e14cc11089a2801f05c40078d2d031a06240c88d1d170e34dc0588d35095e043437585db0a3902c636f8cfd02461b7c67e80d31a620fdc06a80c1052d003e0f686df19fa003c69089c91a4a01740b8826d0716142c0588d1d031e34dc298822103410a5e706802100f508861b4822081632724692800f02e209b414b400f81a634c44e48d2501aa020c03f80b11a66347c1cb81870312062c68e8d2d1a6e003c2578e0d07ee34d236fc9c91a4a1b7c03f8003001a347c0c381891a3a34b464487748dbf34840f689c91a4a05c45028ce51a6e09b41308531190e1aec285836b034107b62b680d31a6207b467e83f901a634c406a834e83db1b7c4e48d2504da07b4696888313d91b7e2b680d31a6203543f486df1a5d1fa601f89d28d433d7400483d881a727246928a151a3a0634696826d0fd233f422986a10af234e450a8d1d1a42061c68f807f02e22724692805d031a34b4136818f1a6e279430f80d501a6284a3f4c9c91a4a017450a8d1d08a6061c68f807f02e20634696826d166a392c4068a19023e283416f87e89433285468e8d21031e34dc2988d350a7212b4552480d88a6285468e81871a3e01fc0b889c91a4a0174690818d1a5a09b459a8ed3031e34dc06a80d313ca187c2008d35095a0f74406856d0c3634e250ac453139234940b88a15097234dc0c8818b1a5a347c5c3826d05ca01fc3554a0d93923494060804f141928566908453000a27ea509c56d0c3528364688d229107220c64349d39392349402e81711d2e01fc68f81870312274a502c9c91a4a05c40c781911a3a306469649d393a634b24f6c18d031227b468e42eb85d634b24fdc58519f927be0fb8cfc841f099410749ed89e2347a104c2091a5527ae23681b293d3063408d441388a20e1c209420f841a34a20fbc20f1a550446193813e801f060402d82e5001e2cd42bb8e4b002607da007c00d001e04424f3cd330c1634c21b9c3730fa1279622a8c5c840734ac1018d228437086c69149e182ee098c2fb49df810209a459a49dd88a6114422b8d311a6634e44edc5870c151f360f787cd190d088669482211a551ee611e828a85e30bc469542eb85d634aa3c6c0810f19005e2bc84611da6392c1ec801717d5048e0918d2a84df09bc3dc49d999fa086e10d8d2a93a7313468e49cd9a5209943dc89cb9a4a27261088d2a938f2fac6984585844e34aa2c0c5850b011e3e1f880668a8f151c3c749c19516298c19e8a2e934b28b4544833d14b9267e5c48369172122b653d88f501fa268243cc8791159265e2298c7c87a3015432d865d07a125be21a896d0b8e1d5c67b841287a30e441e8496d886a265a3b3c17b1c163994285810d0ece04ea119c1a704651b36366847c92772d8423c4929802a0f5a48dc33703120cca43cc879110d244e3298c6c829b03cc0a6490b9432292c19e8a7c827303a436286c10d8e3abc036850b09e2391409c45498a922f9a46ac5ef07820d82254c4cd094d031e06580c70112021c2544253917e094a399c73307d91ce60438738916322c446a8cff047a340a46ac23f0482342a324c089010e192425247a18196032404487a0919b)) (q (ReplayFast.packedGroup 6 0x2442350c25f04f1152e2a581ee8cff11a42144625979e1eaa136c1cb03b200d2134c26d04d2367a30ec0ef13d1186607981528c1f12f42f1460d8a8a1cfa2f1c849143e19d22edc66b146d0f6e0b988cc80330f6c00c45d582e624e22e8c41d10c90c0604083008b93115c2e4459b88b23032209c4350825165e229872a8b270c5c3c545918bd611122c7c4ad12f116360ac89748b13061c729458589a219e22c1c783114115ee192844882f705ec4df457780aa0e4421f83cc86ef0ddc348457389fe380a27bc8d709ed147614186010c45006628e80188ad7133c253456788de186228ec5f3105d12ce32d8c04895f36ec6a7823f1b810e8e5b18b690bf22d9a0e1c1a700ba090c021807d0e160e8c36185070a0a055415a81c288f320a444c427981023bca032c22904f201921b1c18906c5117616b864b07c90f6e2f2882e817b178c05e43d787ae13141ed84bf12f5105624a863887b716fc4b143d792b616fc4a1897286eb114c23c4045808a0ea44ce809286e70aac384400588a600121afc1750339059e34b816686b71dc4706434b86260b5a194c4c70ec2180c74386fd07ae02dc0ce42f1867a29ba175c6ed0f921b9214bc26d1d3109fe117837484f720cc066878484e71a641104249895609642348bc684730c5c16e42278bce0962110c68114ad086e307860c841f264c4c2847512d10826346837a8407080c45e88ab097e22ca101c2030ba2229a101c4c50fb507de34e837c83df17c423841ed8bf604020f5c567024907860c885268307179c255412388421c72088c1e105b504160af8026815b0154471400f8c2a186c23484aa8013272c695800904c2088c694400993ba04140048d1d1a4205d42c2812319f900264e48d250012003c08d82df02221ad474580ac8303161c5d2417f8c4e1892091c0591ed5047612f87b88233069c01e8f5d038e15ac35e40f188a61b7205ec54d08e100460bb801081670e3c3c7402582f22eba008c3690341002608e8d3108a6004468e80f10012349408e8d31016634b4012827504fa34a46938d39010206b43e94025804a004468e805b02462cd455c81108167004468e80091a4a016c09182e5020a2cd455c8e4b11a204644ec8d22804b02f469b80b31a3e0094015800f010634cc23384ff0262036209fc4ff0a5102b627a8d26801302f469b80091a4e09ec69c80810246004468e805b04f234b40c086d7015a04fc06b800f0a5104fe0598d1f023a34c427684ff0cfe34ca004c9ef023a34c40088d1d0246038c017813f01e2002209fc0bd1a6e02cc68f8031001e020c0018d331eba119c27f84290d7e148421985d70a5611da004c05b0d561b5c74c82df0e960024032856d0c5102f605e81058102349a05ec0111a3a048c0c1811d1a6212e40718b7e816702cc0828d39139234940088d1d02f601fc08e8d310246038c2298d2b115e1aac69b82df05ca0dcc69640b3802234744e48d25017a0b9469682df1a5202cc0978031003a0094015800f06ca234c63640bd823a34c42298d29017a34b40828d39002234740bd807f023a34c409180e3004a00ac2bb84b91a6e1cd42c280e0817b04fc05e8d26827f04740f540b3820a34e44e48d25002234740bd811d1a62048c071800f01ae09f46968d2705ca0c9c05980bd027e117c27685291a6d041608e8d3108c2272469280111a3a05ec03f805b024638dc72e817f1a5204145f58cfd000e3a5a0bfc0111a3a27246928d2b023a34c4230817b024601fc02d8e371cba15e410a8bef1a4502f60088d1d00fe016c19380bd1a41047608e817f0b1a34920bfc0111a3a03c409189dd023a15b43c68d26823b00c40d980111a3a048c071844f08d6119469b8d330306020c5bf80111a3a016c227846b1a6e060c09184651a66020c2fb86b5006212bc1af8d3507de0fdc6978df719f904462c2811082333d7400381ee81e305d469040b38de2392c0d682e503dd004600880f11a7209dc69480ed1a3e09f46968d27064e02cc0918d2b044e33f46438d210d6a0da4396834a81e300440788d2904e6349c69281190e1604742b68862823b0464385801101e234a41398d251a4e06b44e3801101ae00c40d9411981da347c00880f11a5209d46968d27064e09cc69281ad0166035c09180e300623aa47468239027e170c2e384ed182a34ca078c0f11a4a03b468f801104f234b4693832702320da4690411984fe080a082c5791822086a078c45713f602cc02e80ed1a3e01fc0918b350022035c01880f1002e34c2078c1b30ada3392059c0ed0412347a008c0f101de00c45d68bab020a00446988583036500460598d3903da34940768d1f024615e423080108167003c0598d2d03da349402e80ed1a3e01fc07880ef024600c45d68bab041e170c1108d3302fe04640fb86571226349c16f81ad09ea1c2c7258ea919ee2cd411c81350239046600780ed01de02cc08c8d2c82ff2eac5d6800f01da03bc07880b31a5a083c1108d330ada163c0bf8d308443175408c8656841f04140598d2d01e203bc5d68bab0b0222d20bfc1ed1a4a03b468f812308b200461048010823b170c2a9820e82330bdc636410583da349469381ad089e02cc696805d01da347c03f80f10246038c00782211a6211ac232846d1a6e0f6c6998d3902fe13cc3e185c71c6e1b5c08e86b5020a) (ReplayFast.packedGroup 6 0x1cb61f5872d084a07844b187611a9a366c1208db8913f2e941f5485b8432227410c858a801f003c0ff475f8cca37d400785571c0d19960ff83ed01120aaa2c5c31510b50dee15485ab00c90c4e189837b06f9018e18d80628b07365c6a482411b3d0dce4d3834e85cb37246ba82e51b59018e03182bb86220b72031c06303be0aec454406380c619cc1b98583057627344c382f886b7162c1ad43738cca0c4c0318673113e1d7c4e6822505a6254c1b9489f843e199244ec313107a138409646718bde0ed4524466580c60c4c338875f113a199425e896e913b0c4c3af86730bfe178a338c1df00c60aee33989cd0b81074615d867105f60aec33881d08ec32aac3b08aae91372a8c55b8a9b011a2aaa1bdc2d905e60492004c03b00720022032c06506f5216e34b838087670ecc42d41c3834e070c0f8487d960a2b0a436c3150d2e21b41c045478ca60e7a031c547114216b444f85b512d2227443e806311352766189883d0d3a0c3c26e845d042e19922a3cac512020c4c2a349a781ae29923e1c1910f8607822a3c69702ce151c1c048a9957e16fc5b3454785ba269c454854693ab0c5434b83e513a7192c16c471595f2064429e4415882a19d2261c79b0985154616986768987130c33d43c18e2a0f042a881e50f1909660428258938f2c0c2608b1e92f7182c20145258a8a157429286388fff05bc0508a03128a13443ff485b90b60b624b7c9cd05f107560ef81d490b719544e347cf8612216a2edc6630bb507563e78bc903a918765e4897a876f2f241db42f385e618721b7c48b06dd092612481fe852f00f414b476788a225ba0bec0e90ecd033e13280ce827305f409c475382f21d4a3f8c5e70fe11cbe229872e8bd3236c2f448fd91fa0b723f6c21910791f3e5e487ec82c3246c0b0478f8f1e1f3a4e6c9cd057619c418381fd03a20bea4e6c5af1271272e0ee82dc9393110c0b748f391e60b724e3cca51099271625e853f0405206618b88948f1f0efc46b84a883d71e3c33b41e7863a07aa0eac819081a079c0ea49bf849a2d6a4acc31711d9199618b88630efe06344ac44c583ba27f2261c4c30cca2842261c4c50986283a41ac29b12a51f660c486ae8ccb130450e462f8cea18bc33286610fb2282441a8a26934f053416c497b901a0b641d8c3bf076221321e9c2dd03ba22521b1c2bd07a60d8c19b48dd92f609520eac1d511ad0ede1db82db094e123446e423983be08e2442c18b0a4d216e18b865f110a193c42d49a389220f9a4cec1df13ad266614d883c877b0ef43fc47998f3237424bdc2a304ad0bfe26a8a4683a325ec17f41af818206ba088c11103a1260e1ab835901b125fe17d82ff06ae1d3a4bdc2bb05da0b62033c38f00cd0f0e25388d7078610c24bcc527031612921a8c19101b10ae61a8830b0571254e18e883c90b70b040b78c2712a6073c42d8c308dbf2f2436f4975814a05b236fc6df094d25a6188878a92cf24e4562493392662a8a49ec16b0b1204a2308c6110c260362178c93d05e227fa4a1c35d140e371c178c93d05e228e249fcddd1ba636c46ce84b71bad24f6522833d140d1f961d087e49273269c33b429182820a42496c25f1b3d07460e888d6924304540b54913843e07aa407cbd302dd08ae153822a8f1b203c3c64491901e124236fc80f0dbd09b6407826c8437203c10d40ad901e02b2488c80f12fd21fe407887e911f203c447422b901e08aa2f4c80f0bd10a464078290912b203c44a48e3901e238a47ec80f12590d4e4078352909b203c42647ed901e1fb2163c80f058d23ce407893c91a7203c4694735901e1cd246ec80f1bdd036640780d8806b203c01a48d7901e37a2468c2ab129123365608a9908ea2ab2460c0fd1c4513de60583a109ed17864608efc8b4f17cc05282588903120431144498b4e308a1b9c5ff0ce902664078999029623cc21085e106e60fb439a8099089114de29b8182917b1794210812307da154c38c48bb91e6194409148b5901e12444c18034916723740de88fc8557203c15548af8136064a455c5e70d21229e01f8b82836719c40d94899849e05ba441c31110db086416e4865870a0ea225bc385096d218e18981f690bf16e433a47c98f920b6241ec69d07010b6e3e482da905f3a2c7af481f81d2207a411c4ed0851207e276813a90330b6c32a840c901f208c4178819101e207a417c8230b7e16bc407885e903f16b42d7881e901f208c0da883d0b5e203a411ce2d10da16fc411482982f20672408c9671ae5203620687e98caa0b62336c66d07c91f6e19b83350ca60b0c0c886af12911f4e24483e286471f6c3e984d706451f6e18e87d309aa38844d38e350fa7299c3e4c655094d1f161038b2c8f87035c1b247b98efa1eae11b8f0088c30e3c1f980c51c190096298802487bb11841ee478f8cc6287a04ac451086e11dc5b08094899b1334218478d9bd21032248c491091e00d23c1c31306f11dd622b862108f91dce0c1846912911dc65768b4b164e12fc58546d1835a099c11a43318bce15640ff402588a20094368414d83120cc40a647618a1e2aa239fc9d109822712396c557084e0faa395c3f90649033e22b80ce8e1716fc27247098102097c59a46eb8e5600fc7b046df8caa122c246893d05b51b760c584671c6600c467446ab8ab224fa351c921098a))) (q (q (ReplayFast.packedGroup 6 0xcb62c5896686570cac196808907a60e442c582dc865b02241e9832b07222034094847912850b4e16989a4865702241e98391101a1c2c271425395462adc2b18a7f074e2a52110cafb161611d4565402b80562564110402b8f1600aa0e6c9a50fde27020b3c4e10bfe147c18a8dda805700ac2dd802b0b7a259a015c2210252272c0e6816703d600ac2da81df0ce2225c16b8819055a219c3fe832b0f8d00ae110802b039a059c0ee832d09ba094c2df81b9018e2ac45598a4312be09fc55a432d825207ac1d1899516d218cc54841cd93ee0732104c3a306c90736110802b13960824211869509ba094c1f281cd065a1a5432f8a530c920dbc2fa432d82522694516892b14ba0cb4598442384122d643cd8a2c882b2f442b181bf15410d2e0f58b67161a293c574420983ba08840158209069616fc16e81b908290dbe1b78818882b158c2af8a7f0c5a18d456f86750d6612541d3841515022b7c3cd8a08882b144456f866914150b4e44b89c112160b4c2a184150fdd0d2e0ee842300560d2c12981b9015d10b643d82dc8847088401584db09ba0d2e0ee85c0841313443e441dd8b5e054e2d6896680570d2c2dd802b069604a42df81530b5a18541ae82dd039a0774104851f05e207f63b0887d1bbd054e1a585b500560b740dc85bb018e2d5c5a2847515b9031e5e88abe8057088406381670055031e2df834a815f29fc55d402b87020d2c2da8129015e0b740ee8837112a00ac06385ad02a502be1a583810b6a07f41e48129006200842ab80af05ba16b41b98153084e123c1cf41538372054c55b835d14fe2efc497438182520bc21a5c12906ba0b740e681dd0696108c0f5889704120e02211c34b0442059e0b382dc87030c5428f884f1b790c1652d8a2b16a20adc182434b85ba07f44b381df03720d2c2d78b590ac629fc56f434b8696259a1b7c031084e124441c420984121744015889482cf07740b385e50e3a155c5f6889486cb213c6df434d8f8e08bc3fe430594b60cac4c541fd82520d7411082dd05b219541608305122a225c31288f306de07f441b8619062a147c6c48d691aa2057449b41fd86de07f441c84230f750c1630787c885770fec29c4221914616fc11082dd0372077c46587fb131e1dda127c6150609088645185bd049e228c16c87a307620882127c2d905ba075c09482bd1146134c25e82bb049d0c8e10f82d6863707ac44b43138d021b3a188c897060b0e8c6e542bb8cf6225a129c69508b9093e33d88c7093a224a0fec03103f907de3298523109904a6011831103ee01e409484db10c620f40958295031a0864127412983ee256418281288413174406380348253008c0fb8079102a07dc26282531032008c18d8209062212f426f834d0576075c19185d1106e178c09489a7138616bc10c8312825307dc18d802309be082425e85e316d204a41d187b10f050d360fb802309be12f419185e306990c8e011807903cd082648c83111c42008c0fb8079062204b40fb83230046094c2db83110b7e131440c8031006612f444183810bca08243e188b506c90e0625e81f70646008c12985b7098a20642168167085a109c2df83658bc602321a6cb3f16562d3c49b895d14d907f6213883883ef0c440fe869d03ee0e021a5c5af0aa10c4e1b2899483ef08640fe831113ae0d3434e81f70e2a20f20fec023062216fc2d783130c3a080c0fe431386220b64273814d11da0c1401182bb03ae0d2c0ee81cd0f8616fc32a84ef0cda129c189466d89ca0fec3c644e78622139c15d431384060c4a046cb3f15d22d640468b0c8b17087c201454f8aae1994703861a8a47107c38e44e784320de2257c46707d90fae2ab83ea885b155c25543b3874e2c2a1b2c3a3095d0c565a78b3f0a1e2caa189c51f0f31078e4088888825316bc0114063883e1c3a011c02300c608942c540638622008c031883d042e0b72031c1e30622008c031830505ba0b6410b82c106f205bc4f4812917a5093e4c0834d06c9008e0318023049e10b434b8313062a0ecc27187ed062a0b721d9cbc907662032216c063049e1a5c18a82d90c9e2f344e588990b15093e01180630cbe0c440f18bc90d3a20f40fb831309ce2034710816f02d6272c78785230766093a0f1c4e1064613a2011c9d5004507465e483b28047008c18881d10ad20b72032c6df0791008e0e8899d03a20c440f1834b11fa153c011868d03be11c2011c4310cf217fc01181d1085a074418881e3069623f40108033086219e42ff855b03be16945248065049e083468b8d991b6e352c6d58241023110b62f78bcc884b24e446641d18636170418881d112cd018e188806286f714a46184373864a227a031c06305b907f642f88ca83a307f40e8434b917e1e22031c7ed05ba0c6c031886d057d018e4e6806306962b12031c063064621b4274434b8d2e19b2110c7e90859018e18882dd043e018a0b3c089083e2062031c0630cbe059c34d822082cf0c440b382dc857f077c2e0416783be059c441858b0b81059e0b385ad060a24e445041678622216c4c0834b057e059c34d837a82cf216c4c0834b057e0c440b3889d0d2e16b4032416790b626044b3885b0536131415380a706220d341a582bf1302094c42682c10ca6195403185ad0b6a27640b383730e5a22a41cf84250dc522a61e488e30e39) (ReplayFast.packedGroup 6 0xb664ab8c8685af39ac4d542d38326086411341f783ee064a04cc421030614dc328809885830ccc3b98b7306a50afe25d861302c10a460ea8b1e845b075411681b5163d093e1df8430845b093c015822d0e0a0a4415f8c2301fa2b3215fc9b30f6a26d2148c8df0892240a139c3330fba1b52129c55310fd08b638283a1045a1c141d38820849f1c143f2867a84732fcc4e842218c421ca210dc5af0525084e02c88a684130e1c3b34099813222f445d42038fe2073400e8021147a07f4329878483fb060c3b9842883ef14dc19a894b08d20a420f1c5e71292246c308800e83bf0e9c55141dd84ca15820ebc8e3134507562d2829283a320c455741cd8fe2015411341c987f613820e2c4f51dca1b420dfc053137d05fe48f890f097e245a05dc16f017605aa06bc3d7130900ae06b8e210055059e1d98ae682a7086c0ff4129964a1304584411792f6111206bc30701ad02ee02a80ba81af00ac18b8319018f07ac46540bf950e0a144c5408d814600d201bc55906de1992015c129005600dc04680bf057a0cdc1b18141028e035c1bd40bf806e00ac32f808d04e60b740eb87cf0b7607ac16c816b055a04bc44888c3065e220205dc0bf02dd0236476802b05fa04a406381eb011a16fc44b835d03ba093a046c0c703ba00dc015865f02a616d434a80bb091e294c046878b05b217d420e89c903890236046871107cd02ee0a98037005602ec26e893c817700dc0a985b50062031c094835d03ba00ac08b878b05ba0b640b781b90c9e318c10385f505e2110422181c5069e1c4406a8e311112361405d82e509e622dc53f88b882a707740638615025207ac1ae8310818f0b6401581cd0056077432987a107a6008432a803705ba077c06381f7084e054c2df856b06e60f2419541538056077432987a107a6008416e80c7084e0b0408b812906ba054c30e81670ff6232a0b3c1dd040e078c1fa83fb0655054e0ee82bf05b9031e0eb82c102de07dc0b580bf81560304718407383d628da01bc8ed00560bf401b85bd0b76259a01bc03700e60ebc1da8ab700e60e842164073818e00dc015807307d202fc0ee812903d60d740a985bf0411054e0a98399011a01cc0ee803707d2031c094835d0e220f9c0fe415382a6071416c415380e6077401b83e9018e1074039812906ba147c0fe40c7825207ac44b85bf05e102fe0eb85a6806f00dc1c7880d011a01cc094835d018e02fc2df83f507d607ac44b83a31baa377411084991ad502fe01b838f018e054c0158073017e16d440682dd0372105455b415387360dca063c3e102a500de094816703d601cc1ae80370b7e16bc188403782520d740df803702ce01cc015865f02fe02fc2da80c700ca19f43c588e6818f059c015807302fe02fc2da81bf038a031c16b41c58caa151a05fc12903d60d7444b85c10746075411c84eb017e37720bfc55502fe081c16e41bf83a216fc0df4007838a001c0e441bf80e607442d685b507222034202816702520e041ae887d15462adc72d81bf1ba9031e0dc80c7156d07461c8807302ce10942db812903d6225c406835d0b5e0e8c0e8859309ca080c6ee41d183d6225c1a5830482cf01cc0b383ea82ff274c2ce416782ce16b41c881d10b7e203416e81b904a5059e015839103a201cc0b385c1101a109c094835d02fe0b6416e8079055a081c19684bd05a6147c17c83151bb236cc6ef826f1a3505fe015807302ce0e440e885c1101a04a41ae817f0b16100c16b8213055a080c169893e82ff0e4440684e482cf0e442ab85af101a16940b387c505b9059e32582d709c20d92039c02b00e602340bf8bc907a60e3c40683230b2204a40f5839906ba18541f085ad112e059a0bfc02b02fe0bf65e483d282ff01cc046838f101a05fc2dd81290b7a07ac44b839906ba059a0bfc07302fe16fc23685ad069d05fe039838f101a0e64046812906ba05fc0f58615112e0f840b3c33d02cd07460ef80bc82ff01cc1cd8021005602342c383e50956179c470408d81120e5c1e9407382520d74039808d006e05fc2f582fc82ff0234039802b02fe07442d6861483a316d419189cb03a20e4c2df83ce87270e5438e43238bca0d841e983138aae148a0bfc12906ba023401b80730cbe1a7c1898bcd089605fc221802b011a2f241e9816d00620e4c19e8e3082ff00ac16c86550ca62f241cf83d2811b01cc046865f05b2193c0bf42fd8c4e2f32046c02b01120f4c20f81eb083a00c430a844b05fa16b4094835d112e1a7c0468bcc85fb38c4483408d8c9e0c8c17e407380e616ec046433d87ce12942378884811b01cc2df808c815f2964542833d144902363c580730b5a0f94015808d177605ba046c0730b6a16b430a808d06560b5c0dc80af156d0f9606180c50c350dbe30a82ab0ba603242a7432b8caa194c195436580ca0cb2195c39f0f420f4a039c02b00e6073648982dc80e700ac19580730dbe16f42d983c9065a0b72039c08d06ca16bc30a81cd00e60ffc10f82d70caa194c1cf87a1112907361b285b7065616bc20183a1025200ac36f835d040607346e34365825200ac19586df017e250a195c02b09d21874272408d811a0cac01585930b7602241e9802108d216b430d80c311c1023616e808907a60e44196832b047202241e98391101a12f427085af0b7a1854213862f0119)) (q (ReplayFast.packedGroup 6 0xe3c1f88e0c835f04f46d5815b1a1a066c6a48d8b0a6603746d0800100ee37dc35f85d70eea0d346d78da9072e161c38b419f88a236a20cdcd8b02b6343401c813d1b5600042998f5d0d6e1aec361850b07b636040cf8da5062210cc21b819a833f056c68680391eba1adc361843b0621056e06d8d491b16056c0c0c15f1acd056e06d8d49033e369421d815b1b4e037c6d086f30d96175c2e48daf07f206020cfc15b08c2369a0adc0db1a9201f46c580df1b4204f46d58001035e36940d88433086e36a41c889b9045613b46c0815b02e6067c2c68d66833f114c02f85330dee399403685d707161be44cb8283033d06c66c580db1a9204f46d581b10e5d06be6c580db1a9210ec39787590e7624246b3413d80020d6c6d383791a9204f46d2843b035d04f609e8d8b01be36841bc8d4900fa0d6c6d3845300be00041cf8433086e36a41c889b9045613b46c081731ace1634732892d07150e7e1bc8d4906b6369c00081af9b16114c0d7852b08ee06c63ab86c3062104f6000837906b6369c6c580e19a92343422984bd0362038436286f10dfa1d6414089a90d6a0e7c6d2813d08ee0f6c2198437074f36040cdc9bd1b5104f603e845300be14ac70884ed062210dc6d484ff1b02056c0b9819b027a25942fb439f93521adc28486b51d0e00e421d85970fae388c432437981b63434643800106b6369c22986b50d7e175c1bc847d06f714ac0d743799d0e00041ad80db00ee36946c580dd1b4234346d3845300be31fc640861f0c4236bc1fd83791b461c642b685811c56128c5268da886f30cec1b489e106f2200203bcd8b01ba368406d8d0d1b4e114c02f803f0f023d742b686bf1572175c03b861f0c4236bc38c8da302ee277c6cf40779b1603746d0845300be25b423e8da90a561f8c6c0817300ed0d6e00080c518fe32041fa835b0e21000600080039b5a14c46c540019b5a00046d380031a92362c03e805f08aa03140bc839f0ea62cd479c875503623aa423b8d0d086610dc21d80df1b5236946d0805107fe0dea1cfc39f02f2115406281b10eb21db423b8433086e10ec6d48da513762ef20d8cab91351000e0008da71b5a362c0bc80dd1b42017c22a8003012b2ae403bc7091b3d000e6c5817901ba368402f84550006367c38480951da601da04ac0db0362343203bc0dd1b421dd46d7845508fa187c06d8d0d0c5215b41f240039b16036c68680950005000600080771a92025606e809480ef000403b839f9a1a037c04ac92d1b4101de05a8d8b1ace057c38189a8800336b40008d4901b603746d080950eea01dc6d78da901660d346d240959a1a362c001c0590eb21d5455c875300063d7203bc77513b636ba000cd8b00fa36b422a839f0ea601640008d0d01be368403b8da9012a08fe11f8d9e80ef0164686807706490e7e35a875508ee10ec21b8da51b520c941f989a91a190e6e79c839582e605d41c9cd810faa35ba1c0c11f1add0dee1c8842b079a367c2e1856916de365a1b9c3cd08660c463eb8d6685bb051c16e42f590c227c2031c0cd00c50b763ed87b685830c2c53842a991d603f450b422b89fe26320d1c0810e8102de0d180b7063a089468341a3816e0c740d182251a262f2411541e78cde05ba0d1c1a3016e0c740ab82a7052a0aa41b382c103ea26ac0f387470a16066c0bb82dc83eb089468c8579041a34320f3c31d034602dc0ab836713561d1c3a4850b1cba07d411281e683eb066c16f80b502ea07d41128d0505ea3432160c2c117921cd2160ca8f06fa159c346873105821842115c31d08d60dec11541a3816e0dcc18e8768816f0dcc18e8157054e0a541b380690726321c35d850b072a066c0bb8173016e361c6e280870e9e1cd42358dcf1b9a09bc0f382f51b5102de1c08c870d76142c1b38157072a068c295819b016e05dc35a85dd1d163a1c1c9806905360aa41cd8389135625dc2b681e71672147c276859b082e170c23a8ac30b7e2fcc188439b8a5601a418e81e705be149c2358dc305ea369c27a8db4872b0c741b98d8f063a0e0464386b70d86055c5c78395073611bc11580851a890e6e18e8d90872b055c18e8381190e1adc3618b8f072a36346a2846b010a08aa1cac31d04de08346c5439380d20c74092438180d20c741bdc18f02490dce044846704560b060c5816a857f04ec136c4ed0a3d09261368946839b137433c40998cee198c55440638a9a0f1432d80991292060c03185e911a61aa419b82c112360afc1f18252817b17c42a680cd017a092409181cc86df19dc3308aba86cb07940e98034801300247ae417f8d4605fa1b1c261185902ee52384a70862123405d431583d60c521aec3370ca6060a1acc5f909010d5e2f783ba86a706f4015899a869f24cc562434d88a20d2e21a8476867b1a9c71d823b0866073a197ce911d0e12e422f892918b10cb655b81df15350cae14983a2864700bc00e81e886330d3443343178ca20f1c46b431187462d9c427860716c50c1e24184f6853f23bc3af429d88fe2512136c97301fa23620a9c2c3053e17b40c98333066e026c1ac826d02a5078e1618333066e0d5c13681e3053a22ba136c55702860aac13680a1044d072e16281ca860b2ba41d38b0c85fb129429041cb83961aaa17cc41b07d9094e340825285e31a0445542e5814205ba16ec2251a21) (ReplayFast.packedGroup 6 0x5637986c50bf6010401380150201011637986c50bf612643728015004d000e6b38041000636ac0228da509321bcc01386c5002a07b2022c61f1ace01040cd8da9086e1144022419b8336000c6d58d8b0a6600e468681af87e60c920cdc0031b56187c6b380411b4e114c02284371b520e446c584531ace010402284371b5210cc29989970eb6142c0ce83db02f236041158dac8007066c30f8d67008206bc6d383f7064a36a421b845101261b0436585dd0bae11ec0d8879d000506c629583f7064a36a46d287f309da147c00141af8c3e359c0208453035e369421d8044835f066c6b3800118d6362c08f8d6f01ca05d40d78da9086e1c8c386852b092616ec0e441af9ace066c0008c6b023e35bc0728d8b07fa014402083910b660dcc1e786c5092607b20cdc61f1ace0104686874d1b4a26a43a286b50d7e10cc21b806d0bae36a40c08da708a611f4295819b1b5a1f8c0cfc9b91b0213b42c68d8a83371a1c6c5418187de0c920b8cd6702be14c401c407584ee09f403a8da0823b163c42a86e4822b12e40b681151add01ee1128001043e014403d804f1b4e114c2958aa902da36b40b8811d0ada16941e483cf08660e0c23b8df907b1047629584531b2e368408e861f0e32368c6d08d9708a6017c6cf81a9047a060423b843307920a4c2da856504aa25820c0c08104c61d5c3ae87551d521c9c2fb8f2b06820a1a08ec47d0eba1c9c08e8d9e82e336846d7862115861a642d9862b0bd60f220b6c4ad09720e046d5415b8b4a0e92027c04f071e0fc41928da902b60e94706846b02da05c41e481d50b422ba20b8cc370af505b61c780551841056e2198437079601546a4414d9ace063c0c58d6f1b1636040ac835e809f14ac6d2804f02b605340b880d51b4a14ac6b3800107ee0c947068da90042020c228843500f6362c08f87231ade352402d87b902ae0d7c37386fb0e0233dc2eb841308f6170c2fe861f089636ba0adc04f1b4a14ac6c5814d07ee0c940ad8d6f0faa047c002415b9b4a36a421a8451010614ac6b3800100b605d43918d49010a1ee40ab835f0dce1bec380825d19ee175c06c841308f611b42fe8dae829b343409e80e91b5104f66fb8957069903a61fa8324809f359c6d280491b5612640278d6f01ca362c29c817508d60bac0ac8d81031603a2027cda51b56359c24c80490a7211ac0c7804f02d603a629484ed09fe1d446d4404f8a72362c6d28dab1ace1264074812d009e04c61fc88fa809f359c000815f02b235246c0804d015225c402740e99ace045443a81591b01037e1ff8aa8815b0fcc0568d0c81bb10cc21f819f08ed00e64d480390d7636b4285882881b7097406c40ad886610fc6d484510e0d00e601c89a90d6e1aec361850b01262e3c1ed8433074d027623587e3031636a404e8520812b3d24686407788023432027c7ab088d011649d8092804f10ec02240058002001400e840100f500162008d67000236040ac804f17a6365c6a482251b42009c2ca8da2800300046a480db1a1a03746d080051b5a362c6cf806b80b205e422a8f490e1100066b380051b5a362c29884550082057c03b8da5000223c40494001800203142198437177a36a2000c0050002195427684ef00d6055c0028dad08aa00040a68da3030a367c04a8d4901b603746868da11b160c0429883690a16068204ac0df00d701ac6c54077887623c4379406b800a36b40bc8531033a00146d681790a62115437c80118ed6146a002c0011b1603bc0028da5012a34346fb803f0d6a1adc35d806d0d86142c0088d8100ee1bcc035819d1a9214ac06e8e111b4213b41b4813b1b4603a405640779b1600446c081591acd00460028da5012a34346fb86b50bba01dc00080c101e6053c3f0801081bf06046c5409d89da1fca04acd8b01b635240c080051b4a036c6a480770002362c07786f30d8201b404a82f3029a04c46b7881f1b01025606d8d49000a369437986c70a16037c6d080011b1603bc03a407780ee025406d816c812b01dc6c08157000a36940008d8b01de34346fb803f0e9a1ad435d806b1a9201b428580dd033a368429583691c22368c27682f3027603a46b7407782ae00146d280011b1603bc04a8d0d00b237dc3a68ab91a92037403b809d1b421e4c6cf8da908a21c2204ac157000a36940008d8b01de037c06d8da11a9210ec37986c70d96142c2eb85c91b5e079c03ac2e11b4500160028d0d01b605bc6c580051a1a036c6a480951b5606041fe807510e502560028d0d01b635246c58181000a343404a8d8b000203bc29980051a1a036c6a480df1b4208fc39040ef82ee05d46d180ad85e635ba04ac0db1a9201046b340059b1603140568d6f012a36ac00281b11b4d0016258800481c317546c040959b1602b46b7817500d201643ce8da708a6038406e8da1012a321a056c06900b2362c00080c105e603bc7a0811b1b460b146b3812d00761e747ae8da70d6a114c07080dd015a36846d4808313c1004627687f31b51000609e8dab02b634340cd8d491b1614cc06e8da1035e369c22980011b5e1884366803b1acd00060ad8d0d190e06bc6d384530336352409e8dab1b1614cc06e8da1000231fc64086bb0d7e142c2eb8c7d0c3e07840088da283c30314060813103c21b8c29f85810d3a1b4c27e85ce835f06bc6d280c50363)))) (q (q (q (ReplayFast.packedGroup 6 0x1f8c6c080e702e605646f1813a808b00346d28df70d76142c229805f0042362c0448d670002053406c825d008a04fc6c0404580fe05cc0ac86e68043362c0068da5000236b422a81790a6200e40ce81570efa02a468680211bee10a4008c6b509da004201cc00d1b4a002437e8ab91bee343401c810d1b4d00e637c800d1b4a1bf455c8df71a1a3b4c6d68d8b0012165c08a816d065e00160028d6e805308946d0400d9ace00340228d48801b00241fd8001087e2eec02a80a907220f2c2bb855b0926359c0068d0d0076055c11d80891eba1adc35685070202038c0098365038e365a006c055000210fc004839107fa31ac1e5857709a2135c2d285b305262332004c0511a9200240268053001a369421f83f300710036043805300a23524004804d005236b40068d811b56359c00080a9087e10c46d2852d093202742658673009e024c0bf409d9ace039c3b186ad01261b92029c0511a92002402680291b5a36ac6b380011b4e12b402980a9086610fc6d2859703e62422029c0291b5a36ac6d384ad0012359c0068d8101ce055c08e80df1b4900260148dad080a0022014cd67001a360407380511a9236ac014843f1b4a014c68680930db5014e01480511a9210fc6d284331b56359c0298da712121cec3ac872f1b15014e01480511a92014c0528d671b5610fc6d28499086200346c081311ace024e0ac8d8a80a701446a48029087e10c46d280011ace00346c080e70866014c05381571b561b9417186bb1bee3434370857112121cac6d340539ace36ac24c8049004201340298d0d1b2e37dc35b85090d5a24241d681031b4e06f44ad85af0e2d00a66b38467001a36040288d490052008402684291a1a13b42ea8d8a805300a46d280511a920004054808782ae362c6b38dab001a3604073817305d500a600680511a920004013c16b0f6500360288d49011200040068dad08ce13fc0c580d904ba009c0ab87e102a2007407980a9014e0ccc219823b0e6a09d46d78da108ae0882013cdab00a235240068dad08ce13fc5e38da51ace126402480271ade362c2998816804f00346d6818b09fe119c044800101da1624013881d025a260c014402780a235240068dad1b1613fc2c480ed08ce2f1c6d28001011236ac02680270866110404385730bd21cd433240879ace12640248383072e0ea46d380578e761d64397402780a23524026800d1b5a13fc0768467031602240e78bd5020e2342006c0511a9236ac2028d670a5a00240498d8b02f2015c0ce86fd0df23abc30188c51ade061c076800d1b4a10fc013808900020364043842a801b14b40bc819d0dfa180c2fd86f9011210146b380010dca002c006802701b61d4a049c0511a921014004804d1b5614b422a80891ace00040ab877d086610fc6d28049093211dc3ac8ed31d5e1cec301858f118a0ea42658da71ade0e0c0f584650ef606cc163897e810f170c12e804d039e00d411d81a50662367c11a835500e9015e2978d6707060e441cb8da51b4e1264256832880a3359c022c0031b1501066b3800382be000a00ac40d009d00266d58da90112359c686803b000214b422a8f5d0d6a1aec35f8e871d22177c28c85d7118a11dc6b78433004e00546d2858f1b4e200c6f9860b0b8613b42b68587001236bc06c825d08c5009e743852d1b5211942348da71b5e12b41ee85750cee132200acdab0a5a343422a8d6700763d7435f85d708ee10cc35d8519177a13b4523801507920c946d381d5095a132200acd0d1b56359c01d8f5d0d6a1dac296845507e2369c25685168013359c0c380e11b15000e0018da10012343411f864c800708640014009843e000e0048d971ace000c0738d81010e03946b78015008200041128c6b1b42047c12181551b56362c36485330e42041439380b502f2368c1458dad0e6a009a004c0090c9a3432004c08b0b05000e00a8d670082022c0018d0d0e8a26a432684330d6e08ec356810101fe124c16685830ad2015a001c015001206bc00140398722315c6f94003802a000c6d580091ace01046d380390866011408086d90dc201b42ec80511b5a12b429684c680a30e446b3822b033d011601c8433002a0144004839109260ffc1e540399b4e114c00a80031b56359c02080930d8a1b2c2fd85d7020211dc25f80de8013000c6b380411b5210dc04986c50bf6002408040278c4236ba004c0151ace01046d58da9086e1d1468680510926024c36585d708a2022c23b84bf0692369c1c783f30ddd000e6b38041000634340048da917162e3a004c0031a1a12f46b380410116002435a86b700da1ab40808d8b1ace00541d08171007236b429587e3181616346c04003897a00541d08d67000201441fe8c6b1b16047c6b780271b4e114c0228da90722000c0ba80410e46205c2198c4480070224001852b0a6236b423387e31b02216402d8d67008200040498c1d027209741a88da2808b010421b80930e1a1b1475782a1096a126a013c0151b160004635811f1ade05d46b3879d1b5a06042988da9086e1c8a00acda50de61b042ee86c50bf61d34686843b1ace010404580451b560054249802701fe06c46d383f7009e0c945548da9088e1fcc54988f90a1e05a404e8dac83631bcc362873b1da61b0421d807d00be0e1407883ab0a06066e0dd8a7e804f359c07280e70725) (ReplayFast.packedGroup 6 0x437e8759033a06846ff815702b20a0c0538d811b4209340768c7903ae2fd41f34021801214c40bc8021005236bc0138eaf0dfa0684134836a804f359c07280151b4a002c0138008805309ac6cf40219ace039400a8da50016002429880031b52116c0bc808303ba36bc010847b0eb23abc013cc5900ce369a010cd6701ca00546d280090a6205e414181a101661bf46d38eaf18b100560208d49001214c40018da908b605e421a813d1a1a0e8423b875b0a1606740ab87b88017002429880031b52116c6b380211b4e002c6d28049070e10d409e84771a1a1d641fb873b12d636aa005c0211b4e01046a480090a6205e46b3800107e6343400580ad002900860208d49001214c40bc80031b5200041c480271b4a00846d584ad12821d1c769850b0eb201143764027800636a41c480090a62116c21a813d08ee34343ac80051da62502010c0411a920024298817900020ff404a86fd0eb201140ce401582ae1eca002c009095a045425c816d000a36aa005c03b0e063d72004c0031b52114400a8da302ee000c6d480831ace0024686803b04d23a62004c0151b4600240108263005100260048dab1b5a000c6d48d6700b6002c02f8d6f1b4e00e46d28499004d00866d680211b5e11bc00a8da302ee000c6d480831ace000471b872700823524042804d009e055c0ac80a71b0208ec0c580d904ee0a346d0404f82ee000c6d480830bee1be41708028804300840208d48804300546d1827102ee000c6d480831ace008468680590b8900860108da5002a368c13880091b5636b401c8da700be05dc0018da90106000429989cf0dce175c022c15701ba1eca01cc3f30dfd00860048dab000636a46b384990042016c0058d6f004f10d40018da9070e359c02483a90e6e1cf42ee82e308220404276815702b231e46c04021801236ac00a8da3000636a4041817704e2008468683871ace12640248b351e7217ec39d8ea9075210cc21c8d490efa073c0ab823b0dca004c0588d9e8043016474a8df6802b00246d58dad000636a46b38001008214cc6a480850e6a36bc00a8d0d007604f47ae86cd1b4a1ad435f862100aa2ee42eb8da101ba02ac0df823b1b3e365c0d480b0802b01046a480091b5614cc6d680031b52359c00a8da70042369421a8057004d00861ff8020804f10d44844021844a00240208d49005636b46d58533002a369c02f8001010a1cd46d780031b52020c6d0877504ca188419e875d15861c9c2dd828f0516087c2d98367032a365c4a888b30a3e387c47485fe802b000404287351b5e06440018da908d6005406c825d04ea367c6d087750c421d74104856f1b4a18141c783f30e490056001866f0f4900461ef89e10e3d00266b38dad0042343401d8f5d0d6a01b47488ab9000636a40048da708b2017c04180411a9200446b780e502ea042c2fb8027031606446c08da3068e0b9a008cdad002201046a48055010a005455480091b4e000c6d484590712359c0108d0d00763d7435a8e8707b2199c55c805f097a020c63f8c81031e009c0b980ef02ee36046d180ed16ba0bdc3588035034a121c2814027810a000c6d4845900be020c00085f704ba03642378daf0346367a010c011002a00246d38d67000201a41ca80411a9200e4013815702b21ecc6c084330316000c6d4851f0a4e13b4237859b00420b5a01cc00118d6134403d4027808235240088395000636a40048da708b2017c04180271b02062c01c846f1b5e00a41328621067900e60428069000636a41c4845900be020c000852101b213b412e8f390dae0e2c3738cf70e96142c20883d900ea11d40fa833d1b41009e0008c6b023e04bc0138d671ade039403480031b52116402f8433007200843378da30ede367a01cc9ab0e863a3415f4021800636a402f80831b5e07d40678da08023000c6d480091b4e11641c48da5007200443ab86b700420f6402f80831bee25b4686839b0c3e15b412e860114aa36ba01ccda5002a000c6d480091b4e11646b3852b086a04f423b8d0d0eae1d6c361850b0fae35243dc8bd302ae047c1af8d6e8043000c6d480091b4e11643a18ed30eb20044295834a8023000c6d48cf7002100561fd801507f636940018da90a5604f403b40159b4a000c6d484011a1a37dc35a85dd002309b43f9400987ea1e742358e0d0732005438885ad001100364bc851e801311ac70683990f3a103427040039ace362c00480031a9100260068da701d20022006cd8b002210cc6b3800d1b4a01146c0807f01ce05cc0ac804f00720084044800104ba03640c882691b45013e229838500be01242fb8b351d021b6439b8ed301fe0eac0cd80f0808b00e40088441001231fc64086910a6a1f8a01cc011001a36942298d8b0866359c6d6803902f214c40ce847702b21d6416c8d811da6343408a8596804300442298d8b0866359c23384191b5a00e40bc8531033a11dc0ab81590eaa36041978c791add00466c5800d1b4a359c000802101aa113c2338dad007205e4298819d02ae05643be80a91b02343400e8df70022053a010c0211b1600246b380451b4e37cc192879309da0fdc6c085d51a190116010800918fe0114686877d039e013c29a816b05e213fc404404f808a34343be80210fc605aa022c00d1b4a00842868d8b1ace10146fb86b51d0e01b42cb80450a56)) (q (ReplayFast.packedGroup 6 0x3b4c090870916e205d45bc404d8422081c00d8079016601346578c61192e02f40028cd5019f170c30a404d80be07ec31f868f001e0132028c65b0cb2197c0288a868193196432d8b550cba1a3c32f89910f7a33142268166809b196402640bd807a196432f862113e6099432d865d021e3d740de86bf16aa2c042eb85cd13f21dd205ace5b038d02ce2d78034815f0f444d58b9a811331cc632871918dd02165be801b17122dac121868f04b6197432c865f045a09245b6407984222e32028c1bd134100b60168b9500962df201fc1750155006e00d8034805b00fc01e8c6880371a3c028801b0432096200dc22300a21a3c31f80890956190c2cf8085003600b432d86590cbe07a464b8bc118c216bc18c82411c5a1efa028c20d00a2035434586590cba16bc03882230b7a0df406d812d019e07241fa8b8d188600046628cc704de335438c846919a2332c298813c80e301e406a40518432083406a80790446196432e80db00a207241fa8071015e02d46218001171a31846608cc702ee114c05940b580022e346308cc5198e069c1c284b708a61bac05e8cd501c61f4408d8cd109723002057c2df00022e34630876504ce325a038c63b0c8602bc1008071031e062c0008c61183e33041198c00815f01e40c680c880e302bc66840518c8204ac038818f030e063408984ef00a2034a038c2810efe036416f833b188600045c68c61199e1d9405a836b00e1036e345828881b318ec32182fb0efd035632c85af0526232a069c6430cb233046688877063502be321865901a63304057833902920c52069c531188503260c881890cb2197432f8b8d188630046688c1f190e14c435a86bb13c62bf4748817d09e205ec0ab8c330191033e18e82a7052a1a2c1be874f0249014632c8314809b18541d18cd480932e045cb8579174d00d60678abb00a200d455f80d301aa01342dd8359158500d606980d914de036c01a82c304e601244a78ab6806b00ac4d88049156e20940698a45056229fc3f781b9074203742d380350659037601589b1009a24045ef88a30dea2a8a06dca07005626c4157866900922adc3f78a810f220e8424b847f081a2a8a06cc04d00ce12f434b80490d02035432c80d914a6211c44d40d993120132069c049156e034c01589b081ab00ac4d8805101aa24144b140d58be6013434488a501aa2b0c54d8475155d035602680d5061e228a06ac5f31536013406a84dd1145035606a8545140e03640ef855c81b30abc554866b0a4903562f38abe81a7144c4b140cf8b5a0132065c2c9066d0326553891e816f02dc42e409d83d6017e33d805f043624ca02fc02b043619dc33189d1013a25f40ea88430cf6017c25e88a303a21ffc11681cb0785027633b86630fbe0a42034c09d18bd008e01180688023008c00840bd8046084a059c023052d02c60118752815b008c06940ab80463a02053c0231d31027601185048137008c79c4099804617da04ac0230d4d020e09288ca8103133c0334035806a103203fc7ef0b961e7c24b875080fb16a459f85bf1555008e01186770cc6210201bc0bd03720b3c15680530013002413d402380fa01fc0118807100a214c166886f006e0274053407f806e1eb203ec02b0fcd00de437802300fe00dc40387cb00fa02042dd888d10d100de041816e806700dc0c140158136028405282dd0282050c36a8015006600dc14f408381061a4c0528853105611d443440838cb2020c04c8690810739e4761808301022fec65185990dba32a203fc6950106020403f8e7919461b7429e407f8056029a011c09510de008c03f409d8f8239e203fc09510de019c26e84cf0f29008e03384dd09b2008c03f8787101e0274053c24718c50276040830280ff01fc03e888b110d025604e809510de029c0418de51081029e3cb884b00ce135c03f80830fee3794416409d812a211441d848500fe020c27d4095812a21ba04cc02b048d025601582470d062982049c0930aee244411340938bce14dc1ae87d907d900d62468489091600cc1728034810f1f7c015823913c501ee04480c901961cca03bc80b13c500ce01985e70ab207fc33f84aa80eb2f845f1869080db176c5954067863e019a034c05d1359019e2df88a30d2e058c096405f836a075402f84bd164a1ebc58f405f836a00ac02f81290e7e271c57887f50932308a02fc9330cee168c2dc405b805627ca02bcefd02b218f202ac25f03522e4a004c8270011014e46a83c0806f154c01b405180922ada027c03d105e0d8a024c5b50091013604c8ac480932b142d2836e808b260c5994041837a076a004c0090179009e013894c8073314426984d5119500a6154899a804f0d4c515402195222d3c0cc8936802b184425d400b8a020f8a004c54d0306074c0f28833084e00d2002cb6f007a1ae2001c0a104ad00066c58001001205e402085311a9200546d2800308661ecc0ab819d0dfa00140208d49002a3694001843300aa002c1c7815b0799000e0208d49002a369400580090a621434001805b00b2017c6b78d0d1b4e2f4c08f8539044a02cc6d08daf0c4221442d583a4800700240018da9004a00546d2800b004235bc013800500ce00a46d740059b4e000c6d4838915723b4c6b38941000a185c68640278082352400a8da500aa0214004853102f214340018da91ace) (ReplayFast.packedGroup 6 0x17e33582af0d4a386c16881bb03820d141a180f700be01f417f803480bf12146f2863908e60e34055405d813a265202cc09d13e90156244807c805b054c0f140258d0200943b98183073a00b40c140518912122c32881fc80531a040148000809f0d843c6404d87ce01f2024c28312c9011634e82c103d620d44cc831f1195010e21882db094e02ec03283b1022100fe26c803480030004129403d80020bc201dc001184d00660008018805f00041bb402d800214ea014c00116ed00960008656803716fc00d402393ea0ac4536401b8772006c3fc80c68037017c2df83b90ff2232a00bc5e70e722ccc0228735095d0026161800880230a7407c40078ab200bc16480cb02460a92000c00100e200d2000c0350b7a0002002c5bd006900060088025190e1af43938001063a0c3401a8023009a036c00280070036005c143826117ad005e32d8051010e2a22003c023002e00d401280db00020c340088c870cb2001402c86b503d60a0c32f800700ee11cc0cb8098800f196401a804d005a16bc0128001061a008c00b8011190e1adc283800500b21ad401d803d000e07ac5b18c390052013a003c285000e071c0d582d080770a0c61a83690c4202c4044402d843a000200dc6590cbe03844d080d114010016000821d006a009406d801100020c7418680170046013432d86590b5e03845b18005187230d4027801b017e00a601a8025002e008c334804d187209843108011190e1ad4743800100b2150c3f7857d07420f54229859708060264090810917e1006e00d868f04a9001601a80db0cba130c01a80db000a19640104005990e1ad401a868b02ae0a243bc8621000a32446418c770e3201ac646400580361a3c12a865916c618845dc805904c202c40148005011100a60148c9a800b013c32e803b0cb21a3c002823d00aa04644b980d7041e0adc183807e805332ac38c8ca6804b035401a400180521af439386b5009a008c0088017003608a401a85af0c423354000826100b2196c31d86430cbe00946218287016208ec66883230e32330417d881d0c8a3002014c0110d161a3c7ae803b00e9009614182850d7a1c9c35a8c430c4202c41468cd519a21c6466040178036004401a8023009a196c32c865f13e6009411485af0002098400b402591920044011804d004a098464386bd0e4e0a2c18680290cb2197c4f9865b14661f7c51440298cbe27cc0088023009a00941308c870d7a1c9c145865b005206f45ab40298cbe1a944f94025987200a40128f5d0d6a1af435f8e910e4e175c1ef868719063234016830d0fa2324413284570eea248c0cb80a6805b197c4f9832105be0bb45fb81750462042c07582d0805330e400d868b06ce0c2c1bf842f004a3d7435e86bf0e4e175c14789230d0e02e46488c8d08fa0dec39a402580762f5a00bcc870d7a1c9c145823b05262d5406481a50b621f32008cb6d004a23240148b95006a004421a8b9b0b5e25ec0148025009a2e0402e802304c22de40568ba300222e5421a8b9b0cb2197c4f980350cba0fd426d8b970fc6114c5ba816b02e6218406c8087012900460128b79006a1a2c32c865d0b5e00445cb83f5173e14fc3b84011804a01345c0805d004609840568ba308a60dd400887591722005c38c8ba6804b00a45ca802d173610d43478445006a008c2d78621174e01345c0826100ba006c345865916f200945d1871906fe267c5398e2d14e900b60218029024e00b400d804d04522e0401a8023170a06b45ca826100ba01241fa8121172e2db45bc8b7108a60e14072803e8093012401a85af0d1e00a408b4049806a16bc014897b008600d40118b85024e2df411e801b009a08a4347825500522e545c0805d0cb212f41fa84db172e083c71380788087010c01a80230b5e18845d38b85024e2df411e801b009a08a45c0832105be033c0e24043824e2df401a80230b5e18845d38b8506ce033c1744029824e00d41fd8b9f00521a2c32c865d138900a6026803500360fc4014804917022e5c2bc845307f62e7c1148b7d0cba1a3c048840507a222c412d8b6b170a010c057875707ae11dc219816f010902be0d38ea90a0e02d43684091861a2e7c057809116d902be5cf868b0c8212c42568b7117462d740c7846f0a7e0bf2014c035009a0fc45cb8b8116fa069c01181f103861c4c5b5874b015d008e00d8bdd1712013463d80bd0d76146435a86590cba197c06980dd01be038c17a802901ce243c657831d115a03a42398e1b068a008a074c0350036197457e84cb01d1039e00d8b89009a31ec073865d01ba197c32c8029003602f435d850b0d1632bc18e88ad06d631041a28bfd06e204840ce853f01fa278a074c4db1975039e32c865f0cba006c5c4804d18f6039c65d8caf02420c745fe88ad18820daa071c0df01ba006c5c4804d18f600d4345828910ba19640ab80bd0d76142c0718a8314460dac1a2819d06e1038e00d8caf02ae00ec0718bfd188230fc1b589b681cf12fc04840e38036048465d8533187d038632e84c281bf07ac06ec01b061a32ba06cc65b0cba197c4f98b0101fa249a069c01b17ba197432f88790cb2232c00d8bdd007602f435b86ad0d6a3a440ab892117fa039408080d301b20a8461f40d98cb2212446540d38982024205ec01b1eba00ec5ee407987420f5422980f10806))) (q (q (ReplayFast.packedGroup 6 0x3604e805d005603aa002c05500fa0034001c07d00990006069800300ea0224042800101fa2a340434001804e0002001c005000602445ed800500020a6c063831d10360952002c0350b6e00640104001800a004402d801d001e001400880bb0c7a000403c401d800a004402d801d000a004400780ad015e24c4035402191fe027200cc01901390046053800f010a0044069807519160242008c00f00ea00ac002800100220274009c05900820172008c02b010a16dc0448059069e2302007c00f0022029c0028085012a004c02e82850042182412540218022003c0028085012a004c02e80d3037a0076078809c8027001c048802b00b23be40dc80130502007436a8064803b293c04e85f104a9004e00380910056016477c81b9014e17841a08049016a0dc40b7816b011602840978f210352004c03288130196293c04e85f1111e11c41d086230b8e10f2009c23b02ae170c01e82350d3e1c6c295850b0339004601580590026005c2a680111df206e41ab8034802f280c04e8017003306f402e40179df20042009ca0300ca00ac008800f00ba08bc02c8013014e0324122401380ca09fc05f4011807e0242007c0050131002e3568ea90c7a3be40238039018e0ac42498157094e0ef4080847f013a004c09b8b17119e08d4790400986820c9c20484fa800f0014000c0110002064c1138215002200040c98227042e020c0088001044e00841618337000603b40ec8006800300440108b330bce000c04580011c42002405180970172237414080768013000c008802100020b0c19b849f0bce01ec00380f501da00a400786470106082c10286d4800f0b0c19b849f0f52179c03d82ab0066003c00580288003004401082c3066e127c2f3807b0006001c00e803101c2000405480c50031000600885e700f60084003803105860cdc07a801d1666002404f8983002e106c2f3807b000200f411b85c105761a7a003c003004a001c189808c804b000c1618b3305de179c01282ab012e088c46e402180060044010802b00b2036403a40218bce01ec0108653059612ac025833505a600dc0608097135e038c469404b8042194c2f384ab09420b4c01bc5e7009e02e2010c5e702c20ccc48d80c3053209f446e8193009e0fb2008c02100da0042010c2c30041004601b809900ca01cc0158089000602c405380750012027402c80c70022017c0434021806e000c05387a9066e0ccc3e9833b06da0354010403781320024032809d016602fc3f783590be602f2004c0d30012124c2d980528013000c03a85b30012019401b808501320b7c07e8bdf107e18dc15a82b30c6a18c40dc804b0742152c05380b1017e0cac2e5857f0a3a0e1c0344037859a01840424009859a16cc0318009006d014e042802b00b2000c03a80a7016a17c41668037058606dc18b885701aa021a01bc0610006016403a808500e60abc044803700ca03e435281b900a6031c04a807f019a12142058541162e07bc0ae8a4080ff1a1402a84b3128a1a7a030c00300b2035c03a404588fe247402a403f81e2005201dc1bd01a500b602c81bd019d007e49280c6802b00ac07780148033208c399401580ba000e00c804502d605040a18015003e019401685e703f20a643578002803f05ac06f8089090a04bc58b8a03012900560b580df007e0064022808f02d6050c0fc8685007601fc04e8333003e195415682c30f1e01b44868065002a024c030878c811f0ccc0b580df011e0af402c816b055a037c09780a500ca0b3c58b81b90b4e0252052c019057a0164156816b008a1a1401d88f7002b179c0fc8015044d00fe24280888033029401f8087003202dc03240cd811201b43d340b7812a102c6f28088807f25d4097803f010e3cb404440a581be019c4ba809480cf00140334019800a0064017c0670129000e00188d08033179c34280a5003200143f5869f005e036a03fc07f0b6603340328a030b4a03a405f407f81be05aa033c09908ea021a01fc0df12e9009e0338027061601cc015806701e60162013c83d0056019c02c8067053602dc01f8791007e18f416a85a5013a009c61482b900fd03e63c8807281e700fc3c840b7816e03c62db8034816f019c14d802b017e016404e851300b9019e2df8034807f00fc0408067039a00ac43c406780ce00fc015805901fa01d2033c081010900fe34e853d0d3a02dc063803f00cd03be04e80eb920a0162040c5850102031a074c32b0a920252073c055094d0396043850f0111013602a804c80fb108403e40e3884e01f2070c14b00f9037e0a3807c80870edc02140dd8bca0be2016c7390059036e46d81f680c7209c03140d9810a035e553807281ab251406340d38056016205cc2a30405013e00380a3087e013a03bc33b05860cdc1b5812f00ee02e40b240d18fea0192067c2cf00b1032e0a2807c819306f42d2809d813a2d62011c09d0045020e04e8082818f0274465406d813a01b2013c09d004d008604e8020817f02745b140bd813a0c1205dc09d10c102e604e88ac811f027404740b5813a21c2058c09d10d502be04e8934815b02744c940a7813a2a4204cc09d16d1025604e8ae8812302745364089813a2caa043c09d169d021604e8b0c80ff02744aa4079813a29a203bc09d11e901d604e893680e30274472406b813a2c2a032c09d16cd) (ReplayFast.packedGroup 3 0x1a82002c0130049000e0068005011201d40088007002e000c043895d0121000e0008017013a000c00c8064802f034c00b8005001a00440038025047600a403a8089090a006c27c80908037061404e88ff0376121428a80b1012204cc647833f003613ec207827880530044003802500ea00740484017800201540104005802e034a001c003000a11bc06e4027899a01441d080d0804b0044053402181aa0002009c02b013a004c4828070802702740098098803f017401d809c803b015c1b6401b867e0d0404e88ff0376070415a80aa803301543064011800202040008011003600d2008c01f005d003e26a824f11ad)) (q (ReplayFast.packedGroup 2 0xac02c8091013a3be400f80270951002e00a8011001a0c6c0488025067e0d040018095000202240588035018e00e4128830901ce011402c800b080e026a006c015004a02740488003012a14ac0008089016a02c401a80c70072094402180e7008a003c02c802301ca01bc70e8407034a0dac374802d026a) (q (ReplayFast.packedGroup 1 0x94000800500ba001c015809100b2008c1688ef90042007407d80f7037611fc02a833f0012323a002c00b04760012005c015000200d4001800b010e) (ReplayFast.packedGroup 0 0x1a85bf01e2000c04a8067006a16f400580750022027400180950162)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30440 : (runProg 6 (evenMask 217) (s30440,get4 s30440 0) p30440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  intro h8 h12 h28 h30 h36 h40 h46 h54 h58 h61 h63 h64 h74 h80 h84 h85 h94 h104 h107 h110 h116 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30440 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4423 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z997 84),Z5441,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u116 Z1864 116),(R Z6194 u28 28),(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z2832⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4782 u12 12),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R (R Z5631 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u57 Z2086 57),(R Z6412 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5001 u36 36) u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1392,Z5776,Z1392,Z1392⟩,⟨Z2339,(R Z6719 u85 85),Z2339,Z2339⟩,Z3475⟩,⟨⟨(R u7 Z722 7),(R (R Z5291 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5978,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u116 Z2640 116),(R Z7322 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4507 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1013 84),(R (R Z5487 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1905,(R Z6256 u28 28),Z1905,Z1905⟩,(R u40 Z2888 40)⟩,⟨⟨Z290,(R (R Z4847 u12 12) u36 36),Z290,Z290⟩,⟨Z1222,(R Z5668 u36 36),Z1222,Z1222⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6468 u85 85),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3317⟩,⟨⟨Z582,(R (R Z5041 u63 63) u127 127),Z582,Z582⟩,⟨Z1443,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1443,Z1443⟩,⟨(R Z2449 u107 107),(R (R Z6886 u74 74) u80 80),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3546⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z5350,(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨Z1712,Z6016,Z1712,Z1712⟩,⟨(R u116 Z2694 116),(R Z7578 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4044 u12 12)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R Z5524 u36 36),Z1082,Z1082⟩,⟨Z1960,(R Z6308 u80 80),Z1960,Z1960⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z320 71),(R Z4894 u12 12),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1271 121),(R Z5705 u36 36),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2245,(R Z6534 u28 28),Z2245,Z2245⟩,Z3372⟩,⟨⟨Z628,Z5201,Z628,Z628⟩,⟨Z1556,Z5839,Z1556,Z1556⟩,⟨Z2507,Z6923,Z2507,Z2507⟩,Z3642⟩,⟨⟨Z884,Z5375,Z884,Z884⟩,⟨Z1755,(R Z6062 u28 28),Z1755,Z1755⟩,⟨(R u116 Z2713 116),(R Z7696 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z4239⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4707 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),Z5578,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R Z6362 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4947,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1352,(R (R Z5746 u63 63) u127 127),Z1352,Z1352⟩,⟨(R Z2289 u107 107),Z6592,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3420⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5256 u36 36),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1603 u127 127),(R (R Z5867 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7073 u74 74) u80 80),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z3725⟩,⟨⟨Z907,Z5401,Z907,Z907⟩,⟨Z1794,(R (R Z6130 u28 28) u74 74),Z1794,Z1794⟩,⟨(R u126 Z2800 126),Z7812,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4470 u36 36),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1001 84),Z5459,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1876,Z6212,Z1876,Z1876⟩,(R Z2850 u63 63)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4812 u12 12) u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1204 u20 20),(R (R Z5642 u63 63) u127 127),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u121 Z2115 121),Z6424,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3197 126)⟩,⟨⟨Z512,(R (R Z5011 u63 63) u127 127),Z512,Z512⟩,⟨Z1423,(R (R Z5785 u63 63) u127 127),Z1423,Z1423⟩,⟨(R Z2346 u110 110),(R Z6794 u85 85),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3498⟩,⟨⟨(R u71 Z745 71),Z5299,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),Z5986,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2646 116),Z7367,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z3976 u12 12)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4539,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1017 84),Z5496,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1919,Z6268,Z1919,Z1919⟩,(R u116 Z2911 116)⟩,⟨⟨Z295,(R Z4864 u12 12),Z295,Z295⟩,⟨(R u84 Z1226 84),(R (R (R (R Z5679 u36 36) u63 63) u107 107) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6484 u85 85),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3322⟩,⟨⟨(R (R Z595 u74 74) u80 80),Z5045,(R (R Z595 u74 74) u80 80),(R (R Z595 u74 74) u80 80)⟩,⟨Z1464,(R (R (R Z5815 u63 63) u107 107) u127 127),Z1464,Z1464⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6890 u74 74),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3551⟩,⟨⟨(R u1 Z817 1),(R Z5357 u36 36),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1734 u36 36),Z6028,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u116 Z2698 116),(R Z7591 u28 28),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z4094⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4640,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5541 u63 63) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6318 u80 80),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4902 u12 12) u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1279 121),Z5713,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6544 u28 28),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3378⟩,⟨⟨Z641,(R (R Z5207 u63 63) u127 127),Z641,Z641⟩,⟨Z1574,(R (R Z5849 u63 63) u127 127),Z1574,Z1574⟩,⟨(R u57 Z2518 57),(R Z6961 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3649⟩,⟨⟨(R Z890 u20 20),(R Z5383 u107 107),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1759,Z6080,Z1759,Z1759⟩,⟨Z2738,(R Z7738 u28 28),Z2738,Z2738⟩,(R (R Z4249 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z4727 u63 63) u127 127),Z141,Z141⟩,⟨(R u7 Z1143 7),Z5584,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z6370,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u1 Z398 1),Z4958,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1361,(R (R Z5752 u63 63) u127 127),Z1361,Z1361⟩,⟨(R Z2293 u107 107),Z6620,(R Z2293 u107 107),(R Z2293 u107 107)⟩,Z3428⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),Z5266,(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨Z1614,(R (R Z5872 u63 63) u127 127),Z1614,Z1614⟩,⟨(R u116 Z2602 116),(R Z7142 u74 74),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3732⟩,⟨⟨Z915,(R (R Z5407 u63 63) u127 127),Z915,Z915⟩,⟨(R Z1815 u107 107),(R Z6148 u74 74),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u126 Z2809 126),Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4479 u36 36) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5466,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1893,(R Z6236 u80 80),Z1893,Z1893⟩,Z2863⟩,⟨⟨(R Z268 u8 8),(R Z4824 u12 12),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1210,(R (R Z5652 u63 63) u127 127),Z1210,Z1210⟩,⟨(R u121 Z2128 121),Z6446,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨Z519,(R (R Z5020 u63 63) u127 127),Z519,Z519⟩,⟨(R u84 Z1431 84),(R Z5792 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2403,(R Z6839 u28 28),Z2403,Z2403⟩,Z3505⟩,⟨⟨(R u71 Z751 71),(R (R Z5309 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),Z5994,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,(R (R Z7452 u28 28) u80 80),Z2652,Z2652⟩,(R Z3996 u12 12)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4562,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1038,(R (R Z5505 u63 63) u127 127),Z1038,Z1038⟩,⟨Z1923,Z6284,Z1923,Z1923⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z309 7),(R (R Z4870 u12 12) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1242 57),(R Z5693 u36 36),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R Z6496 u28 28),Z2198,Z2198⟩,Z3326⟩,⟨⟨Z606,Z5052,Z606,Z606⟩,⟨Z1485,(R (R Z5827 u63 63) u127 127),Z1485,Z1485⟩,⟨(R u40 Z2463 40),(R Z6894 u74 74),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3610⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5362 u36 36) u63 63) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1740,Z6038,Z1740,Z1740⟩,⟨(R u116 Z2704 116),Z7601,(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4661,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1121,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1121,Z1121⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z6328 u80 80),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z329 71),Z4927,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5731 u63 63) u127 127),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2281,(R Z6558 u28 28),Z2281,Z2281⟩,Z3385⟩,⟨⟨Z649,Z5222,Z649,Z649⟩,⟨Z1580,Z5858,Z1580,Z1580⟩,⟨(R u121 Z2542 121),Z7006,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3665⟩,⟨⟨Z895,(R (R (R Z5389 u63 63) u107 107) u127 127),Z895,Z895⟩,⟨Z1763,(R Z6108 u74 74),Z1763,Z1763⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7763 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4267 u36 36)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),(R (R Z4732 u63 63) u127 127),(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36)⟩,⟨(R u7 Z1149 7),Z5601,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2024 u104 104),Z6392,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z4978 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1375,Z1375⟩,⟨Z2308,Z6644,Z2308,Z2308⟩,Z3445⟩,⟨⟨Z705,Z5273,Z705,Z705⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5962,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2626,(R Z7251 u28 28),Z2626,Z2626⟩,Z3756⟩,⟨⟨(R Z940 u20 20),Z5415,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u116 Z1847 116),(R Z6174 u80 80),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u126 Z2816 126),Z4340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4494 u36 36),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5472 u63 63) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1899,(R Z6248 u85 85),Z1899,Z1899⟩,(R Z2875 u127 127)⟩,⟨⟨Z286,(R (R Z4842 u12 12) u36 36),Z286,Z286⟩,⟨Z1217,(R Z5661 u36 36),Z1217,Z1217⟩,⟨Z2151,(R (R Z6456 u28 28) u85 85),Z2151,Z2151⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z544 u107 107),Z5034,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u84 Z1435 84),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2423,(R Z6847 u28 28),Z2423,Z2423⟩,Z3521⟩,⟨⟨Z774,Z5320,Z774,Z774⟩,⟨(R u65 Z1700 65),Z6004,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,(R Z7527 u28 28),Z2658,Z2658⟩,(R Z4027 u12 12)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4592 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,(R Z5509 u36 36),Z1049,Z1049⟩,⟨Z1931,(R Z6298 u80 80),Z1931,Z1931⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u7 Z316 7),(R Z4878 u12 12),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1256,(R Z5699 u36 36),Z1256,Z1256⟩,⟨Z2207,Z6512,Z2207,Z2207⟩,Z3353⟩,⟨⟨Z620,Z5193,Z620,Z620⟩,⟨(R Z1499 u85 85),Z5832,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),(R Z6900 u74 74),(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,Z3633⟩,⟨⟨Z864,Z5369,Z864,Z864⟩,⟨Z1749,Z6048,Z1749,Z1749⟩,⟨(R u116 Z2709 116),(R (R Z7649 u28 28) u85 85),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z4215⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4686,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1127 u85 85) u94 94),(R (R Z5571 u63 63) u127 127),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R u7 Z1990 7),(R Z6348 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z333 71),Z4935,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z5737 u63 63) u127 127),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2285,Z6572,Z2285,Z2285⟩,Z3412⟩,⟨⟨Z653,Z5245,Z653,Z653⟩,⟨Z1591,(R (R Z5862 u63 63) u127 127),Z1591,Z1591⟩,⟨(R u121 Z2551 121),(R (R Z7058 u28 28) u74 74),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3691⟩,⟨⟨(R u84 Z902 84),(R (R Z5396 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1788 u36 36),(R Z6120 u74 74),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2767 u85 85),Z7779,(R Z2767 u85 85),(R Z2767 u85 85)⟩,Z4283⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R Z4750 u12 12) u63 63) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u71 Z1172 71),Z5613,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u40 (R (R Z2053 u8 8) u36 36) 40),(R Z6404 u85 85),(R u40 (R (R Z2053 u8 8) u36 36) 40),(R u40 (R (R Z2053 u8 8) u36 36) 40)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z450,(R Z4991 u36 36),Z450,Z450⟩,⟨Z1388,Z5771,Z1388,Z1388⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6690,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3469⟩,⟨⟨(R u7 Z714 7),(R Z5281 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5970 u80 80),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2632,(R (R Z7295 u80 80) u85 85),Z2632,Z2632⟩,Z3821⟩,⟨⟨(R u84 Z945 84),Z5423,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u116 Z1854 116),Z6184,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2826,Z4392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4430,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z998 84),(R (R Z5442 u63 63) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1866 u104 104),(R Z6196 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2837⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4783 u12 12) u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1191,Z5636,Z1191,Z1191⟩,⟨(R u57 Z2089 57),Z6414,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R Z464 u12 12),Z5002,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1393,(R (R Z5778 u63 63) u127 127),Z1393,Z1393⟩,⟨(R Z2342 u110 110),Z6720,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3489⟩,⟨⟨(R u7 Z723 7),Z5294,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z5980,Z1659,Z1659⟩,⟨(R u116 Z2642 116),(R (R Z7333 u28 28) u85 85),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4510 u36 36) u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5492,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1908,Z6260,Z1908,Z1908⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z292,(R (R (R (R Z4848 u12 12) u36 36) u63 63) u127 127),Z292,Z292⟩,⟨Z1223,(R (R (R Z5671 u36 36) u63 63) u127 127),Z1223,Z1223⟩,⟨Z2164,(R Z6472 u85 85),Z2164,Z2164⟩,Z3318⟩,⟨⟨Z592,Z5042,Z592,Z592⟩,⟨Z1447,(R Z5812 u107 107),Z1447,Z1447⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6887 u74 74),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3547⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R (R Z5351 u63 63) u127 127),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1718,Z6018,Z1718,Z1718⟩,⟨(R u116 Z2695 116),(R Z7588 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R (R (R Z4048 u12 12) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R Z5526 u36 36),Z1088,Z1088⟩,⟨Z1969,(R (R Z6310 u28 28) u80 80),Z1969,Z1969⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z321 71),(R Z4899 u12 12),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1274 121),(R (R (R Z5706 u36 36) u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2248,(R Z6536 u28 28),Z2248,Z2248⟩,Z3373⟩,⟨⟨Z631,Z5202,Z631,Z631⟩,⟨Z1558,Z5841,Z1558,Z1558⟩,⟨(R u57 Z2509 57),(R (R Z6934 u80 80) u85 85),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3644⟩,⟨⟨(R Z885 u20 20),Z5378,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1756,(R Z6064 u28 28),Z1756,Z1756⟩,⟨Z2719,(R Z7734 u28 28),Z2719,Z2719⟩,Z4240⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4709,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5580 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z6364 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3021 57)⟩,⟨⟨Z387,Z4948,Z387,Z387⟩,⟨Z1355,Z5748,Z1355,Z1355⟩,⟨(R Z2290 u107 107),Z6600,(R Z2290 u107 107),(R Z2290 u107 107)⟩,Z3422⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z5257 u36 36) u63 63) u127 127),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1604 u127 127),(R (R Z5868 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z7078 u74 74) u80 80),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,Z3726⟩,⟨⟨Z908,(R (R Z5402 u63 63) u127 127),Z908,Z908⟩,⟨Z1797,(R (R Z6132 u28 28) u74 74),Z1797,Z1797⟩,(R u126 Z2803 126),Z4303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4474 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1002 84),Z5462,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1879,Z6224,Z1879,Z1879⟩,(R Z2851 u63 63)⟩,⟨⟨Z247,(R Z4815 u12 12),Z247,Z247⟩,⟨(R (R Z1205 u8 8) u20 20),(R (R Z5646 u63 63) u127 127),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨(R u121 Z2117 121),Z6428,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z514 u12 12),Z5015,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 Z1425 84),Z5786,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2347,Z6795,Z2347,Z2347⟩,Z3500⟩,⟨⟨(R u71 Z746 71),Z5301,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1675 1),Z5988,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2647 116),(R (R Z7413 u28 28) u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z3984 u12 12)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4551 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1027,Z5497,Z1027,Z1027⟩,⟨Z1920,Z6270,Z1920,Z1920⟩,(R Z2928 u104 104)⟩,⟨⟨Z296,(R Z4866 u12 12),Z296,Z296⟩,⟨Z1228,(R (R (R Z5686 u36 36) u63 63) u127 127),Z1228,Z1228⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6490 u85 85),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,Z3323⟩,⟨⟨(R Z597 u80 80),(R (R Z5046 u63 63) u127 127),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z5816 u63 63) u107 107) u127 127),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2454,(R (R Z6891 u28 28) u74 74),Z2454,Z2454⟩,Z3559⟩,⟨⟨(R u1 Z819 1),(R Z5359 u36 36),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1735 u36 36),(R Z6030 u74 74),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7593 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4647 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5550 u63 63) u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R Z1975 u110 110),(R Z6322 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4903 u12 12) u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1280 121),Z5715,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z6546 u28 28),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3380⟩,⟨⟨Z644,Z5215,Z644,Z644⟩,⟨(R Z1577 u63 63),Z5850,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2535 121),(R Z6997 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩,⟨⟨(R u84 Z891 84),(R Z5384 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1760,Z6092,Z1760,Z1760⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7740 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R Z4729 u63 63) u127 127),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u7 Z1145 7),(R (R Z5585 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z6376,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u1 Z401 1),Z4964,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1372,(R Z5754 u107 107),Z1372,Z1372⟩,⟨Z2294,Z6628,Z2294,Z2294⟩,Z3430⟩,⟨⟨(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R Z5267 u63 63) u127 127),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5954,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2611,(R Z7144 u74 74),Z2611,Z2611⟩,Z3750⟩,⟨⟨Z917,(R (R Z5411 u63 63) u127 127),Z917,Z917⟩,⟨(R Z1816 u107 107),(R Z6160 u74 74),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u126 Z2812 126),Z4328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4482 u36 36),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5468,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1894,Z6238,Z1894,Z1894⟩,Z2864⟩,⟨⟨(R Z269 u8 8),(R Z4836 u12 12),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1212,(R Z5656 u36 36),Z1212,Z1212⟩,⟨Z2136,Z6448,Z2136,Z2136⟩,(R u126 Z3301 126)⟩,⟨⟨Z525,(R Z5022 u107 107),Z525,Z525⟩,⟨Z1432,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1432,Z1432⟩,⟨Z2405,(R Z6841 u28 28),Z2405,Z2405⟩,Z3506⟩,⟨⟨(R Z754 u80 80),Z5310,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1694 65),Z5996,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,(R Z7464 u80 80),Z2655,Z2655⟩,(R Z4010 u12 12)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4567,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,Z5506,Z1044,Z1044⟩,⟨Z1924,Z6292,Z1924,Z1924⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z311 7),(R (R Z4874 u12 12) u107 107),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u57 Z1244 57),(R Z5694 u36 36),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2200,Z6500,Z2200,Z2200⟩,Z3328⟩,⟨⟨Z609,(R (R Z5053 u63 63) u127 127),Z609,Z609⟩,⟨(R (R Z1495 u85 85) u94 94),Z5828,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u40 Z2472 40),(R Z6895 u74 74),(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3611⟩,⟨⟨(R u65 Z840 65),Z5363,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,Z6040,Z1743,Z1743⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7602,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4671 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1123 u85 85) u94 94),Z5559,(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z6334 u80 80),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z330 71),Z4931,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5732,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2282,(R Z6560 u28 28),Z2282,Z2282⟩,Z3386⟩,⟨⟨Z650,Z5227,Z650,Z650⟩,⟨Z1581,(R (R Z5859 u63 63) u127 127),Z1581,Z1581⟩,⟨(R u121 Z2544 121),(R Z7054 u74 74),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3670⟩,⟨⟨Z897,Z5390,Z897,Z897⟩,⟨Z1764,(R (R Z6112 u74 74) u80 80),Z1764,Z1764⟩,⟨Z2746,Z7772,Z2746,Z2746⟩,Z4271⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4739 u12 12) u36 36),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1161 71),Z5603,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u40 Z2038 40),Z6398,(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z3071⟩,⟨⟨(R u65 Z430 65),Z4983,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,(R (R Z5767 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2310,Z6652,Z2310,Z2310⟩,Z3446⟩,⟨⟨(R u7 Z707 7),Z5275,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,Z5964,Z1637,Z1637⟩,⟨Z2629,(R Z7253 u28 28),Z2629,Z2629⟩,Z3757⟩,⟨⟨(R Z941 u20 20),(R (R Z5416 u63 63) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1848,(R Z6176 u80 80),Z1848,Z1848⟩,(R u126 Z2818 126),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4498 u36 36),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1010 84),(R Z5473 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1900,Z6250,Z1900,Z1900⟩,(R Z2876 u127 127)⟩,⟨⟨Z287,(R (R Z4843 u12 12) u36 36),Z287,Z287⟩,⟨(R u84 Z1219 84),(R (R (R Z5662 u36 36) u63 63) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6458 u85 85),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z545 u107 107),Z5036,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1436,(R Z5803 u107 107),Z1436,Z1436⟩,⟨(R Z2425 u63 63),Z6853,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3522⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z5325,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R u65 Z1701 65),Z6006,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2659,(R Z7528 u28 28),Z2659,Z2659⟩,(R Z4028 u12 12)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4595 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,Z5513,Z1076,Z1076⟩,⟨(R u40 Z1937 40),(R Z6300 u80 80),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u121 Z2949 121)⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R (R (R Z4882 u12 12) u63 63) u127 127),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u121 Z1265 121),(R (R (R Z5701 u36 36) u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2212 u171 171),Z6518,(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3355⟩,⟨⟨Z621,Z5195,Z621,Z621⟩,⟨Z1553,(R (R Z5834 u63 63) u127 127),Z1553,Z1553⟩,⟨(R (R Z2503 u80 80) u110 110),Z6918,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3635⟩,⟨⟨Z873,Z5371,Z873,Z873⟩,⟨Z1750,Z6052,Z1750,Z1750⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z7651 u28 28) u85 85),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z4224⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4691 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1128 u94 94),Z5575,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1992 7),Z6352,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z361 71),(R (R Z4936 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5739,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2286,Z6576,Z2286,Z2286⟩,Z3413⟩,⟨⟨Z654,(R Z5248 u36 36),Z654,Z654⟩,⟨Z1600,Z5863,Z1600,Z1600⟩,⟨Z2560,(R Z7059 u74 74),Z2560,Z2560⟩,Z3692⟩,⟨⟨(R u84 Z903 84),Z5397,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1789 u36 36),(R (R Z6124 u74 74) u85 85),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2769 u85 85),Z7791,(R Z2769 u85 85),(R Z2769 u85 85)⟩,Z4286⟩⟩,⟨⟨⟨Z189,(R Z4770 u12 12),Z189,Z189⟩,⟨(R u71 Z1174 71),Z5615,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u40 (R Z2054 u8 8) 40),Z6406,(R u40 (R Z2054 u8 8) 40),(R u40 (R Z2054 u8 8) 40)⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z457,(R Z4992 u36 36),Z457,Z457⟩,⟨Z1389,Z5772,Z1389,Z1389⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6708,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3470⟩,⟨⟨(R u7 Z716 7),(R Z5283 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1654 u94 94),(R Z5972 u80 80),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2633,(R Z7296 u80 80),Z2633,Z2633⟩,Z3823⟩,⟨⟨(R u84 Z948 84),Z5427,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u116 Z1858 116),(R Z6188 u85 85),(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2828,Z4408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4453,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z999 84),(R (R Z5445 u36 36) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1871,Z6200,Z1871,Z1871⟩,Z2848⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4790 u12 12) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1197,(R (R Z5637 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u57 Z2095 57),Z6416,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z493,Z5008,Z493,Z493⟩,⟨Z1421,Z5781,Z1421,Z1421⟩,⟨(R Z2344 u110 110),(R Z6754 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3491⟩,⟨⟨(R u7 Z725 7),Z5296,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R Z5982 u85 85),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2644 116),(R Z7353 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R Z3974 u12 12)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4512 u36 36) u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5493 u63 63) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1909,Z6262,Z1909,Z1909⟩,(R u116 Z2905 116)⟩,⟨⟨Z293,(R (R Z4859 u12 12) u107 107),Z293,Z293⟩,⟨Z1224,(R (R Z5673 u36 36) u107 107),Z1224,Z1224⟩,⟨(R Z2183 u110 110),(R Z6480 u85 85),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3319⟩,⟨⟨(R (R Z593 u74 74) u80 80),Z5043,(R (R Z593 u74 74) u80 80),(R (R Z593 u74 74) u80 80)⟩,⟨Z1459,(R (R (R Z5813 u63 63) u107 107) u127 127),Z1459,Z1459⟩,⟨(R Z2451 u127 127),(R Z6888 u74 74),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3548⟩,⟨⟨Z811,(R Z5352 u36 36),Z811,Z811⟩,⟨Z1720,Z6020,Z1720,Z1720⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7589 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z4064⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4623,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z5531 u36 36) u63 63) u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z6312 u28 28) u80 80),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4900 u12 12) u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5707 u36 36) u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,(R Z6538 u28 28),Z2254,Z2254⟩,Z3375⟩,⟨⟨Z632,Z5204,Z632,Z632⟩,⟨Z1559,(R (R Z5842 u63 63) u127 127),Z1559,Z1559⟩,⟨(R u57 Z2512 57),(R (R Z6936 u28 28) u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3645⟩,⟨⟨(R Z886 u20 20),(R (R Z5381 u63 63) u127 127),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1757,Z6068,Z1757,Z1757⟩,⟨Z2732,(R Z7735 u28 28),Z2732,Z2732⟩,Z4243⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4711,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),Z5581,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z6366,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u1 Z389 1),Z4950,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R (R Z5749 u63 63) u127 127),Z1358,Z1358⟩,⟨(R Z2291 u107 107),Z6604,(R Z2291 u107 107),(R Z2291 u107 107)⟩,Z3425⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5259 u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1605 u127 127),(R (R Z5870 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u116 Z2598 116),(R (R Z7079 u74 74) u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3727⟩,⟨⟨Z909,Z5404,Z909,Z909⟩,⟨(R Z1813 u107 107),(R Z6136 u74 74),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u126 Z2806 126),(R (R Z4309 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4475 u36 36),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5463 u63 63) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1885,Z6232,Z1885,Z1885⟩,Z2854⟩,⟨⟨Z265,(R Z4819 u12 12),Z265,Z265⟩,⟨(R Z1206 u8 8),(R (R Z5649 u63 63) u127 127),(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨(R u121 Z2119 121),Z6438,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z515 u12 12),Z5017,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u84 Z1428 84),(R (R Z5788 u63 63) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2401,(R Z6808 u28 28),Z2401,Z2401⟩,Z3501⟩,⟨⟨(R u71 Z748 71),(R (R Z5302 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1678 1),(R Z5990 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 Z2649 116),(R (R Z7446 u28 28) u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z3986 u12 12)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4555 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1030,(R (R Z5498 u63 63) u127 127),Z1030,Z1030⟩,⟨Z1921,Z6272,Z1921,Z1921⟩,(R u57 Z2939 57)⟩,⟨⟨Z297,(R (R (R Z4867 u12 12) u63 63) u127 127),Z297,Z297⟩,⟨Z1235,(R Z5691 u36 36),Z1235,Z1235⟩,⟨Z2194,(R Z6492 u85 85),Z2194,Z2194⟩,Z3324⟩,⟨⟨(R (R Z598 u74 74) u80 80),Z5047,(R (R Z598 u74 74) u80 80),(R (R Z598 u74 74) u80 80)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5819,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u40 Z2459 40),(R Z6892 u74 74),(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3606⟩,⟨⟨(R u1 Z823 1),(R Z5360 u36 36),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1738 u36 36),(R Z6032 u74 74),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7594 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4651,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R Z5551 u107 107),Z1114,Z1114⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6324 u80 80),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u71 Z327 71),Z4921,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1288,(R (R Z5716 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2279,(R Z6548 u28 28),Z2279,Z2279⟩,Z3382⟩,⟨⟨Z646,Z5220,Z646,Z646⟩,⟨(R Z1578 u63 63),(R (R Z5851 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2538 121),(R Z6998 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3661⟩,⟨⟨(R u84 Z892 84),(R Z5386 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1761,Z6100,Z1761,Z1761⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7748 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),(R (R Z4730 u63 63) u127 127),(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R u7 Z1146 7),(R (R Z5586 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),Z6380,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z424 65),Z4968,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,(R Z5758 u107 107),Z1373,Z1373⟩,⟨Z2295,Z6630,Z2295,Z2295⟩,Z3441⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5268 u107 107),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5958 u74 74),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2613,(R Z7167 u74 74),Z2613,Z2613⟩,Z3753⟩,⟨⟨Z935,Z5413,Z935,Z935⟩,⟨(R Z1817 u107 107),(R Z6168 u74 74),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u126 Z2813 126),Z4332⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4486 u36 36),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1007 84),Z5469,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1895,Z6240,Z1895,Z1895⟩,(R Z2872 u127 127)⟩,⟨⟨(R Z270 u8 8),(R (R Z4839 u12 12) u36 36),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u84 Z1213 84),(R Z5658 u36 36),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2138,(R Z6452 u85 85),Z2138,Z2138⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z541 u107 107),(R Z5025 u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1433,(R Z5798 u107 107),Z1433,Z1433⟩,⟨Z2412,(R Z6842 u28 28),Z2412,Z2412⟩,Z3517⟩,⟨⟨Z761,(R (R Z5312 u63 63) u127 127),Z761,Z761⟩,⟨(R u65 Z1695 65),Z5998,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2656,(R Z7465 u80 80),Z2656,Z2656⟩,(R Z4011 u12 12)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4574,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,(R (R Z5507 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u40 Z1925 40),(R Z6294 u80 80),(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z314 7),(R (R (R (R Z4875 u12 12) u63 63) u107 107) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1245 57),(R Z5695 u36 36),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2204,Z6502,Z2204,Z2204⟩,Z3351⟩,⟨⟨Z615,Z5054,Z615,Z615⟩,⟨(R (R Z1497 u85 85) u94 94),Z5829,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2486,(R Z6897 u74 74),Z2486,Z2486⟩,Z3613⟩,⟨⟨(R u65 Z845 65),(R Z5364 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R Z6042 u80 80),Z1744,Z1744⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z7645 u28 28) u85 85),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,(R Z4208 u36 36)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4679,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1124 u85 85) u94 94),Z5562,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z6338 u80 80),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z331 71),Z4932,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5734,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2283,(R Z6566 u28 28),Z2283,Z2283⟩,Z3388⟩,⟨⟨Z651,Z5233,Z651,Z651⟩,⟨Z1582,Z5860,Z1582,Z1582⟩,⟨(R u121 Z2547 121),(R (R Z7056 u74 74) u85 85),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3689⟩,⟨⟨Z899,Z5393,Z899,Z899⟩,⟨Z1765,(R Z6116 u74 74),Z1765,Z1765⟩,⟨Z2757,Z7775,Z2757,Z2757⟩,Z4275⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4741 u12 12),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u71 Z1163 71),Z5606,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u40 Z2044 40),Z6400,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z431 65),Z4989,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,Z5768,Z1384,Z1384⟩,⟨Z2313,Z6664,Z2313,Z2313⟩,Z3447⟩,⟨⟨(R u7 Z710 7),(R (R Z5276 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1639,Z5966,Z1639,Z1639⟩,⟨Z2630,(R Z7254 u28 28),Z2630,Z2630⟩,Z3818⟩,⟨⟨(R Z942 u20 20),(R (R Z5417 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u116 Z1852 116),Z6180,(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2821,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4499 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5474 u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1902,Z6252,Z1902,Z1902⟩,(R Z2877 u127 127)⟩,⟨⟨Z288,(R (R Z4844 u12 12) u36 36),Z288,Z288⟩,⟨(R u84 Z1220 84),(R (R Z5663 u36 36) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6460 u85 85),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R u126 Z3306 126)⟩,⟨⟨Z580,Z5038,Z580,Z580⟩,⟨(R u84 Z1437 84),(R Z5805 u107 107),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2426 u63 63),(R Z6884 u74 74),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3524⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R (R Z5326 u63 63) u127 127),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R u65 Z1703 65),Z6008,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,Z7535,Z2665,Z2665⟩,(R Z4035 u12 12)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4602 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,Z5517,Z1077,Z1077⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z6304 u80 80) u85 85),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u121 Z2950 121)⟩,⟨⟨(R u71 Z318 71),(R Z4887 u12 12),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1268 121),(R Z5702 u36 36),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,Z6524,Z2242,Z2242⟩,Z3357⟩,⟨⟨Z623,Z5197,Z623,Z623⟩,⟨Z1554,(R (R Z5836 u63 63) u127 127),Z1554,Z1554⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),(R Z6920 u85 85),(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,Z3637⟩,⟨⟨Z882,(R (R Z5372 u63 63) u127 127),Z882,Z882⟩,⟨Z1752,(R Z6056 u85 85),Z1752,Z1752⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7657 u85 85),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z4227⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4693,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R (R Z5576 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R Z6356 u85 85),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z363 71),(R Z4940 u36 36),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z5742 u63 63) u127 127),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2287,Z6580,Z2287,Z2287⟩,Z3415⟩,⟨⟨Z657,(R (R Z5249 u36 36) u107 107),Z657,Z657⟩,⟨(R Z1601 u127 127),(R (R Z5865 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R Z7070 u74 74) u80 80) u85 85),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z3694⟩,⟨⟨(R u84 Z904 84),Z5399,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1790 u36 36),(R Z6126 u74 74),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2770 u85 85),Z7793,(R Z2770 u85 85),(R Z2770 u85 85)⟩,Z4287⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4772 u12 12) u36 36),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5616 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u40 (R (R Z2055 u8 8) u36 36) 40),Z6408,(R u40 (R (R Z2055 u8 8) u36 36) 40),(R u40 (R (R Z2055 u8 8) u36 36) 40)⟩,(R u116 Z3114 116)⟩,⟨⟨Z459,(R Z4996 u36 36),Z459,Z459⟩,⟨Z1390,(R (R Z5773 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2334,(R Z6713 u74 74),Z2334,Z2334⟩,Z3471⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5974,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R Z2634 u52 52) u179 179),(R (R Z7297 u28 28) u80 80),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,Z3824⟩,⟨⟨(R u84 Z952 84),(R (R Z5430 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1859,Z6190,Z1859,Z1859⟩,Z2829,Z4416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4467 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R Z5453 u36 36) u63 63) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1873,Z6208,Z1873,Z1873⟩,(R Z2849 u63 63)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4798 u12 12) u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1203 u8 8) u20 20),Z5641,(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R u57 Z2099 57),Z6420,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3195 126)⟩,⟨⟨Z509,Z5010,Z509,Z509⟩,⟨(R u84 Z1422 84),(R (R Z5782 u63 63) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2345 u110 110),(R (R Z6783 u28 28) u80 80),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3495⟩,⟨⟨(R u71 Z742 71),(R (R Z5297 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),(R Z5984 u85 85),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2645 116),(R Z7356 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z3975 u12 12)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4524,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5494,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1914,Z6264,Z1914,Z1914⟩,(R u116 Z2909 116)⟩,⟨⟨Z294,(R Z4861 u12 12),Z294,Z294⟩,⟨(R u84 Z1225 84),(R (R Z5678 u36 36) u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6482 u85 85),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,Z3320⟩,⟨⟨(R (R Z594 u74 74) u80 80),Z5044,(R (R Z594 u74 74) u80 80),(R (R Z594 u74 74) u80 80)⟩,⟨Z1461,(R Z5814 u107 107),Z1461,Z1461⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z6889 u74 74) u85 85),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3550⟩,⟨⟨(R u1 Z814 1),(R (R Z5354 u36 36) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,Z6026,Z1729,Z1729⟩,⟨(R u116 Z2697 116),(R Z7590 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z4082⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4636,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5534,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6316 u80 80),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z324 71),(R Z4901 u12 12),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),Z5709,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6542 u28 28),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3376⟩,⟨⟨Z635,Z5206,Z635,Z635⟩,⟨Z1564,(R (R Z5846 u63 63) u127 127),Z1564,Z1564⟩,⟨(R u57 Z2515 57),(R Z6937 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3647⟩,⟨⟨(R Z887 u20 20),(R Z5382 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1758,Z6076,Z1758,Z1758⟩,⟨Z2735,(R Z7737 u28 28),Z2735,Z2735⟩,Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4716,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5583 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z6368,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u1 Z392 1),(R (R Z4951 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1359,Z5750,Z1359,Z1359⟩,⟨(R Z2292 u107 107),Z6618,(R Z2292 u107 107),(R Z2292 u107 107)⟩,Z3427⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5264,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1606,(R (R Z5871 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u116 Z2599 116),(R (R Z7097 u28 28) u74 74),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3729⟩,⟨⟨Z910,Z5406,Z910,Z910⟩,⟨Z1814,(R Z6144 u74 74),Z1814,Z1814⟩,(R u126 Z2807 126),(R (R Z4311 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4478 u36 36) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1004 84),(R Z5464 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1888,(R Z6234 u80 80),Z1888,Z1888⟩,Z2855⟩,⟨⟨Z267,(R Z4823 u12 12),Z267,Z267⟩,⟨(R (R Z1207 u8 8) u20 20),(R (R Z5651 u63 63) u127 127),(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨(R u121 Z2126 121),Z6440,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z518 u12 12),Z5019,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1430,(R Z5789 u107 107),Z1430,Z1430⟩,⟨Z2402,(R Z6818 u85 85),Z2402,Z2402⟩,Z3503⟩,⟨⟨(R u71 Z749 71),Z5308,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),(R Z5992 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,(R (R Z7447 u28 28) u80 80),Z2651,Z2651⟩,(R Z3988 u12 12)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4556 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,(R (R Z5502 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1922,Z6282,Z1922,Z1922⟩,(R u57 Z2940 57)⟩,⟨⟨Z298,(R (R Z4869 u12 12) u107 107),Z298,Z298⟩,⟨(R u57 Z1239 57),(R (R (R Z5692 u36 36) u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,(R Z6494 u28 28),Z2196,Z2196⟩,Z3325⟩,⟨⟨Z599,(R (R Z5050 u63 63) u127 127),Z599,Z599⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5822 u63 63) u127 127),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2461,(R Z6893 u74 74),Z2461,Z2461⟩,Z3609⟩,⟨⟨(R u1 Z828 1),(R Z5361 u36 36),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1739,Z6036,Z1739,Z1739⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7596 u28 28),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4659,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1118,(R Z5552 u107 107),Z1118,Z1118⟩,⟨Z1977,(R Z6326 u80 80),Z1977,Z1977⟩,(R u121 Z2960 121)⟩,⟨⟨(R u71 Z328 71),Z4926,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5724 u63 63) u107 107) u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2280,(R Z6554 u28 28),Z2280,Z2280⟩,Z3384⟩,⟨⟨Z647,(R (R Z5221 u63 63) u127 127),Z647,Z647⟩,⟨(R Z1579 u63 63),(R (R Z5852 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2541 121),(R Z7000 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3663⟩,⟨⟨(R u84 Z894 84),(R Z5388 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1762,(R Z6104 u74 74),Z1762,Z1762⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7758 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4256⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R (R Z4731 u63 63) u127 127),(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R u7 Z1148 7),(R (R (R Z5597 u36 36) u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z6390,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z427 65),Z4971,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1374,(R Z5759 u107 107),Z1374,Z1374⟩,⟨Z2306,Z6632,Z2306,Z2306⟩,Z3443⟩,⟨⟨(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),Z5270,(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5960 u74 74),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2625,(R Z7217 u28 28),Z2625,Z2625⟩,Z3754⟩,⟨⟨(R Z938 u20 20),(R (R Z5414 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1846,Z6172,Z1846,Z1846⟩,(R u126 Z2815 126),(R Z4336 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4491 u36 36),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1008 84),Z5471,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1897,Z6244,Z1897,Z1897⟩,(R Z2873 u127 127)⟩,⟨⟨Z285,(R (R (R Z4840 u12 12) u36 36) u107 107),Z285,Z285⟩,⟨(R u84 Z1215 84),(R Z5659 u36 36),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2145,(R (R Z6454 u28 28) u85 85),Z2145,Z2145⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z543 u107 107),(R Z5027 u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u84 Z1434 84),(R Z5799 u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2422 u63 63),(R Z6844 u28 28),(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3519⟩,⟨⟨Z768,Z5317,Z768,Z768⟩,⟨(R u65 Z1698 65),Z6002,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,(R Z7491 u28 28),Z2657,Z2657⟩,(R Z4019 u12 12)⟩⟩,⟨⟨⟨Z35,Z4583,Z35,Z35⟩,⟨Z1047,(R (R Z5508 u63 63) u127 127),Z1047,Z1047⟩,⟨(R u40 Z1928 40),(R Z6296 u80 80),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z315 7),(R Z4877 u12 12),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5697 u36 36) u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2206,Z6508,Z2206,Z2206⟩,Z3352⟩,⟨⟨Z618,(R (R Z5056 u63 63) u127 127),Z618,Z618⟩,⟨(R (R Z1498 u85 85) u94 94),(R (R Z5831 u63 63) u127 127),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6898 u74 74),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3632⟩,⟨⟨(R Z859 u85 85),Z5366,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1746,(R Z6044 u80 80),Z1746,Z1746⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z7648 u28 28) u85 85),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4683,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1126 u85 85) u94 94),(R (R Z5565 u63 63) u127 127),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z6340 u80 80),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u71 Z332 71),Z4933,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1336 u94 94),Z5736,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2284,(R Z6568 u28 28),Z2284,Z2284⟩,Z3390⟩,⟨⟨Z652,(R (R Z5234 u63 63) u127 127),Z652,Z652⟩,⟨Z1590,(R (R Z5861 u63 63) u127 127),Z1590,Z1590⟩,⟨(R u121 Z2550 121),(R Z7057 u74 74),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3690⟩,⟨⟨(R u84 Z901 84),Z5395,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1787 u36 36),(R Z6118 u74 74),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2766,Z7778,Z2766,Z2766⟩,(R Z4279 u107 107)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4747 u12 12),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1165 71),Z5611,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u40 (R (R Z2052 u8 8) u36 36) 40),(R Z6402 u85 85),(R u40 (R (R Z2052 u8 8) u36 36) 40),(R u40 (R (R Z2052 u8 8) u36 36) 40)⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z446,(R (R Z4990 u63 63) u127 127),Z446,Z446⟩,⟨Z1386,Z5770,Z1386,Z1386⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6672,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3449⟩,⟨⟨(R u7 Z713 7),(R Z5277 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1641,Z5968,Z1641,Z1641⟩,⟨Z2631,(R Z7293 u80 80),Z2631,Z2631⟩,Z3820⟩,⟨⟨Z943,Z5418,Z943,Z943⟩,⟨Z1853,Z6182,Z1853,Z1853⟩,Z2825,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4506 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1903,(R Z6254 u28 28),Z1903,Z1903⟩,Z2878⟩,⟨⟨Z289,(R (R Z4846 u12 12) u36 36),Z289,Z289⟩,⟨(R u84 Z1221 84),(R Z5665 u36 36),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6464 u85 85),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R Z3315 u127 127)⟩,⟨⟨Z581,Z5040,Z581,Z581⟩,⟨(R u84 Z1438 84),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6885 u74 74),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3545⟩,⟨⟨(R Z782 u8 8),Z5345,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1706,Z6014,Z1706,Z1706⟩,⟨(R u116 Z2693 116),(R (R Z7568 u28 28) u85 85),(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R Z4036 u12 12)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4614 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,(R (R Z5520 u63 63) u127 127),Z1079,Z1079⟩,⟨Z1957,(R Z6306 u80 80),Z1957,Z1957⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4888 u12 12) u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1270 121),(R (R (R Z5704 u36 36) u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2243,Z6532,Z2243,Z2243⟩,Z3359⟩,⟨⟨Z625,(R Z5199 u107 107),Z625,Z625⟩,⟨Z1555,(R (R Z5837 u63 63) u127 127),Z1555,Z1555⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),(R Z6922 u28 28),(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,Z3641⟩,⟨⟨Z883,(R Z5373 u107 107),Z883,Z883⟩,⟨Z1753,Z6060,Z1753,Z1753⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7659 u85 85),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z4236⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4702,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),Z5577,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z6360,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z366 71),Z4941,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,Z5745,Z1341,Z1341⟩,⟨Z2288,Z6588,Z2288,Z2288⟩,Z3417⟩,⟨⟨Z663,(R Z5252 u36 36),Z663,Z663⟩,⟨(R Z1602 u127 127),Z5866,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R Z7072 u28 28) u74 74) u80 80),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z3696⟩,⟨⟨(R u84 Z905 84),Z5400,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1791,(R Z6128 u74 74),Z1791,Z1791⟩,⟨(R Z2771 u85 85),Z7795,(R Z2771 u85 85),(R Z2771 u85 85)⟩,Z4291⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4775 u12 12) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1177 u85 85),Z5625,(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z2083,(R Z6410 u28 28),Z2083,Z2083⟩,Z3120⟩,⟨⟨(R Z461 u12 12),(R Z4998 u36 36),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1391,Z5775,Z1391,Z1391⟩,⟨Z2336,Z6717,Z2336,Z2336⟩,Z3472⟩,⟨⟨(R u7 Z720 7),Z5285,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5976,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z7298 u80 80),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,Z3854⟩,⟨⟨Z969,(R Z5431 u36 36),Z969,Z969⟩,⟨(R u116 Z1860 116),Z6192,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2831,(R (R Z4420 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30440 ok30440)
