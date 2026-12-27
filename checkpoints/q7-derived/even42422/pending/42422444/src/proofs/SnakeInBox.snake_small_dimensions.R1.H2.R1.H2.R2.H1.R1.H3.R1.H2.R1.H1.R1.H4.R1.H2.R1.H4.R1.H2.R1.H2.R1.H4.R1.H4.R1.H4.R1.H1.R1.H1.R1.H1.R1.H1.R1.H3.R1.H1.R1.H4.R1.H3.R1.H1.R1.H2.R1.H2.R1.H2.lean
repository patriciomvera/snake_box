import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s27488 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819749693805658136) (lf 90117) (lf 90117)) (node (lf 2617548809) (lf 8634085132875273601078) (lf 2617548809) (lf 2617548809)) (node (lf 9003002018649834406036) (lf 137998776270870) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195149) (lf 7453340371076686266388) (lf 3195149) (lf 3195149))) (node (node (lf 95118293049477) (lf 1026943867054456856) (lf 95118293049477) (lf 95118293049477)) (node (lf 20669825044) (lf 1116998268757803072) (lf 20669825044) (lf 20669825044)) (node (lf 14832853205) (lf 134703463465030) (lf 14832853205) (lf 14832853205)) (node (lf 3440961) (lf 12348932128) (lf 3440961) (lf 3440961))) (node (node (lf 116558702747780) (lf 1026906483659030556) (lf 116558702747780) (lf 116558702747780)) (node (lf 12953575613) (lf 9371972926716181774420) (lf 12953575613) (lf 12953575613)) (node (lf 1892581) (lf 101165404733448) (lf 1892581) (lf 1892581)) (node (lf 3473785) (lf 7969903274725300846660) (lf 3473785) (lf 3473785))) (node (node (lf 4228128799) (lf 981879282807259180) (lf 4228128799) (lf 4228128799)) (node (lf 58829979607107) (lf 134703462531080) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121147495) (lf 828747003226963980) (lf 8121147495) (lf 8121147495)) (lf 1105992))) (node (node (node (lf 1597575) (lf 1026920777309929496) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 704584) (lf 1417261) (lf 1417261)) (node (lf 66526963769431) (lf 91267719807008) (lf 66526963769431) (lf 66526963769431)) (node (lf 3408153) (lf 6125057705276382412822) (lf 3408153) (lf 3408153))) (node (node (lf 1433739) (lf 8412490002516081475612) (lf 1433739) (lf 1433739)) (node (lf 135802102669479) (lf 8634103152771341254720) (lf 135802102669479) (lf 135802102669479)) (node (lf 139653010800798) (lf 891820486613844036) (lf 139653010800798) (lf 139653010800798)) (node (lf 3490125) (lf 101166076264484) (lf 3490125) (lf 3490125))) (node (node (lf 48929945346069) (lf 9150611967044938924060) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235342531) (lf 1144037459110920278) (lf 15235342531) (lf 15235342531)) (node (lf 137454725709994) (lf 90165322481672) (lf 137454725709994) (lf 137454725709994)) (lf 3473791)) (node (node (lf 87046200935750735069642768) (lf 8634103141776224976940) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5436383245) (lf 76974068596748) (lf 5436383245) (lf 5436383245)) (node (lf 2039929) (lf 828755799320117260) (lf 2039929) (lf 2039929)) (lf 15704580202))) (node (node (node (lf 4630683653) (lf 981890277923356696) (lf 4630683653) (lf 4630683653)) (node (lf 103915460010125) (lf 14630469718) (lf 103915460010125) (lf 103915460010125)) (node (lf 136354476007636) (lf 138001058660388) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326241) (lf 891795194960723990) (lf 3326241) (lf 3326241))) (node (node (lf 1187981) (lf 10469687324) (lf 1187981) (lf 1187981)) (node (lf 16644513974) (lf 1117012562409111624) (lf 16644513974) (lf 16644513974)) (node (lf 15772459235) (lf 16845226064) (lf 15772459235) (lf 15772459235)) (node (lf 3473755) (lf 101166210482214) (lf 3473755) (lf 3473755))) (node (node (lf 10404368998033136959498) (lf 116559775957036) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125358554259588) (lf 8486529217773582450784) (lf 125358554259588) (lf 125358554259588)) (node (lf 1007735) (lf 118759604551688) (lf 1007735) (lf 1007735)) (lf 116557561364504)) (node (node (lf 11476983971) (lf 128655075131446) (lf 11476983971) (lf 11476983971)) (node (lf 6510223433) (lf 1130485979774369812) (lf 6510223433) (lf 6510223433)) (node (lf 1007725) (lf 7453160227091591118868) (lf 1007725) (lf 1007725)) (lf 128652189450312))) (node (node (node (lf 1677860873) (lf 1008922871206674456) (lf 1677860873) (lf 1677860873)) (node (lf 1433773) (lf 136354475212896) (lf 1433773) (lf 1433773)) (node (lf 14698569883) (lf 1130514568285077542) (lf 14698569883) (lf 14698569883)) (node (lf 3440941) (lf 101165405175834) (lf 3440941) (lf 3440941))) (node (node (lf 12013756563) (lf 981870486714122268) (lf 12013756563) (lf 12013756563)) (node (lf 140200686117039) (lf 1117009263874195540) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369543845) (lf 909808493555515400) (lf 15369543845) (lf 15369543845)) (node (lf 3359083) (lf 891820490707484740) (lf 3359083) (lf 3359083))) (node (node (lf 10478164982626875817996) (lf 954857684640268332) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 40136939708425) (lf 81372115009544) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056439) (lf 5682263784414951669772) (lf 2056439) (lf 2056439)) (lf 85771235803164)) (node (node (lf 125905692565637) (lf 8486457137089800208438) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933972254741) (lf 972858891627593748) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162371) (lf 972858889278324756) (lf 3162371) (lf 3162371)) (lf 1053965467167572064)))) (node (node (node (node (lf 155659) (lf 954857684640038936) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 9150611981338590085174) (lf 1400875) (lf 1400875)) (node (lf 48934106488855) (lf 1130493676758532122) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211535) (lf 7453376399873705295892) (lf 3211535) (lf 3211535))) (node (node (lf 774704907479523466) (lf 1035953265466703896) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 34638307581975) (lf 9150539929242110165056) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832803997) (lf 16443179088) (lf 14832803997) (lf 14832803997)) (node (lf 3162439) (lf 108857020432416) (lf 3162439) (lf 3162439))) (node (node (lf 47832447000599) (lf 8265123215508996046876) (lf 47832447000599) (lf 47832447000599)) (node (lf 1597507) (lf 9150639019429028773972) (lf 1597507) (lf 1597507)) (node (lf 16644882660) (lf 84667764260872) (lf 16644882660) (lf 16644882660)) (lf 3219847)) (node (node (lf 10671579287) (lf 1116987273641639980) (lf 10671579287) (lf 10671579287)) (node (lf 981897982089117834) (lf 138002265882632) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8523800663) (lf 7969687071156861091852) (lf 8523800663) (lf 8523800663)) (lf 1106006))) (node (node (node (lf 1335443) (lf 589848) (lf 1335443) (lf 1335443)) (node (lf 1351139264859291684) (lf 15435874376) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 66526426882073) (lf 12349038624) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195163) (lf 828753600967917590) (lf 3195163) (lf 3195163))) (node (node (lf 1695879) (lf 819740898920677404) (lf 1695879) (lf 1695879)) (node (lf 135802505322647) (lf 981901273039798344) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287299617) (lf 134703328641092) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391829) (lf 7969876235535350530084) (lf 3391829) (lf 3391829))) (node (node (lf 18143619751945) (lf 9150638988642703196188) (lf 18143619751945) (lf 18143619751945)) (node (lf 6778560579) (lf 1117019159478976598) (lf 6778560579) (lf 6778560579)) (node (lf 7315742765) (lf 882796790993436680) (lf 7315742765) (lf 7315742765)) (lf 1138695)) (node (node (lf 1335331) (lf 9371981911925203976236) (lf 1335331) (lf 1335331)) (node (lf 12249124504285802479628) (lf 1130494775330652172) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 25233924184) (lf 891813890684928012) (lf 25233924184) (lf 25233924184)) (lf 16643981323))) (node (node (node (lf 13221601413) (lf 1116998268757737496) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 15704342614) (lf 4228243499) (lf 4228243499)) (node (lf 16644833497) (lf 1130514568150859812) (lf 16644833497) (lf 16644833497)) (node (lf 3375401) (lf 738675003700281370) (lf 3375401) (lf 3375401))) (node (node (lf 3422724115) (lf 126454307012636) (lf 3422724115) (lf 3422724115)) (node (lf 12953559197) (lf 1053967664244621384) (lf 12953559197) (lf 12953559197)) (node (lf 15504007363) (lf 76967961526280) (lf 15504007363) (lf 15504007363)) (node (lf 3408225) (lf 7305793449980110340134) (lf 3408225) (lf 3408225))) (node (node (lf 711654513434574986) (lf 125355869110316) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 56630687948871) (lf 9150621011627589025888) (lf 56630687948871) (lf 56630687948871)) (node (lf 1007715) (lf 972881979022753800) (lf 1007715) (lf 1007715)) (lf 123154362794008)) (node (node (lf 15235113123) (lf 8633941017687197483062) (lf 15235113123) (lf 15235113123)) (node (lf 6107603027) (lf 1103472078591655956) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 6125012668180596998164) (lf 2056413) (lf 2056413)) (lf 119852807929863))) (node (node (node (lf 106507) (lf 1117009263874179096) (lf 106507) (lf 106507)) (node (lf 1581201) (lf 136354743648356) (lf 1581201) (lf 1581201)) (node (lf 1810525) (lf 134701315375142) (lf 1810525) (lf 1810525)) (node (lf 3424565) (lf 972867685371379744) (lf 3424565) (lf 3424565))) (node (node (lf 1946361877) (lf 1053928081825792028) (lf 1946361877) (lf 1946361877)) (node (lf 864796144030826654) (lf 8486484175180238897236) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029808365607) (lf 693636807732150280) (lf 61029808365607) (lf 61029808365607)) (node (lf 3285391) (lf 909835988728627270) (lf 3285391) (lf 3285391))) (node (node (lf 103914386186381) (lf 1026915279751938092) (lf 103914386186381) (lf 103914386186381)) (node (lf 48933703852101) (lf 137999044263944) (lf 48933703852101) (lf 48933703852101)) (node (lf 2056419) (lf 6272559594774731063308) (lf 2056419) (lf 2056419)) (lf 1116978477548142599)) (node (node (lf 125355399856260) (lf 1008906378532274230) (lf 125355399856260) (lf 125355399856260)) (node (lf 12544200348022960848916) (lf 1130493676490096662) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3260675) (lf 738671708118220820) (lf 3260675) (lf 3260675)) (lf 774704900767711256)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035922479140667416) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736874783114616842) (lf 116561118134336) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12618104419557713788950) (lf 138001058578458) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3326223) (lf 972858889278717972) (lf 3326223) (lf 3326223))) (node (node (lf 647215) (lf 1144040757645852696) (lf 647215) (lf 647215)) (node (lf 11437512784544503578646) (lf 1116998268757917760) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17114603727) (lf 16443179118) (lf 17114603727) (lf 17114603727)) (node (lf 3293511) (lf 118753162035232) (lf 3293511) (lf 3293511))) (node (node (lf 84023517546408279781031942) (lf 9150566931048665137180) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5570617411) (lf 1026940568519524438) (lf 5570617411) (lf 5570617411)) (node (lf 61030076801067) (lf 107756703186952) (lf 61030076801067) (lf 61030076801067)) (lf 3441021)) (node (node (lf 1302679) (lf 8486484153190006341676) (lf 1302679) (lf 1302679)) (node (lf 5436432453) (lf 118755510910984) (lf 5436432453) (lf 5436432453)) (node (lf 7986667575) (lf 891789696731185164) (lf 7986667575) (lf 7986667575)) (lf 14630469643))) (node (node (node (lf 1089541) (lf 15033171992) (lf 1089541) (lf 1089541)) (node (lf 12684992683) (lf 14227783764) (lf 12684992683) (lf 12684992683)) (node (lf 66526426865737) (lf 138002265882656) (lf 66526426865737) (lf 66526426865737)) (node (lf 3375389) (lf 7453250300183650320406) (lf 3375389) (lf 3375389))) (node (node (lf 7600842271574581133446) (lf 8264961085922410414108) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651925142) (lf 1117009263874179144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12986944727638820388896) (lf 138001997496390) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3539285) (lf 972867685371740196) (lf 3539285) (lf 3539285))) (node (node (lf 10330573015638421454868) (lf 819749695013699628) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 6778691653) (lf 8412724223781565628506) (lf 6778691653) (lf 6778691653)) (node (lf 69826438324327) (lf 972868784883023880) (lf 69826438324327) (lf 69826438324327)) (lf 85771235328024)) (node (node (lf 3422871587) (lf 105565330604086) (lf 3422871587) (lf 3422871587)) (node (lf 5436465223) (lf 1130507969470382092) (lf 5436465223) (lf 5436465223)) (node (lf 1121531563521802424) (lf 7969876222341210996748) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 105562176667712))) (node (node (node (lf 1105927) (lf 123151745351704) (lf 1105927) (lf 1105927)) (node (lf 7449600047) (lf 125358956118106) (lf 7449600047) (lf 7449600047)) (node (lf 50033349713947) (lf 1130496976098770982) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522857) (lf 909811792090497050) (lf 3522857) (lf 3522857))) (node (node (lf 5570224147) (lf 864776895194464284) (lf 5570224147) (lf 5570224147)) (node (lf 69823350956087) (lf 1117021358502264904) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876069) (lf 675621309442588680) (lf 1876069) (lf 1876069)) (node (lf 3539297) (lf 7969885243834116915238) (lf 3539297) (lf 3539297))) (node (node (lf 981871590588432522) (lf 139649520484396) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 98531217821735768159698950) (lf 9150639028225121796196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811059) (lf 909835981346619400) (lf 811059) (lf 811059)) (lf 139647037456408)) (node (node (lf 368677) (lf 1026920777310076982) (lf 368677) (lf 368677)) (node (lf 14698586323) (lf 134702523645972) (lf 14698586323) (lf 14698586323)) (node (lf 1810621) (lf 693635711844433940) (lf 1810621) (lf 1810621)) (lf 125353386082390))) (node (node (node (lf 1155211) (lf 125351037157400) (lf 1155211) (lf 1155211)) (node (lf 417827) (lf 139653412798566) (lf 417827) (lf 417827)) (node (lf 6241869853) (lf 1130507971483648042) (lf 6241869853) (lf 6241869853)) (node (lf 3359031) (lf 972868784883023904) (lf 3359031) (lf 3359031))) (node (node (lf 83418980732527781374738436) (lf 8043735265026314502172) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9371810785588483047582) (lf 8412724220483030745172) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 13208400242012121219110) (lf 101165136265224) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359091) (lf 972888582535184458) (lf 3359091) (lf 3359091))) (node (node (lf 846763051944411276) (lf 1144008871808401452) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12101460473106039095364) (lf 137999715434504) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1859763) (lf 7305577262904345001996) (lf 1859763) (lf 1859763)) (lf 1026915282369413164)) (node (node (lf 6912663591) (lf 1116992771199778870) (lf 6912663591) (lf 6912663591)) (node (lf 121510330785989) (lf 134702523662358) (lf 121510330785989) (lf 121510330785989)) (node (lf 3514795) (lf 7453232284685629177876) (lf 3514795) (lf 3514795)) (lf 954848888546885656)))) (node (node (node (node (lf 1335429) (lf 100060390408216) (lf 1335429) (lf 1335429)) (node (lf 783720904639398026) (lf 126456722931776) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48934106603593) (lf 1130514567479771162) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162391) (lf 101165136347158) (lf 3162391) (lf 3162391))) (node (node (lf 1302673) (lf 7822194192156302082076) (lf 1302673) (lf 1302673)) (node (lf 101717107957911) (lf 8486484164185122619456) (lf 101717107957911) (lf 101717107957911)) (node (lf 139653010899150) (lf 1130514569895690302) (lf 139653010899150) (lf 139653010899150)) (node (lf 3457353) (lf 855785095276511268) (lf 3457353) (lf 3457353))) (node (node (lf 100066162565254) (lf 9150593952646429409308) (lf 100066162565254) (lf 100066162565254)) (node (lf 14161584323) (lf 1144034160575987798) (lf 14161584323) (lf 14161584323)) (node (lf 109412288167125515646877738) (lf 118753161641992) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3359103)) (node (node (lf 53330676293661) (lf 8486511174787770613804) (lf 53330676293661) (lf 53330676293661)) (node (lf 7315480645) (lf 666609718919331852) (lf 7315480645) (lf 7315480645)) (node (lf 17114783975) (lf 828752500785184780) (lf 17114783975) (lf 17114783975)) (lf 15436144742))) (node (node (node (lf 4630585349) (lf 16643981336) (lf 4630585349) (lf 4630585349)) (node (lf 103915460059277) (lf 126458065109076) (lf 103915460059277) (lf 103915460059277)) (node (lf 53332287234073) (lf 1130494776941264932) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211553) (lf 972878684648833046) (lf 3211553) (lf 3211553))) (node (node (lf 5435957261) (lf 9150404801462079504412) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184567) (lf 125351037157448) (lf 136902151184567) (lf 136902151184567)) (node (lf 6913040483) (lf 138001997742150) (lf 6913040483) (lf 6913040483)) (node (lf 3539287) (lf 855785095410728998) (lf 3539287) (lf 3539287))) (node (node (lf 50029725442067) (lf 8412535047308448284716) (lf 50029725442067) (lf 50029725442067)) (node (lf 116561454579844) (lf 8634103167064992415834) (lf 116561454579844) (lf 116561454579844)) (node (lf 69826438291535) (lf 107764488110088) (lf 69826438291535) (lf 69826438291535)) (lf 196619)) (node (node (lf 11208532131) (lf 119858981978166) (lf 11208532131) (lf 11208532131)) (node (lf 7449731143) (lf 1130514566540247052) (lf 7449731143) (lf 7449731143)) (node (lf 1007707) (lf 5682272796012252938260) (lf 1007707) (lf 1007707)) (lf 9060401224))) (node (node (node (lf 581639) (lf 136347495497752) (lf 581639) (lf 581639)) (node (lf 11745452199) (lf 139652607492186) (lf 11745452199) (lf 11745452199)) (node (lf 104576584816600607743361050) (lf 1130507971215212582) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260715) (lf 7969732114849716273178) (lf 3260715) (lf 3260715))) (node (node (lf 14161191059) (lf 8633941003393546321948) (lf 14161191059) (lf 14161191059)) (node (lf 11732696719620923834398) (lf 1008922871206690900) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 13134568224772871192612) (lf 747678904554258440) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3457381) (lf 7969903260431649685546) (lf 3457381) (lf 3457381))) (node (node (lf 15944730714125) (lf 8412580083304722071596) (lf 15944730714125) (lf 15944730714125)) (node (lf 126457663250566) (lf 9372063010803357253738) (lf 126457663250566) (lf 126457663250566)) (node (lf 2056437) (lf 972888576092618760) (lf 2056437) (lf 2056437)) (lf 10470121500)) (node (node (lf 3020201989) (lf 954863182332723254) (lf 3020201989) (lf 3020201989)) (node (lf 14698569875) (lf 1130512368053829652) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884832141422) (lf 101165002129428) (lf 1720444884832141422) (lf 1720444884832141422)) (lf 1008926172627337306))) (node (node (node (lf 1155085) (lf 139646433148952) (lf 1155085) (lf 1155085)) (node (lf 100067571941522) (lf 954868679756546112) (lf 100067571941522) (lf 100067571941522)) (node (lf 761941) (lf 138000118693930) (lf 761941) (lf 761941)) (node (lf 3326271) (lf 108863999754272) (lf 3326271) (lf 3326271))) (node (node (lf 954848892909928580) (lf 8634031075386093895708) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 21475369022) (lf 9371954912317672259668) (lf 21475369022) (lf 21475369022)) (node (lf 16577781959) (lf 82468740972552) (lf 16577781959) (lf 16577781959)) (node (lf 3375481) (lf 891820483728162884) (lf 3375481) (lf 3375481))) (node (node (lf 990895282651824268) (lf 8412670155297269645356) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 6107553867) (lf 16845832200) (lf 6107553867) (lf 6107553867)) (node (lf 2007269) (lf 666609718046916620) (lf 2007269) (lf 2007269)) (lf 100064618414134)) (node (node (lf 1035923583015338118) (lf 8634058111277509328950) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510599237781) (lf 1103490770423824406) (lf 121510599237781) (lf 121510599237781)) (node (lf 3227913) (lf 891813891221798932) (lf 3227913) (lf 3227913)) (lf 1035913683047514136))))) (node (node (node (node (node (lf 155653) (lf 11543085080) (lf 155653) (lf 155653)) (node (lf 19864535076) (lf 9150593966940080570422) (lf 19864535076) (lf 19864535076)) (node (lf 9002984002601856041108) (lf 1130522263792844822) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244301) (lf 7305793440084505690132) (lf 3244301) (lf 3244301))) (node (node (lf 6346382602072256233604) (lf 1035951066443415576) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1499191) (lf 954868679890862144) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 108864000188486) (lf 14832853149) (lf 14832853149)) (node (lf 3506497) (lf 909831583300042784) (lf 3506497) (lf 3506497))) (node (node (lf 1237015) (lf 1035913683047989276) (lf 1237015) (lf 1237015)) (node (lf 12953575609) (lf 8634112170965712289876) (lf 12953575609) (lf 12953575609)) (node (lf 16711999717) (lf 855768595756695560) (lf 16711999717) (lf 16711999717)) (node (lf 3506553) (lf 972885277557784644) (lf 3506553) (lf 3506553))) (node (node (lf 2080595991) (lf 1026915279752052780) (lf 2080595991) (lf 2080595991)) (node (lf 99740291233317385788735498) (lf 108859906113544) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147479) (lf 7305604284502109274124) (lf 8121147479) (lf 8121147479)) (lf 589835))) (node (node (node (lf 1204363) (lf 1035927976698888216) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 14630469704) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287348761) (lf 137999849668640) (lf 53332287348761) (lf 53332287348761)) (node (lf 3490073) (lf 828752501456273430) (lf 3490073) (lf 3490073))) (node (node (lf 1695883) (lf 8633850931400998748188) (lf 1695883) (lf 1695883)) (node (lf 105015642841239) (lf 9371999937318829768768) (lf 105015642841239) (lf 105015642841239)) (node (lf 139652608147614) (lf 1130512371275055172) (lf 139652608147614) (lf 139652608147614)) (node (lf 3178833) (lf 972878685588357156) (lf 3178833) (lf 3178833))) (node (node (lf 18143619768329) (lf 9371972895929856196636) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161633475) (lf 1035953265466703958) (lf 14161633475) (lf 14161633475)) (node (lf 1126029114627145898) (lf 972867685371379720) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3506559)) (node (node (lf 87046201075363972919820304) (lf 9150611975841031946284) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 6241787917) (lf 137998104789004) (lf 6241787917) (lf 6241787917)) (node (lf 206716307161176) (lf 7453250294686092181516) (lf 206716307161176) (lf 206716307161176)) (lf 15704342539))) (node (node (node (lf 4630814725) (lf 1008911876090232856) (lf 4630814725) (lf 4630814725)) (node (lf 846771849111306380) (lf 15033172054) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15034163412) (lf 1130507971080994852) (lf 15034163412) (lf 15034163412)) (node (lf 3227943) (lf 909809593470238742) (lf 3227943) (lf 3227943))) (node (node (lf 1204243) (lf 119857237147676) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 1026943867054456904) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369789635) (lf 666609712007053320) (lf 15369789635) (lf 15369789635)) (node (lf 3539291) (lf 972878685722574886) (lf 3539291) (lf 3539291))) (node (node (lf 87421711769747) (lf 11543429164) (lf 87421711769747) (lf 87421711769747)) (node (lf 1630279) (lf 9150612004428334268512) (lf 1630279) (lf 1630279)) (node (lf 974947) (lf 891817184522125320) (lf 974947) (lf 974947)) (lf 9060401176)) (node (node (lf 12013854883) (lf 136351656640566) (lf 12013854883) (lf 12013854883)) (node (lf 12396644407632502259728) (lf 1130488178797658132) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007709) (lf 675621313334919188) (lf 1007709) (lf 1007709)) (lf 136348502523976))) (node (node (node (lf 4899151881) (lf 1026937269984591896) (lf 4899151881) (lf 4899151881)) (node (lf 1581231) (lf 139653010145376) (lf 1581231) (lf 1581231)) (node (lf 14698504347) (lf 134701315129382) (lf 14698504347) (lf 14698504347)) (node (lf 3457325) (lf 972878684917268506) (lf 3457325) (lf 3457325))) (node (node (lf 14161240211) (lf 1008892084880998428) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117023) (lf 1144030862041071700) (lf 140200686117023) (lf 140200686117023)) (node (lf 1099004218327990436) (lf 81369229328392) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391851) (lf 909834889216999492) (lf 3391851) (lf 3391851))) (node (node (lf 10478164980977407000588) (lf 94563771940908) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 48933703852103) (lf 137998641561608) (lf 48933703852103) (lf 48933703852103)) (node (lf 2023651) (lf 666609712812425228) (lf 2023651) (lf 2023651)) (lf 981870486713761803)) (node (node (lf 94569074278532) (lf 8634031089679745056822) (lf 94569074278532) (lf 94569074278532)) (node (lf 12544200349672429731908) (lf 137998642298900) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3195139) (lf 828752501322055700) (lf 3195139) (lf 3195139)) (lf 1117015861950873696)))) (node (node (node (node (lf 286739) (lf 94563771711512) (lf 286739) (lf 286739)) (node (lf 58827026571307) (lf 9371972910223507357750) (lf 58827026571307) (lf 58827026571307)) (node (lf 47834326425623) (lf 1130494776270176282) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244303) (lf 891794095449096212) (lf 3244303) (lf 3244303))) (node (node (lf 774704907278172292) (lf 1053967664244621336) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65425170161687) (lf 981890277923536960) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101288655) (lf 16845832272) (lf 15101288655) (lf 15101288655)) (node (lf 3211591) (lf 972886377069330464) (lf 3211591) (lf 3211591))) (node (node (lf 47830836371475) (lf 8412697168098940895260) (lf 47830836371475) (lf 47830836371475)) (node (lf 4765294659) (lf 9371999948313946046548) (lf 4765294659) (lf 4765294659)) (node (lf 1925227) (lf 972862187813158920) (lf 1925227) (lf 1925227)) (lf 3375485)) (node (node (lf 12819095707) (lf 1144008871808516140) (lf 12819095707) (lf 12819095707)) (node (lf 1053955576127045770) (lf 16442327048) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8523800631) (lf 738667307118886924) (lf 8523800631) (lf 8523800631)) (lf 704523))) (node (node (node (lf 1597587) (lf 14227767320) (lf 1597587) (lf 1597587)) (node (lf 11068532857727317475340) (lf 15704342600) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53332287332425) (lf 16845832224) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244315) (lf 7453232285785140805654) (lf 3244315) (lf 3244315))) (node (node (lf 1433759) (lf 7822239228152575868956) (lf 1433759) (lf 1433759)) (node (lf 135801968320663) (lf 1008922871206674504) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401323098192) (lf 138001863524420) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3424597) (lf 891802891542118436) (lf 3424597) (lf 3424597))) (node (node (lf 48930482233365) (lf 9371999917527620468764) (lf 48930482233365) (lf 48930482233365)) (node (lf 5704851525) (lf 1144040757645852758) (lf 5704851525) (lf 5704851525)) (node (lf 893029) (lf 891803990382395400) (lf 893029) (lf 893029)) (lf 9060401163)) (node (node (lf 2617548835) (lf 9150638997438796218412) (lf 2617548835) (lf 2617548835)) (node (lf 12249124504285802430476) (lf 1130496974353940492) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16712130777) (lf 909828289194442764) (lf 16712130777) (lf 16712130777)) (lf 16644137080))) (node (node (node (lf 11074183301) (lf 116553870278680) (lf 11074183301) (lf 11074183301)) (node (lf 7449468971) (lf 16643981398) (lf 7449468971) (lf 7449468971)) (node (lf 136354476007636) (lf 134701180911652) (lf 136354476007636) (lf 136354476007636)) (node (lf 3408169) (lf 747682203089240090) (lf 3408169) (lf 3408169))) (node (node (lf 5570207763) (lf 128653330300956) (lf 5570207763) (lf 5570207763)) (node (lf 12684992669) (lf 1117018059967332424) (lf 12684992669) (lf 12684992669)) (node (lf 15504007331) (lf 101164465094664) (lf 15504007331) (lf 15504007331)) (node (lf 3440993) (lf 882796791798988838) (lf 3440993) (lf 3440993))) (node (node (lf 8043492070650799079562) (lf 126455380754476) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 98530627489893313900199942) (lf 9371999954911015813216) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007699) (lf 891820483057057800) (lf 1007699) (lf 1007699)) (lf 125353386082328)) (node (node (lf 8338730055520019054755) (lf 954863182198407222) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107619411) (lf 1130493676355878932) (lf 6107619411) (lf 6107619411)) (node (lf 2056381) (lf 828747003763834900) (lf 2056381) (lf 2056381)) (lf 119855827861590))) (node (node (node (lf 221195) (lf 1144030862041055256) (lf 221195) (lf 221195)) (node (lf 105564794618000) (lf 139653278580836) (lf 105564794618000) (lf 105564794618000)) (node (lf 6510321755) (lf 137999850258470) (lf 6510321755) (lf 6510321755)) (node (lf 3473717) (lf 101166210138144) (lf 3473717) (lf 3473717))) (node (node (lf 46731190542357) (lf 1116978477548503068) (lf 46731190542357) (lf 46731190542357)) (node (lf 1144019871287656622) (lf 8634058127770183745620) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 65428391780423) (lf 82465519747080) (lf 65428391780423) (lf 65428391780423)) (node (lf 3309935) (lf 108863999836230) (lf 3309935) (lf 3309935))) (node (node (lf 121506572230797) (lf 1035922479140896812) (lf 121506572230797) (lf 121506572230797)) (node (lf 44535120437257) (lf 16441933832) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056403) (lf 828743704692031500) (lf 2056403) (lf 2056403)) (lf 11543085067)) (node (node (lf 125355869642884) (lf 1026920777310191670) (lf 125355869642884) (lf 125355869642884)) (node (lf 12544200349672429617172) (lf 1103473178237517846) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3318163) (lf 7969732111551181389844) (lf 3318163) (lf 3318163)) (lf 819740897712504856)))) (node (node (node (node (lf 1106053) (lf 1116987273641295896) (lf 1106053) (lf 1106053)) (node (lf 10994736874783047434250) (lf 12885606464) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12618104419557713690646) (lf 1130507970409906202) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3195157) (lf 81371243085844) (lf 3195157) (lf 3195157))) (node (node (lf 81605370723245044590002182) (lf 1144050653250650136) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512780695877238806) (lf 1144019866924793920) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 17114603679) (lf 16845832302) (lf 17114603679) (lf 17114603679)) (node (lf 3342663) (lf 828753601907441700) (lf 3342663) (lf 3342663))) (node (node (lf 819742003734659206) (lf 8412724189696705167388) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 6644359235) (lf 1035947767908483158) (lf 6644359235) (lf 6644359235)) (node (lf 61030076604459) (lf 108856349032456) (lf 61030076604459) (lf 61030076604459)) (lf 3473789)) (node (node (lf 1564831) (lf 8634058105779951190060) (lf 1564831) (lf 1564831)) (node (lf 7315529803) (lf 138003205521416) (lf 7315529803) (lf 7315529803)) (node (lf 17114800375) (lf 909804095509102604) (lf 17114800375) (lf 17114800375)) (lf 14630871130))) (node (node (node (lf 872488965) (lf 15301640216) (lf 872488965) (lf 872488965)) (node (lf 11611234445) (lf 119860995244116) (lf 11611234445) (lf 11611234445)) (node (lf 48933972287513) (lf 16844980256) (lf 48933972287513) (lf 48933972287513)) (node (lf 3440925) (lf 891813891356016662) (lf 3440925) (lf 3440925))) (node (node (lf 1187857) (lf 8412535038512355262492) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 1144030862041055304) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305049) (lf 1103500669249847366) (lf 15101305049) (lf 15101305049)) (node (lf 3359063) (lf 972867686848200740) (lf 3359063) (lf 3359063))) (node (node (lf 10330573011789929414664) (lf 819749695953223724) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 125908377182403) (lf 8634085152666482901082) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076833871) (lf 909820588183601160) (lf 61030076833871) (lf 61030076833871)) (lf 94560952975371)) (node (node (lf 6644097059) (lf 12214403126) (lf 6644097059) (lf 6644097059)) (node (lf 7449747535) (lf 1103489670241091596) (lf 7449747535) (lf 7449747535)) (node (lf 2056315) (lf 7453376395475658784780) (lf 2056315) (lf 2056315)) (lf 981890281211904064))) (node (node (node (lf 73735) (lf 125351037042712) (lf 73735) (lf 73735)) (node (lf 1433771) (lf 126458467762266) (lf 1433771) (lf 1433771)) (node (lf 12765696388745191374922) (lf 134702523793446) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3162411) (lf 84667764310042) (lf 3162411) (lf 3162411))) (node (node (lf 10134659219) (lf 7822284264148849655836) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956079) (lf 1144042956669141064) (lf 69823350956079) (lf 69823350956079)) (node (lf 1603340847750594628) (lf 693635708220506120) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3375461) (lf 972868784883367974) (lf 3375461) (lf 3375461))) (node (node (lf 1286173) (lf 864785691287486508) (lf 1286173) (lf 1286173)) (node (lf 113263053914246) (lf 9371999957110039068772) (lf 113263053914246) (lf 113263053914246)) (node (lf 679987) (lf 108857020432392) (lf 679987) (lf 679987)) (lf 774704900767711243)) (node (node (lf 6778363941) (lf 1035927976699035702) (lf 6778363941) (lf 6778363941)) (node (lf 14295916739) (lf 138001058529300) (lf 14295916739) (lf 14295916739)) (node (lf 137455329837244) (lf 7969687075554907602964) (lf 137455329837244) (lf 137455329837244)) (lf 128652189450326))) (node (node (node (lf 1269899) (lf 126450683002904) (lf 1269899) (lf 1269899)) (node (lf 417811) (lf 136355146301546) (lf 417811) (lf 417811)) (node (lf 6510321749) (lf 1130512369530224682) (lf 6510321749) (lf 6510321749)) (node (lf 3244351) (lf 909820588183601184) (lf 3244351) (lf 3244351))) (node (node (lf 117108525670547) (lf 8265096193911231774748) (lf 117108525670547) (lf 117108525670547)) (node (lf 1144019320927797406) (lf 8486511196778003169364) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 13208400238163494748198) (lf 882787994900283400) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391859) (lf 111063023337546) (lf 3391859) (lf 3391859))) (node (node (lf 990878240020267148) (lf 954857684774584364) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12101460469257547055112) (lf 137999849668616) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1728691) (lf 7453151215494289850380) (lf 1728691) (lf 1728691)) (lf 1053936880133685292)) (node (node (lf 88859811120685952352403462) (lf 1144014369366655030) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510330785941) (lf 138001058545686) (lf 121510330785941) (lf 121510330785941)) (node (lf 3383707) (lf 747678907372978196) (lf 3383707) (lf 3383707)) (lf 85767678558232)))) (node (node (node (node (lf 1597573) (lf 954863182198259736) (lf 1597573) (lf 1597573)) (node (lf 1053937981860438154) (lf 128655746220096) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 66526426882133) (lf 137999044706330) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211543) (lf 891795194289324054) (lf 3211543) (lf 3211543))) (node (node (lf 1433745) (lf 774704903586414620) (lf 1433745) (lf 1433745)) (node (lf 105015777091751) (lf 8412724209487914467392) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159933730974) (lf 138001460625470) (lf 123159933730974) (lf 123159933730974)) (node (lf 3490121) (lf 882806693040783396) (lf 3490121) (lf 3490121))) (node (node (lf 819742003734659206) (lf 9371954881531346681884) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235326147) (lf 1026943867054456918) (lf 15235326147) (lf 15235326147)) (node (lf 129207851638955) (lf 747687700647411720) (lf 129207851638955) (lf 129207851638955)) (lf 3383707)) (node (node (lf 35736342700049) (lf 8634085127377715462188) (lf 35736342700049) (lf 35736342700049)) (node (lf 5033730061) (lf 1130484879725854732) (lf 5033730061) (lf 5033730061)) (node (lf 17114783927) (lf 828753600296828940) (lf 17114783927) (lf 17114783927)) (lf 15435874315))) (node (node (node (lf 1409392645) (lf 17046683672) (lf 1409392645) (lf 1409392645)) (node (lf 12684992677) (lf 128657088397396) (lf 12684992677) (lf 12684992677)) (node (lf 66526963769369) (lf 1130496975964553252) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244321) (lf 7453340372176197894166) (lf 3244321) (lf 3244321))) (node (node (lf 2214731785) (lf 105563585773596) (lf 2214731785) (lf 2214731785)) (node (lf 12886417590) (lf 128649974693960) (lf 12886417590) (lf 12886417590)) (node (lf 7181475939) (lf 138002265931850) (lf 7181475939) (lf 7181475939)) (node (lf 3359067) (lf 882806693175001126) (lf 3359067) (lf 3359067))) (node (node (lf 10404098780955983101962) (lf 8633895976193365557292) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 125357547602052) (lf 9150612001129799385178) (lf 125357547602052) (lf 125357547602052)) (node (lf 13503516619794991923246) (lf 108863999754248) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1138712)) (node (node (lf 11476967587) (lf 123157516910646) (lf 11476967587) (lf 11476967587)) (node (lf 13893198023) (lf 134699570298892) (lf 13893198023) (lf 13893198023)) (node (lf 2089211) (lf 675621310113693716) (lf 2089211) (lf 2089211)) (lf 123154362794056))) (node (node (node (lf 1237127) (lf 139646433034264) (lf 1237127) (lf 1237127)) (node (lf 12819226795) (lf 125359358771296) (lf 12819226795) (lf 12819226795)) (node (lf 12765696388194831515674) (lf 1103489671985922086) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3309867) (lf 828753601236353050) (lf 3309867) (lf 3309867))) (node (node (lf 10403111059) (lf 9150449837458353291292) (lf 10403111059) (lf 10403111059)) (node (lf 96114251527134608588390430) (lf 1026937269984608340) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1603340847750348836) (lf 101165002031112) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3506533) (lf 891817192172601406) (lf 3506533) (lf 3506533))) (node (node (lf 18143888187405) (lf 8486367059599694495788) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035941177349128326) (lf 134704670924888) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007267) (lf 118753162035208) (lf 2007267) (lf 2007267)) (lf 85766739034119)) (node (node (lf 6778363941) (lf 8043735279319965663286) (lf 6778363941) (lf 6778363941)) (node (lf 981901281160872082) (lf 1130514567077117972) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1720444884832141374) (lf 891794094777696276) (lf 1720444884832141374) (lf 1720444884832141374)) (lf 1026940571136852058))) (node (node (node (lf 3020136461) (lf 1008926169741606936) (lf 3020136461) (lf 3020136461)) (node (lf 20669939748) (lf 105558888218688) (lf 20669939748) (lf 20669939748)) (node (lf 6241820701) (lf 134702926594110) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 111063023042592) (lf 3350935) (lf 3350935))) (node (node (lf 116558702747794) (lf 9150539909450900865052) (lf 116558702747794) (lf 116558702747794)) (node (lf 175926223028256) (lf 8486529211176512684116) (lf 175926223028256) (lf 175926223028256)) (node (lf 16577781927) (lf 972859988789870600) (lf 16577781927) (lf 16577781927)) (node (lf 3408249) (lf 7969885260326791331908) (lf 3408249) (lf 3408249))) (node (node (lf 1302559) (lf 8486457131592242069548) (lf 1302559) (lf 1302559)) (node (lf 7181295691) (lf 138001460477960) (lf 7181295691) (lf 7181295691)) (node (lf 2007253) (lf 828744804203675660) (lf 2007253) (lf 2007253)) (lf 1026920779659116598)) (node (node (lf 1035927981061849222) (lf 9150566945342316298294) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311307415701) (lf 1130512368188047382) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260681) (lf 909828289731313684) (lf 3260681) (lf 3260681)) (lf 1053928081825431576))))) (node (node (node (node (node (lf 286725) (lf 864785690750451736) (lf 286725) (lf 286725)) (node (lf 162730271342600) (lf 8486529194683838267446) (lf 162730271342600) (lf 162730271342600)) (node (lf 9003002017000365523092) (lf 137998776516630) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293453) (lf 7453367392674450538516) (lf 3293453) (lf 3293453))) (node (node (lf 702640716170477700) (lf 1053965465221333016) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 34638307680279) (lf 8412670166292385923136) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101305045) (lf 138001998348358) (lf 15101305045) (lf 15101305045)) (node (lf 3522881) (lf 891820483057057824) (lf 3522881) (lf 3522881))) (node (node (lf 47830433718291) (lf 1116978477548617756) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953559225) (lf 9150621005030519259220) (lf 12953559225) (lf 12953559225)) (node (lf 2040039) (lf 891797393312530440) (lf 2040039) (lf 2040039)) (node (lf 3539321) (lf 972886377069412422) (lf 3539321) (lf 3539321))) (node (node (lf 4228112411) (lf 1035922479141011500) (lf 4228112411) (lf 4228112411)) (node (lf 129207314800843) (lf 138001997414408) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147447) (lf 7453178237092054122508) (lf 8121147447) (lf 8121147447)) (lf 1138760))) (node (node (node (lf 1335435) (lf 1053942375476805656) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 15033172040) (lf 59926403915789) (lf 59926403915789)) (node (lf 66526426882121) (lf 138000118136864) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522841) (lf 738672807629848598) (lf 3522841) (lf 3522841))) (node (node (lf 1302663) (lf 9150359765465805717532) (lf 1302663) (lf 1302663)) (node (lf 100617327796375) (lf 9372062987713613070400) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843297) (lf 134703328395332) (lf 1843297) (lf 1843297)) (node (lf 3244369) (lf 101166076510244) (lf 3244369) (lf 3244369))) (node (node (lf 48930482233367) (lf 8634112140179386712092) (lf 48930482233367) (lf 48930482233367)) (node (lf 15235375299) (lf 1117018059967332438) (lf 15235375299) (lf 15235375299)) (node (lf 7315742821) (lf 765703198936973320) (lf 7315742821) (lf 7315742821)) (lf 3539327)) (node (node (lf 87046201075363972919787536) (lf 9371972904725949218860) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7315529741) (lf 1103472078054785036) (lf 7315529741) (lf 7315529741)) (node (lf 25233924214) (lf 855785093665898508) (lf 25233924214) (lf 25233924214)) (lf 15704612970))) (node (node (node (lf 10000375941) (lf 1026926274868150296) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 15301640278) (lf 1433647) (lf 1433647)) (node (lf 136354476007636) (lf 1103489671851704356) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260711) (lf 909809595483504662) (lf 3260711) (lf 3260711))) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (node (lf 16644571321) (lf 1117015860944044104) (lf 16644571321) (lf 16644571321)) (node (lf 15369789603) (lf 675616911396012040) (lf 15369789603) (lf 15369789603)) (node (lf 3318163) (lf 101166210727974) (lf 3318163) (lf 3318163))) (node (node (lf 120407194837147) (lf 119858310889516) (lf 120407194837147) (lf 120407194837147)) (node (lf 47834058006599) (lf 9371972933313251541088) (lf 47834058006599) (lf 47834058006599)) (node (lf 974931) (lf 909831583300042760) (lf 974931) (lf 974931)) (lf 119852807421959)) (node (node (lf 15235080355) (lf 139650191573046) (lf 15235080355) (lf 15235080355)) (node (lf 1728595) (lf 134700106776596) (lf 1728595) (lf 1728595)) (node (lf 893021) (lf 7969669061156398088212) (lf 893021) (lf 893021)) (lf 139647037456456))) (node (node (node (lf 79791760533807327459983364) (lf 1035944469373550616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1581229) (lf 126459138850916) (lf 1581229) (lf 1581229)) (node (lf 120410684874907) (lf 137999850012710) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375413) (lf 7969885237237047148570) (lf 3375413) (lf 3375413))) (node (node (lf 7748434236364146507923) (lf 1026906483658915868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200551833775) (lf 8265123246295321624660) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892455) (lf 972858889278226440) (lf 1892455) (lf 1892455)) (node (lf 3457387) (lf 107764488208452) (lf 3457387) (lf 3457387))) (node (node (lf 10478164982626875768844) (lf 981879282807144492) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 44535120453641) (lf 134700240912392) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023635) (lf 6051198665889813790732) (lf 2023635) (lf 2023635)) (lf 1008892087498440732)) (node (node (lf 125355869642914) (lf 9150539923744552026166) (lf 125355869642914) (lf 125355869642914)) (node (lf 12544200349672429731860) (lf 1130488178931875862) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3219847) (lf 7231862348601457147924) (lf 3219847) (lf 3219847)) (lf 1117015862219309152)))) (node (node (node (node (lf 548883) (lf 981879282806915096) (lf 548883) (lf 548883)) (node (lf 10994466657705893576714) (lf 9371981917422762115126) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 65426780905495) (lf 1130496975293464602) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260687) (lf 909808493958610964) (lf 3260687) (lf 3260687))) (node (node (lf 385055) (lf 1144039658134208536) (lf 385055) (lf 385055)) (node (lf 65424633159703) (lf 1008911876090413120) (lf 65424633159703) (lf 65424633159703)) (node (lf 17114603739) (lf 134704671424600) (lf 17114603739) (lf 17114603739)) (node (lf 3227975) (lf 111056043720736) (lf 3227975) (lf 3227975))) (node (node (lf 84022336846697872777953286) (lf 8486484144393913319452) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5570601027) (lf 9372062998708729348180) (lf 5570601027) (lf 5570601027)) (node (lf 61030211084331) (lf 91262015504392) (lf 61030211084331) (lf 61030211084331)) (lf 3391869)) (node (node (lf 1302683) (lf 8265123224305089069100) (lf 1302683) (lf 1302683)) (node (lf 1053962173398212746) (lf 16844980232) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7986798679) (lf 747674506507845644) (lf 7986798679) (lf 7986798679)) (lf 1138774))) (node (node (node (lf 1597603) (lf 704536) (lf 1597603) (lf 1597603)) (node (lf 1351139264859242508) (lf 16643981384) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 66526963769429) (lf 138001460477984) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 747680006884605974) (lf 3277083) (lf 3277083))) (node (node (lf 1695903) (lf 819740899860201500) (lf 1695903) (lf 1695903)) (node (lf 7010591510958326464662) (lf 1035944469373550664) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401323098144) (lf 1130514570432561222) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3473749) (lf 7969885242734605287460) (lf 3473749) (lf 3473749))) (node (node (lf 48929945329673) (lf 9372062967922403770396) (lf 48929945329673) (lf 48929945329673)) (node (lf 6778593349) (lf 1117021358502264918) (lf 6778593349) (lf 6778593349)) (node (lf 7315693613) (lf 909818389160312840) (lf 7315693613) (lf 7315693613)) (lf 85770966892568)) (node (node (lf 2885984291) (lf 9371999926323713490988) (lf 2885984291) (lf 2885984291)) (node (lf 1695823) (lf 134702523580428) (lf 1695823) (lf 1695823)) (node (lf 16712130745) (lf 101164465651724) (lf 16712130745) (lf 16712130745)) (lf 17046683659))) (node (node (node (lf 13221666949) (lf 5771952152) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 17046683734) (lf 4228243495) (lf 4228243495)) (node (lf 1794139) (lf 1103500666968145956) (lf 1794139) (lf 1794139)) (node (lf 3424553) (lf 101165404782618) (lf 3424553) (lf 3424553))) (node (node (lf 1812127763) (lf 136349911810076) (lf 1812127763) (lf 1812127763)) (node (lf 105565801250972) (lf 1144039658134208584) (lf 105565801250972) (lf 105565801250972)) (node (lf 15772442819) (lf 891789696731021320) (lf 15772442819) (lf 15772442819)) (node (lf 3490145) (lf 7969876236634862157862) (lf 3490145) (lf 3490145))) (node (node (lf 981871590655615114) (lf 128654404042796) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 98531217785703672605851654) (lf 9372063005305799114848) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007667) (lf 107757508788232) (lf 1007667) (lf 1007667)) (lf 126452897726488)) (node (node (lf 1351717) (lf 100061330079798) (lf 1351717) (lf 1351717)) (node (lf 5839151171) (lf 1130494775867523092) (lf 5839151171) (lf 5839151171)) (node (lf 2007261) (lf 7305604288900155785236) (lf 2007261) (lf 2007261)) (lf 119856096297046))) (node (node (node (lf 352267) (lf 119852807929880) (lf 352267) (lf 352267)) (node (lf 1466419) (lf 128658296356966) (lf 1466419) (lf 1466419)) (node (lf 6241869909) (lf 134702523826218) (lf 6241869909) (lf 6241869909)) (node (lf 3506485) (lf 891803990382395424) (lf 3506485) (lf 3506485))) (node (node (lf 5704458261) (lf 1144000075715379228) (lf 5704458261) (lf 5704458261)) (node (lf 1144019871287656606) (lf 9150566961834990714964) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 61029808136231) (lf 738672804676943880) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342703) (lf 972886383511928902) (lf 3342703) (lf 3342703))) (node (node (lf 103914386137229) (lf 1053936877918814252) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933166948361) (lf 16844587016) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056371) (lf 7010429357724455305228) (lf 2056371) (lf 2056371)) (lf 11543863340)) (node (node (lf 1368103) (lf 1035927976699150390) (lf 1368103) (lf 1368103)) (node (lf 119311307530437) (lf 1130494776001740822) (lf 119311307530437) (lf 119311307530437)) (node (lf 3350935) (lf 828753600833699860) (lf 3350935) (lf 3350935)) (lf 10469212184)))) (node (node (node (node (lf 1138821) (lf 1144008871808172056) (lf 1138821) (lf 1138821)) (node (lf 129204361732267) (lf 119859653066816) (lf 129204361732267) (lf 129204361732267)) (node (lf 1777753) (lf 1130511268944838682) (lf 1777753) (lf 1777753)) (node (lf 3227925) (lf 828747003898052630) (lf 3227925) (lf 3227925))) (node (node (lf 1187979) (lf 6715389547731715719196) (lf 1187979) (lf 1187979)) (node (lf 105015777091763) (lf 8265123235300205346880) (lf 105015777091763) (lf 105015777091763)) (node (lf 17114554575) (lf 1130511271360757822) (lf 17114554575) (lf 17114554575)) (node (lf 3408201) (lf 7969741127546529169444) (lf 3408201) (lf 3408201))) (node (node (lf 86871553228934) (lf 8486511165991677591580) (lf 86871553228934) (lf 86871553228934)) (node (lf 13356277955) (lf 1053962166686400598) (lf 13356277955) (lf 13356277955)) (node (lf 58830516477995) (lf 111055640723464) (lf 58830516477995) (lf 58830516477995)) (lf 3506557)) (node (node (lf 35736342732825) (lf 9150566939844758159404) (lf 35736342732825) (lf 35736342732825)) (node (lf 5436432397) (lf 16845225992) (lf 5436432397) (lf 5436432397)) (node (lf 16712130791) (lf 76971182915596) (lf 16712130791) (lf 16712130791)) (lf 15301640203))) (node (node (node (lf 1409359877) (lf 15435874328) (lf 1409359877) (lf 1409359877)) (node (lf 103915460059301) (lf 123159530176596) (lf 103915460059301) (lf 103915460059301)) (node (lf 66526426865689) (lf 138003205521440) (lf 66526426865689) (lf 66526426865689)) (node (lf 3522845) (lf 909828289865531414) (lf 3522845) (lf 3522845))) (node (node (lf 1140957193) (lf 8486322014807327686684) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 119852807929928) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101296856) (lf 972886379418288198) (lf 15101296856) (lf 15101296856)) (node (lf 3424599) (lf 828755801064947750) (lf 3424599) (lf 3424599))) (node (node (lf 10330573015638421438472) (lf 8043600165833586163756) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 125908377182341) (lf 9150593986731289870426) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076833839) (lf 972870983906312200) (lf 61030076833839) (lf 61030076833839)) (lf 196615)) (node (node (lf 3422904355) (lf 116560447045686) (lf 3422904355) (lf 3422904355)) (node (lf 5302214727) (lf 1130511268005314572) (lf 5302214727) (lf 5302214727)) (node (lf 1040507) (lf 7969885229540465754124) (lf 1040507) (lf 1040507)) (lf 1035933476472012864))) (node (node (node (lf 188423) (lf 126450682888216) (lf 188423) (lf 188423)) (node (lf 1433767) (lf 128657491050586) (lf 1433767) (lf 1433767)) (node (lf 12765696388745191374874) (lf 101166210834470) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3195179) (lf 972862187813208090) (lf 3195179) (lf 3195179))) (node (node (lf 10403094675) (lf 8412580074508629049372) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956063) (lf 1144050653250650184) (lf 69823350956063) (lf 69823350956063)) (node (lf 1603340847750594596) (lf 81366008102920) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3391845) (lf 891813892698193962) (lf 3391845) (lf 3391845))) (node (node (lf 18143888236565) (lf 864785692227010604) (lf 18143888236565) (lf 18143888236565)) (node (lf 1035941177349128326) (lf 9371999958209550696550) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13651140118577370775602) (lf 972886377069330440) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 819740903416971292)) (node (node (lf 303109) (lf 1116992771199664182) (lf 303109) (lf 303109)) (node (lf 14295916691) (lf 1130507970007253012) (lf 14295916691) (lf 14295916691)) (node (lf 2089087) (lf 738671705165398036) (lf 2089087) (lf 2089087)) (lf 136348502523990))) (node (node (node (lf 1400971) (lf 128649974693912) (lf 1400971) (lf 1400971)) (node (lf 12282388643) (lf 139653681234026) (lf 12282388643) (lf 12282388643)) (node (lf 794717) (lf 1130514568553513002) (lf 794717) (lf 794717)) (node (lf 3277119) (lf 104465953177632) (lf 3277119) (lf 3277119))) (node (node (lf 117108525670533) (lf 8412670146501176623132) (lf 117108525670533) (lf 117108525670533)) (node (lf 1581121) (lf 8634085149367948017748) (lf 1581121) (lf 1581121)) (node (lf 15504007367) (lf 891795194289242120) (lf 15504007367) (lf 15504007367)) (node (lf 3506547) (lf 118759604551760) (lf 3506547) (lf 3506547))) (node (node (lf 990895282651873428) (lf 8043735273822407524396) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12101460473106039078920) (lf 138000118136840) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 9224480056518695862450) (lf 666609716033650700) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 12214255627)) (node (node (lf 127005875298467) (lf 8265123229802647207990) (lf 127005875298467) (lf 127005875298467)) (node (lf 117112149942421) (lf 1130507970141470742) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178761) (lf 7453250299084138692628) (lf 3178761) (lf 3178761)) (lf 981870486713761816)))) (node (node (node (node (lf 1204359) (lf 100061329932312) (lf 1204359) (lf 1204359)) (node (lf 1053936882281627786) (lf 136352327729216) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 48934106603545) (lf 137999044952090) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227927) (lf 909809593067241494) (lf 3227927) (lf 3227927))) (node (node (lf 1695889) (lf 8043555121041219354652) (lf 1695889) (lf 1695889)) (node (lf 105015777091735) (lf 8634085138372831739968) (lf 105015777091735) (lf 105015777091735)) (node (lf 139653010899102) (lf 138001460871230) (lf 139653010899102) (lf 139653010899102)) (node (lf 3195211) (lf 891813892295540772) (lf 3195211) (lf 3195211))) (node (node (lf 18143619768341) (lf 8486529180390187106332) (lf 18143619768341) (lf 18143619768341)) (node (lf 13624729795) (lf 1053965465221333078) (lf 13624729795) (lf 13624729795)) (node (lf 137454725906634) (lf 101166075904008) (lf 137454725906634) (lf 137454725906634)) (lf 3408255)) (node (node (lf 53330676293657) (lf 9150593961442522431532) (lf 53330676293657) (lf 53330676293657)) (node (lf 6241738765) (lf 1130485979237498892) (lf 6241738765) (lf 6241738765)) (node (lf 16577781943) (lf 7453232280287582666764) (lf 16577781943) (lf 16577781943)) (lf 15436177510))) (node (node (node (lf 2483134469) (lf 954868679756480536) (lf 2483134469) (lf 2483134469)) (node (lf 11611185293) (lf 136353669906516) (lf 11611185293) (lf 11611185293)) (node (lf 66526426767385) (lf 134702523777060) (lf 66526426767385) (lf 66526426767385)) (node (lf 3277089) (lf 7305793441184017317910) (lf 3277089) (lf 3277089))) (node (node (lf 5435957257) (lf 10469572636) (lf 5435957257) (lf 5435957257)) (node (lf 136352328261814) (lf 136347495612488) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181492323) (lf 138002266177610) (lf 7181492323) (lf 7181492323)) (node (lf 3391835) (lf 891813892429758502) (lf 3391835) (lf 3391835))) (node (node (lf 85232590831888008332066826) (lf 9371765739143089799212) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1026937276495052932) (lf 9150639022727563657306) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13503584176538449985582) (lf 111063023042568) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 9060286488)) (node (node (lf 12013838499) (lf 125356540198966) (lf 12013838499) (lf 12013838499)) (node (lf 1695947) (lf 137998105182220) (lf 1695947) (lf 1695947)) (node (lf 2056427) (lf 828744804740546580) (lf 2056427) (lf 2056427)) (lf 126452897726536))) (node (node (node (lf 1368199) (lf 116554004594712) (lf 1368199) (lf 1368199)) (node (lf 12819226791) (lf 126458870415456) (lf 12819226791) (lf 12819226791)) (node (lf 14832853195) (lf 1130512369261789222) (lf 14832853195) (lf 14832853195)) (node (lf 3326251) (lf 855785094605422618) (lf 3326251) (lf 3326251))) (node (node (lf 12013723795) (lf 954848888547246108) (lf 12013723795) (lf 12013723795)) (node (lf 11732696719070564040734) (lf 1035944469373567060) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15369789637) (lf 882786895388639240) (lf 15369789637) (lf 15369789637)) (node (lf 3539301) (lf 104465953325118) (lf 3539301) (lf 3539301))) (node (node (lf 51129505521677) (lf 8633941012189639344172) (lf 51129505521677) (lf 51129505521677)) (node (lf 44535120453701) (lf 134699569741832) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007251) (lf 118754638495752) (lf 2007251) (lf 2007251)) (lf 85771235688476)) (node (node (lf 6778298373) (lf 8265096208204882935862) (lf 6778298373) (lf 6778298373)) (node (lf 1744981) (lf 134700107169812) (lf 1744981) (lf 1744981)) (node (lf 17114783935) (lf 909808493555613716) (lf 17114783935) (lf 17114783935)) (lf 1026943869403299936))) (node (node (node (lf 80999653353768227677749252) (lf 1026940568519524376) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 20669939732) (lf 1008911876090298432) (lf 20669939732) (lf 20669939732)) (node (lf 761885) (lf 138001461477438) (lf 761885) (lf 761885)) (node (lf 3375425) (lf 12348686368) (lf 3375425) (lf 3375425))) (node (node (lf 116558232961156) (lf 9371900838335818137628) (lf 116558232961156) (lf 116558232961156)) (node (lf 21475368992) (lf 8634103163766457532500) (lf 21475368992) (lf 21475368992)) (node (lf 15503777959) (lf 84664543035400) (lf 15503777959) (lf 15503777959)) (node (lf 3424633) (lf 891820485741428804) (lf 3424633) (lf 3424633))) (node (node (lf 2214846491) (lf 8634031084182186917932) (lf 2214846491) (lf 2214846491)) (node (lf 6107521091) (lf 134703328296968) (lf 6107521091) (lf 6107521091)) (node (lf 2023543) (lf 6051225687487578062860) (lf 2023543) (lf 2023543)) (lf 1035927978913873974)) (node (node (lf 1035927981531652230) (lf 8412724203990356328502) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510330671253) (lf 1130514567211335702) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326217) (lf 101165002522644) (lf 3326217) (lf 3326217)) (lf 1116978477548142616))))) (node (node (node (node (node (lf 548869) (lf 94562832187416) (lf 548869) (lf 548869)) (node (lf 19864518664) (lf 8634103147273783115830) (lf 19864518664) (lf 19864518664)) (node (lf 9003002018649834291348) (lf 137999044313114) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162383) (lf 882786896194338836) (lf 3162383) (lf 3162383))) (node (node (lf 774698310208405636) (lf 1117015860944044056) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 30239992635415) (lf 8634031095177303195712) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101304989) (lf 138002266783818) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 107757508788256) (lf 3547567) (lf 3547567))) (node (node (lf 47830836387863) (lf 1144000075715493916) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115624304824) (lf 9371981933915436531796) (lf 106115624304824) (lf 106115624304824)) (node (lf 2040037) (lf 909811792090447880) (lf 2040037) (lf 2040037)) (lf 3187075)) (node (node (lf 4228112407) (lf 1053936877918928940) (lf 4228112407) (lf 4228112407)) (node (lf 129207314768067) (lf 134703730999304) (lf 129207314768067) (lf 129207314768067)) (node (lf 8523800679) (lf 693631313797922828) (lf 8523800679) (lf 8523800679)) (lf 14227767307))) (node (node (node (lf 1597579) (lf 12885426200) (lf 1597579) (lf 1597579)) (node (lf 1351104630041640972) (lf 15301640264) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48934106505241) (lf 16443179040) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162395) (lf 7969732112650693017622) (lf 3162395) (lf 3162395))) (node (node (lf 1433735) (lf 100066027552796) (lf 1433735) (lf 1433735)) (node (lf 105015642742935) (lf 116554004594760) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332555800609) (lf 1103500669115629636) (lf 53332555800609) (lf 53332555800609)) (node (lf 3342673) (lf 7969849213937586257956) (lf 3342673) (lf 3342673))) (node (node (lf 48929945346057) (lf 9371981903129110954012) (lf 48929945346057) (lf 48929945346057)) (node (lf 1613893) (lf 1144039658134208598) (lf 1613893) (lf 1613893)) (node (lf 893035) (lf 101166210138120) (lf 893035) (lf 893035)) (lf 9059893259)) (node (node (lf 87046201075363972785569808) (lf 8634112148975479734316) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12249124504285802479684) (lf 1130493675819008012) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 206716307161176) (lf 882806691430170636) (lf 206716307161176) (lf 206716307161176)) (lf 16644104312))) (node (node (node (lf 11074117765) (lf 1053947873035026456) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 15435874390) (lf 3154468903) (lf 3154468903)) (node (lf 16644776148) (lf 1130512369127571492) (lf 16644776148) (lf 16644776148)) (node (lf 3309863) (lf 972859988790345750) (lf 3309863) (lf 3309863))) (node (node (lf 1812111379) (lf 125354795368476) (lf 1812111379) (lf 1812111379)) (node (lf 12953559213) (lf 1144037459110920264) (lf 12953559213) (lf 12953559213)) (node (lf 15772475619) (lf 693631310173929480) (lf 15772475619) (lf 15772475619)) (node (lf 3375457) (lf 7969849215037097885734) (lf 3375457) (lf 3375457))) (node (node (lf 120407060603027) (lf 123156845821996) (lf 120407060603027) (lf 120407060603027)) (node (lf 56630687899719) (lf 8634112177562782056544) (lf 56630687899719) (lf 56630687899719)) (node (lf 974899) (lf 104458973855752) (lf 974899) (lf 974899)) (lf 119852807421963)) (node (node (lf 12013887651) (lf 8043645207327418089526) (lf 12013887651) (lf 12013887651)) (node (lf 5839167571) (lf 137998641659924) (lf 5839167571) (lf 5839167571)) (node (lf 208915397443676) (lf 6051225691885624573972) (lf 208915397443676) (lf 208915397443676)) (lf 981901276328181844))) (node (node (node (lf 1138699) (lf 1053958868151468056) (lf 1138699) (lf 1138699)) (node (lf 1417361) (lf 128658162139236) (lf 1417361) (lf 1417361)) (node (lf 9224362949183415074970) (lf 972868787232243750) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391797) (lf 891802890870751264) (lf 3391797) (lf 3391797))) (node (node (lf 1220629) (lf 1035913683047874588) (lf 1220629) (lf 1220629)) (node (lf 140200551833759) (lf 8412697198885266473044) (lf 140200551833759) (lf 140200551833759)) (node (lf 61029808365639) (lf 81371242594312) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162479) (lf 972885284000301124) (lf 3162479) (lf 3162479))) (node (node (lf 103914386186389) (lf 1008900880974020652) (lf 103914386186389) (lf 103914386186389)) (node (lf 48933166964745) (lf 137998775795720) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023603) (lf 6124985642184786214924) (lf 2023603) (lf 2023603)) (lf 1053928084040663068)) (node (node (lf 1026915284114751620) (lf 981884780365398070) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12544182333624451366932) (lf 137998775877654) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227907) (lf 7305649324896429572116) (lf 3227907) (lf 3227907)) (lf 1117018060974129252)))) (node (node (node (node (lf 548899) (lf 1026915279751708696) (lf 548899) (lf 548899)) (node (lf 90068884478223274941366282) (lf 12885491776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12618104419557713788998) (lf 134702523695130) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3293455) (lf 909808495971876884) (lf 3293455) (lf 3293455))) (node (node (lf 647199) (lf 1053968763756265496) (lf 647199) (lf 647199)) (node (lf 11437512784544503578662) (lf 1026926274868330560) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101288607) (lf 118759604838488) (lf 15101288607) (lf 15101288607)) (node (lf 3260743) (lf 111058056986656) (lf 3260743) (lf 3260743))) (node (node (lf 84023517438318590189256710) (lf 8634058096983858167836) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5033746499) (lf 1008926169741606998) (lf 5033746499) (lf 5033746499)) (node (lf 59930564976683) (lf 12348293128) (lf 59930564976683) (lf 59930564976683)) (lf 3416479)) (node (node (lf 12819095703) (lf 8412697176895033917484) (lf 12819095703) (lf 12819095703)) (node (lf 8634058124478159274122) (lf 134704670638088) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986798647) (lf 101164465258508) (lf 7986798647) (lf 7986798647)) (lf 14630838362))) (node (node (node (lf 7158066364012550996100) (lf 14630469656) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234469) (lf 17046683720) (lf 11611234469) (lf 11611234469)) (node (lf 53332287332377) (lf 138001997414432) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293467) (lf 7969741119849947774998) (lf 3293467) (lf 3293467))) (node (node (lf 1695919) (lf 8043600157037493141532) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925158) (lf 1053958868151468104) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401323032608) (lf 134703462613062) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3490133) (lf 7969903257133114802212) (lf 3490133) (lf 3490133))) (node (node (lf 48930482233353) (lf 100067101294636) (lf 48930482233353) (lf 48930482233353)) (node (lf 55531042054213) (lf 1144050653250650198) (lf 55531042054213) (lf 55531042054213)) (node (lf 892973) (lf 91264834125832) (lf 892973) (lf 892973)) (lf 85763786211339)) (node (node (lf 2886000675) (lf 9372062976718496792620) (lf 2886000675) (lf 2886000675)) (node (lf 5436465227) (lf 138001058463756) (lf 5436465227) (lf 5436465227)) (node (lf 16711884985) (lf 972878683977744396) (lf 16711884985) (lf 16711884985)) (lf 105562176553024))) (node (node (node (lf 13221798021) (lf 119852807815192) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 123159932829786) (lf 7449468967) (lf 7449468967)) (node (lf 51133398212635) (lf 137999716040740) (lf 51133398212635) (lf 51133398212635)) (node (lf 3457321) (lf 891797393312579610) (lf 3457321) (lf 3457321))) (node (node (lf 3422740499) (lf 139648446742556) (lf 3422740499) (lf 3422740499)) (node (lf 1564735) (lf 1117019159478976584) (lf 1564735) (lf 1564735)) (node (lf 8634112179769926238370) (lf 972854491231649800) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3514795) (lf 891803991053746214) (lf 3514795) (lf 3514795))) (node (node (lf 981870491076804746) (lf 136350985551916) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 98531217821735768226848774) (lf 9371981942711529554020) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811091) (lf 972885277557686280) (lf 811091) (lf 811091)) (lf 136348502523928)) (node (node (lf 6778298403) (lf 1008906378532159542) (lf 6778298403) (lf 6778298403)) (node (lf 5839151123) (lf 1130496974890811412) (lf 5839151123) (lf 5839151123)) (node (lf 2007229) (lf 7453178241490100633620) (lf 2007229) (lf 2007229)) (lf 123154362794070))) (node (node (node (lf 614411) (lf 123151745466392) (lf 614411) (lf 614411)) (node (lf 450611) (lf 136354877866086) (lf 450611) (lf 450611)) (node (lf 761947) (lf 138001058709546) (lf 761947) (lf 761947)) (node (lf 3522869) (lf 909818389160312864) (lf 3522869) (lf 3522869))) (node (node (lf 5704491029) (lf 954848888681562140) (lf 5704491029) (lf 5704491029)) (node (lf 1144019871287591070) (lf 9371927890719907987540) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 13208400242012121219142) (lf 747680004065902600) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3482023) (lf 111063023091786) (lf 3482023) (lf 3482023))) (node (node (lf 121506572181645) (lf 1116987273641525292) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933703852041) (lf 134701180551176) (lf 48933703852041) (lf 48933703852041)) (node (lf 1859795) (lf 7231790286609372577804) (lf 1859795) (lf 1859795)) (lf 94563771711499)) (node (node (lf 3691372583) (lf 1053942375477067830) (lf 3691372583) (lf 3691372583)) (node (lf 119311307530389) (lf 1130496975025029142) (lf 119311307530389) (lf 119311307530389)) (node (lf 3449251) (lf 7305658332095684329492) (lf 3449251) (lf 3449251)) (lf 85766739034136)))) (node (node (node (node (lf 1204357) (lf 12214255640) (lf 1204357) (lf 1204357)) (node (lf 129204227498147) (lf 125357211287616) (lf 129204227498147) (lf 129204227498147)) (node (lf 53332287348821) (lf 1130512368456482842) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277077) (lf 7453178242589612261398) (lf 3277077) (lf 3277077))) (node (node (lf 1187975) (lf 774704902646890524) (lf 1187975) (lf 1187975)) (node (lf 101717107957927) (lf 8412697187890150195264) (lf 101717107957927) (lf 101717107957927)) (node (lf 17114554527) (lf 1130512370872401982) (lf 17114554527) (lf 17114554527)) (node (lf 3424585) (lf 7969759141945038684196) (lf 3424585) (lf 3424585))) (node (node (lf 100065692762246) (lf 8634085118581622439964) (lf 100065692762246) (lf 100065692762246)) (node (lf 13624713411) (lf 1117012562409111638) (lf 13624713411) (lf 13624713411)) (node (lf 109412288176133265261609034) (lf 5368971272) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539325)) (node (node (lf 53328528777241) (lf 8412724198492798189612) (lf 53328528777241) (lf 53328528777241)) (node (lf 6241738821) (lf 1103463281961631756) (lf 6241738821) (lf 6241738821)) (node (lf 16712130743) (lf 972854491231813644) (lf 16712130743) (lf 16712130743)) (lf 15301959780))) (node (node (node (lf 2483101701) (lf 15704342552) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 125358553464916) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769417) (lf 16845226016) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178785) (lf 101165136740374) (lf 3178785) (lf 3178785))) (node (node (lf 2214731789) (lf 8633895967397272535068) (lf 2214731789) (lf 2214731789)) (node (lf 9076653868811560468630) (lf 123151745466440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 134703462858822) (lf 1859683) (lf 1859683)) (node (lf 3490135) (lf 7969759143044550311974) (lf 3490135) (lf 3490135))) (node (node (lf 1269787) (lf 8264961094718503436332) (lf 1269787) (lf 1269787)) (node (lf 125358554259650) (lf 9371954915616207143002) (lf 125358554259650) (lf 125358554259650)) (node (lf 69826438324303) (lf 104465953177608) (lf 69826438324303) (lf 69826438324303)) (lf 1105944)) (node (node (lf 6644129827) (lf 12214517814) (lf 6644129827) (lf 6644129827)) (node (lf 7449731147) (lf 1130512367516958732) (lf 7449731147) (lf 7449731147)) (node (lf 1007723) (lf 909804097925365772) (lf 1007723) (lf 1007723)) (lf 116557292929096))) (node (node (node (lf 319495) (lf 128649974579224) (lf 319495) (lf 319495)) (node (lf 1564847) (lf 136354072559706) (lf 1564847) (lf 1564847)) (node (lf 12765696388745191309338) (lf 138001058676774) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3244331) (lf 828752501724708890) (lf 3244331) (lf 3244331))) (node (node (lf 12013707411) (lf 8486367050803601473564) (lf 12013707411) (lf 12013707411)) (node (lf 11732417495893667069982) (lf 981901273039814740) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1603336999258325028) (lf 738671705165299720) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424613) (lf 972878685991010346) (lf 3424613) (lf 3424613))) (node (node (lf 18143888236557) (lf 8043645201829859950636) (lf 18143888236557) (lf 18143888236557)) (node (lf 126457193447558) (lf 9372063008604333998182) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023669) (lf 111056043720712) (lf 2023669) (lf 2023669)) (lf 10469212171)) (node (node (lf 827429) (lf 1144014369366540342) (lf 827429) (lf 827429)) (node (lf 14698569923) (lf 1130511268542185492) (lf 14698569923) (lf 14698569923)) (node (lf 69826975227967) (lf 747678904554356756) (lf 69826975227967) (lf 69826975227967)) (lf 139647037456470))) (node (node (node (lf 1663115) (lf 136347495612440) (lf 1663115) (lf 1663115)) (node (lf 12282388627) (lf 139654620758136) (lf 12282388627) (lf 12282388627)) (node (lf 6510321693) (lf 138000118448170) (lf 6510321693) (lf 6510321693)) (node (lf 3309887) (lf 107764488110112) (lf 3309887) (lf 3309887))) (node (node (lf 85771907383428) (lf 8486457122796149047324) (lf 85771907383428) (lf 85771907383428)) (node (lf 175926223028256) (lf 9150593983432754987092) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007335) (lf 909809593067159560) (lf 15504007335) (lf 15504007335)) (node (lf 3252619) (lf 118759604731992) (lf 3252619) (lf 3252619))) (node (node (lf 990895282651873420) (lf 8265096202707324796972) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1663051) (lf 16443179016) (lf 1663051) (lf 1663051)) (node (lf 2040053) (lf 7969660049559096819724) (lf 2040053) (lf 2040053)) (lf 12214951990)) (node (node (lf 819750800901554310) (lf 8412697182392592056374) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510599237829) (lf 1103489670912180246) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211529) (lf 882806691967041556) (lf 3211529) (lf 3211529)) (lf 1026906483658555416)))) (node (node (node (node (lf 1335431) (lf 981884780365135896) (lf 1335431) (lf 1335431)) (node (lf 1053937981793255562) (lf 14227767368) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 53332287348809) (lf 137999715434528) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277079) (lf 972859988789952534) (lf 3277079) (lf 3277079))) (node (node (lf 1302667) (lf 8264916049926136627228) (lf 1302667) (lf 1302667)) (node (lf 101717107859607) (lf 9150593972437638709312) (lf 101717107859607) (lf 101717107859607)) (node (lf 1144037465285836958) (lf 1103490773510832196) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3457357) (lf 909828290805055524) (lf 3457357) (lf 3457357))) (node (node (lf 13745439023113) (lf 8634103132980131954716) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161600707) (lf 1117015860944044118) (lf 14161600707) (lf 14161600707)) (node (lf 137454725906602) (lf 891802890870751240) (lf 137454725906602) (lf 137454725906602)) (lf 3441023)) (node (node (lf 87045020344130017658339344) (lf 8486529189186280128556) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7315529797) (lf 1130488178260787212) (lf 7315529797) (lf 7315529797)) (node (lf 1144050661371723958) (lf 747674509326467084) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 15704342535))) (node (node (node (lf 2483200005) (lf 105558888153112) (lf 2483200005) (lf 2483200005)) (node (lf 12684992653) (lf 139652204838996) (lf 12684992653) (lf 12684992653)) (node (lf 136904298930389) (lf 101166076616740) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293473) (lf 882787995705966614) (lf 3293473) (lf 3293473))) (node (node (lf 5436088337) (lf 116558702215196) (lf 5436088337) (lf 5436088337)) (node (lf 136352328261814) (lf 139646433149000) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504023779) (lf 118755510911056) (lf 15504023779) (lf 15504023779)) (node (lf 3440987) (lf 909828290939273254) (lf 3440987) (lf 3440987))) (node (node (lf 10404368998033204142090) (lf 11543314476) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1026937276495052932) (lf 9371999951612480929882) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13503584176538181550126) (lf 12348686344) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 116557292929048)) (node (node (lf 15235063971) (lf 126456051843126) (lf 15235063971) (lf 15235063971)) (node (lf 1695943) (lf 137998105427980) (lf 1695943) (lf 1695943)) (node (lf 2056411) (lf 7305586274501646270484) (lf 2056411) (lf 2056411)) (lf 128651921014856))) (node (node (node (lf 1630343) (lf 981901273039798296) (lf 1630343) (lf 1630343)) (node (lf 12953444525) (lf 128657893703776) (lf 12953444525) (lf 12953444525)) (node (lf 14698569931) (lf 1103492970520854566) (lf 14698569931) (lf 14698569931)) (node (lf 3391789) (lf 891813891624452122) (lf 3391789) (lf 3391789))) (node (node (lf 14161207443) (lf 85767678918684) (lf 14161207443) (lf 14161207443)) (node (lf 140200686117047) (lf 1053958868151484500) (lf 140200686117047) (lf 140200686117047)) (node (lf 15369789605) (lf 891794094777597960) (lf 15369789605) (lf 15369789605)) (node (lf 3457383) (lf 972881985465417790) (lf 3457383) (lf 3457383))) (node (node (lf 10478164982626875818004) (lf 9150449846254446313516) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 48933166964805) (lf 137998104625160) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007219) (lf 5534689831825006821388) (lf 2007219) (lf 2007219)) (lf 954848892238331932)) (node (node (lf 125905692565667) (lf 8412670160794827784246) (lf 125905692565667) (lf 125905692565667)) (node (lf 51133264076821) (lf 81372115501076) (lf 51133264076821) (lf 51133264076821)) (node (lf 140204511772862) (lf 81369229426708) (lf 140204511772862) (lf 140204511772862)) (lf 1035951068658057312))) (node (node (node (lf 95118293082253) (lf 1053962166686400536) (lf 95118293082253) (lf 95118293082253)) (node (lf 169328146415636) (lf 1053947873035092032) (lf 169328146415636) (lf 169328146415636)) (node (lf 15101305051) (lf 134703329247300) (lf 15101305051) (lf 15101305051)) (node (lf 3408193) (lf 118759604551712) (lf 3408193) (lf 3408193))) (node (node (lf 954848892909928580) (lf 981870486714236956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691421881) (lf 9150611997831264501844) (lf 106115691421881) (lf 106115691421881)) (node (lf 1108012517094375590) (lf 747682203089190920) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3449251) (lf 909834882237677636) (lf 3449251) (lf 3449251))) (node (node (lf 2214846487) (lf 9150539918246993887276) (lf 2214846487) (lf 2214846487)) (node (lf 7181393995) (lf 138001863180296) (lf 7181393995) (lf 7181393995)) (node (lf 8523817079) (lf 6125012663782550487052) (lf 8523817079) (lf 8523817079)) (lf 12885426187)) (node (node (lf 8486322024707295297670) (lf 8486511180285328752694) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9003002018649834406084) (lf 134700241387542) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178765) (lf 972878684514615316) (lf 3178765) (lf 3178765)) (lf 1144000075715018776))))))
set_option maxRecDepth 524288 in
private def p27488 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1932823c5bd208d2f0e5e1818d178616f48118836a0b3014c05d817f033e043482bcfe50c7541563748658a0473e7406a8fb120462f040948be6a0a314040f44bc397862da2821c68d06992f0e2de8bc317ca301c09188369787410c5e180d30b9617248288c0b0402302402580f702ee01c4060903ca0a716bc162505182320a7c608465b862a0d4a302c65b0d8a1812827cc09209b030411e826a9feb01c4060823d1fe9412e37e8680a087410c5b450498b7a20da823c1c104b2087a821c5bd208620da822c6fb206d410e0948c06a083410407480ed11f1410643380ef0ff540f611e8086a07709540fb50318b4a3f0e2e386fb0e1e1c32327c6ef0c9d3ebe0498faf00c930d67e181a29807300c5f3812f16cd300e093812516d91e866018c3502462e4a2acc05b01a6045a08cd03d0ab22f940c885bd0f4204622acd03b207a17242ac856b2082100482182c12061410e2df85bb087e1262820c5bd14763ec481e8bc10b7a03b441b45f18be21aba7d3c2551f4d40fe7a984aca07b16f44e088370212292281dc0d5207306347ce50378afe16920a6c0730b7e05440a685cb0b9200a400b80d503c608f40bc503589fa07f235ec70f0d793e1e7c384ac8dfb1bfc37e50338c1e024a818cbf3205f3ec460846a98e1e1aa2816c11d04f940ae1c78c98a04f087c6384f2f8b7a409c79750298b7a286a813c2d11381176e2c485daa04b01cc2de821d043600a40558f9c9f6306247d850238246047c5e347198e361c647c75021981a144c60c4fbb81aa3eea80fc099013e3eaa5cfd01f20422e6c0aa8b9ea043056c0ab8bc2a03f2f1c603815917453ed602d818f1f694076618817f17f93fee7fd8be502fa2f9a80dc17b184a05f40bf8c0d1f622fba7efcfdf0a73015c3068645012614e40f9501981263f2432a46538e0e194a80bc5bf0b7a31d47a38c72a02b1bdc3215013823e0432808c18f053a4032807c6f70bf1403602d8118a017129424c50098a263182803c5bf0b7a0edc1dc8c611e8e31727f1c05501263f8c08850058b7e16f4801c0770719400613d8fff9f1616927fec071010d3fee0bf8183180d3fe663084ed1959180638486009fef16fc2de8c0b183213b47a38c169e4f15542e38f270de117ce2f985da9feb011c0414ff38e1219527f8c3bf1fd13fbe1db83b9195917b634980930bda18427f6c60b01253fae37b868c9fd316fc2dd84a29fcf00a410f4fb180e63ec27f0cfe101253f9637b861c9fc7187437b860a9fc318347efc4f902193f762898bfc9fb701ac0368c0c9fb31c1c30c4faf9f5e17d27ebc6e90c592c6e0eb8b1a9fab16ec181829b05d53f4e03880849fa3060c08645e5821a186c2f2862902753f3e38486289927095c2dd8c931f9b064c1774fcb877a128a344c7070d113f2638486089f8f18dc0d04fc58b760bbc05882f5075a067c7e1c0931f5e18da7e0c5bf1f7f01cc0a64fad9f5a055c0388bbe9f7b02641354fbb83163e727dcc6190e0e17d2309c6390e12184a649c303192507ae2de807503d5191e03b8f348bd717ac3234fb78e3a1b8e38786e29f6b0a740894fb38c8e024c2f5860e9f6316fc7d841eb84b6086a0f2c1e5003207aa7d8c0db02a13ebe38386069f5b054c0aa815717c62efc7d5c04501053ea665c8f4719793e9e0dc81f69f4b0fec07e4f1b9e36168a7d1c05f062a0d5a7d0c01b005a078a2f9c7190be61c2e38585c69f3f202c21288069f3b16fc7cdc07302a10bb61df84a285d70bb405582ea9f3302b41774f97838607142ba4f9587ca1abc2d385f18be21c0a7b7c4751edd3e4e23b819709593e462c085a29f1f15fc7b94f8d84fa3e2e37d86678e1e199a7c4c6fb0b4d3e1e36585ef8bde1bf42d14f858dfa17bc34082f89f0716341a3840e9f03064c1778f7f815e12827bec5970aee0ae42d84f7b837a00ba7bcc58b0bb53dde0ce82fa8ce31c6c3384f7589561aa438786c89ee716d42ed4f718bde1a02334c27d037f171c0df86689edf0f042554f6d82120a4235dc6330d571bfc35546318d761c6c3184f6b8b76164c2ef4f698cda04d4311c5f10c453d9e031842719f53d961a380631a753d8e38d86ba8d671c6c3594f61899e15d27afc6ff0cd13d7613482630161133e014802b099d3d6e2c88423021210427acc2c90ba53d5e12d82189eab168c2558f538dfa1bfc3654f5188323d3e1e383e29e9b005c7a5c02b06713d260268340893b0c7424e4f4780ee0eec18e838e9e8b034c07b4f438132027424d4f418b763cfe16385d29e7b017c1a944f98dd2187a27ac4f509f215d279dc4db1e73171c36b81bf8dfe1c420dec1bd037e15d279bc05f07760d4a79ac3bd071d3cce2c984989e6315dc2c985b09e5f16ec2de8a74893b01dc1dd838886ab017c18a83548933127405684989e5b171c17c870d0e1e19fa795c2cb0ba53ca622985c70d763c9e38d870a9e4b070410c4f238b4a1354790c6fb0dab1c3c36a4f1f8b7211bc29782291e3b171c33186ef0e253c6e37c8f198e361c6278bc5830852169a78ac0e302953c4e21b85a89e2316142d34f0f87a60f540174f0d8a8e09ea0ffc1c104b207fa785c46b0b720f2c2294a7d883e0f041b84a7b94f610842128a7c94f729ec21b8a8c9e133c244e6843713d13c262108425139d3c1e5488a9f083e2a021b8c34706e1) (q (ReplayFast.packedGroup 6 0x183437486750c161bdc3468099015602941a6908189ca0b5e0fe826b05060bd416b507d80a6024c30686e90cea182c37b868d0c121c2432a836106160d3427281f903fa06a4141820d20fa0b5a83cc01903f141c60189069031a41665e1902118390e0e2898382a09b06340189069181a05ec0c885f917dd410e124908aa07b182c37b868d061200b4029836121120d32815c28303ed409e1dc83b1198117e609185f8a017402c1e14381836e06d42978f2685170924006800f02820e04109428585160a147934ff7806241a4638818d1fb602b404f80530b7e16f401b81ad0022083c184851320553fbe091905897db3fbc65c83b519792f960c88bf4938b181c04946458a02079230cc619049e094462c461998d6093464e45398a262952018c0310ada15842dd85bd0326064415b8bed180a14e40f889c50a62270229cc03103222fb40c68be503262fd41008be920c62fbc29c806b049a2f9c05d817b00a616ec7fb86190c8a29c27fbcc050b7e15a42b085bd042629b432a84ff0e123d1c3048bfd076e024a322c19100622fb4602818d17ca064c5fa820117d2418c5f7806b049a2f9c05d817b015a027c02985bf0b7a144c29b8bfd01263d1c1c7860b18022fec18486f706ca410a30cc5bf0ad215842de8c0509fe144c7a38bfc8a7302ac04f85bd035206bc10f8bee806315b42b08103006218643228ff7059e0adc29c4c078b7e16f41db83b9210914e60c68c0704020a24126817b0b7601ac83f9081035e271416b86750dd214e461b4ff7806230e2322c0310c8a30e60c98c2c8de71c3c37985548c8b18640188103031a15b42b082cf05120adc8438f2f180e09343224673835e413a322c06b0c8a30bc619817b00a616fc2dd80bd06ca0ec404986070e0e126435184a5078519162df85bd1e8e0dfc6184619984600c60c980308bcb088480f40318bca048c05d818d02f6014c01886451826033482f90590c32054c0ab87070cb62ec42fa80651fea00dc621464582f600c461c85e5024602ec029824d0c8a3fdc82f861d0dee19cc16b4ff7831a16f4055809f04363f6c0bd8053178630340d78c1b183a0ecc28980931fee182c80a81f28c8b30e401882650c8930e6018818d0bca048c0bd80ab00a6302c62c905f187218745d486f70ce641bc6288bcd84920b5a018c18d0bca048c05d8031181630e45d4902702a62f344135027831a302c09180bb02f617e261cc18d1816048c05d817b02ae17e25e6c17b0bf205545e68265203d17e6066806b200e04ea018c18d024602ec0bd80ad0156029402985cb0b920a24609902700d60334018815302ea05dc0cf80450c7618f483786f70dd231c42f385f90c3a1834123810f012630e40328011068a0c241a98c969873026404f8037207a310a018c289006117962dd82f50bca0a0c1758c3905124134018c65b024616fc2dd80310932129483840318132027c0188033010a2ec2838c18d182602ec0bd805300ca17e437b863b20e20682813c0ab013e16f40d481af204d41c604c809f02aa055c5ea861f176141362dd828305d60a2409180bb02f6054c83881a10c761bdc2fc904d0cb7326c05680a506ca0dac64b865b192941c62dd85bf201541362e585c9031a05dc0a985bb05060bac1448c13024602ec0298065006e41e2803c5bf0b7618a438486392016068261cc2f50b76179414182eb02463164168883a8c3f011404245e585ea048c05d818d02f6026405580530bca1914605806b20be186430f87070dd217fc30690070126413461c803704d641c4110908f175141360c68c0b00d60bd405d809901563fd41358ba9044200cc8474645831a02b404f85bf0b7a19145e182011812418c60e838d20411916029812302f6417c30f86e90c321c1c2ff904d211a02ec04c80ab00a608041358221212219141278c4ea12301ac055809f0b7a06a4002821f1756423e0ab807c8c8b1834035817b012619142dd85bd03e6313c299853914e9313e63c9063189d4236029812302f6417c30f86e90cb201ac04c80ab035e091c135904f84420832826c123017605ec04c80ab00a6413c035905f0c3e1ba430686450cb20804837826b209a088461d81af048e083c04981f30a66313a2f2c2f5031a172c2e481770bca413c03585cb0b9206340bb8053024605ec827905f0c3a1bdc31580cd02a604ea83cc0ab20de413461d819320f2310a827c18d0156080482745e5831a054c091817b00a6302c03580cd0bc9422e1288c78a11313940fc50878b7e26e2842cc311e8e30ba841c6e90ce942066129063183d41fe05d80bd186541f617a907b844209aa83cc0cd030601b414485e49f93048c6154bd38022024c7e485e2822f15b42b0812902462f4c5f980d300b6045408b818f055d418e0dd9062a0ef034c839507580b6045a839c05b03220452317c18500d618ba7dac0d31f691a4e33d8692a0e309148378c51049631aa837c0710b7a08cc10d5007a00e31aa317c2d7027619dc362862ea0db06ec0f1506b8c12024a834c075208d419e82582fca0cb03041354baf82a6055c7fa8baea0c716f403a822f04391e8660187a08227016c0c78112a0c3014c05a9060979700cc01a8bcb1fea2e6a830c07d00ca403c301505f819a043282ec46b079611527d3c05d1f4d416e12b82ee9ee301b4106464d9ee2) (ReplayFast.packedGroup 6 0x31aa1bec37d0b7e16ec0028fca86fb0014308860f04a20614035800500a616fc2dd80930c0e1c1c351837d20d2196c2ffd0690b7e16ec2ff4b9d800a3fa22ffcc7706ca402a1bec60f04a2061409c8b9c85db0bb4656413980ea01ac0298093000a16f412990630a6e086c10f8221035204e47f88cad0c121c242f186070e0e17fc0358053188e2edc01b837c827301ac02980930c121c242f186070e0e17fc5cf8037040231845d4830f02712e7e30487090bc6181c38385ff00d6014c6248ba7061e00cc09cc13900f92e76128806b030a014c049860b0dee1a3400285bf0b7631d4628861f0cb70bb4639461f89da0a2c63b46119fe22fb2307cc7900ea411c6358201189d17e62768a6c8a6f094c837437d80fa0df409cc1390021145664b82ef06063212288cc5905de0c0c62b450f99263272286c0930c1e1b14375853e86f732f42b485610b7613fc7fc8a7085170ebc029830f05150c26029828b86ca0d32081c0530352003c0d7834d21123182018c153013a028c0aa815717b63eac5dc4005a0fe06342df85bd0206001460b8f4720e10016002818d006241a47ed817b00a616fc2dd85bd03260644288828b06123d1c09f86290e121824049851514b229542fc8537186d0a2e00281030b7e16ec2de828b14b2295429b837b0bc90a2e28680310206064c2888191000a06348348fdb02f6026402985bf0b7a024c30487090c52195434e850f176a3d1c14580cd02810a2e5fa8bfd05160e0a286c0310206064c288819120d2143430f45d79faa31ba287cc371f5a08840a0800b04190e06308809286a729d410882130bae0e02002c03102f616fc2de819303220014288850f06123d1c28a85f906a5145660283b717f90c260c88103031a00c48348fdb02f630bc5fd83090246401a288c51104922f2a288d069208631c2287c0050322040c0c6803120d23f6c0bd80530b7e16f404986090e1218a432a83091e8e2e7c09d800b019a084c7ee8c0486132fec066813a800b00141848353980e30da184c03120d2040c28680910272054c0c68fdb015a0294029815502ae143c1db900517b62ee46568ff5203e31241108037035a083432b86f70bce004418483528a1f0de42f2450da02e0edc63c4005832600c48348005050b410c5e740058322054c081818d006241a47ed817b0132027c02985bf0b7a024c30386090c161c1c38486f70bea18dc32a861d0c3e2ed47a38005186e30c4289821100f608840448ba2800b04e423881530322064c081818d006241a47ed817b00a616fc2d985bb02aa055c5ce8123021e417c1e58283093212940d2850f000a14342888513050a3262002c123031a00c48348fdb00a6084c79780050cb60192287c2830b6632742f28f2f0a2a143c1424b9d97822e747fa8be8976b054c617815502ae2f645db8ff5203e413c623461f831a00c48348fdb02f6014c049860b0dee187408180ab014a31cc6128bef0246417c14190348bcb16fc2de8fa88207063401890691fb605ec029902702063074606861f0496024a081c5e5006241a42df85bd020629540c98c71193a2f1c2898c988207040c2f2817b176a064c61c85f917e92ed609c819317692f3e6388bcb84963272081c5e50206063c5f24bc7831a00c48348fdb204e05ec02985e5193a31c41258093015a02ac052809f0b7e16f41c7903d062e32525dac1530bca409c0c6803120d23f6c0bd805318e23274616824b02aa055c0498bd5176218247fa901f0e12310c11085e30caa3fda2f2d027031a00c48348fdb02f6014c82180930bca187e8138031031a02b405580a5013e16fc2de9071071e40f418b8c148bcb00c483485e50c3e17940c6803120d23f6c813817b00a6410c04986090e121954314813b001a002c066820d044242141b2819118012e7e01890690c3f413461245e5831a00c48348fdb204e05ec02990430126182438486550c52026405580a5013e054c2f2861f173e2ed483e81410016031c1068bd7044201240414bb5984a05545e7461f8bca054c0c6803120d23f6c813817b00a6410c04986090e1219543148099013e187c8438141211600340058bb5041a0884041908506ca2ef230fc153006241a404c809f184a055c30f8baa8bcb054c0c6803120d23f6c813817b00a6410c04986090e121954843908b178e001401b8bcb18762e9c2f2820c978f063401890691fb6409c0bd80532086024c30387070bea423c2528191183e42346198be7178e0d9408f8064a11b11c409c818d006241a47ed902702f6014c82180930c161bdc30e8155211a2f041e59090983f423c0c884a5006241a40c68fdb2086409c0bd80530126182438486550c161bdc843908b08e204e40a9861d0132027c5da8be9183e102c8488085174542460c6803120d23f6c813817b00a6410c049860b0dee187430387070c6e17d42d9812320be01940d2828306ca3cbc6608c770a1a1444142508f8b7e16ec24c508d82aa043c5e04c1f831a00c48348fdb02f62fa40878ba3184a423460f4be997de2e745f4908da03e413e0d6904e821f014c091810ea117055c6128c1f035a088c1064bb5806241a48219027031a3f6c0bd8099015602940268045175641f45da508782a600c40c680ab014a06e47fa81f9173e012c8285085831a00c48348fdb204e05ec02990430126))) (q (q (ReplayFast.packedGroup 6 0x172c2e485bf06f5040e0189058810f021c081419f97de3fbc6124103815e028c0188bc3000a16fc2de8cc1077a306c65d81510a2600a410f8c76810f021c05780a300622f0c00281031fe20ef410885131959021e05780a9014600c45e180050b7e16f41c18fb102a200a406a821f2086021c0fc84e5077a0d0c1b280bd075a02bc0518053010a067c5fe8bdb00da00d408f8fae810f02bc2de80a30b7e00140a88029043e03540618fb100622f0c2b68561056e0ef40438343830e30145fe851317dd021e82180bd075a00c45e1805306860e3403680930c161bdc30e808700a613b46028be30512404a1a1c3430ac215a427f80bd075a02bc05180530b76021465e8c61033e2ff45ed81af00da0a2408f8fdf14190e3663c84ed18a10e0e0188bc3183a0e0c834838c870700c460e8bc318160e0c1c6c3bd20410e0e0189063040230221bdc0731f82054400e80d5016203040bc42d78d1217d208bc031000a16fc2de8c1318e201cc08b4211806200142df85bd182e045c639419f806200142df85bd183231d408bcfe702a10216029806f0bda0a2a018c085006216fc030882e810f40246354085889e021c12a800505ae045c04282111739045e00285bf0b76128c0cf8087010a41a4018806b00a6324c1de8c771976092c0498117075e18220cfcb9d010e41a40358053050a024c30487090d3a0214043803100d6067c1de8cc1022e32ea16bc18506f502165ce808704aa41a400285bb010a0b3c1798fd506f60a0c1538c9300d6014c637824b0126182c37b861d17e63f2482f420da0ae069208bc30f0705021608b8085030a0efc64b4085822e021c83480310b7e16f40428c71192e143c7a38539193102160439069050a01ac0298093022e00c42df85bb0b7a02141068a5514b2144c2988a5309fa0ef4656420d877e31ca08bc087000a08340c28183022e2fd2106c08720d20a14018806b00a6024c30487090d3a083428783bd19320c3c1c6420d810e41a4142806b00a6024c30686e90cea182c37b868d0c121c2432a8629013a095402e8031033e0504006800b06120834272822105ad067e30387070d4617fa08bcc7d00ba0a7c81d80290235021e0028087075a3fa2043c087000a16ec12b82ef0606045c0be8c2a822f021c6498257000a16ec177830318ae00142dd808704ae0bbc18182f500d6014c12780930c0e08043838c2b188218dc08b8baf033d021e0438b9d006216fc2b48561077e33041088c6509fe13b45294087810e113e1d68b9c810f021c62c80050b7e16ec251803100d60efc1de8c970a1e3264276830f05160e3434583af8e121a72043c08707620ecc1d785e4810f00142df85bb010e128a1bec07504a602c2043c185006201ac02983bf077a186404986090e121a740438c5d18c231ac187837c810f01ac0c280530126182438486550ac215a41df84ff077a02a422780871959113e035818500a6024c30487090c5200c400285bf0282294c06180cd09da0454602438f84ce02c21c6c38318e20e5429b8bb0810b18243848629030a0274051803100d617941c88395027e32ac5df815300920212043c24d013a028c0358391072a328c5db8537009231cc339808686fb0e0c1ca8c510a6e2ea2018d07f0b7e16ec002803109450dee09b85bb02fa3fec61682a705e506de2df85bd027301dc1c74031800a16ec0578031077e145400285bb015e00c409c8c9b05de0c0c645413980620ef40db813919323f5464341398062143c09c83650b7a144c51541b7806204e41de80af000a16ec0db8c9905de0c0c64341b78ac20efc2b484ff0062143c05780050b7616f42898a6d09da144209cc031027241a42eb8c70827300c428783bd075a02bc051806b000a014c0db8395027214dc628824f0c3e406c2f64139827205f45d141b78b7616f463a8c990436099417741398062143c1de83ad17562ea412781388063001401880bb036e3fc461742ed8512144c4e04211877e32c20dbc031017602d45d18071042202cc00285bf0b7a06dc1a9838d05d90d4e02e8255016106de1de81b685db0d0c2b485610b7a13fc6188c371846144c2fc4211984a14dc5d141b7806202f405a8cc119762ef429b8c770a26018482441b58caa06da018c5bf0b7600147e580050b7e16ec01883ad094500c61be8249030a01ac00280530b7e16ec04986090e12195401881b5036e0bb20dac031000a16fc2dd84a302070efc65c4031800a16fc2dd84a306fa0924035818500a6024c30487090caa183c0db81b500ba182c37b868d015e32ec1b28103041a088404e80af00ba01ac0c280530126183437486750c161bdc34686090e1218a40189081061100c6035800d027600c461841b7849201ac2d985bb0b7a1144227851306a506d6307834306fa0924035818500a6024c30586f70c861a3430487090caa18a400285690ac213fc0da8c6106f63fe40d781f30f321e7410682d1044228647ae8cbb18620c24018800d027506d62b083430ad213fc124806b0b6616f4228844f0a26084c53682110a5e06dc0da84eb1e4d183e3078255197a01741be824900d6061402980930c161bdc34686090e12195400285bf0b7616f4660828b09ca0dfc1ca90790f4a08442518221013a021c5df460f997a0df4124806b030a014c04986090e1219541bf8213035e) (ReplayFast.packedGroup 6 0x15d21bdc06d04920dea5c2c0bd01763a325bfc0fd16f712240bb42b59a8a0ad46704b7999c2055468a4b758792114a5b9c6391f9e04ea5b8c53d1c892db601480f696d30c142e94b6786de01942fe8b638c4e0f0a5afc507058929ee67b90111a7929b60be81831c3927162908836917706140be8e828f3f092c7f6479983260ba238dc0451fa51c5606080470e291c5e16582428e2b08f47fe471380563cf2388c6010c711c3e1df83588e1b13042914709862a1c1e1df8f3c8daf00cc05a86d68dff0fec7a580fc848309042e946f7862a3cf237ac02d06751bc62bb85d28ddf1a647e343e187c203c208bc0f10023045c00846ed803e078a375ce8d07663a3a374c5e90cc91b9e79c84d88dcb138419e46e18cf6155236fc18f20191b6618a833c8daf01f4302820e8d9f0a7415d46cd8b8e0c6e34282fa86330c6c18c85748d8b186434684aa8d6f19d430c46b581a60452357d0771c610ad60638150855b0ab42b382b48be716d42f94085876a02120a8c24902a11a9e03490608d4729ec783409382fe024a087c17f021d0c261d883088d43012c0f1469f8b6a3de2032c05300c914662db85188a2f16dc28b445b8b72116a22bc5b908ad114e2dc8452827701ac09d420f80da083a09ec06b027905060358140869b01641a6407d80d201f21a5c05906950d4602c8350869f01641a7413f80d604fa0f9c05703e5044602a8110821b0154086421380da084a2ecc5b50bb111662dc845888ab16e422a469d8dfe1ad234bc6ff0d2d1a6e37f86d68c2f1c3c30b465f8e1e197a2f3c6f70bcd185637b86148d331c1c4e245e18e0e1782343c7070dcd1a1634386848cdf1a1c33746518d0e194231ac6870c69189634386248d1b1b3c366467b8d9e1ada33bc6cf0d5d19d636786a08ce71b3c34d46638dde1b9232dc6ef0dbd1956377869e8c871bbc34c463d8dde1b622f4c71b0bd118b638d86e08c5319ec37646278cf61a9a30fc6c50dd51876374863c8bc71c242f145c78e2e171a30cc7150b8d185e38685c68c231c4c2e3460f8e22171a2aac6f50aa917a63788554802317a400845e78bce00422f1c5e3002117862f080108c1b06145e6460b819a01547e8444f82fa113a304c05d2075181e2dc905c8bb716d42ed45ff9e5e40a22fcc0751ead0e2603b8388811701c404541f780ba07da1c5c0770715147e2de851e83f701740fd41f980ba07e20fec05d03f9087e03a821e843301d410c421b80ea086a2f6c0751e49087603a821c8bbf16ec2ef44018af61002233c5bf08cd046e02d811a810701c4041408980e2022208ac05b0229138e2bc84e2880f15ec20344038af6100a1ffc57b07fd10162bd84048a4316f429045238b7a148a28ec5bd0a3916c62bb85b08bcb01cc78a414b80e6052a0a4c0730291053e039814e86af017c1ab435980be0d622ebc31d1e6d07fe02e81fe8b9700145c945b3800a2e322b6c005170914e60028b7e8a6f00145b94515800a2dc2288c00516d9143e0028b6689d700145b14451800a2d7a227c06b018e055409d41738dde198a0b8c1730ba205c21d7c0c301a605441d7815702aa35ca1d7cd9302b237720a8c06d030a054409d438380d60e0a1c6c4a50baa12621adc05f06b50e0e0a0815182a2084a108c5af0891054682a862c829b1b1433b4119850a021c12b85bb06063f32081c7070c4d024e062811d0219021e1088119020600145c48b95000a41a45ba83b704923ec45b3805516da060403780870126182438485e3000a3ec45b3805500de01cc2df818d1fe205440a68b85018603545b8830f16c606b401f8010850b00145bc411982063ec42b68561056e04dc08c8073000a16f45c48b950a262dd4129821f033f00a481c41038206067a0dac099013a128a081c2110686040c8348fdb030a41a414280050b7e16f45ca8b75076e144c52a879f036a1c24304808701250dee80c8212868700145c442ed8c1a024a081c103033f00145b44103800a2dec0028b890b9617242b6856102060adc0cf853702ee00142df85bd16e62d9c5b68b5f0512055c45b837f115d067e2b6856102060adc0cf41038322040a0cfc005033e2dd2108c00516f5040e0818537000a2e240028b8d072a2d7a105c8a705a222ea0cfc0050b7a2dcc5b382ed1729040e01880050ad215842de8b7317122e542898ff109fe17e45c24087800a2db405f8b8c80632dd4002c5bb000a021c081834304ba0bcc15380311ff60ef41084031810e0d0c00285bb04ba0bcc15390690062324a08bc6e90c2d00c608180311786406c289901c8207021c081907f068600142dd825d05e60a9c14182ef05ea41a403b85bf06f63f040a8811702a6030c0cf824b1925040e83f8087068600142dd825d05e60a9c83483830b7e040c039800502a2030c7e08153010e16ec179828305de0bd40188bc32046067c105826510050e0e1a1837b022f16fc039800502a2030c0148fc102a6021c2dd825d05e60a9c14182ef05ea41a402e80530422408c0cf809d075a01b47e28093022e2f9a1bdc087068600142dd825d05e60a6c0188c108687021c01880050ada15842dd825705de0bcc181902f0565045e029860b0dee1874815810c810f00c45e180050b7e16f40438c130a1e01cc0a8802b022e144c79a8c98822f021c08b825318e1021e0438b9c8423)) (q (ReplayFast.packedGroup 6 0x31c0ac813c9b83166c2ef446188c23e6a6dcc3250ae936de231849c9b67091c0f9465d841e1974314853a8ec31d8429d4d99866a012c271410182ce04026c9c2cb02ee1abc6c3c0d51f351b0633186c09ab335643fb80ed11e9356607480ef10c534ce02e81f9004a02c2318c6fb0daa134a0b0c63102c1345629783a6978714ac68a44d9865e2f0c1f3854f0aa61364645827c97871ab4358863d0cde2f0a696c4bb09a531e62a2854718f1345619684d29a0f145c7db85d8998312e429584d3074e19d436d42158982085428f4c6b8a5e01ec1d5c6110caa0eaa3cbc46b08a51dde16882fa8edb0124045473b9a4e3aec1b08ebc8e530994033450d9ebe09ea033c73b0eda1ddc63580a100e2005401281f7198207bc0f8879d0a021e5c0f381d31a3a366405a8e2300e6395c03b8e9f0e521ddc050809f00ce0a2474c82f3030617542868ea499831db403b8071002a01d40128eb51b363afc1118e9303ce138465ecec107223aea65dc6b3082132e603b80750ac6148a075c47b01d63212658c58f097a3c9a656c5990bbd32ae0e984da96f701c40398b7a99470cac6284c9d84f215d264dc3e1095915562aa867707c5326623c8a7a992f37646e581571ad51dc603b80750ee11dce13e866f0e0a169a3b8c52b0a4e1dc43868772992b01c400a8075004a07a41214c9389aa322e31e866a98e309bc074827c8f1b09bc13e4755859201c403987548a1b0edc28647618c3e40ca3aecdd502ae35920b1c1630b8d1d662978a7a8e771cec1604755890e05da39dc73b05922dfa3a0c37f08a51cee63587410eb21d54074873a8eab1d54398878d0ec204247b3875c8f1b1d7c051809f087e126a3afc07700e6120463847418e821d663ac87768e831d7c07480ef0e811d7e39880ed0ebd1d663ac8023002a03dc635873b00e201cc64581090f19322e6dc8d5f02ae36ea643c5911ed932161e3841d07c931e61f28c7784fa31ce33786b096ff01c4011801500e62dfc0b84c7187a2119a637c015004a078a635c09f0046046a367c6cf04853196308863d09a5318600a802503d1317603b80750a41311e6238e5c98b3056c0aa8d86973f2e7c3074c51977e0f8a627c6d50c2e152426a4c4982b2365a623cda502ae39d2621c259038207e261dc255186d30e63338617044a0a020e3c1c7039215d261bc1b903f130ce06082331ff930c60c58148985f37f41b58df6985b094c1178c2b8376086238cc7190df1309679085a4984712ec26c4c1f872a0e446b74c1b865a0dfc77f4c159f863c4216bc2d70695304e1c4852298230aec2d84c09809603f2603c25705d10f863468618808301041f04c0580ea096c0584c01818a03346b040e181c23e6a5fec04f09c207a25fdc4c917eb16742ba4bf38312036c08d4bcb87762f2a5f7c18b04b60ba25f6c0c11ff92fa67af868097cf095c1794be59e3217625f1c1f11d712f6e25c84d497b30f1c20b83e48e471a343914bd7890a174a5eac48507fd040606a814881f7040400b80fa979f0f441ff4bcd887e2eda5e5c31d06b5058e31a8162978f16fc2e94bc384fe154426c43418aee3caa19bc33700360d025e0c049062e0ce25dfc6770c312ef623584ac976f12041e8840096e314945b84bb58d521b54269854f07c52ec61e88404975f10842564bab84de0b4414845198c22198c28c4ba98aa609f25d3c41b1f292e8e260851c938b01ac03789c507921afc5cfc6ab07c92e762bf85a6972b1314261802e8c0f11dc303438f84c20e3a4e2c46d13892e4e82582fa971b03bc0b14b898b8e15042d34b85859e177a5b8c06f00da29b253dcfc30b4d181e0358069033205822f7c6070bde1afa536c4bb0a3127161e484589177005c0f1471180923f4a375c04b03d11b3e2bc81e88d73131c28e46af890e05e22f2c03906c20d3416bc2d700c90ebe6db84ed1b650e0e0398491091a02c400e814a86f7062406d814885df11842f242dd80fa1c440d042b5830e0a240864111938a04446998e730252048c3578df484bf01247fe411182222e1415a4111938a0ad40888e510252048c6e790771c2d04464e28b89056a04440c9825f20ee044412b824700ae01b453682dd2066187c1bd81231c6a0c0c17785d516e10dee123806d00ae40cc30f82571cf60c0c17785d50a7a3a3a16eca7b0dd5044612f86cf032222ec0d78057075e0dec53d81af048e084c32c90830cae3f947468e1d0762033409382890706044430682dd0b120f2c20782fd0d0a1ae2367c6b5035e0ebc45d805706f61b3c53dc12314f51b3e0d782470426196484183ad1c3a0334144838305ba11342ea84a2875f3a0c0918e3a84bf015c0d7824704be2e4c5c686cf11760ebc1bd8b9502521baa5cace0d0766383a12fcb930606097a5c9cdfb025239ea12fcb8d11760ebc0c8825e875f38040948e8284bf0bd402d837b04260eb432c90830c1a0a0c08d8023002e030c1d781510182054c058825f01052e365c68e1d025237025c6c11f0246377253dce430766391215acb89035e27146838d15056a29ec683423f847e174a5bcc4890ba529ee69e8a7b1a8a0c0c7da8cf7024a414c6ac4a7b94f641dc67b4a7b835e091c1098659210603341448151032a183215acd1519c22de408e8a7b05692e264e28d2d1cde04a40918df120ee38aa190c321063e) (ReplayFast.packedGroup 6 0x4c2d98b8b1a7e03462d78e5c819f127c02f8d530f12033c24f805f1a7616bc20a87a70b06168c37c86b3081e0f2c3c740cf893e017c69d85af0622344c05f805b19ea05fc02e8d2b1706014424687510e861f543eb857f206e1bec37c8f191ee61764126828907663f8c7f6800b019e034480a86f309d207ca3a1c49f00be34ec2d787a7093e017c02d8cf5082a01746958d3b0622344c0bf80bf0b5e12343a185830b461bec37c86670d6638bc02f805b205a33d23a8c05f00de01ac6a884631a091d0e02887270e9e1d0c3a88583206e1be478c86b31ee61764207824d05120ecc1e78fe0893f105418881b300be017402d849f06d60d84718843f1d9e390474481230e9e1d0c2c185a30df61be433386b31c5e080413f449f8366127c39b47799cfa0d9473c472b87f638c2367c02100260ce224fc01d00263e9402f805b093e0d947008e3c893f38fc0918e8686231d2c188434584023a82188c31103660d141b283670e561f9a1a2c311093e1b3c3f180a9014a016c1a28cfb16c22f7c3ef87cf094210343bc85a300be017437d86d50fba13fa5efc3470f9d2d866a7835d1ab51f9e1b087af86ca3c0a188c74b00be0c441a28d5486230c4402f83451df60dac7824311893e1b3c3f1831103651cae02e801f1cdd102e2a3827c868b127c36783450fc50c461888345884a1f3a188c02100260ce41fd831300be007c6aa86eb04020c42189c05f00ba3b446ae8ece86233ab41b78eaa836706cc02f8e0b00be337c3d7805d1bde0084009833b09c208046f341b383660d9c1b2849f00b637f470885af1bbe02ec70e8bdf00ba37cc6fe805b1b8601443a187270e9e0d1c205840d068a168c37c828d0622093c7094287867614043a641b3893e017466c805b19a2336c054805119aa05fc6fd8ce519c61ebc1d8835d017e16bc1438347081610340d98313062201bc0358ce119a60d462318ddc8627017466c824f19cd0c460bf82ed206618742f583108367339466d85af16c2017466c81ab03660a3466b86d30df2138426b85a30fcd0c460bf81f30506042416182f503490a360d981b10bd10a1e5b0805d19b2016c66880510e561f5467384ed049e3fb47f58351001a0c4c1888fe3051a0a1c73ac5a30bd21be26fdc1250fc310243a147dd864e12dc26e84c70fba1f8429284d2893f12941e08dfb19c6129424f4e738cd6193c1024151835e054272ece5d0ba51ef625d852509a9127e6fd83c10d9e127c3de8d5a893f0f0469f8b8b093e1b3c22583f91ce3174c18282c49cbb03dc16482c49bf71d2c72e836706c237ec1e0805d003e3c0c737ce690dd713843754e699d6208047694e5d8d9e1ef41e0805f1e09394633382809bf70f0402f8e0b07820d847038e511cba37ec6f44e5d80ba08046f94e5180ba37cc27082011bd1393e7758e4586c23b92372c02100261b9271ac4e11bf5360e6c18e4f02b236426c1c15b02aa360a717c5530a8e103a700c1231d0933f62bc85d299bb017c02d8e1b023e376a664c57f0bb11ef621b841f0fa91de602e8d3100b633ec2cd85990bba1ef43bc8d48893f02a405285bb0b7e127a663c6fb0f6b199c13d47b18f623354661815719a51ec63d88cc902b233f23d8c15b02aa331a3a5c4490d9f1d2c36785af0f021ec466e836506ba34e41fd877d0f6933762d7805f00ba3af42838dfb1c011ec602f802100261ec466e8d3a8f630084009836506ba1ec2710c77b1a75380e35486c91a3711cc2564cab8a5a32aa66ec36506d6141c19e8ee08f63394469c47af80be1ebc1b2836b1c051ebe02f8cdf06ba33723bec05b1c691dee1b2836b1dc11de6144877c8e7b03b41f546cf8ef21ec43dc873d0026007c71082010d9e346a3bcc7b10f7239143bc87af1a311de67be805d1a62016c67d8013003e1de40f48d230606352414481d70ef51ec63dc874b1c8a38bc3d88e5786063daa3d8c05f00ba004c00f87b106ca395c76847b180be35543d887b58a0a1d323d8cd1900be35543d883470f6a14143ef47b5833a14143da4e578a0e08040f48eac9ca3141c19e45e5861617926aec05f00ba0d8c1b78d2a8ef3140c3bc47d1991609ea3dec05f1aba13b46aa474b8f7a1f443dc874a9c5f02a405284a08e97356c009801f0e9608043678eb08e97141c3a547d18a0e1ef4009801f03d21f443dc8d1b0402356a68dc05b1c4e348c0918e688fa3004c00f81e91c42346c3e8842303ae1f72710c05d00b634c471781231ce11d2e02e8013003e07a43a581d71d29346e02e805b1a351f46009801f03d2017402d87430fa2075c68dcd1b024e38823dcce511cae1f3c21c87b89caf108c21387ba9ca31d2439e841f0e85391605480a50b62164c2504e439a8204946784e359b7a38d466d805b1c7704746784e3580b6343c6dece35024604a46de4e359bb2047c70c4e31803a004c07e4be597ca1b1a715c6850e49388e333827c8f5f1eec39e819d0f5d387609181291b851ec63e7819d0f611ef62d787bc9c2f08bc1354e0f8906174a3dec50500be3bac707874d8e9a1cf41a387428ef31de40f887bc9c1f016c71b8d3f024639f2700c05f1a76080474e4dfb8026007c0f446cf8a0e07a2347c5cf0d9d0d2e2fd868f06ca0d2c00380649bef062408a4df589120ffa6f8c01b0042009c0168f0f0805377618b83889b9f)))) (q (q (q (ReplayFast.packedGroup 6 0x3cc0174ce799ce23523fdc1990ff5391e16386f09c83035407b47c5800a1f123e1c0050f85350e1688d428f7f00143df4c238b06308a71fc0290056087c057813899eb02ac0568cf49c7b00ac00d80fc9c6b00a47cd4e3184de09fa716c0ed04f9389683385a694db14945364e1b858a30f2709c6770db538462cc84fe99eb087c01681388e3f33d438f4abb883610c455d4e0b8b4e1bec33386a91751380666385a89bf716d46794df98c2e183c37d8f5f0817102c2d24165833205925dfcbbf07d137de2d78d0e985f30bc66d4df39ebe0a026f7c66504f533062178cc09bcf394437d479787921e5a5d3c3c7174d36ce00d81e88e331c642d34d93868e13ba6c8c32f1ea12e9e0778583174d3626337827c9abb1ac4337878c9a872e4c7884d1183c2138a67ac6fd206d33ce30b904499cf065c4224cdd87d6335e63982808f6f00143db4cc5885610b420b8abc998310ac20b884c98d729742988a628a3316dc292851897532ea41f2451989761462624c5b50afe29ea618cfc30b51308e2108a7a87c306641f04c1d890e364a60cc47d18d50b7605b82dc869702f41a54c17865a3302042c0bd0109116e1e5845a981b11ac22b4c0b84923dc2353c0330d4d12be23584ae8efb070c3be41e7809e079a5efc52518452f6606d8df697070b4434f4b6588e62f624e2c46d1389158603585bd0b7e01bc60c8f47182e01b46069069181630742b4856116c911860c68460819f13dc06742ef831a0bba2f6c2590bd92e06801838b07a20c5c2024b6589da13fc3cd4b61837207da5abc0ed1909228621f85b091270b7c6e047e183a614b45ed47dd84aa07f23e7c029002e07a23bec29703f51d960dc81fa8ea31c0c7c8474f9f7201923a6c1af1b6503fe02580fe814f029c6248e548e971214200473f8b1a160c2c48b568d9f36f46788dbd024a343a230c0e308c1079e11784e10376079a24fc06311250e0e265802e804315fc010423f83a2075c4504211890e3caa067c5630ab615a42b78f97012f09540fc405d80d603340c18bd280b71074211842915ed014629584d28027160425c86310b49001602d8013000a0844028836706ca391a028c05b19f60d8c67c4013800a084402e800500b62d94028850f0422004c3ee85d280a3025c02d8005042201746758cf9000a014406783c10ba2173c02d850f047e30c466282cb02b61d9202ec05b00ba0d940098e2d1c6a0804712409784220014009873f00a216bc002821100b6004c24f850f1ce20142009c05b16c20d841b28e3e800b1b3c04b80510422004c1b083650b5e0e0c00284b31ce11b3e3a580968027004c06786cf023a2f7a367c0970e96025c02886cf0b5e1d3a367c013012e084406780e700be01742d0874d088e121420285650ade13fa143c46d07920f8a010cf1b0bb1004e10880cf0042004c367811d050d1b3e04b80510d9e0fdc28885af093e39c23a4cf850b510f861f084b08e6f078c27147278af615dc22046e58a7e0c0c3e74383893e32920f7c3db0ae9025e0678097023e1cda053c15b02aa362204bc0cf012e084409087e0812f025c1088d5b06ba0f046a787510e91029617e84b10d1a1a0a04bc0cf023a3462028c0cf01ce1df40284093850a174a028c6e51a7e08441d880cf00b633c4062805d1a4e029c052809700a2343c393817f017e0f043a48b811fca0ad40498d37050607bc176861d034a068417a815302aa0bc41c18d0083df01740f78d269703016c678817f00ba349c028801d0c763fb40d0824d02a605545c18d368dcb08441b2805f00ba393c76082011c6a3a82108c211019e017c02e8cd71cda1b945c0823d19b92e0604b80131ff91b9602f805d1cda00d46c880b517021b94301807d04421bb466ec2011ccd1b965c0805f00b6386c062805d1cda039c66e80350c2a08040788e6707ba1b94742836b1d112e0602f80a5003a054c5c04cd78422033c09487368ddb004c3764c31814e025c5b4826a970305246c147cf8baa0bc23a8c4b50e7f008400984850671084602f80cf00b633d4108811d1a250846108873f090a033c02f8d3b042212946898d53017e1d445c0856d0ba51d4602f805b19ea05fc062805d1a56029c05280510ea2068431d8fe501260ad414187cf1a851d46052805f003a054c0aa87508e7f1cfc02f802100260ce41958d4a8f7315bc202421180be34ec02f87b9042235525efc05f1a22345c1ae8d12970730c46804b6180b633cc1ae8cf88fcf1c042d4423f814e025c5b4823f04d51f8e33782808fbf336c6fc83651bf91f76010801307ee0ce23ebc5830b4d1f560cc84b08f4f3e342d2431386ca3bd2188c36f1dd506ce65780d186d6327a067c1b30622033c3d3831306ca0d841b384b501a23c0a3e7c2ff05d11e2629681db05021bae64584da862706cc18880cf0f4e017c00f83130f120db41b78ef90dd60804755478980be3c141b587891df51e9e06783110366017c3d38d551aa60da43c48d4a8f4f1e9c6ad835d0f12353a3d3c36306be1e246a6478f8e3240da3c4c0d109691d460a48d048e8702a40528fe88e573ffc3c6449f8042004c2bd857906790346010801307fa0ce2067c1b30622127c06784b30e860d74068872b1a71034600e80131f4a1d4400e80130a7203423a8c01d002615ec07e4743862212cc0d9849f003a) (ReplayFast.packedGroup 6 0x2b1a851c431144121be660886ea14309e418c509f85a2270a84eca3d14ae29848318a2ca13711bc50a5099890e1bc206bc0d701b215d2701c0ed1c051e0613b82ae800b00143c050979f3605c2781ca2f1e0628fa84ace0116993c0e1e08f02969307c45a44c1d816201fc60e5093858a410a7f7c5a5206e3fba595c5811655326620d8c989e070cac2158f02a11f0b2c2de908d890e174a38fc71f1991194e32986369c5716f42438f3e92cb26044b2842710192a268498a88907b20f420d883d086a20fa541c1db1c5520f6541842910791076847908d0866107455e5093952210744245091886210f442e4abb9576258c21e880a95771094214880692e725cc218841b12c525ce4b9842512c12ad655d8aaf084a2b7a554caa90862106c55a4aa995ae1094554508f95c221a42138ab0a11b216420c8876a11725fc4c4841d10254226237860ea10f0cb4655500983b64022594c58716513ace16282ac9d5f3a5c75785131d65145e25d8516a10b11bc53d4b0b8b6a16dc585508388de11e45764fcd87923f32840c489080118be063862e8fa310844f344c98fa213521c1c4c90705406619390188e3315fc38c47e78fce135265dccbb0df141fe0318d1c8bdf10842f74e758cbe19fa3f3c63d0fcd38b62c28e74966f1acc37c4af9966e2be25f2c26f1c5919ce239846b15dd198633986da8bb72f94256431b8636176a115c1db0cc208aa795c1d71e5514362a9850ca0fb16e42db8b38a0f30a04838c6670c4113c60f884f0a0df0ef424d46c18d82145a1d3c37f074d419e36d867306e93c064078109130530462c98c109343149c4d04db186420d6a55bc32b1e063c041ca8db081fb011407e486fa0ce2a9c211884a90a321bc55b841d10a117be2c185eea0d319fc17e46bf8d7e3c2a7a5c19d1e96171a437c419086621ba833c41f087221727bac42b1eea3d42831c32b078210ac830cf75050d417e2a9901a9eb70f2c7ad505d805200b41ed4f2f81da3cba82cc09d0941415e30b871d0bb141562da85b716b13dc61de838a8caf0cac7a845e7835a179c32b8f709f5310d47d44ae588f22b92829c3c906fe10ac19583c107c60e9c32a86aca09f1614818504b8a5e149c49d50298a5e149c4be4bf5803200b419c4ae588ea11bc57245458a8a314225fc579097e2fd259fc5b7167d2e265c4866f205209ea80fc527203d11561e484549337149c297899a8ea319dc3a84cc5a0963312826c5850b022782825c42f08662b12824caf9086e2aca823ca030856275279bc9dd0862273a662c88710b210ac4344af795ee331481a805b90d2016c5704af795ee3cdc8234af795b22bdc2128aaaa08f2b1420c8b1ea08b15fc2c285811419410e08a82ac8e6f00b400d84c30e6d40f61de9002a07711241ff50399026108c4c450358876108421b884ca05f40bc214843d156d40be428842510dd40b61bf8874a05716e42db8b3c93f316e42db89f897131c145c450298a9a151c53d5027815e126a68ac0f10c26068235bc6b71a29408e293852f135940862108437157d26ae293852f1355407e2978992a03b09b413d501b83a209ea80cc3c507fd405e81b86f91e323eb2809c1cd2001078e0de81e28cc337cc3304b3f8b6a16e459f500b83a23c927d5c5b91f55380e20b8e028d7f1a7435f5009a06e3c8e79186fb0aa21ed23e8c5470fa1401e07384151bcf379c2d4415f832e057a802cc8b17b53fee0ed89909ff30b442ed4b3588de11d459a4ff7899615d27facff5166a11c448c4ff588d611dc4884ff180c604d258cc57f0b062c627f7c5810b062caa7f4c48107a20ffc5db83171fcf013419d4f6d897a3db27c8c5251f2138ae64982808d3f11f423a8918894f0b447f384a705f638ac34f4fe785a23c4437c8f190d3d3f7e23a847d1225246e23a847d12353f7623a8b449fb712041e8804f009610127eac64704ca3a4a7e8cf850b4930962928c251a593f361e58ae09f9711d46fd4fb79e0e3edc7d64fc98c7a1f827e3c52d0c2d3f161e38b169f83076c79d4fb983ee13fa7d8c0ed07c93c363378f0c9f5f10ac19783e28d031a6c3404fad8a62161c2ec4fab8792314273ac26f1ce92ed61988bb4966f11b42398b369f5303b463c4fa58a56185a49ec93d1316042440a4f918a5225627bcc7d117b531de63b83ea9edb0d1c21285a70e02196c2774f6784de163c2f44d93897a14c46c94f5799160a027a5c68505f93cde20d8431156d3cd607687ee998f331c7884f2f98ee2d5a795c26f1e5619ac13d4f2b897618f426a4f1d9d263c72793c04701153c96137827a9b730c8c6dc4f2183b616d43f1c7e30b8d198e30886631e0d3c7678d838a99e716dc2938cf29d2700b400d8e929e3702bc78ac09d04d53c1e25e85310a2d3bfe25d85b718c92686295852f13413a7e78e822a9d270c9418b87369d1f0ce42714e8d81de31e2479c47908fa11d447948d388fa234a743c1990d99382e645827e80a30cc40284c7998f2382a742c52718613a0e2c085a49cf7075c5ed4c178782305a738c0ef0e550fa6336866f0cee171c2a583e89c07380c5b24b9f878e2e7a392c52b14f50c7618e83bb07150c6e18d87248f7700143dd4e6f8b6e12ec2928e6d9e721352663c26f198d399e07789c49cbb06640ca88809cab379c2d34e4f80ee3c3c1ff8401062e)) (q (ReplayFast.packedGroup 6 0xbf417c822d040e08a40c082d30ca514362da8a3d0a5e11e40e8860f0a1a1eea329c0b7042604a432981a09f771edc23c8a1094eb16dc53a471f83a22e220a2c71f14ee05145314f4b8b72296238fc5010e3d3c5623a846f149d2be64d58a1d14c220e423a8f4a8c5b16d45398a5706fe18b238fcaf90b6a1c7c4d58a2d14c2297e1e084750d891c7e57c871f1f76297c80b8a5c95f3130457c8f1517460c9c1bb894f0d6f29842da8a2d078214bc23a86b69e2b3c54260851f041207445ce86fb0cbe14bc1144fbb8a5e3f2a7d5c52f0c1d3c562608f1515f32be42714f15864e42f45ce4f038b7a33f2316ca730a521c2c3168f0714dd38d671a82188cf301dc33c4ec79d26191a75bce6906e9025604a80a104d53a9e129821a9d2f3a4c1c54e95a0da147a72cc2530a3d387e2608af917463a4c747851f1b8b0064635c253043119ce244848715ee121c6358489090611a4280867298d7120c350896e97db0b0c76f46738ce631ac4d58a3d21523eac52b4b1781563ef24b7caf90e851ede2978c488e8713042718ba30a3e0c5c1298f1507111a8602d8743090e0994350474380b61edc13284890d4315e416485d30ad21d0c35084e28f6f0b2402d85790f6e25bc2e982650d430b240bb8179033e1a824b7c26512dd2be6616816e958f062c7cd496f8f6e22ec60487b71176120c02d8171031a3e6a45dc02911751efe58b837f16591ede164805b0af2429c2e9856909c61d0e3a1817702f201cc0cf80d51f7601340438679862e00ba317c62f144a10c451a462f885a2be229ec64709860c5c2714455803200b4747416d82da378467281231b890b6616c853d0c5219e20b7c4c10a3d05b603f8cfb0252387a03fc11d023e346202dc07f0af20b2402d84890ba60a141818579059212242e985bf0b7a3f54043405b80fe054c0b68bed0906121c0b7816b00b60546132907e80b711a427184c3098a13041328151019e110402d9052843b096c10f41518c8e11a410e830305ea033c160828302a2016e56390b50f6e016a0a8c44b02a2396474a8b3f0f7e115474b81d112dd115659f90370df61af42bf824914f640a480f8c790c5e11524b7c99512de25fa74bc1d113391c7e85b871e9d2b35241008ec69cb334d41008eb682a33a5c74a8eaf1bd639640a88ea697db0b242bc85d30ad20a142718bc10606021a107c513041d05b603f826502d90856191838882db011c5f6407f9e060854244807f0af205b4202903b0ade138a0b6c16d216540ee0238579042a122403f84050ad60f4412081b51ff93f36244903a9f8b3c3c81d4f038af201fc10a8f03089212241ff8f378ad6174a781c215091201fc0b68449080d314679b8437219525be831896e9757105425a4b29a0aa1c2a3e2c12910511f0e39f8b288f7742a46284215842a1de6243844709691cde12e81f8842b085439b804720b23ff239bc07f0f761de439b857909c615bc24185bf1ee242fc23347bb8ef2085403f84c109c62e8c0238ffd01320e142504143828605d22c5c58b17551de628087bb0f862bdc63587788f871eec10a8673958e19cc59f87bfa04630c453b47bb8e6e085403f84c109c6011c5d18ffd013a0e2239bc21500fe1cda3dbcab50a5237ea3bccae5213905460638150846f1de4687421580fe15e41658215211a15a411e84e2842b2bdc11b84c1098a0854040807109322f1c01787c50f7e1edc3e187bb0a4e11cc6244bc789063f1211bcaf700fe138c11b851f03be0854040850100e22f1c24184411e0631ac3e1802f1f8b0f640a38e019ee2119a5e3c1cd15ca427457290951c012bb67e68fc515d90856165857921662bdc2bc807f0a02130c27181cd046e147c85382cb178e2b9410a909d15ca425210acae500f20852853c483093142566358547167e42bc53d4215842a380413d866520ab3c645449054842b42548538e010429432e4e589cf085a2752864c59d215615d284fd09f1439431e2d386fb0cbe4316297822ca0ff01245f649c183a241fa3c7c78f1381416604c9058a06b40d481750c383a2080a57cc437143d19ce3398af8a1830acc4c5c0df0ae901fe024807f17d925864b3842d12c120564b889a9102a3d944c550bf82d2174a85ec7010c8642ee49f894b128e29f44a150b9a16e0082855c275215542de4a58531129942d64b9805aa15709dc01750558bb2161c537421596b22b5482a821480ff0b2c2bc807f21562f0418b8489178e191a859d08d058a0a12858c19d096311d41e084b0a1570b2c2bc90ab0232174a855c4832155414e7618ea3198b08046a0405b998a016a635d03700421c0c3468c6b08ea414c25550af8a4e29d24e0c021143614c450c478fa06e1e3c37c82d11e3227047d689be98d731ac52f50538b6a15fc53d83c10a4e28aa544ca730a6229ba10ac52707820eaa0a2c5a90e061a3423a84ab078228ba054c52720a501fe02482cb0af216f42608ba30a3e08548468bc1042e122403f80a90892393a03fcbc100fe0b2c02480711bba001424480b11c9e05141fd8174907b20f454450ad87963e0a852c4891e1e00bc0798400a0930b2c2bc85bd2156174a563d0a5158e4122853ce01214d3c0e7818a62a157121c24c50a9947a0cac51650a795aa0cac58649b785a226da823d04713c9429656a8b0d08562d32563c431085a) (ReplayFast.packedGroup 6 0x752320c709016e0bd45ec90731872030c0be8b73034504f6242815d096a10fc01084a5027a01e416e87310e5a338c1ca8ce1077a37742478f5c827b0bd405b817f034618e47e78ce30e1204141ca8ce1077a37742268463027a30e2010c4b50e12105403c82dd016e0bd425287ef11be23ac0108ce319be0ec44708cd102fe068c5b1864091c302dc5ec907319a6030c0be81a30c723f3c09e844d072a33843adc3bd1bb900862c1875b016e01a425281231c12068c31b88e10b061c640108b9d04a21be434c86b30772104a704c58303021c64470c8ed091a23841e58950927b121449e4dcb838e17e249ec2ef0801204e19d802b01ed00ce019806482bb12142bd84b5087e0fec0ae815b09d61c240ab81531e7e28b461c818d17b23efc23188131b7e24f2409c07b102536fe0918e1d041b0d946df415d82b6121425a83fb09d61c2417a857b02ba174c79f8dcb02b6054c252818d17b23efc0a4848d08c6030c71d820d127b338c1ca8ce0841b056c05b8e091b860834141893c9c130d941ca8e089c7701ec4b84dcb82b6055c1828dca9c17005c7054c399b9a37441b28cd282bb05740ad8485096a0fec384857b09d62da43ef415d82b6121425a83fb09d610540ae857b1e7e2e7437d85b5187224fa106ce1d041a370a711c191201924f603d893c874703141d14e0b80560cea6dec02d005642821d1c17f023a056c01d81a587460692106c17f041a0432655ce0b195536c644980669a5b3af41448eda922b0b2c84c48d7922a1fe40ce88d684b3070412c81f694eb29d40fe80df0156046a65dc0cf1876138a658c3171ee132661d984aa98a3015402b8292984703b471144c99846150c2644c239e4616922f8c5f10fad2f3e21d8e548bb3160429885d8972715bc23383251ee125be2df896e96ff0ef41c44b2b92e6422a594c65b0e412be623e8c3094eb3e5c0fd45f7806a031c0aa80bb027a17dc032477d8efa0d6c6d8802d054207ea531c0c702fa04f20e4c21b0432072428e496f89061bc24adc1231c4d0f3e06283cf0821255623a861692a703bc3c6495199761f5a40ac4891eb1201623d83ea8f8715c42b182b28f731ee427145178a4a145a3ddc5bb19f91e3e2928d2c8e7f16d47a547238b6a29d21a5c481179d0b5e2db8cb0821f01547f0403986d600e4032400d82460d2c1b284f9021e003400182d68e3f12ac3918f7281f301347a680f88daf111c646465788f2195a35bc04d06711abe5c985a48d43066423b84ac8ce737fc6a0811f1c7117b628f85ed09fd194e039807102ed18b62398f748acf15942b380e48bef3f3c2fb43738afe1f0a16ec2c90d5d05166289046812711d4611405b828a0b2c3508579058a016c142908c80b700140a2805b05960dcc16e81df01262dfc0f084891f891436323808686e70514165809309120ccc2bc85d31e0616fc32381188127140435082c5028a0b2c2bc80930d420b140a2822100b6054c24184870a1a0dcc1178c3b0ca6112c57b862c8ca7191c801802b1812194a286c2cb0a19194e05690968c5b3b5c7788ec31b5e350477b8247035e144c36b46139d72080469b450da09208a41cec4c508a90dce241904885bb090c2718261098a130410f42d38e7e2caa114c24304c2087a0a2c5010289051e517843d107505160a38145082a19cc25a4147828a051c53b902114c5051e0a284150ce6051c1148bcf15ed08a62da86a105a608a457c42d3828a0c9c5d1822906ee1adc81c899c828f1a844b78147045340d40a2c501028907566de8d0f1c76336a0a2c14514ee254428686a1028a07548118a7514ee0b4c78e82dd0ce608a4193865285ab018c1b942d394e229642c09084828f051c4a7422987a2119c0b38404828b075402d814513561c3c2da8b2914e629bc516883914963edc0318347073a33320a3ca5708de18b20a2c6a1028a075478e822907ba129433981530afe2e7438086f90c9e3c6485c82d307a2119c24781471ee60b3c3c7909303da430a169c2d3173a1c1434287010c9e1bec333865f0afe14bc17c82fd05aa074472a827b045a081c13980b7007604a468a43a38c2603c2169c52f21363122114c22905a50b762bc81450d4242ca114c1d5028a1a842bf85a70df61b8c32f84a502a60b747dd87b70a5e0744116822908f20e747838a3885bb15fc2da894d1282250c2938c9883ab387c35081d512de0b1416e8327074626bc56a849f03a2138468e42dd89820b721d1c6a103aa2e8c74983a28ca70ccc1d1c3570ca614bc2d487010c8629c4517858103a2431c5c483a31499194e16288148a1b28fc29784790e3d075670f84c10d4225bc0ea832705b9075670f86a112de07542868fdb09823a52286c4c109c60ccc4a7835714de28b40e8865314950e8e1d1837083ab387c350896f0982075416ec4e31fb63a520eace1f09820cd474a8e1f06661a840a2805b02a6075416e835703a215fc2d387050d0a39541628d1d1d3a3a841b287c505f90b761ab8a19141e07443298a1283ab0d5c286857f0b4e1c1434287010c8612944a5893f0f76075440282d512860d1c1b9806312a60b7417e4953858a36a2402c57f1f0a169a3ddc9430ca70d1c1628e9c8a1b254c4ad835712aa0b147b2880485a714344a742298b8a40dc38286850e02193c37d86670cbe15fc72a827b04e2))) (q (q (ReplayFast.packedGroup 6 0x344027808d0af6099407e8b6b16861c9c64640d184ca0cf4068823304ca088435381530aee15ec162855c846708cc05e80d10b9e013c01b85770af6099411082c5067a157c03e86031fd60804629824309fa32442728c8107662f441a784290dad157e2bb81531c39157607d8b6b02b6309a068c04f0af215dc2bd850901a2080463184fd047b32bc0a1c361194903462bb857b04ca0dbc16286d6809f050c132833d0466050c068822f0d1e099402783a10aee08f219ec577058a2eb2119c265046508f61628c7e846715dc1628c88809f15e42bd804f067d034613280d08287099411e80d18aee386a046c57704ca0b145bb808d0176309a046c01d0046050c1c783ad011a034c5f880d5181e060c0358b770af21f3c61e80c3005217342e7857b04c20994613812301a203ec0bb823318da0ba41418c910496043a0a1c08d01a615e43e78c3d16ee00a4130819301a3155c2af82b103ee0804629408d803a008c01485cd0aae157c2e785770aba099c1308265058a2dac068863901ca2fc404680b10286062c1588c7b03ee2ffc1448c52811b18e40688b7704ca15dc16285790f9e30f458d8c89017a030c0158017005215ec130833d011918e62bb8265058a15e43e78c3d16d6036c2bc857b0c72075c6ac40d196ee09942bb8e08811b0eb42bc85770a122f1404685f502ba080401c836518b613f464f408d8aee15e428483ad1fb21a1c1008bc9011a0eec27e8c5f0722316a046c4e50ab6155c7dc8283021a02340c3853f0e322f441b280d097a315e42bb81d715952f262728ca918d2179427e8cb6978b13945fb84fd04022faa5b5c577058a2f4258dc265082a173425a8b1a96cf02f45b34b4396862daa58dc5790f9e15dc58d8b431c352dde1328b76968715e42bb8bc519f6106c0eb8b42978b15e42bb857b082e10846824b1b8af22dac5e48bdd178a12a458d4243988630ec1214ca5866e32925bbc577058a2dda347c02d00361a3a653c6d9088e329a5d9c33717651b6602486d89c3b15ec07d8e09858a309c0948bd0814b11dc0524ddb8ff203b447b4dd785a226ca6eac3cb081d374e2da8a2e9b9f11743ad440b81de102a6e6c5b70f490e8e1e3841b07c9029e05383a29b93121c52747938b721e4a3ecc46f08ea1f6238bc07100ea1c5a3e3c47908de1f1a360c37f0a4e1b042294dc788ee3a1a3aec75d1b8d362e6c58e4902b237526c6c1591b19360e3338f2486f3360c1bc4dc388ee0f82050c0a1013e019c1744dbf82ae06826c7c027002a0cea6c4ce7304fd35fe118851e84f300b401582789aaf122416487ba9aa316dc293847d0c2d351e2928f2a9a8b16ec2cc8ff69a7b1e3c61286dd0a8e3622692c5c516c5293e2dd85d2918b2314527847711852316238846b1189348623a847d11891c3603a80770e19344619a8d109a2b090c0608fd29a13310c067851e97ff15ec40d80ef0fd52fe62bb857b088d2fde5ff8bf917ee02f42f245518f6a154426b44c98a5613220d8c1ab036209ea682c1d715fd340e2c28fff1e4933fe0eb81d1132d33e62a8827a96d72dac67c4cfb8af215ec0eb8af096d704b40958b6a99f315dc43b857b2146217267bcfc31d0530d62968c3499d312e46324ce3817a00e2670c5251dfd1b662bc857b0db12bce579843b10c9337e21684351105163e07688fa89e3163c2784b798af60b2c5bc4cd383a61ef2191c32308be04e261cc2af0566063c8608114986b076c2644b739a420d9c75546f580321bd25b1c1d70991256e1de86b884e309c413e493d8afe14b480448e18af616fc24085d28ed3160c7aa4741818a05fc68a472d83ae2522320c04d07fd18de1e5874085b7131c28f420d8c6e083416d463f8912101231cc5cf0b9a05d231bc15b05b518560ad81551afd18360c080bf07010de61bc8d708c030d446b343a39aee374c0ab8de086f3376c0ab8dcc86a337240ab8dd685b7363c0aa8d80841b056472641a583ae074449c41a38a261f020aec03700c90536721812f024638e209dc13b025e256a09dcd23024a33b2078c1fd03f20a847cb4021890a00841fd84b48077071c10c4021804203c409580b702ba01e416e803b07ba129417a83a3041a0694034870902762f64711907300520d440be81a30c7218fc31b8fcf0c020534531807d089a0884297875b05b634fc1ca8d3c85b711bc1418069053a0a7c3068d571a8e0de416d460d80d20e546a88d4507620b6e30686150d320b6c62487688c2b091412682191a490d466828d011a1201641d8829d053e340c67f8181049a30d209dc2f5094a33e409d817d19d2069c1ca8cf6834f0ef41a8413b816e068c31c8fcf072a33dc1de8ddd089a118c6e78ce881e302dc0ae807905ba008401d83dd094a0bd41d1820d034a1fcc0d387fd0c7618e430a860101e201f4064813b0fdd069617a84a507ba10fc7be893d1c4633a467d817d018e04ac0d2420d87ba129417a80b7004200ec03c82dd02ba121409487f3034e18ec31c900f0c2a180401980f100fa032409d87fd027b10fc25a413b884a160c2d18f8b203500860ae8485096a10fc010813d0e1204ec0be817f18722f641068dc282771c2403c82dd016e0bd425281a30c723f3c3f68dbf17b241cc61c80c3027504f62bd848502ba12d421f802109d601e416e84a50c82334409e87f316d2) (ReplayFast.packedGroup 6 0x13b46b884e5179635cc1c88fa31add01766ba84e5188635a40bd8d790496095469981391ae20eb419183bd1ae60c3c6618c3b1aca00dc12a81f903521f740298b9b172e20246af8d6b00ba03c42308d6082730954071410b9f2e07e2071c2b516ed030e3ee8d631aea01866b5800185060a7c14d82a1052e357c0008d6c80af1304271401d8316003e01581851ae201846b0800f075a0ed40618d72801f0bb402b8d5f021604e46b68257001e00746bc400f80ae357c0718d67001e35ac14181391ada015429f817b070218a40f88303053a35e209cc0571abe038c6b38289001f35e40c180e31ace06146b880571abe015429f84ed003a3fb47f5901503e6003c1a6830b1ae900760c28d7101c6359c27680611ac200ac00e802302f601b4037879b1ad235cc1de8463027202c40da851b1c21060e0718d67030a35c402b8d5f00aa14fc1298d791ad213b40368fb30e99038e12a80611ac2038c0158017003a008c0148b9b172e07dc0fc84f7219103961de80c388c60e22030cd7901ca01846b380571abe095c6b6828905da030a072c2ed00ae357c0308d67018635ac1448d6d030a35c41dc81830a7e01ac02a90330c3e0394276817b0dc9030e0c28d710772015c6af81830a7e01ac02a83810d2640cc2f580611ace13b4061810f03e6003c1a68063198503960c28d71077201846b384ed00ae04dc6af818300d6015429f80c317320a0c13b80e5078a0bb48198381021e3f8c2f58693081a07cc00781ab051a0d34324821380c6081a030c2550c1a00a4030825d0e3207da030c2ed09ee01840c28d711af20ee402b81370ace357c0c1806b0a7e030c0158017003a008c0148b9b172e3f8c2048d770c1209dc86482b11e1e16bc2234185877e1c4a0a0cb611985042e0bf8d6280c30954014810a80af35e4393818501b6358403580df01ba14fc5cd8b9704aa0504030805709ea35c202bcd6700ae0ee4176906a80c305040c282551ace015c06d8d610e4e01ac29f865920d6084c6b884ed1986018441a4213830a02bc015835a8283036c6b0818504a635a412a8d67035e1c9c057853f018600ac7f98fcf042605042858513089a04e46b9472781b635840be8d62830b06146b690111ad517961de8d72830b0614176c3231ae906166bc82ed0cb200ac1ab8d711c4617946b384ed00ae036c6b0806b0a7e061481985eb05061d340f98d69035630b46b2465987720edc5b542ed82f60bb42ce900c85db35e406d8d61030a17946b3805700d6037c06e853f018600ac0148b9b172e15d4263821f1ad206bc32c82130a2635cc39382ed1fae050422686468e4f00ac1d6838a8cb301ac29f80c30cb23fcc7eb906b02820ee41db844d1ae23d1c6b945e58e4e1792306c02903f1179601481f68a7f0bc4122802903ee0bc46bc825117490c2e1b28cc285e3359c1278d78856b00b41ab429d85e2175429f420f876635d2000c18700aa0c8c0918001049a17d48078fd9021a0024107424d86462e6c5cb80391ade0c6403283651ae213f41ab4001830e01541918001000604347f2820f9af20ecc1288fec838335b40c38d5f030a1fa20c5c17b022902f618583b100b20c8c2f2834d02461a4c6b58d5f017a388c5ec8d67053a35841278d6d00d618320c4c24b041d05ee661817b1aea09346b880ad06d62eb20bdcd751636330c6b18d75064607046b3817b00d600040048d610312062c6af8d6d02461d3c15a417b9af235d4191824d1ae207046b3805702f602b43be824f1fda403c01c8bac864702fc6b1424d864635d41d881c11ace05ec6b180bf032606346b68d6118020934144806b021e048c6614bad8dee35ba5d2c7191ad92dde27e81f8838307043be8cc296c3048c6b141c18646064c0e08d628efb358c09183238322357a179c4850809070666180bb1ada05ec055805303820a0c5b0825903fa35946b484fd1ae235e41dc8249201e05741b28d748383330c05d8d6d015a2e6c5cb8d6b1af207046b884fd0ef907060bd8251077206346b08c0100d6043a085c28303ed007e0e08d6900da06e46b28d5f16ee09740c981a909ca2e5c00f82f31ae6042c6ba42f3813a07d40e081c304ba064c265802d06463514179432388be304c191401f9aca357c0d48025003e02c41de8d751ae6330c085c30f00b200dc14580850d16042c2f14b77838235a41258d78818b03146b140bd86ca02f41d8805904aa2f646b0806b16ee13941a68d791fd62e941538d6d04a206147f64ba583ee00a483a4b7784aa30ec0fe88091ac9262e06e898a96d735cc5e58d709687048c3d7424980da09247f64b1b876635e2404c2011ad60a7c6b347e997b235823d7c11b1abd1c9e14f8d6a8cbb092c32e4719853635aa36bc2831ad22fbc6b046a782f64032347c2f917d2406a343c6870f5e353a343c35d06c2356a119c5b7046518e621e843710c1180e297880e8abf10d421d8af0841b083464b455d942e0b444de445594320b444df41279cfe343c0938e18869f427c53b412f9e22282a096c127025a04bc6dd433f989631141d08ba4867b0cf407480ed11310cf640480ef0fd108ce2dc8a54838b307c70340fd81fa38341cd8d7481fb0e841c88d7281a300b40e28455067d013e0278b76818b0ec4254836307850236062810e809f15dc13282c5009e17345fc84b4809f)) (q (ReplayFast.packedGroup 6 0x156c20642a78b7a391a0c5c2a7031502d62de8914806702d4019452382aa298a1b9c5d506e50b4e2d082d2845714b411541218912393a03fc12100fd0b4e2bf82d2883b0a3420e40a988da02a228dc475182d0c8618a831f080902f623180bc8557012c7bd40b7816e36fa152c02b20ea0a941558320830f01540c3903289f30b2c63544f580920c5c19d44d58602174a042c0850d0e0d9c1b1835f1a99021604284d506da0da46a944d59df20dbc6a54085810a3bea265ce211dd510362b185710ad2060a12ec25d03f90ee61dc8197033a23621dcc7fb108d0eb63078a7b0d36150c5e140a5833202921c0c66114f90d561e0835486fb40fc3eb435597860cb4833435394f6168c2a4863086471f8434082fc861706742178d1a861310fc20040df887e045406980df0e950bc624384b485db11e45da410788f2328a082c107020a2f4a15ac4b90a563ce45e142b38af62f5a042c0851e090abe077880485431494296895c853f131c265821e853b2b8c21a8878851b0a342129090851b0a342148435154d0a36425841b10990a2e4378851155621842138ad884f30fec7a440ff917603fa129c279064104c60848130849f013437f424381ce090c283850512d225ac0eb8f5717b5093615882b304ba042a124ce6b1c52048c693424789720142121c52b0a0e25a2102c64b0409083e0eb81f38c22171c31e866f03e507de29681db0daa199c0f9ccf909a9079e2bf8bce838710843eb41c1882e003a0dfc3c70b063e520d0c17f034106d609485f6835f06340a441ab84ba1e620d1cddb01de03a4432418b831e09741744189944a067450741858c1e1524269413181d204c4838878c83070c841ab417b8a5e14ac4c7415d8a5e2652086c1d7021a0a020a6c193195905062de85d28273160c587810f8b061604589810f0a022c42087c10f090a15ec58c85830b0a279c2be85df05be2a2c16785811626151c3478b63130214945278b15024f131c6bf410f8b062b5c58c85830b0a279c2be85df05be2a2c17282cf092612443e687cb0a8e1a3c093898101de043a093cb190b0616144f3857d0bbe0b7c54582cf0a8e09f4333867f05f1043e60e88fe821b322c26b40e38056006c07b40cf81da03a447840c599be2bca061c5d1060d02f60c6906e81231b3c339408f8aca15cc15840858d0e0dac6aa4061829a049a02fc52f00f611f474f405d837e402a01cc41b001d007e2248400803b3ff40b8400f878e0cc423c83e2801b09bc61186fb1e2d002e0c984a0801315c42b182ae800f38540ab8d7a8007205c41d82d1104d000600182f11ac6000c0488cc3000235b46ba806100b9000600180910001000e001820f1af1000e00580031ace000638c801d1abe0004059809b198607dc0fe84fd1aea358c6b8801f0019000e005801d1abe0004059809d1986014c1008d651ad60c0c6ba8d63024605fc00486991fda17d47f5803900be35bc0038003021e07c4184800e801300746af8d6302fe330c091806d00d61b5c004405f800202cc04e8cc3007201946b78365001f1bdc6b8400b803a357c00080b3013a330c0298d6d030e35d46b18123001e359c144820100163592007c00f1ada01766618fa71aca00dc00080c3003a357c6b181231aea061c05980530c1209640e18d6909f60924807824c801f003c6b38d7502ba330a007c283003a357c6b68187000202cc04e8cc300a6003c1008d651aea002e00486991fda043c2fa90150006002c01c806503e635bc1b284e506aa35c2004c0011aea00746af80b3198601b40048d69021a079c27c8d6f0bf600e2007c01d0282357a000c001001e359c12a84fd01c5003e6ba8b1b1af201740428d69048e35d41918cc300a6023c0368fed202a1d3414180c50002017c007817b017a35cc03b80b104ae04e46b640bd80ba02146b482471aea0c8c6618053017a023e06280851ad206bc6b5800100be01740bd808f0382095c18180b104d601dc6bc82211ae6144c32e40c5877e000205ec51300da1d82042c00100be05ec1df837c80030004661817b1aea02f46b980851ad201d41a98d67183e079c1008d64810b35c402e8cc31aea02f46b9828b0d2217ac0c180cf1ace091c3a680c5010a0a0c3538d5e819f082405e8d73000205ec06783530a4635e428987a48307082405e8d731ae2330c6ba8365000205ec0c18d67019e0d4c29181a31af1060e02e8cc305161a2c7f981af048e02146bc81c10312095c83d413985121eba062c3b119860c8c0298d6b060635b40e08289049240543a640bd800205ec03b83531ace35c466182011aca02f413286ed1eb902f66618d791aea08046b28b9b172e031405e85d3047607947d0816f1ee102f6661836500ba373c6b780bd1ac503161298e16800335c402e81390ba200046bc8d750306359c12185010bca330c191828b1fd61a941c88d6f066e0fdc0628d76830708841d68cc3040235941178d69035e060a0aec0611ac5000602e8d79198635d41b283231e360eb4029800f02f6062c6b381851aca35ac1818d631ada00040c08259168635a40ae900f0491062e661824f1ad60c0c6b18d6d030202142f241858c8a30ea09ccb9b172e061409c8f1a830b088402e83ad17362e5c6bc85d3046208ec6b48d65035a060e32e85130bc904e65b48d6a80bb35d46bc805d1ace) (ReplayFast.packedGroup 6 0x2fa65918b4116ca2bea047c08f02152f9e1de8be2839307242904be387a212045eec60901aa119a5ebc46f11e12f4e2d08448979f15ec2df83d10ae92f260c88eb2977f10a421e8a20894312840c68466959322f40cc8a248e27149c2958ac8824738dc0918d3e8103005c0408712974f354443788f08c8319042004b9b9342185a14ec29d083610a44354b9388d621a2565c47b174d2b0e23d846d12152ae66478a7a943f16dc533427f878e03bc13f83e493e72dac2ba49d184de404a3a0c11d0e8123963528a2c8daf064c5f346a58dae1a945138265127a24fa36bc9b30d4a283c4148bbf10523c4437c8671144204242c546a581be28ba343c475144913c65c988dc85ff1a1c507413b95961ae206fc0df112604ea17bc6d71ee104ee06f813b0e52090e24a849716ad04ee1218a1f1792037c09d8485087e3cc417b82ff1ed50bde2dd86f0827714145e7813a8487287c2bd848901be0b240a08bd3144d04ee4e8885311ca2b0c0988ab881bf2f2435280df144e14145078a25127e20a4514819d0645037e51386a5143e2f242c98485087e124c06f89f303ca04ea0f6c4f10bbd04ee5078829127e076c0fb82430c9619fc2b990c303da0adc09d82f693e72f245cd8a1e8d4b16ec50f8b79144e27cc3524bd39366351c51546a5941e238c5128661105228840eb84230d4a0a025e7cbcf136527ce2dd8b79091a2884511866103ae0a042498bd10cca27cc5154bd198ba170a5e7c1891442288c51483cb0dd92f265168bc5944e14ac5b18a26902b16642f6c4c70bda1ae217ac2f50a1111662bd881482c3058422c4bbf88522882278c4f1051d04c60cb842302612ed65a1840091c711f44714bb18326409c17448e388ea238a1cdc39b17620e541c88da697633b8c1d08daa873736b4777839b1dc92eb62498f9a974b1224200840707a60cec0248178848710041ff80e704860c9c3c44b9b887e30423b4c46b0ed12e665f98174972f03bc79a4b9589222d5a5c9c8eb0836237a1ebc5270d99001600283d6855700141554383800a0e0a5c6c00521912e060028b948cf3001433c4b77800a42925b5c00521550486002812096c30014602438f800a0e3a5abc0051eb902c600280b0805f00140174b43800a3c3a205c6170c1e1bec7af840a966f11e47d44b1b99ae2d5a58cc19505f92c4e12d85de95e703040444acb8bae13fa50fca27143e11e437fc52b0312083a176c2ed1f111bb60eb84b90c0b09bc7b38dee85ef0b3c17b45ed8bae17b22e1c00509220e3a278c25b0b76072410a8dca851f1484147851e85eb001465681930b32131c35c82db12b6127460282670bd90b8e19a8d9908090b86045876d008a1012023c08b0eda011c02b42d995620cc4565400f80a2384c007428f899a2dfa111c6ff0dd906266e985b9144606242468a248313374c3c285b9144616dc0c48a0f05c228b4510842105c6166451488931366088c2e1854d0a8215242da85a30e021be4381865b0ce21a340f884f1051e094464c818105b10b8e00284950bbe0b8c7ae42e18312283c6e98893136628842828f6b05ea28a417081f103fa319c2d78c5485eb108c41442239ba606245078223145a164c44985050bbe26cc51482e103e207f46104223944216e45118dd30b8615042468a2508423e1a0c4c2230312287c51285c30a9a20a4076842f0d4a09f20c4c829031228942e18673084628820c4c5b914461534333882904fa039c5db8415144a0bd40c48dd30c0a28b42c985c3095a1b443428b851eed18162dc8a230a9a15042d08605143e20a41118a2508761dcc0738ad988922eda302c5c31f5220a2111c5b9144612346e9407d8b723ca201ec03d044606b403e86051815262e4c58114957b15042a58f94955714ac4374aa7858e33f2527c485149d298e1088ffc93e73d8c2f2498188fe05024b4c4811761233e1378f2e90f3149c818486f8b724222434c42106f9201625c810c85af14a416b45f1883617c423d880490a314ac674480990123a72426c5950b61211e1688be2901313b4752480588363d3a1f4c3e904fa15342a98bbe8ff7171466e47e98912101a3aec7e90eb905663fd815902ae377a3fdc00102aa36523f4cd8b02b605546be47d788fe12141ed47cd80d201bc6c2421588be0ef410a45f78b0617da3e5c0b9017e365a1ecc485080d0f5e2df857507b20f5c01747af8bbe128a3bec06d00de3b623b0c5b514ed1d3e2248fe88417082c467474da0e60ada393c431085a259a38cc47d08f22372389c17102f2120c56346ffa06a2b1421188588ddb40d443b8abd08722c7a0dbc18d077a3e7401581b68dcb14ac29789a28daf038c5c046cf85962332353c4b917851a9633386728d330cbc2aa4693831a3efa348c4391fe11a2e29581f28d0f375c51746818d1a1a821d6c52b075919ce364819d0959198645e80e9105119760928cd08cb314ac1074649819e03bc42f458f8c9203a42c7464990d203bc3fe46458ae2093231bc5d109c6015c5c946318c5222fc07687ec8c5303bc074882a87730ee454e8917032a221213fcc7304fd15762ae8a6a8c1b03740894609835e119a207c5830796168c59b840e8bef16142bf89f2816f05f405b42ed8a560bb20dac17d036917ae2398fae8bcb11bc31b45678156409a29fc47b17190c262428308881b))))) (q (q (q (ReplayFast.packedGroup 6 0x17443dc437d8ebe1f62186c47512110b0e32d84f2852716dc25d84d3203217a201fcd5111a900461e88e00801b0034008803f104a10a44f7403f802200fc0068be310ad00fe006843b086a10a40088585082a168458e8adf1922169437d8667082a0afc3c680e701210046008803f001a20742128818807f00340088429087a2732008c03f001a00442d08b2b039f16142d286fb0cce402a01fc011001a00fc2c285a50df6199c37e84151f3e14a43c680e7176e073c212886f10d9073e437884e807f2efc00640118022003401f85850b4a1bec6a880418fe610943f7403f801a10f421480110b0a169437d866718e2237a008c00d05260b0c1be85850b4a1be433886fb0cce0b2c0a9826f1e4a1e346288011007e15e46e4882b10760f7c679403f8b6e218c1ef8527209d004601f85a50df61b8c2db84bb16e230940e786f301960c34008804086fb16142d286fb0cce16dc3c68527209e0f7c23a8860858716142d286fb0cce105481a857b0f1a039c3a5856b04210a4e00682930b0a169438286850df6199c3c6812b05f90a4e2d0800d052620f42d082bf058615ec500821105d6000c63e42c39086108441f4293801a168441e800d087610a4546857b1402084417585bf207a021a006c00d0526272441282c30fce24ea161c00d052620944e485a90e0a1a141618b19116d0b0e0068293104a0b0c59b89e2858716843a0857b001a0a4c2d082c3140e34942ff837c8527003441b8293001a16142d186fb0cce25843c64293852616142d186fb0cce0034805894c8bff0b2c1088dc90bfe0bac63e4293914e16142d187030d1a1bec333800d0b422f9414982c3151e1d0457a90b1155d0a4e2c285a30df6199c4538be5001a0a4c1488afc852716142d186fb0cce2804149829105a22d4a453c5850b461bec333800d114e402c4ae48a7801a16142d186fb0cce16844538aa10e822f9454348a78b0a168c37d84a78cce0a460eb8f24801b003440b8291001a129a3f3c5a90e0a1a14380864f05fa074410381291bcd129e4d885a90e0a1a14380864f0fce379c25382fc8fcf074449744a78252081a148c00d052216dc2538af9114d129e2d486fb1aa22fc2148c5270b42003425382c3151e1d044ee8290894f00343f384a7166e277a3f3c5a1058600342d486fb059616dc575852716c625544fe44a7897614940eb87e6852716147e8400d894e00342c285a30df219c437d85010cce0a4c6a887ec852709bc2c28c71052604244604293852607c446444a78b42003416184a7151e14042c285a30e02196c37d86672016252c25e81f109e624fc1a38942951f15e41428210894f129c5474ab381ea03cc5c04a8f801a168428082c317a63a8c66287dd1d851d06165855d89123112253c1cd1a05066e1658c44801b157400685850b461bec33388c718e220ca006c00d0aba16142db8527191629ea006c55d001a16142d186f90ce21bec333826f0336406c4c1880f1e02321c2c58293059e26940f88cad133d066e2c285a30df6199c792878d007e0f740a986f90ce216841618a01151e16dc7428fdd0b16129c6a1874103362202547c2cb15d500362c285a30df6199c006855d156621122aec585195d0a462db8c30801b16142d186fb0daa199c0068bc718d900362c285a30df219c46578a8f108a0034084826f140215741484caf8b461bec36a8bc783ae1ef2575c285056500360068a8e959b11d457a4ab398e22352542c86f15d50f9e19783e68a67037c559401da01a2fcc2ac8099003900360068a84869312f4299834909dd28062dd8b7892ef14bc4a6440f92ee39746738a9a863f0c7c1ff41b98842103a068c1b901a11da621087688f9b00ac5e3460d81be2b32151c06b0f990416151860c80ab015408245db88d6176a068c01901a11b0623786c083d707ac6e5437d939220944f78a01033a0df25ccc559173125de46a87f7033a244a4b0c0e911951c9e4b08727086e25da5f3c32b0cae0a1c5884be3887a109443a438b97c62f9c1c54ca984662b946184ca58aea0c641fa86b699471f646184c9f8e4630c264bca5b08d6294248bc47d122d324683a855907aa1d2a36fc6df060d309e23e8c2697af11f45eb4c8188f23202647c47d08f223e25ebc47917ad29c607384151ca9185679289bc88ab115453846018c0218546c68e4a991b11e42378ae6991711e451b4c8988f2322262fc58118bd322623e88f4990311f447b4c7f93fe10b44f04bf18a4e22da2afc55f17e131ee5338a450bca2942639c5791eb131b6805895893bb11d423c89dc916311f44584c6988fa11e447e48d388f2234a150c2a11f222a82458c4751161245e23a891698cf11e423e88aa98bf160c2c289ec98b711ec0778c76988b1eec02d4c4397c62eda61ec52f0a4e25b261dc47d11d9309e237890a984711d452d4c2188de276a60fc54b07c530760e88cc68ee7161413780ed086a1dca60bc43d0862218a609c5b71299302e23c846f12e91d361658cfc85cb166c3a6424d85ca37020c7c4871eb1034e2b185710ad215bc2bc824d01a60454055818f1815304604d8710935316044d44c0f859a0aca605c4c503f20022602c19909613006297889697ff09540784bf7948a10a441946638a4e0dfc3314bf1910210b44314bef8a56255255cc52b08ea2ae25f5c47f0ba5) (q (ReplayFast.packedGroup 6 0x264c3b4898689a7015c4b684d28e971a347b746e9864e29f22fbc067128d167e2cf84370312238c82789308b3f227c49b847d0b0a1cac82780e70b722edc4c6424f83a2402c4588b88841712f43744067890a05142bc8067058e33f450385bd0a7a0462033c50115e605142d08579090a019c3ee82c1050a12d422a8e230e1e105444e90450b46167c37d820b0cce093c242859f050a15e420281d5066a137441488d7046e215c13680210ff209ea127c0e7049e1e3426589b288ab124c5ca43a581c60e2a186d04f13fe10dc4e942ff8dfa21bc37d85b71aa20c3430b42eb8ffe1cf447e420b838e31aa0d5c189172232d41b28cbe828b00344b685a1057a06ac0a28c2105d6184a0a2c5a1001a06ac02b82eb064e17dc0a285a30df61aa45f688d3136a3d3c4db41458356082c2d0800d00ae130415e8501149a0bfc1fd814515b10bfe1758edf1dda085e4db82ff068e11520a2c00d0b7a0acc0a2823102dd082e0d5800d00ae1cfc2d082eb064e17dc10b82bd1746082c5eb8bc11b4a3b741d28a7a842f00340b7800d0982051468881ab042e226424c800d0e1a2d0c17585a10e96156415f8edf00c2000a44cc5a1089200340a287278b7a08c415941ab83561c9c2d08cc5113106ae00684c116fe25840d58e1096ff003439388990b42123415e8cce9133003402b800d039f073c18b8ba28e4f003402b87271132123481a48998666073c0064727801a1c9c0d58bfa8e4f00340a284c10e4e2e8c24085790b42293415e896d0a3e12340a08239017a22623a1c18911c630c2393c00d00ae0ccc0e7cb7f17450516280800d0b4215e465b8c0f0e86330c39381cf028933162468af6981f32dc81a800d0b7a303a65bc5a1001a0af465b8cc5199f11044934cc58e8600342bc8cc3859a26023a1c743001932de0068caf80ae321c16688e09133112444c4c1f983e185a608cd150e36026c10f45179822087a143c5170a5e40a41438527132532468118c3099172fd46364c8797463c6c6ee49279a823a8c1008d091d850b5648387ff124e0d1c16a4bed888e10745f64c7f8afe16d43ec8c7d206124e6297893898fb14bc4a449778a4e25da211c4231f2531b6635816e8c27184c74c4c5182de2e8c10c80af1bb930864db842505fd03160628c30956f40a455b8c3c92a3160c4a840c599ee031246bc57503962d0a44ec56f09c60fb4223489b83e2227209dc4c7027522667618e7f1b5e3bdc7768e6302ae13b446b48979132226c32b889697f713042cc813a95831da41c98f0a844f39d411342d7878e0b5a194cc31158240c2125c32904952146198885097e301ec4c44abd8b6e2af451d4b058a4214742b18b0497d716e44a2473183aa08343984b138ace30aa542c179150a05d235dc5b9105d03ae35d80ea960b2c4c5df4ae19ee22f72558cae1160a0d1c5584a8f890a12d216cca8f05b12f4e0568fbe978f18dc271807317012efe3cc85de97632ec47b542b18b3641cc1584ba78b6e29ca266c51f0a4213341c4451794f6168c64784790df61bf428b4b8d8eb614720f7c31903dd2c3623e82b4835716640d585de958316042c28c7e950b01245864a6d88f228d246dc52b106521265428849033a2462424c849150a236a2f8cad106fe2b02105c20b136a26dc2f8834e91a731a453688d2949b2f2c28e4887910e1ff21adcbcb149a0d6a5b8c84b0662214a595c4271dd90d4e2a08352961b2c340bc43619a1e0d8473b4b0d9ffa02647cd4aef96122c142988b0c95132a2453b4aeb8b7e383a526c4cd0a3926de52689b71425239e2da905680bf06244b5805f11cd2b362da85b915dd2a362958a8c951f0cb41958afe951b14bc4bc49b5947e284416889b48ee314bc3b84a85832e065454f4887910e06644244a6d85a2319a503c5bf17d50d861b08e7886b70d6c5e580af03910e1e0158481070e18224d8c5b914ad229e2dc8a508ff3080466547cb89c21422327c9b1114d080e37d87010cbe193c10187cb00f643123e5c96b03e224c2300c6010f6100f66858d491ab6333c69a8d231a321f2c0ab803c838b07c43fc40fd81fa0714702497d89120cda3aec4c509c518063ae82010c010c46188897c92db09640b7485792da349a111c223206a215a4e4cd2b06be34a24d8c9b11a5e0db476549b186de0da4694497d9dda0c4c6a0496d9d7a0d9476049618bae2e8a4aacd231d620d94756494d9cd208041b58ea892870cdc04248d589c20212453c8a71a6122de74e83651d41229e766836b1da5227644e8d2f06c634aa44ec36706de3b3a3bdc77b1a6121de6988ed106ca3b4a430cc5f14f51dee76683611da116ce2d9853906ba15b2265c4cb0ef6391469f485790ae10e420f887690af221c2138b1e86230c4469f83631a750c461b38310909f018c09946998b6e12ec34c477b8ef60d7469c484384023b02325c64b040d20fe6fb8d18907b16fc2418cfc904b0cd407a89688fe711f4237889c8fdf11f423788c28fb311f446347b987a2004418b846687072fec1c18b8c8e83160c7b64717886e12c47a98f128de711e461045ff88f22a122f4c97d130e195c4b645e788f22b320c2c5a50df61bf436a818485db106c17644b7864e12dc27145298a5230c228bc527174d134e1938eb6887711d481844358e2e0e3a125cb710a2e29b412585e687bf) (ReplayFast.packedGroup 6 0x2aea180c009195e019a0dfc449124d044608886fb0b4615042a241118d52307a033c30100ce0dec4794067837e0e140338111060e149c55a4111870a044418385b720822af2088c385060206fc00483130b521c0c3468111091a123a088c385037e16a437d84510e02190c02f8301073a09340fc821f0a7a1a4c2938371073204421b8c527160604441c98371155d06fe23c81be86f712345eb41bf870a06fc20d837b060e16dc524437b8836102a0dfc385037e0dec2c185a30df61aa41d18c310b6e41020dfc385037d123e2938af50d4223e2228c8ef1aa22b7a180c28d0601102e2938a4886030b4c2d187010cb60e14180840b191e320463487191b2628c2180c479060206fe1bd81bf083b149c820440b8602149c51d4385801216841628447083a249a1bdce8d11810c4e29388d91d1a2a1a186c0fb0b6e41045f04307a062160c2c0890308162b72180ca7b189216dc5858e8d12550bae0578f98850f15bc559863e828b15bc2b48644807b10542d08a8f08390026004803d206903e66218bb706960c5c1c5403d807a12145d58008818b266c21b8c3c807b168420e800980be224c26980088043122407a817880131404132805f112600240a28579018a00f4234828509aa008201ec977193d00860a2805f0012008406285a1050e11247d1803c818b15e4181830511c23f5459f80870ba611a4062857f192103164bb8a7a804300242428af30af2031426a856908a2144401084e2818b017c0048145018a0a1c2fb80c5090a098c3dc837b055a07e4014848f0291031618183050b3d00f67768d4106261caa004c26515e6051402f80c5007a224c2d08009089603ec2718cbb0f860dec05382d305d5002602f8145018a00f444980fb15e615e42d0839d04c6138c0fc856900121f0c26a837b08d211fc29e80f885d7168c37d86a90e4623cc3ac8896850f138c65d8008807b1684062805f09c6158c18185690af215bc5ff8571056e0dec579828708960514753803d0e56253432742878b42031402f84e30ac60c0c2b485790ade2ffc2b882b706f6130c07d830515e605145038cfd0c8e11a46e080f9888e029c55b870f1892021447640c581f2017c0a288930e4623cc4bb80c481f30c347a68bf501f2017c13181f9050e0c041c24287864e2bcc0a2805f0af20c1c50382df029e08cc1438c6905d50c367a68bf501f20c9c181830515e6051402f8579140e3f54131814f0466021c0fc828719fa11a444982eb861a1d4417547178ebe373465145f78bee1c5a069c4e301a60f7a395cc3d0e851c5e38b857f13511c5e39187f312ee40c22fbc52f05a61c8c3f790308b3f0acc470853d010d12fe3c08385a0e60ab2186c1a318f22c1a175c60105d50a1e2bf8b9d0df61aa41434145861a017c449849900ae0514199870d00be0cd45b585bd07a212fc24084c10af233f41808b690a3a34241c282ad03222d5a020c47d008210f421488de861b015c260870d171a147416ac48f055f0ef45ab41cf85aa23b20a2c2650289066e16f8306828b322c02b405f861a066c02f82af0b4214042ae82cb18be3c242d187030d1a3c244dd81450a5e24ba0cdc19b001a09940cd82af0af2017c00682c915d627e4280830d13ba412c194419b839e017c2d084830336387a0e7c1cf00ad151e1658483188913c62b3821a89a7168402d44b7946603b4417430d80be168410182c90596003402b805b091a321a157c05f0b421404157805b1aae280400682bd00ae05bc5828335190e123405e8c3302e20fec81a8926855f017c157830d04ca0032186c2cb00ae20f40e742af873a0abc2bc805f1c3e00341648aeb15ca0c34293862f04663052186c39d055e15e402f8e1f001a0b245758ae50466413c57285852052266c29785a5085a264c37d83c90d5238b425b83e2855f017c2d08203059231b400642038af2372402d41459ede11d40c4886080bf017c2808203209a0abc633814513c6093e2db8878828b017c1ce824f02890abe157805f05190abe280805f040641342d186fb0cce0514132878d183a0cf2101c2af083610c410189cc855f0514132805f0406319c28082af18f203bc19588a8855f0abc37d85a30a8e160462d88b4855f199c35482af07c6417c44a424f82de0994635420380be051410185850b461bec33389530d52307413288968407168421884f10b0a39c2033c5b71475017e0a2826500ce093c28084d3086e10841868c3d180205bc104805f03a2258a02fc2031d06017a269c5010fba093c03387f90b4a1bec333830d1336130452684d30a5e24da269d00b12ce226c4cc424f80ce093c26989371262225438b81971001134e12780670b3e1d0c2fb814508ea0f0428087dd0b0a168c38086430df6199c792904f18261ffc269459f8b0a168c37d8667049e019c0a285010fba167c3958c0118e2201a395c5010fba05142c285a30df6199c3c68f250e02190c57983c10e2e149c39587ff134e228c0f8815b1b3d1ffe2bc85bd00ae0c9c1fb837516d2210a2cfc5010af2259c4cc899b03e216f42608057149a167a127c0670a5e093a2cfc87710ae0fdc5b4430d882a167c3ff85410b021614458830c8fff169437d86672016406c458854d20611fe62c0858513fd093e2d48f8b049d1cae2d487010c86149c1e084d31276161439580e7176e))) (q (q (ReplayFast.packedGroup 6 0x34e069860c8d8302142d681828cc7095c7b5465f84ba3daa0acc7b102b20d941bc432186420d5a327cd011cc20d9472f427784ee3d822e1c5650b8519264738a768c8b3c6c1ac46438dd2015a0acc1591ca6056462c8dd08c7f1cdc7b544c5898a077c27146378ade34445a143ed8b3616ec2bc84dd07d918b658b8f1b0945034665d80d103f1117e2cb88a083d715e42cd85df02de2e8c17381eb077a117c24d46038b123eb45948d92877730ac28f42e587761472171c3d1090213045e782e505c62daa1f6c33507da0ccc4f945ff925203bc58445f792fe03bc45241c18a5a3c82028c0511c2607020cdc2c70335023e2cb8577011e0ab2190c0e306410ac601482750561133e4c584cf022917a61b98f728bcf10fc7be45c38ade15cc61c459f88f221421c0c32d07021a9a2c2c32d19c1151629685448a8710642a145698b6a28fa2aac5b50d8915160ed8e6c8a870f1c2c685548a670f04316437b86620dea288c59b03d9123e2968fc088a300b46d9444b84ca13442124437986a2502212c1e500f110860ed8bea881721fc2118b1487bf16144e883ac87bb0eb40e684c8875b002404b807907be0f747ef8a170816160c2d287030d1a40c42dc88c708420eb45984421801201e404b83df1fbe0f7450b840b0b061694381868d118e2b2c210830101ce2edc20a86a10012025c52d83df812e00243ec8009012e0f7446384250b0640c42dc830101d20f7c6fd888c884b0c04074887087bf123443e43dd8012025c1ee80790b8a0f7a210c55f0d422bc2205c097001229121efc40f14b621a452243dd8012025c29383dd14ce31f41c38a6a87bb0f740048097118e0f7c004809717ed0f7e2bf800911b6065471243dd812e01e40048a16875b108435043a3812e231a1ccc5b514d5093e127822885db160c176438789262f420c2c1850a86150463242b58b720ad21a9c43706a50e16297899686a714ac1d6832d06a50dee1968aac869311e423e87f08627218c1958852860f0cb45b843019bf215042a687a685ff1004320881307fd0bde0768b1a81a7134406942e587a20e1a16fc4810f7100462408010850f16341a4427f8b76116210dc5b70cc508561de82f684070b2c5d2416188e205820e7c2df05c902061658080837f11ec13f41ad8b121c7a0d5c1530c91004e196801280f3099403c414793422d8a03cc09700f2224c0a3418b87961b020a3c009129226f40a2cbf7183901e61328078822f20dc2148a4880f3025c0048a6b001216d42bf894918fe31f48188c23206e1bec333865f03a20a0407382dd00f208b207cc59d0bd9034e198832d0a65031e21b8f6e812f14ac5b140679ab2076c19e405f8a56180a020c2c915d500de165883c8013140403380d3008200242d080370b762de457b85bb16f20e7404b805388960b148294037828e017c033859b01a601042d080f90aba0514119803709c60f7c14380e706fa1dc46fc4037828e017c02080670b3603e42d0855d028a14f4069824d043640d42d08009058a0cd419980671f460f740a380d30082017c2cd85bb02a615e40d58b6b08921df47518d411de23b5c7768b7709ba014c01b81ad061e00a40e58575194a0ac40c584611bfe024473180c7022d06ae3b88716828b1f343af882517022f1c5e7833316d503e60a380d30b422bdc07c85a100ce017c2cd8041001215e457581ab09c6051431b40f98b5203e42d08af70a4e32a20d5c0d3028e1684033805f092a3a5c57b85a9064e1c043218441049a086c0d585e71d5e074485d41ab8012019c0a380d3092a06fc16785a115ee16a4382868506b2110417c81ab060230c20dfc0671b82017a0a3c05f00ce010402b84c10b3616ec2bc824d02de14746e782150e9a00ea069c04100ce017c2d08009028e080c06984870b761d3404a8333066a166c2dd857905e22dac1f68312828f01042d0877881f31bec35482330bd214bc37e86fb0bfe185a033c4d30083019c020903480cf051c0df80670012168402081cf089203e2020c05f0012019c02085790b42124c2468a4f01a60cd434982cd058a0bfc011807101ee045439842ff8922124c1c74147828e40d40df814705fe010424985c3060d0bfe29387d3084a1f020a3c5a90e061a340df8009028e010403381bf00be00242bc85a1149e034c162848d0d260ccc19a853d0a4e0bfc1f683fb06f601c4106876686f7166c2dd857916d60c4e26e857485ff3bc41c98ef4849f011460841cf8b520bfc2d08917077230c41628c28828f149c1dc81cf168e16040a341cf896229fc35088e8828f0ee47128a9c8083073c0a381bf039e093c0208dfa849f149c20584251455073e03381bf0012168416985a30e061a341bd81cf1236093c1938385062640c21c2c371167d0c4e293839f154624ac3ea8b4a849f0b4c2d187030d1a0c4c48d87010c86093c5aa8ad314fa2d2a0e7c37b00ce06fc004805f0b42073c27180d30ad20aca0e7d0af064e1c8c16985a30e02190c57c81ce81a70b14069437b837e0b4c1bd8dfb05a6168c380865b08fa0b4c46588c11192364c45e437b8012149c2d187050d0a286c4658b19106d0dc6224834a828b2f640a243018a5e149c4ae4145858a05120dfc1bf060240d20dfc0090b420c0416281be86272c845498abf180a241a180c06706021c9c0b743078a5e) (ReplayFast.packedGroup 6 0x3b0c0228ded04923b0425484f51a4d00be0818857049201146f68d27006a02ec032900f016e040c75e80331b3601240178e2902fe04fa017c0b70066366c02480711442040c75e80bd1d7e0ed41878249008a37b46938035017601942fa8689069a16348078059082a01bc6298c5518ae04fc0be81050302396c75c80db17e60aa4762831909ce00bc0d485e10192032c37083ce827f02f475f83b500b23b141dd8c331d6902de75d80bd016d040e05e8ebf0e1232f2072c4a1093102f61de8ec11cd601146f6825f017a3af424e8db7089a396c0da8d26817b349c76081a71d7639ac0228ded0492338c2fa810301ca129405e844f1cb503961248ec1034e3aec67185fb0c3a0ec402c8e6b017e01dc0228ded027e068405882450786039472d43c380d605f40aa861284bf069c75d835d0bae3af20d3c1a70066366a0d3c13f18a6097c6e78cb10ca61c42072c463031a03940158f9a8173121419b40339d8202e40228ded0492349c1d08ebb034e00cc2fa85fd072a040c3138ebf0bae3af41d883c3094a02f43ad8e5b089a148c73541a79d82215c2eb8726834301146f68249032206347148e6b1cb605540d040b78e3e3b02022c045016e3aec35a8ec0816f3b043848045027e02dc18b8ebf0e221caa05bcebd1a4e069c761836307f202dc6cd43f9827e011438d41a79d82069c75d83fb034e3aec022813f0e221adc31d8d9a834f1ad4022cc5718a60fe40d38d9b027e011453141a787f212943158ebb1a4e39ac76081a70e12215a0d3c249006617ec30e81a68d6b04fc1d0871b1b350fe635a83f905163b0a35ac44307f30fe475e87091d820fe43918ebc87f30fe47618ec106c61ad451040b7849200cc2fd861d1cd612a405b8e5b072a039475f46b5881241dc71443f987f63aec1fc8ec1027e315c22483a11b36011438d83411ff91886816886c81b303ec07b80d907fd04d631081348c770e5418b8ebe820b06040bf8eb9020a38a2315c3a11d8104fe0608e6b1b36349c76086b5049218ac31d83a11d7604fc0d3c0b7072a396c0d38ebe827f3b042528f43089a0e5475f84631cb6055c0be813e849339ac1248d268d6b1bdc04c900f0d691cae1ca8d9a8e4f0e5475f46f790ae027439386f71d751c9e760836b1a4d1c8e2eb8ebb0e3f0e4475f4249849204a483b8dec8d6b00cc12481290d6a37b238cc593177d1bd67d088bb07b51bbe23a8a6c8d4b2d843d7467999ea3e72329c2cb0281184e05d86ee89b303b43fd84d88c03250c06f44f994f213e446845c3987a3f0a2d9cb9711ba03a4425453d917203bc4f244f981de03f227ac03516cd10be2138f8287a700645b643bb80da1e7a1c1c3830776345c1b18d1887770d941b38e9087073a24689836f1d150d862268498863b075c0e889a2805b0c7408c85bf0b7a006c015802d1e8e19e42d9431d863a00b41a788e50a0a07ec29b89b303e228a21a7c50714590c7635285bb145e0c74192c1cd00110c7681b86fb1b0626ca18ac5c71e1a40c2144c19d1c0509ae23980ed085e19cc0fac6670d5207d2104c58110f107d613e85531f61053e4aa8b7306de0d8c68f41478a4e23a2023ce930c8e0e2426080af0a3e30ac7498389013a191c02b80090236051c26080ad0a3e082405780070a0e016c02385bd0af238d410c839d04d62da41fe814e828f1304056851f015e086401490428237046c26f814703e909066008dfb11d9051e0a3811b04ca0034117c22f02dd051e08d84df028e07d67d08647030b0e2405783ba828f046c27080070a022f2c2838265057a132c4ea8ad51502211c567411b800e141c004811b04ca0af41a78612823714f402b80070a0e016c6ee809d0e2202b4004814718a20064014811b058203dc0ea86010ff9053e3008911114a074478f41478a0e016c0a3802b029d051e5e9838880c30aec2cb82c4800f001c0b78c2d000e13042ef8593195a166c1de8bcb00ee138c0048ddd092e12345ab82bd08920c44806806110b1001e65685bb0af20c747b8802b062e0c942718507077a40f474b846308ba125c3dd82411e82001c1268c372125001e65687650236003415e89c30d9e311c516873b06c20a240034121959e2b542988ad081eb075c0e8895881e712245db90810fd20f54542402180420c9c692852b0309008601082cb01e612242bd8f370809008601084d1028d03ce01084d101e60b2c0a340f381e600842d084d104b20b1407a83fb06760c54188871316c503ce0108121091213442d080f307fe15ac0fa807916f207920fac48907fe0f4c2b580f50af60b142e181f50ca62dda079cb7b01ea008409085a109a20fbc12c82c5050a03cc2bd838304da10540738f8d0b51096603c812784ca0792090c44b0019008601085bd16f203e2010c44b098e1ae416d84d10b42096409082bd00420fec2eb84cb11c9008616d82590e32134435c8489080a382c37a84f50cf213e46ee80af05b60084093821889f31ae42de82db04b21c6424484050dea16843a784f905651c662b2813a824312247f4849d09fe159432083ff0dea04821c2c52b0709086e237821a8e2f07443f146e9840234ea362c6f517f91976263851f045e0792306c09b01320ba20dec50701bd05b62cd84a2825b41740de407f82da04b4306807f025633aa306c12d0cba33520e2c1c50fd5)) (q (ReplayFast.packedGroup 6 0x20e440b844b1ff2209a066c039107640dc41c409381ce0c0201cc0391066006441c8147105a070c37d86a9012620ac41686571051024e41680391066112441c8009039a051c0e186fb0d7a199c140827b01ce15345db882f1582024a01cc839105a160c01c834f028e40d422480cd08960afc55c40cd905a070c37d80390e721cd4066882f176e039c0eb8e50819b0a0c0e186fb0d7a199c78585ef17260f2c0dc8951061e182c066861b1f9e113c140827103ba178a1a7c583091a1aec41785a5186a1bec4018a010fda11c47d24039905a160c415828d0b4e1bec3548038869b12e414881d719250c96293857f0b6e10ea06cc0d9080d0c6615c8284840720a410185051022075c40584d103ca14143878347029e0b4e2d78e9c840715dc26882d3090a10fc1798211040615ac1ff8fe708a2075c28a42f3890a134421f850510520bfc19085650ad615cc2d881d705ab15dc0a786c50d810b4e2bb82d304221344414832d066e14e2169c82910561fb4197847b01de0602159c52b08ea083a154c6d503ae154206bc32d1ab1013602680e301ee3f9c26e80d6853b10fc242856b061219047a287a0853310fc17842938b7a2de212fc5bf0cf109761958532842711bc1094103891a2eb206ec0dd020509262368b74848b0df437742418a4a0a4a109c527074d057e074847702bd079e2de85bf005a14320dac507144d06a6513881913ae00644e7850700b6275445480e9064a079a0d3cb491405049612e8d0d1a6204ac0928cd91f6a33ba0d0c3f7066d066e15c819a831f0b9c1c7418b916e34720c2c4c117463a4c0c241818a560fa20bfc5791e8105f61a5900712d105b60e683ac828f051c0be8a61064a28940be8a6102da05fc52e85810b461be435986fb0cce09ec2a98f83148505fe280814682fb141c0a3416d828e40bc2838a6082af075c0fb864a828f289452d832d0a56075c26d86dd0ca2084c418413f865a14ac0eb86eb0521046e5f8890482331afc7ad40f397de1bea06dcdbd1fcd027e16480f280eb11e4022cd911c261a9a00cc075091a006408c834e80330464283850114de011428080750e1e141c08c8579140e027c00c82c7058a127c69d401980320464283809f02361404537813f0e1e2bcc4d7807b093e333204fc0db0a0e046404f40db8a0204642838a6f01b612f429884ef0cb61c847d6413f925223ac49686031209046e08d81218a0e016a08cc075091a134c03a811902421404246852705a616dc0a390371bf604fc37c414798d20a7453d413f99023c642ec412180ea0f4400c8121074a0bca090c4e10011046e2468074823301d4246807502320f4400481cd0a0213841698bd514e20bca08cc019156a006400481cd2082379a081c29920e9034623c8c850e7a0cac51040a784de150a04fc01914e501d628380750a0229bc068801914e612f4525818b14ad01d605380a3013e128c03a80ff91261ca203ac0950a0e01d2068c50701a2028c04f84a301fe36c404a40ff81a201d6051809f094616ec0138f3d002a01d42bc821101fe174c68a84b311aa1e1207fc23b00121eaa068c13f014e141c2808a6f003240f438780ff0922124c1c78103096a0464276802f19761f7412a83ed01a1046600c8ee91d4e051c76a41038a021c3c5378487090a2bcc08d802f09da3bac77483951b5103fe280870f027e029c08c80ff0a0e29bc00c903d0242040c1a3862d02ae12142598aef08323bb20abccfd04623b5477481478a2629ca09fc0ff16bd046e12a80d081ff141c00c80a708aa03fa08cc0190b76141c07fc5011511029e00c903d0232006400485a10af203fc11d82650422174c159800d0a02138465d80a703262f22053c4b308d2002438a8019039a0e3c24883bf167e02141699031028e046c349828d014d046e073811a81ff002438a8019207a15e409f8f1b001a2c5c0b6850109c222ec7d083570946177c1678ac7046603fc2598cfd059a05c415583ef07b503fe25a808505e211a42428c3d01fe3cb427c413f8a0200247d0835708aa15e40c78715003240f4270813f08d2121425980ff010a30f40ab819100fe37ec42d415780123e841ab84b3010a30f424280ff08d222ec0a582411bf60a74053413f801213842bc871516d20e6a08dc28d1ca9040e0818b2c820b0b141cd4103897a036c59787bf0a4e14c468340db8b0e163459740cb8986138a023c47d1f5501161a38a4a8033006413280451b8a05ba022cba304ca3a4c260870d0b7a15e42808d0901b63a3c24284d505aa011a00ccba30bae13042de80190a0e1404684816f1866036c00484e314de0c5c19c8485056608c478d84b501960fec162846302e2083401780450dd2202206dc16f045e41b200cc019174615e40818c6d02de08c406d89810922032a081c4c109c608bc63640db8a02141c00b80191746130472c8579066a0344636816f0462260406580ad20b6424c08d40cb89820e246ee8e93045e138a064c201101102f66878d01199634ec0ab80448177075c0e889a4816f24a44908d47117100d60eb8034811b2a945a68199125901962c483c7082e16d464d8b9f0aaa186447385f3030202fc33d83b304a2023420840598b521a04381404983e200ba022c905068e23aa01ac1d1101d00ce24383ac805f39ac05e8ebf005e0edc762402f805e) (ReplayFast.packedGroup 6 0x37626581d51051036e2c78dd881a7212444340c3802e00a4828409f8872326a045c1f9186e1d72028c29b062100b6122879d0f5608243d2401d8b8e19bc14081d1129d00062828507013e0cdc061809f0dde00b40288f7d0aee0a2c2e580d317e6156406e9075003a09943608029002e036c04585b303f60002069c12700a216b401680c3013e0a2c2e58f7d0aee0994069808504a60d5a069c28b0dde20a451381d71c4e3aa4691810901a6047c0e0409f824a027c0958df4813f14140928f7d005a0b242448b991f46027c22c412b8ad61162092c0c3024a12040288e57093104960288577024a15ac5b4412580a204941ff812b05be15dc1828140825710041ff80c30aee3ccc24c85bb0099049617786411c821002061ca8f05e23df471180c281b703ec0d180db01fa2ab446789d281fb018c2138ce481b732040d1882910462194137832b083231da061c04501f601fa04fc5cb0a1e10242b6401da0ea099400b801c805b141401640018002079404f8de90742379204fc23f034a07c41a8409386ae3e8c6f8402d808a288404f802d1efa018c04980c303e2039c7be80db03f600a483a807e81b734c40958d0c818703a445640939442018c04f802d00a23df404980db01c60d5c1e981fb018607c445689e90872065c68c40c3944215dc06185370b5a013206dc0630aee339427584390b5a27a40f88cd914ea01fa049ca2100c600b404980fb19ca10cc5184093813e3df404980db1266074414080190cd63f244f540db890a00b47be82a713de03f4140866b0c7a1ef406d40fd890a00b47be81d701b727ac14e8aa681273df402884851442018c04f81f1024a024c0f38e46812709bc510806303e2362400c80928177065c348409f94423df404f89ec805b3df4016850513da288404fc507027e2c8a049c1d7012500b601684e50e1d00b60288f7d005a28842bb80bb18e60d040428337013e16b406d40bb89120214044c507066d00b61648f7d0b7a16fc2e4802d0b96191c5cc834318061882028c0fd1e620144044828b06961262028c0bb03ae141c07e80510b62159479881a905e22f5413280fb03ca37aa0d4c1d7093237fc751834b0f9e302205dc507144e02ec4268f7d035227ac4108347084e1c3c77641a9835202ea07ec50701fa289c4268fa3017609940f281c310e227044c141c383ca0d1c59580351d3907060e0893081fb02ec25c832700a20432061c77b13920db41b38ec88177141c2d885650112030c1208051109a3cc47be80fd044207940e18a0d169e02ec137852d187e19a20e1c5b50442070450281c300b9090623483ff0ddd03f64268f7d137e02240a3824103ae0144718866d0cee092c5b280c3011221342d8826501fa25ea125c84d148d0906061808900a216c44268f33069635745f440fd86963cca061c08900a221347be832704ca141c06181e501fa267c4c2896b03ae107c75140fd84ca141c0f28f7d109a01440448327018607443c48a271d46107c59140c393fe2d044cc826f03b632aa044c5b10aca022424282f10a0e0bfa044c26505e203ec2838051066e09a40618089096a11fc81e80fc818716c465c8563096a14740618193055d070e295852f0a0e267a028c051038621340d182f10482141c1458337049603b457d837b1dcd092e432888304ba2152028c1c300a216c40738565109a3df420185071c1641d40488855027e2222120c1c30b62039c2b2884d04822b74840890301d221ca120c84d038603b443941c380a206a64268f7d03e2045e3ee802e80a3141c07385b10aca21347be80510612100c705814720ea0244411881d03862082028c5071efa01444ef89cb109a27844ec8381146a0bc408b88aa80a3141c7be80ed066e20740778507109a3cc47be805113a622d4178825d028d01460778241115206a417884b900a2273a120c0ef048222cc178825d13f9090620c832f1dcd045e7be80e901de206a087c01903c9024e0e88982808740d41808117206a14941468043082a3384193809307b1010e146903506021054021834b064e2edc073810f1a7a2f8c510410f88520112021c46f061e40d40878345069e30942d286fb0daa1ef4021841508d21be412086e304e610a43e48c35049509ce36a87bd00861b8c6698745049709cc1cb824a869f2c54214887e868b11bc554430fa06a0c0600c8bf685e702c412b85de85db0d1469f42bf865e136214cc0ed07d109c6295833109b61b74337827b0a9a167a103c41f0aa90776031819d040e193417e40cd89721512022c0390a0e20cc0668147008a20ec0dcc5b50565033641480390aee033400c8833065a06e4234847908fa11bc41587ed105e194c5e6880301ce1e220dcc829003220cc1968045107616d401c848f0405033641b80cd003220ca066c045107600e4196878f0da63c647d680cc808b06e40a38039003220cc022882b05320bca022c1b9028e00e4414801910661234417846d0a0a20d4022882c837307740dc883483bb141401c41b9905a06e441981c3870220a20dcc507007103362828834807320e406687030d1a00e400c8147206a3dbc4144039906600e441b88390a4a2d8a01cc833007216f40e1859d037217b20e1c5bd1066033437d86d5106a1f8440181b9905a20e41ee82ed16f220aa01cc0cd0df23c6441680391076)))) (q (q (q (ReplayFast.packedGroup 6 0xee00c85070012099401d409d8a0e099415e85010fba00242838501003200bc0d3802f14de07c44ea83c105d9026e076804481332804024409584ca008a048cb091aa223ea045c1db02a9014e13786ef120a17fc16b85f6804709342cd80490b7615e428080910136008c04c805309be30dc45d8fa10aea073c1ed809d0115014e12685010136008c0488099013a2d5c0294023804a008c0fc81cf0129026e00c859b0ae2024404d8099013a2d5c045849a8137012400a802718de3a3a04cc24d0162224c78d409185ce3702045c08b092e0bca045c0490032141c220809900a622ec0228c09022a0b1404840538136012400c85070a020e740fc8af700a5020e19980ca8093141c00f801b000e006478e80951e362c5c2ef849b04ae12041e888e108ce0b3408082e91f9a0fb4840401f8b32006c32280070b3600342c98565003226ac78e801f0902119c5f985dd0fba0af45378049005e069c041834703e22752041cc831c6634b44ea815914bd007e003801b1e3a16642cd85930aca191415e800d0032007c2708fcd1e4e049200fca6f003e3ba477984ed022d007e53787bf0be20d1c74e8d3b0402045a00dc01b066a001c00c85bb0af2140428384dd0f96002400f85650ae60f442b384f10f56235c44981fc803f141c00d84dd008a020c19983350b7615e400f85d107ee022c2cd857501fe2daa045c2c10dbe024200fc0190a0e007c041c01b0a02141c3e5827f0666001c00c85bb0af20ff41fa83fb15c2159c1e9804d03f2166c11182c120a5006e13f8007003612041e8896917ba3a4c1c5401b8032020c27185790a0e006c2808fa106ae022c2b2827f117603dc0db408b9176224c2dd85df0376044c26a83f301b9020e00d85070032159c280808b04fe16ec2bc856f0ae2158c0dd81830bbe1a4c7a1808300120c0c53780bd019200ba0ddc5bb03c5006e003801b0ac63b1c2ef827f06062bcc1cd401b9126005c00d85011b320d5c0dd811301bb0c0c06e41bb8032366428385df0aca06de2248402835325dc6184007803213040b781a9000e138c8368c2b1fb6159a003c1b7112606a45d1816f0b7615e400385f90052044c18184d507fa057a0dbc01903d605bc5d1800704b61e620d4cba302de130464584e3037617e400341a5801206144bb419f8b06104a0c8c1870df6185c6fd8f4a830f061c01e85a8830f40d42d4417d886e28da0b5c1e50759019618a85410a9a4002018c03100c90156018805482d300c40c341619dca1384750415f83aa01120acca0313e2107c4ea41558a5a07ca037c4d100de079428281d714461c3c0a5c18b0b5e053a08cc2370b5e0e0a075c5af099501be1328f6b00de0aec14a8505144616ec268870f03ae16bc16a406f944614142c980eb00de197c01780990b7615dc387818d0322046450084cb009a1c440ea8159038901be28282e700dd03ae7988505144615dc075870f051e08c408c814107ee132a075c4d101d6046651184d1066e141438784ca81d7288c28285930b7615dc50084cf0e1e132c705804d02961f7c0ea82370c9e05543fa40e18b5e355206dc433057d034621f8000816b018c1ba82a90d2901be2c982b10c7e12fa035c1f1094e075c102406981da07d2024c04913e100ee16280fb01a6036a018c03100761bec2d285830f1500ee018803b0d7a01ac037806909921e2c3ca800908b61e44036c4e102f901a601881cd0012075c3ca403b80621e1c59b80310b4200e2018c03b0f2201b43c5806b00de0f2c018806902c21dfc0ca8044807702d43d6848d0076051a05ac0b5007700ec06887570c0e18d4368878b08461ce2068c0310efd02d62da87a900761d5c0a380190f2a1e0c2828b0d0f3501b63ab803b8f5200c401d806c810f37cc7d5406d8efe021c0a3876b00d201b4022819d03a2089c17e4087834a021c0c98f6b0931021e0d2808720de3ccc2bb806f00d22ee41518f9b01c211840148575093601a4037806d1b4602bc1df829f0f360ebc0fc8d9c810f0b2c4b780870ac22de40a380b50d8e1dfc3c3830b0e7102d63c88f6300d601bc606408782d615dc32980868077121c01d80b5010f0d042b0819f0b7e034410e821f010e02bc80140d18ac201bc03680d0807701bc036803b0ac24094068c1b718e900ee01d90990e7203443c584270f05034628287830f1601ac034879b0e1e0d1c6da81691cc900ee21f87870e721dac00c806900da03b41158794806300ec3d480d1059206a4037806d016a24542df856100620d0c71f825e81a300ec3d481c102be000420a80eb058e0342075c06b00d21d4c39980eb0edd03462bb8a0701a21cbc733874681a301ac03480ed138a03443b181190d6103ae075853e838300ec3d48001087e1e1a0afc001087e1e1c000841502be08843ab82c9035342640368561204a00c20afc47b02be18cc7af86ab01de2ea20afc06b00d214fa08cc6350a7d00ee0a3803b0f521e4439c846b00de01ac22b806b0d8618d40af878b000201bc08c84430eea1d5c18c845880771ea40d482650aee00042d785ab008216fc035806915e6070401d8d810ade119428e403b84c600ea0e0c06900da36820d4c1a9028e01bc03687570f4611dc28c85070f2906a62bb8040834b120c2df8340825706745de412788ea051a092c2bd0735047e68a85170451) (ReplayFast.packedGroup 6 0x202017c0250dde061c37d80231736304c61a8a1e805b061c01686fa804b00940078033030e1bec01785bb006f013c10840338922123400d80830bbe1334249860d0d4900be246802f00661f1c3c987710c2d00ce1268493092200640128487091a02c401e8033134211e430b8111066241f2019c5110182173c01d402f8032123436a8a8d005e185c2dc854915ce2f0c511402f991a07dc605402d8c2e019421088a6804b0eb40878387030e1bec2468bd70466185c1d681cd030e1bec3338024801f00bc016800f091a166c2cc8033006e10c420d8a23148e16e4236805f10a2106c4c189eb0a5e413a02fc02f005a00dc20d803300e2003c2ab908f07ba291201bc033005e01c4007859b0aae017c84783dd075a073401b405f806600bc007848d0b36017c04e8095198e24e204ec59b001e1234017805f0a56025202fc033005e00b4007857d08f23ea4246809d114e017c53d409d83b62fac39240959712331c379402f801e00642c9800f091a420c2cc80710ac614745e5859b0a3e07fc0178a6f005a037c16c8337068e3b246508efd09d201d404a402f8b26003c2468aed0b3229bc2cd89f1005e2c9204aca09014e2c92038c09d0b26166c041803300e228240eb809480e3003c2dd85570422164c2cd8083091a1664537803300e240ac576802d1ece19944a980b6813b164c2cd80830b3229bc0198071001e12348158aed063a181404ac5930b36020c007848d210600b44f882f70089020e00d800c80670064007402d801e0064007848d0b26166c2cc802d14de2bb44f2802f15fd00b6007848d0b3615f42ab801b001a00cc2d386fb0dfa199c04189df15ce3c94016886e8107166c00d857d0066169c37d800d001e16642ab83dd090e194c06f8a8d03ee004c4bd40338b36006c006800f0aae00cc1ee84870ca630d44b940338b36006c006800f091a155c64689df15ce16e4681904f005b073454680330ca60eb2007c00f005a025c0418a36805b1bbc016800f0b36025c04a857d0b4e1bec33386a9010602f404e8614817b2f9c511409d839a0eb42ab8aeb059607444a440958b36006c006857d0b4e1bec35e83c90ac61474048c37708a5020e007859b0036001c0064071897212f45a8400f801e01c400385930b3229bc2cd89e503e215f40028b0912fe12f4805866b15620b0a038c00f0b261664537859b0afa001c00289c3149609bc5d383c7129e29cc105900a800f0014003400f801e164c534400f801e164c2cc8a6f0a560d32017c6ed0b820d32007c5930b3229bc25c802d0b36279400789f0805b164c57b401f89da00ba00dc26504b2006412c8009003e00b4589816f0036140404a8233118a0ca406281a88037006c12c401f84b2025412c800909be09fc0168259001222ec00f85790b7604b437a8c9c803f096400c8259000e15f40218259003e1bbc0168233034a29ea01dc1771b0e05e2016c265005900de66389bc805b10942bc8041005a12342d08445005a01c401b803b001100de0168071091a099401b4071891a18ba01bc007061a00da01dc1cd1bcd00de377833d0a524102016c48102fe006a012c41d0501001601d805704ca009426f81df03c2073400c8579006e00340c3859b0df6199c0a3802d0f4a28ac524827b078209b43b4800514a900b602b8265006e00340c386fb0cce141c01281cd003200ec2cd84df03be078428085790b6e00b4038901d000901c678a852700c900de01d80570a0e01c404c803714e600640a38ba7145a28f452b8527079210ac08340718032099428380570d3e2e9c0a38a73145a28744668a4b0a4e0f0420f83e080af08bc012403b8076141c132802509c20734280812100ae29bc5168a1d119a01c436486cb0cce1a7413d85531496107c7c1407183320f0460284af082a10ac52b834b1479015e00c8265024200ec2808fef0e061a3402b80c7141d015e69080c714422b245d7403b8032051a014c18f1b81009628385010032002404e80250596157402d8037088216ec2cd870f1b8228b42bc8085062213747a6829503dd0096012809d1b821404283800914de099400c8029125a2d345528ad5165e107c60286c90d96354434b864316b100a600c81470a0e002401d8029145900ee0048507149500a600c85070a020024537841f04ba180c7b786c90d961a5c34e8a7d215a0c9c02b809106e22cf2012c2650a0e002400c869f059e0094014803b125a246448283c100a3107c0d6403b8032099428380090d3e0b3c012802900a200ec0cc814680a32a7c55286a315220f040d6403b803209942838009059e0094014850105f619f478c803b0bd22d3201dca4b0d061a3420f84b080532a0456288eb15aa28840cc831a804b00ec16782650a0e002404e80190d3e166c05e8029174e032401286cf15022b14568819907ad00a62cd870d17460b8c3ad4025817a137404e859b0b76140401d808306ae15e4064802507f6329414a8310804b1404283800914de1b3c52583470ba202f401d808306ae0274012805100e600a2028c33507da2ed2014c07106f100962808507001229bc3678a4b068e02f426e809d05ce00ec0418357004a00a413a83ed0292032c02881ca819708e41bc40c9866a16ec2bc87bb023e34541f881c6817b00ec00c8507098a015c271856f08920ffc20185d1049d)) (q (ReplayFast.packedGroup 6 0x11c03f8a5914ae00b450080211ff6340a009c04700fe296452b802d1402288c04c809d02f6004a04ec04700fe296452b802d0132294203fc0470baa018402d8a5080c3025c52b405d8a5616d479d404d865a0202023c0470089012e1978080808f02040238a57118603a402e84a5027210f40b68e54808f027402388ff084e1414387890d068e3bb403180e0808f017405e804706120f548398047013a01fa023c04b008e0654031883e8097109c05e805d013a121407480630a0a291c190804d01b2012c2838b1103ae20141af8d1e809b03a41938805014d011e05e804701ae01342138a8a809b0f4c02387b300ba121404e80631a8201840268bd501b2012c69181d703a22a5c31b8956809b013c2e5804c81af03a404e804701fa2a2a05ec0fb01d20274283806319ca14142198ae715d201bc5668b0c813b01740238415087e027405e8195019f2844065c0c9018b141c54b40bd80ba10fc20a88f10192035a04ec05d087e03ec06785af1bb1017605e890900ba141c485809d0372296205ec09d14b216d402e8507017a032c43d40bd828e017405b8081017703a40eb90790175027602e806f016d01760238a15028e295c0c387030d1a230c4628199175e2902023c09d017a017452b81870dfa242400d8a590b6a0994023898c817b099402e8a570036296400c80bd1289027613284a500ba295c0c387030d1a006c52c80c5064a0272062c05d14ae03140c283ac818b251402e8a570036296405ec93d14a102de2838a5080bb02dc02e8893093102de02e8081000210fc15c804501f6018c0678cda80bb017405b83dd07be27da05bc05d016e2cec05b89fb027e288a02ec0bd016e00647fa8265132a27ec0ae89b100b902f600d8a59075a07341328d03003223144fa89350fa21eda05bc001016e10fc0408415017a279c47f8ad704de141c62d832f162102f600080b7082a02f406287f5103e09bc28381bf10fa076c10140c5817a00040408415018a141c4fb80c983ae0afa062c507018902f600080b7087e020420a88f113b6217c0d580bc818b03b41e38be5119e19b4561867707cd02de0408001082a032405b80c514b201bc06e80f38a0e21f206eca5900de037406fc50713ed037652c806f0262035e283890a819302044f38b0f11fe21b4638819701d219b43118690816f03242da80b701ae03a428382b31215035e2da850701970acc43e40b7810202dc40f8001082a1e343a5866c816f02040008415019622bc08480b70f19032e09889b8819302040008415018b24244fa887b01d202f66388109016f19b4311884e814f141c588409d921e102c599407986d20202027c079013a15e42bb857b009e07945b7831d12e6111c5c74079816e175c2bc85770af6013c0f280a7066e0cfc18e8079020902de04085790af602dc19b81b2816f02042bc857b06ca050a04ec57904420794110809d016e15e42bb85090ab6155c5ae8b6f063a02f427f8255084a419205ecb8b0bae1b645c3839116f902de04085790af6029c5dd836b1765029e2bc85770a12029c62580b709fa080463140b7810215e42bd823c814f02042bb857b06ca0dac1b780a7088e32ca053c5770af6329a04ecbf9044217342bc85770af612d43778af716b631341128c31063902562d782848103020404a8a288103141404040958102141c51386ff014e025404e846f1445027604e8469010216fc37882cb187502760de8080812b027406f80230129027604a80a712e20a0c04e4095814e020404a81bd13ad029e05385c50102141c513893f1cf6075c36986dd1e3219bc1408661010211a42bb86531f5a28aa053c095013b02042838a270fc21b7433781d3044211a414081e51366027450782b918821bc41648660813b055c3e28322812b02040da85c50699020e2d78e9a810328b45e280190d0e28b404080830312170c0c34083810600145134083945a02040c386fb09a2062438986870c2d02065168bc5145a06240c386fd0102001c00c805b11c63eaa040c005127d01c607d8e9b01ae378a017c50715b5009601284d101be1bbc19790410301009647c8a3509a2410443381d7050219b431180bb01bd003e012800f0dde01c40eb802e80e3009400781870df61bbc7d2400f801e020402fc083000a008a007c05f005a009400d800f000e02540388a35142223d457d81990b022e143574071812a001c0384095805a0f7202fc501004a037c02f802d0dde061c37d86d50d52020404e832f012a0f8a04ec0250dde0d4c51a40958a9e05b426b4081830e1c0c34680df00e2006c012805f005a28d450886a111e901c6012802d01be017c3778c7901de231a019c1870df61bbc30b802f8b820192016c01b005a003c2ef8193180d00b6017802d000e31742d0802912b61422016c00f005e001c2ef82e718ba09340c386fb0d52009437781c9077a02c4019802d0c2e118c2a5817d0c5e0f9407380c102e100ce012802f000e003c2ef82cf151a006c0038385085a1d242958a16805f00cc002802e80bf10c431c403b943e185a019c1870e061a3437d86bd004a1bbc0218033092e08cc0a384ab0076185c1c9852715fa092459c4033805e00940198435092a051c11981870df61af463d803b81e6061a019c02f0596325400785bb009e1f3c2288aeb025a177c1ed81e90556) (ReplayFast.packedGroup 6 0x61c37d8667012e0e8c1d681cd050203a4419401b800e0022007c16b0032003c0e881870df61bf4333827b1a4215347d5400f80320eb40e68009001a001c7f786fb0cce0a0419e81cd001a00240038fef0df6199c14080e70b422b640038498801b003c280800c801f003c13a8009098e006c16d8e590431006e280800f00120b6c00d86b90b3a014409d82970cba0eb4241849d010225f4265400f801e03e4004400f801e0024263859d0b7a00b416d801b006e1ae402883ad013a030c3eb401b846a0b2c1d6400f801214040c384c70b3a16f401683c50036003c37780970abe1c0c34686fb0d5213942858399028e12ac618802116020e7c1f140218e061a3425684ab017e1be43598f19012e15fc6648f8f04a2326429d8a450c3e05a4208401b898e16742de802d078a061c37d86bd012e2f3c0098c9701221ae2004c039000a00240c3803b010200844cd40098b42006c01d8039001200cc0c386fb0cce16840c886171bf6151c01f403381321bba004c03b007200240e6803300ca01b4462403f8a9a16dc80d89ac8077006401cc039003600ec01f8043012e2c9c2c185a30df6248c6a88b52807f00fc04b8a66807f00ec01f823b075900fe01f807f00760eb40e6803b012e309c02f8064807f149c01d80971fbe37ea01dc097030e1bf401d801300b221ba01dc03b0b7e00dc01cc5a10086109401c809712921f9c50b403b828e00fc01d807580260b2c03a403b830e1bec23580970076017e04b80598a4e299a01fc1870df6032c0a3401b8036051c02f800f007e28040c386fd091a004c4d0886e807f017c01f849309220eb40f28c61071d00fe0a3801b80be003c0648043030e1bec00d80971402033c01f809700b2231a067c0970036247c02c8aa0819303240c386fb0197025c4d0847500750326024800e818f039c062c9690025014e2468053009203bc51e40538092140453780230a7a014c47d40c18656020205cc419010102c6367807480e313dc27d802c8057031c05c808101d600ac01387068057198c24984910162030406380b9010210fc0758707005638f40818171017210fc063808101d61c1c71e870f018a16bc2818c2f03ca019c03840c7817210fc04440b9818e141c05c40c78a0a031a062c267018a124c283850509220e3c6c780c78e1e02160428080818b1244040843f018a00540138f3d067203aa062c663092602c205cc0b90969026604c805a809f013c84740bd809e094a05bc04f0ca502d602782768167013c0854041809e0102053c04f03d902760278db880ff013c5034075809e2baa037c04f131501ae02782a480a3013c0a04047809e03c201ec04f0ba500b60278574801b025c12c8a17137a0514006802d07be28044a4400d94d626f4006894905a209bc347400d801a0f7c4de400d805a0964149800c805b09640408c17001e00f401686f91e32011c4108b831089011e007802d0e0a1a1437c86710df6199c0238a1113be162c3bb811d0f19011e007802d0df611e4034403d801e282c4468773160100b65ce812e80431c0c34680c68027004c283802d00422a5c010802d10820204031803d138e004c0358505153100b603f802d009e004c0378047059200f40008075088612245cc80810a0e3d0406f80a700c6263c0f2810903a233b2016c03d00ea020402889f5005a04fc5984051813a02cc009800114b202041e0847500a20b3c03a8443007a011c0f384588167029c009409d81020f0403f80130002105419680b480ff01d40098001082a00f4040881f10f609bc016887d03ae1ed43648f6e80eb013c0098001082a011c01e8081087e01d440f885f10da09bc2c884790cae0f1c358866f20162034715887f0d3203ca03ac013008e121c164803d00022e6421f808100ea276c56b8063021216bc678407581020cac00980ed08f2000420a873d0d62189401e80630266290408489b880ab132c040403d8026141c009803d14a201bc0eb852b0e7e015451985e71e2a07ca02ac055010201d4520405580261414529403d80420204009884100fe2a5421c80cf01020084420807f152a10e402a803d008e122401080811082018c54c801315160d1c2d780939aaa0d5c7d1831e80ff0084040884100c600f454c801300fe10fc5458427068e1c3c6aa407f802600840408841142210cc0654055804202044208063007a2a640098055152a117c5088a8b01da0d1c66d8e3d06ae34ea02ac02100260e3452c806f018900f62828012804300840228055033a00f417e81f70cfd0156010814700261414022803d03b6015403f809301b60202049c7e115d101fe36e866f096e0a0202ac013007a076c2688221087e14140f28081210e1b74337828101ce024c0a7403d807a175402a849880c310e40404055805a0154022898f03ca020403181d7002625940648d23087e25d202ac0450102004c02382cb090e1bc414285af0b96109c520403d805a004c52c806f14a100b62838012804302dc009c04f008e295c03f8a59144600b404c8a01002600842c080610fb627dc4c78187049a1bec38086f90dfa199c32d86b30a2205ec59c907d0c1e12f464b8493007a124443e8b1101620d1c3a0842f050e0f3405984f31c5e067c29a81b104f6076402a4021808e01fc52c8a57005a280404e8021186a2642009c09d0026))) (q (q (ReplayFast.packedGroup 6 0x8fc0694081810234e40518ee0810302040508d3a80ef026469d406781fe01fa029c01501fa14ac0248469000e037407e861100a618f41bb837f001e1ae473d80f280a7121c00380dd08d21c2c7b18489028e1e5c01c405180ee004a019c479013e03041f5401189720044066402380460c4a00bc265002e00cc00c80d90002019c0f28d5901b20cdc0268082802f039c24382c902ea06343aa8b5700a209a413282dd1ffa005c029403381ce00cc16e8485059205d423081510809034e74e8d1d01463a82019c04501d2034401940cf83ae03f205dc137002502d660c807e816300340208400811716d404540a980b61a82040c35d0101029e1b1808081470d9404040a186d60202031c0630101027e219808081330dbc0404091884e0202042c3470101016e20f808080a711347cd401388ce004a028c48b00250126241801280831204009403b8b7e004a01ac47702c900c628380988053001c090402588e600c2011c4d1060d007e00380590a02037c1b980f8802b001c02d40118b8a2a0a004c47d0065001e00480070a0e079404080150022041400f835b029633fc08c819d0069007e004801f000e141c4d04009800e00245008507066e0044082870f0886021200fc105028e005400f80070102141c0118045087200a423a8024805325240e881dc804b00940fb8672804b1cb462786728047001c0408507001200442dd82cb068228044b78469146e28e415a8012803f041400a814704d60112003c007003e008c00880f301b6009407e854d007e07447bc4025800e007c011801101e6041407e84b901e2049c736401f8012054c0828005140202c407e80e1003e0acc51a401f8012054c05880e1000a03f4008859f01e5005600a80c31126001a00ac015003e066c003401f8012005450085bb0102007c1968a11068211a400880251ea2284a012c6ad0c7a091c50c401f801200545008a110a0e041454d80411089005628380071126285c0828147020a00440048507000e09344498015003e07241bb851b0101007e50b814701ea0a845ed86dd0cde1b6c33b81e5010209ec2a985eb0e1e28442448045142610e4031834705a6024a00ac0111431002600380150012008c2cd8011020a16ec4d08029003e299c01281d7016a00ec11981f2803f16ec08280110b36002401180151b82224c01489a1059e007c2db8081081e1b3454d85b7008a103c04f401f8b6e16ec08280110b36002401180151b82224c01489a1059e007c73740298dde231405a803a803f33fc07a8dc7047d0056004824d0b36224c0e482cd00a2117405340098b7601240038009007a31740148231077a1482004c04918ba005402480071126014c2ef81930022041424d83bf1a12002407980d3058a3a0400f8e7880130124029828f000e177c0c98105185a126c1df8893000a020400481190342103c0eb814e80a7166c0034049800a012400885088093014c0228081020a004400282650e1e051c21c80910142103c0248a64814312ec040843900c60d52048c8c101762912029c265000a0044082800f0102299c38783b900a602445a38b1d084e01261a380488123003c21c809100920d1c524409181762492029c00f110a223c43a8347083e012673c85af1d1501061358a16807712041e882150c11005624a8497071d001e0038105007600545d8403b800e388c01d402783ca009c040403b800216bc008870f0102141c13284cb03ca009e13c818b03aa00d200ac007002a125424b8f6b01422d5c6034015800e09941308718801303ac042400780221f740828147020a004400a8007000a01240138081001e02a40048012804f03cc04881f10e1e03bc2208af71da1002600a80810782009c195842b00120af40b04009802a001c00280810656009c08280490dde01040048cdc804f005400281d1007d005607e81d701fa14ac00880f3200a03f4148803a8023053404080110a0200541218495071e141440a80db01fa03c465682cf020a003c1968bdf0dba1a1425d85b70dce0be423a80be802b004c2808081020a141407e801512b6003c013878f0da61b6c7b1867500a60f041094027809a03f200ac0110a02141407e810501ae004c2dc8081029a0e3c06d80f1065a3cea008c081020a0054013807718ba004400985050a02033c00780fd06760f0460d4011814604140138f3d0a0201cc62e80110a0a11043004105891a00ac00c810505ea003a082c50b091a004c015800f08de006407e85850101040e002852b01f9040604e80ff8782020205ac3d501690326103808080a7179406440098012014a07ec00914d102c600480b0803b002400e40f98012192207bc0090235034e00480d2811b002404640f3801229ba078c009063903be0048ab081c300244d840df80122a2206ec0090ec1036e00486e481b300242c740d780122cd2067c0090fc9032e0048a4a8193002458f40c38012287205fc009153d02760048918812f002445240918012279203fc009133901b6004895e80cb00244d7405f80122a9202cc00914ed015e0048b2e808700245a6403f8012253a01dc009138500e60048a3c80670024466402d801224b2010c0091311006e0048904801f0024539400d87a2004a004c0090b42003c02d85a1001a1422007c00d0b42006c28440098042003c02b80088043) (ReplayFast.packedGroup 6 0xdc01085cb013e28da007c017000e0024006800b0fee2234007804f1116086c03a400f800222043778863198201d4011802e8013000400b8153001e002c004809f017221c2004c0450002054c004800e8023027c004c0630011003600b800d008a03b40068015050219b433b8032801b002c0008017146d002e005800d0b6a0044000800b007614ac00685b5041e004e237807480230004028894100220112006c00b0002001c51f400b83ae09c2004c47b032a007a000c007000200240a34001804200040308044800300c400e80010032172c00680b1077a004c015803c8003172c25283610032015c252800d005202c41ff8641001600940729077062e2dac15b8001004d00c62528360805703540b381ae802b074439640038006011401084e5002a00c4031802a80630d6420682e4802b005400b8a44802b00842da80310b3e0054518403b801e22fa018c4b90b6a01342cf810d1462039c029402b810a02446aa401182ae0c8c09480108007008429884e5005600640228a4900c60244001402b802e16d4015888b0b3e219a015c01714ce28ec25c804b01da0432000c0710001009e023800080430124000401d80560002001c08501250006003800300020152001c01b050a0d641ab840d004201ac013400180060004033801c8043006c142802106b1009e0008057015a01cc01340038036000a013c06f0559008600080af00e60192001c0430886000402b8361004a00ec00680b300b612fa000ce230036000400b82850086000c4be805f00da009a001c04300b20a1402a80bd06ad000600d80430002057c07183fb0041000600084430085000601880770036041436b8fa3000634ec0008d368007041436b80630146000c76d4077808600c4040828500b202f4383405380321002021c04300a600c403c807d1f4601dc776407980fe01e404c8d3880ff3b9c0508d4080fb029c0518d4080f7003c47b4071852e01c2000c001042d01ce00082ea800b080c002406d80021912033c45f00090196047800480bf0d0400240038002000a02dc0011f0101662d5800480af165c00240538b2a0012028c001142101262d78004808716c400240418002285a01fc001143100e6002803b0a0e23d44bc8049068100d600788f48063011473e8d3f0252048c83b8dfc805f03fc830402b80020aea007c001007228d401a8a1100560654007402b800a141c015886310d6022c101400f800a00e451a8507006a00bc51b86310002001401585691422003c00281d70062080a01cc001005e2844252819900b603ec22186291bc100d61a48001002e00bc508819501d232240eb80318122018c7b48280805f11f4018802f000900c60188a35000a00ac57185b510ba075c074852b0fc500c60dc800715c5003e7e390688003001400085af001d00b60258180801f0014283800f066e14143878054801f001400085af001e00b4018876d000a000400783f7058e0a14378403184ca0014282800f1f4600041fd802d0a0e020a007c00500620314068800e806300140008505005a038c1ab85af00a900b600284890592000404a86f080430d5c02a401f81da01a409a401d8112001200dc50500090066242800f0081005e2838004802b0024006800f800e0d82004c005090a04f2002c009000a003a004c015002e01b400e8a13001e14bc003805f003200c405f80090135005e0078019003a005c020800d00720b8400380150036007c032805700860234016805b01fe01ec5d08dc28037005c01c8051003614bc010809700fe016c052401b8b6a002400e800d0082184430b86550d9200fc00d8059013a0c9c03d80c50752039c1bb80bb02c5006e00485b50b8e18d400e80c9010e03dc00d8327018e00d2028c0670a5e16d401c80090c2e1b2401f80390012171c342861102e6014c3f182fd045a056c080403f8042025c054807e80730074018800e805301cc0284017802e003c00381210032007c2978021012e01fc2c480a900b61b2c34e8501005203ca00fc0070a5e019200bc00f08de032c1e5807d06ee2e8c00f400f801e049c00b400f8072003c01f80fd003a033c3de869b002e2aac004803b16f100e601f801d090a02dc01c403f808a00fc07e806302ad005e00380dd002d026e07f80c88073001c06e8009002f196407e4015800e099400a8017003203c401c8281003203f4335863d009a136a043c0090b6a032407b83aa80b302d404e4015802a037407e82b3028d005628080148073099400a850101b500561328509002a002401c80e7000e037400c80f300b200840e8808680b30214111800900b201fc07f84ab0d921b2c333869d1c5e09f202cc52f00121c5a01cc01d0a12006401c84490161014e0e880668073001c284801906c100a60428dd4804b02ac7bf401d8072026c003805301ba1bbc012826501820072012c0c300a61bbc01480070182037401c814700b2185c14c871d0049014e01c8029000e030402c80cd00a6035c069803e81af00642da80fd016e00dc007803b097611b463240d3803216d407e81db08f23cea014c03901a600a406b402581963fe401240d7866203f2069c039019b001c06e80090182033430786ab01b22d9406540cd800e037400480c101b2051c30780191ebe03f40eb82808183040c297803e810707940138bd9041a)) (q (ReplayFast.packedGroup 3 0x4402580151122075c2da8019000a049c02e401988f2055200ac01100960024076801500ea000c3c4894a802b03b4008846d005900460018a6480030004432400f800225ea006c00115f5002e0008b06801300040048003003601ec640837b03460602004c0030012006c48e40098006002400d88888013000401a8011003600fc001c00b0006005c020400380020024006800b000e005c00780150032000c51b8b4505122c9a001c0010442161c001801d146a067403085db0071007604f80010dde01a43648147025601d200cc001002a003c00b80090016244c01a82891201005600780170012003400588c70002) (ReplayFast.packedGroup 1 0x2e006c00180050002000c0028007001616d4006800903ae018c0ab800f00261a2a002c0070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27488 : (runProg 6 (evenMask 217) (s27488,get4 s27488 0) p27488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h38 h64 h68 h76 h80 h84 h88 h90 h93 h100 h102 h107 h111 h116 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u88 Z2911 88) 116) 120)
  have u118 := (R u120 (R u116 (R u88 Z2917 88) 116) 120)
  have u104 := (R u120 (R u116 (R u88 Z2923 88) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s27488 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4769 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z973 20),Z5490,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2185,(R Z6216 u104 104),Z2185,Z2185⟩,⟨Z3373,Z7139,Z3373,Z3373⟩⟩,⟨⟨Z290,(R Z4883 u76 76),Z290,Z290⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5596 u100 100),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2380 126),(R Z6542 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3616,(R (R (R Z7452 u28 28) u80 80) u119 119),Z3616,Z3616⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5023 u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u88 Z1634 88),Z5778,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z6769 u28 28) u68 68),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3862,Z7804,Z3862,Z3862⟩⟩,⟨⟨(R u7 Z713 7),(R Z5277 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1888,(R Z6002 u68 68),Z1888,Z1888⟩,⟨(R u57 Z3020 57),(R Z6922 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4374 u29 29) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4807 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R (R (R (R Z5523 u29 29) u93 93) u100 100) u107 107),Z1076,Z1076⟩,⟨Z2248,(R Z6299 u80 80),Z2248,Z2248⟩,⟨Z3433,Z7202,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z325 71),Z4931,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1376,Z5639,Z1376,Z1376⟩,⟨(R u111 (R Z2452 u107 107) 111),Z6603,(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,⟨Z3677,(R (R Z7526 u28 28) u104 104),Z3677,Z3677⟩⟩,⟨⟨Z550,Z5045,Z550,Z550⟩,⟨(R u65 Z1701 65),(R Z5801 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2769 u118 118) u119 119),(R (R Z6801 u68 68) u104 104),(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩,Z3884⟩,⟨⟨Z780,Z5299,Z780,Z780⟩,⟨(R u38 Z1937 38),(R Z6043 u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z3071,(R Z6972 u28 28),Z3071,Z3071⟩,(R (R Z4406 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4830 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1119,(R (R (R Z5551 u29 29) u93 93) u107 107),Z1119,Z1119⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6364 u28 28),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3475,(R Z7273 u104 104),Z3475,Z3475⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R (R Z4970 u29 29) u93 93) u107 107),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5685 u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2538 121),(R (R Z6688 u104 104) u119 119),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3738,(R (R Z7592 u28 28) u104 104),Z3738,Z3738⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z5225 u29 29) u93 93),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1764 u100 100) u102 102),Z5838,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u57 Z2938 57),(R (R Z6844 u28 28) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4012 u76 76)⟩,⟨⟨(R u65 Z849 65),(R (R Z5427 u29 29) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z2041 38),Z6104,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u62 Z3181 62),Z7047,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4500 u100 100)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4861 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u120 (R u88 Z1212 88) 120),(R (R Z5570 u29 29) u93 93),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨(R u111 Z2334 111),Z6428,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3530,(R (R Z7357 u28 28) u104 104),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z430 65),(R Z4994 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1588,(R Z5759 u107 107),Z1588,Z1588⟩,⟨(R u116 Z2602 116),(R Z6742 u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3801,(R Z7741 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R Z676 u30 30),(R Z5248 u100 100),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1822,(R Z5959 u68 68),Z1822,Z1822⟩,⟨(R u121 Z2954 121),Z6885,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4088 u107 107)⟩,⟨⟨Z909,Z5468,Z909,Z909⟩,⟨Z2151,Z6155,Z2151,Z2151⟩,⟨Z3317,(R Z7078 u80 80),Z3317,Z3317⟩,Z4658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4774 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,Z5497,Z1023,Z1023⟩,⟨Z2198,Z6240,Z2198,Z2198⟩,⟨Z3384,Z7152,Z3384,Z3384⟩⟩,⟨⟨(R Z297 u102 102),(R Z4889 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1358,Z5615,Z1358,Z1358⟩,⟨(R u126 Z2393 126),(R (R Z6550 u28 28) u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3642,(R (R Z7469 u80 80) u104 104),Z3642,Z3642⟩⟩,⟨⟨Z503,Z5029,Z503,Z503⟩,⟨Z1659,Z5784,Z1659,Z1659⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R Z6774 u68 68) u104 104),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3868⟩,⟨⟨(R u71 Z742 71),(R Z5283 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1919 u102 102),(R Z6008 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z3030 57),Z6928,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R (R Z4386 u29 29) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z4814 u29 29) u76 76) u93 93) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R (R Z5527 u29 29) u93 93) u100 100),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2252,(R (R Z6311 u28 28) u80 80),Z2252,Z2252⟩,⟨Z3443,(R Z7217 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z329 71),(R Z4954 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1386,(R Z5664 u100 100),Z1386,Z1386⟩,⟨Z2472,(R Z6626 u119 119),Z2472,Z2472⟩,⟨Z3708,Z7542,Z3708,Z3708⟩⟩,⟨⟨Z557,Z5052,Z557,Z557⟩,⟨(R u38 Z1718 38),(R Z5809 u107 107),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u62 Z2781 62),(R Z6810 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z3918 u29 29) u93 93)⟩,⟨⟨Z811,Z5306,Z811,Z811⟩,⟨(R u38 Z1948 38),Z6052,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6994 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4415 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4836 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z5555 u29 29) u93 93) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6380,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3508,(R Z7293 u80 80),Z3508,Z3508⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4974 u29 29) u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u126 Z1542 126),(R Z5694 u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2547 121),(R (R Z6716 u68 68) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3759,Z7605,Z3759,Z3759⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5229 u29 29) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1782,Z5845,Z1782,Z1782⟩,⟨(R u57 Z2942 57),(R Z6852 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4022 u76 76)⟩,⟨⟨(R u65 Z856 65),Z5439,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2089 57),Z6114,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),Z7055,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4589 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4866 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R (R Z5575 u29 29) u93 93),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z2348,(R Z6446 u119 119),Z2348,Z2348⟩,⟨Z3566,(R Z7407 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u26 Z452 26),(R Z4998 u100 100),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R Z1600 u93 93),Z5763,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2626,(R Z6748 u68 68),Z2626,Z2626⟩,⟨Z3823,(R Z7748 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z686,(R Z5252 u100 100),Z686,Z686⟩,⟨Z1829,(R Z5968 u68 68),Z1829,Z1829⟩,⟨(R u121 Z2958 121),Z6889,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4113⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5474 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2161 u58 58),Z6180,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3323,(R Z7090 u104 104),Z3323,Z3323⟩,(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4779 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1047 u29 29),(R (R Z5511 u29 29) u93 93),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z2212 u47 47),(R Z6256 u28 28),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3390,(R Z7163 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z316 7),(R Z4897 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1364 u28 28),(R Z5623 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u111 Z2435 111),(R (R Z6566 u28 28) u119 119),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3649,(R (R Z7479 u80 80) u104 104),Z3649,Z3649⟩⟩,⟨⟨Z519,Z5034,Z519,Z519⟩,⟨(R u1 Z1674 1),(R Z5790 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2732,(R (R Z6785 u68 68) u80 80),Z2732,Z2732⟩,Z3876⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z5287,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u38 Z1925 38),(R Z6015 u68 68),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u57 Z3034 57),(R Z6939 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4391 u29 29) u93 93)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4819 u29 29) u76 76) u93 93),Z35,Z35⟩,⟨(R u88 Z1104 88),(R (R (R Z5542 u29 29) u93 93) u107 107),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨Z2256,(R Z6328 u80 80),Z2256,Z2256⟩,⟨Z3451,Z7232,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z333 71),Z4959,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1390,(R Z5670 u100 100),Z1390,Z1390⟩,⟨(R Z2480 u64 64),(R Z6636 u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3715,(R Z7557 u104 104),Z3715,Z3715⟩⟩,⟨⟨(R Z569 u28 28),(R Z5210 u100 100),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u38 Z1729 38),Z5817,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2836,(R Z6814 u68 68),Z2836,Z2836⟩,(R Z3976 u76 76)⟩,⟨⟨(R u1 Z825 1),(R (R Z5418 u29 29) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1984 7),Z6068,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3120 u128 128),Z7012,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨Z88,(R (R Z4842 u76 76) u100 100),Z88,Z88⟩,⟨(R u7 Z1149 7),(R (R Z5560 u29 29) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2313,Z6404,Z2313,Z2313⟩,⟨Z3515,(R Z7301 u80 80),Z3515,Z3515⟩⟩,⟨⟨(R u1 Z402 1),(R Z4979 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1560,(R Z5703 u100 100),Z1560,Z1560⟩,⟨Z2560,(R Z6731 u68 68),Z2560,Z2560⟩,⟨Z3764,Z7614,Z3764,Z3764⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5234 u29 29) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1791,Z5858,Z1791,Z1791⟩,⟨(R u57 Z2946 57),(R Z6863 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4046 u76 76)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z5448 u100 100),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u121 Z2115 121),(R Z6130 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3209 126),(R Z7063 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4870 u76 76) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5580 u29 29) u93 93),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u62 Z2358 62),Z6460,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3572,(R Z7419 u80 80),Z3572,Z3572⟩⟩,⟨⟨Z462,Z5013,Z462,Z462⟩,⟨Z1604,Z5768,Z1604,Z1604⟩,⟨(R Z2635 u52 52),(R (R Z6754 u28 28) u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3833,(R Z7755 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R Z699 u80 80),(R Z5257 u100 100),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1839 u52 52),(R Z5976 u68 68),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2962 121),Z6894,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4232⟩,⟨⟨(R u20 Z926 20),(R Z5479 u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2167,(R Z6194 u28 28),Z2167,Z2167⟩,⟨Z3337,Z7101,Z3337,Z3337⟩,(R Z4741 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4801 u76 76) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1070 u93 93),(R (R Z5516 u29 29) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2244,Z6272,Z2244,Z2244⟩,⟨Z3422,(R (R Z7192 u28 28) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z320 71),Z4927,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1370,Z5627,Z1370,Z1370⟩,⟨(R u111 (R Z2448 u107 107) 111),Z6580,(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,⟨Z3656,(R Z7522 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5040,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u65 Z1694 65),(R Z5795 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2744,(R (R Z6789 u68 68) u80 80),Z2744,Z2744⟩,Z3880⟩,⟨⟨Z774,Z5293,Z774,Z774⟩,⟨(R u38 Z1930 38),Z6031,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u121 Z3055 121),(R Z6949 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4402 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4824 u29 29) u76 76) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1110,(R (R Z5546 u29 29) u93 93),Z1110,Z1110⟩,⟨Z2260,Z6352,Z2260,Z2260⟩,⟨Z3470,(R Z7253 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z338 7),Z4964,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1427,(R (R Z5674 u100 100) u107 107),Z1427,Z1427⟩,⟨(R u57 Z2509 57),(R Z6652 u119 119),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3724,(R Z7588 u28 28),Z3724,Z3724⟩⟩,⟨⟨Z606,Z5216,Z606,Z606⟩,⟨(R (R Z1760 u100 100) u102 102),Z5824,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2842,(R (R Z6840 u28 28) u68 68),Z2842,Z2842⟩,(R (R (R Z3995 u29 29) u76 76) u93 93)⟩,⟨⟨(R u65 Z840 65),(R (R Z5423 u29 29) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1996 7),Z6080,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7037,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4847 u76 76) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5565 u29 29) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2320,Z6416,Z2320,Z2320⟩,⟨Z3522,Z7316,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z422 65),Z4987,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1577 u29 29),(R Z5754 u107 107),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R Z2585 u58 58),(R Z6735 u68 68),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3780,Z7674,Z3780,Z3780⟩⟩,⟨⟨Z657,Z5241,Z657,Z657⟩,⟨(R (R Z1816 u100 100) u107 107),Z5871,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u121 Z2950 121),(R Z6870 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4068 u29 29) u93 93)⟩,⟨⟨(R u26 Z881 26),(R Z5464 u107 107),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u121 Z2128 121),Z6144,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7072 u28 28) u80 80),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩,Z4624⟩⟩,⟨⟨⟨Z247,(R (R Z4875 u76 76) u107 107),Z247,Z247⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5588 u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6492 u119 119),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3612,(R (R Z7446 u28 28) u80 80),Z3612,Z3612⟩⟩,⟨⟨(R Z488 u76 76),Z5017,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5773,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2647 116),(R (R Z6759 u68 68) u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3858,(R Z7798 u104 104),Z3858,Z3858⟩⟩,⟨⟨(R Z704 u80 80),Z5271,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u38 Z1873 38),(R (R Z5992 u28 28) u68 68),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6900 u119 119),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4322 u100 100)⟩,⟨⟨(R Z966 u84 84),Z5484,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2175,Z6206,Z2175,Z2175⟩,⟨Z3353,(R Z7130 u28 28),Z3353,Z3353⟩,(R Z4746 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4770 u29 29) u76 76) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),Z5492,(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨Z2186,Z6220,Z2186,Z2186⟩,⟨Z3375,Z7145,Z3375,Z3375⟩⟩,⟨⟨Z294,(R Z4884 u76 76),Z294,Z294⟩,⟨Z1341,(R Z5608 u107 107),Z1341,Z1341⟩,⟨(R u126 Z2384 126),(R Z6543 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3618,(R Z7455 u80 80),Z3618,Z3618⟩⟩,⟨⟨Z493,(R Z5024 u107 107),Z493,Z493⟩,⟨(R u88 Z1637 88),Z5779,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u116 Z2694 116),(R Z6770 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3863,(R Z7808 u104 104),Z3863,Z3863⟩⟩,⟨⟨(R u7 Z716 7),(R Z5279 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1897,(R Z6003 u68 68),Z1897,Z1897⟩,⟨(R u57 Z3021 57),Z6925,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4375 u29 29) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4808 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,(R (R (R Z5524 u29 29) u93 93) u100 100),Z1082,Z1082⟩,⟨Z2249,(R Z6300 u80 80),Z2249,Z2249⟩,⟨Z3437,(R Z7205 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z326 71),Z4933,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1379,Z5649,Z1379,Z1379⟩,⟨(R u111 (R Z2453 u107 107) 111),Z6604,(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,⟨Z3689,(R Z7527 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z551,Z5046,Z551,Z551⟩,⟨(R u65 Z1703 65),(R Z5802 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2771 u119 119),(R Z6802 u68 68),(R Z2771 u119 119),(R Z2771 u119 119)⟩,Z3885⟩,⟨⟨Z782,Z5301,Z782,Z782⟩,⟨(R u38 Z1939 38),(R Z6044 u80 80),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6976,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R (R Z4407 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4831 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1127 u118 118),(R (R (R Z5552 u29 29) u93 93) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6368,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3501,(R Z7278 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z387,(R (R Z4971 u29 29) u93 93),Z387,Z387⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5687 u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u121 Z2541 121),(R Z6713 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3741,(R Z7593 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z626,(R (R (R Z5226 u29 29) u93 93) u107 107),Z626,Z626⟩,⟨Z1765,Z5841,Z1765,Z1765⟩,⟨(R u57 Z2939 57),(R Z6849 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u65 Z851 65),(R (R Z5429 u29 29) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2055 u56 56),Z6108,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 Z3182 62),(R Z7048 u104 104),(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4862 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u120 (R u88 Z1217 88) 120),(R (R Z5571 u29 29) u93 93),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨(R u111 Z2336 111),(R Z6430 u104 104),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3531,(R Z7358 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z431 65),(R Z4995 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1589,(R Z5760 u107 107),Z1589,Z1589⟩,⟨(R Z2611 u118 118),(R (R Z6743 u68 68) u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3803,(R Z7742 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z5249 u100 100) u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1823,(R Z5960 u68 68),Z1823,Z1823⟩,⟨(R u121 Z2955 121),(R Z6886 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4091⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5469,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2157 u58 58),(R Z6168 u119 119),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3319,(R Z7085 u28 28),Z3319,Z3319⟩,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4775 u76 76) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1027,Z5498,Z1027,Z1027⟩,⟨Z2204,Z6244,Z2204,Z2204⟩,⟨Z3385,(R Z7153 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z298 u102 102),(R Z4890 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1360,(R Z5617 u107 107),Z1360,Z1360⟩,⟨(R u111 Z2429 111),(R (R Z6552 u28 28) u104 104),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3644,(R Z7470 u80 80),Z3644,Z3644⟩⟩,⟨⟨Z506,Z5030,Z506,Z506⟩,⟨(R u1 Z1663 1),Z5785,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2719,(R Z6775 u68 68),Z2719,Z2719⟩,Z3873⟩,⟨⟨(R u71 Z745 71),(R Z5284 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1920 u102 102),(R (R Z6010 u68 68) u104 104),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z3031 57),(R Z6932 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R (R Z4387 u29 29) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4816 u29 29) u76 76) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5528 u29 29) u93 93) u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2253,(R (R Z6312 u28 28) u80 80),Z2253,Z2253⟩,⟨Z3445,Z7221,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z330 71),Z4956,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1387,(R Z5665 u100 100),Z1387,Z1387⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6628 u119 119),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3710,(R Z7547 u104 104),Z3710,Z3710⟩⟩,⟨⟨Z559,Z5053,Z559,Z559⟩,⟨(R u38 Z1723 38),(R Z5810 u107 107),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6811 u68 68),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u1 Z814 1),Z5308,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u38 Z1950 38),Z6056,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u116 Z3105 116),(R Z6995 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R (R Z4416 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4839 u76 76) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),(R (R (R Z5557 u29 29) u93 93) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6382 u104 104),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3509,(R Z7294 u80 80),Z3509,Z3509⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4975 u29 29) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u126 Z1546 126),(R Z5696 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2548 121),(R (R Z6721 u28 28) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3760,(R Z7607 u104 104),Z3760,Z3760⟩⟩,⟨⟨Z647,(R (R Z5230 u29 29) u93 93),Z647,Z647⟩,⟨Z1787,Z5849,Z1787,Z1787⟩,⟨(R u57 Z2943 57),(R Z6856 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4026 u76 76)⟩,⟨⟨Z859,(R Z5444 u100 100),Z859,Z859⟩,⟨(R u57 Z2095 57),Z6116,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3199 126),(R Z7058 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4867 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z5576 u29 29) u93 93),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u62 Z2351 62),(R Z6448 u119 119),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3568,(R (R Z7413 u28 28) u80 80),Z3568,Z3568⟩⟩,⟨⟨Z453,(R Z5000 u100 100),Z453,Z453⟩,⟨(R Z1601 u93 93),Z5764,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2630,(R (R Z6749 u68 68) u80 80),Z2630,Z2630⟩,⟨Z3824,(R (R Z7749 u28 28) u104 104),Z3824,Z3824⟩⟩,⟨⟨Z687,(R Z5253 u100 100),Z687,Z687⟩,⟨Z1831,(R (R Z5970 u68 68) u80 80),Z1831,Z1831⟩,⟨(R u121 Z2959 121),(R Z6891 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4199 u29 29) u93 93)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5475 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2162 u58 58),Z6182,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3326,Z7091,Z3326,Z3326⟩,(R Z4736 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4782 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1049 u29 29),(R (R (R Z5512 u29 29) u93 93) u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2214 u47 47),Z6260,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3413,(R (R Z7166 u104 104) u119 119),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z317 7),(R Z4903 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1365 u28 28),(R Z5624 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u111 Z2437 111),(R (R Z6568 u28 28) u119 119),(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3651,(R Z7491 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R Z540 u76 76),Z5036,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1675 1),(R Z5791 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2735,(R (R Z6786 u68 68) u80 80),Z2735,Z2735⟩,Z3877⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z5288,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u38 Z1927 38),(R Z6016 u68 68),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u121 Z3045 121),(R Z6940 u80 80),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4392 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4820 u29 29) u76 76) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1105 88),(R (R Z5543 u29 29) u93 93),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2257,(R (R Z6332 u80 80) u104 104),Z2257,Z2257⟩,⟨Z3454,(R Z7250 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z334,Z4960,Z334,Z334⟩,⟨Z1391,(R Z5671 u100 100),Z1391,Z1391⟩,⟨(R u111 Z2481 111),Z6638,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3716,(R Z7563 u119 119),Z3716,Z3716⟩⟩,⟨⟨(R Z570 u28 28),(R Z5213 u107 107),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1746,Z5819,Z1746,Z1746⟩,⟨Z2837,(R Z6823 u68 68),Z2837,Z2837⟩,(R Z3983 u76 76)⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5419 u29 29) u93 93) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1987 7),Z6070,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3124,Z7016,Z3124,Z3124⟩,Z4440⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4843 u76 76) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R Z5561 u29 29) u93 93),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R Z2316 u47 47),(R Z6410 u28 28),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3517,(R (R Z7302 u80 80) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z415 65),Z4981,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1562,(R Z5704 u100 100),Z1562,Z1562⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6732 u68 68),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3775,(R Z7623 u104 104),Z3775,Z3775⟩⟩,⟨⟨Z652,(R Z5235 u100 100),Z652,Z652⟩,⟨(R (R Z1813 u100 100) u107 107),Z5859,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z2947 57),(R (R Z6864 u68 68) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4055⟩,⟨⟨(R u20 Z877 20),(R Z5449 u100 100),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u121 Z2117 121),(R Z6132 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z7064,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,(R Z4608 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4871 u76 76) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5582 u29 29) u93 93),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u62 Z2360 62),Z6468,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3609,(R Z7428 u80 80),Z3609,Z3609⟩⟩,⟨⟨Z473,Z5014,Z473,Z473⟩,⟨(R Z1605 u93 93),Z5769,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2637 u52 52),(R Z6756 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3835,(R (R Z7758 u28 28) u119 119),Z3835,Z3835⟩⟩,⟨⟨(R Z700 u80 80),(R Z5268 u107 107),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1842 u52 52),(R Z5980 u68 68),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2963 121),Z6895,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4240⟩,⟨⟨Z943,(R Z5480 u107 107),Z943,Z943⟩,⟨Z2169,(R Z6196 u28 28),Z2169,Z2169⟩,⟨Z3341,(R Z7102 u104 104),Z3341,Z3341⟩,(R (R Z4742 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4803 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1073 u93 93),(R (R Z5517 u29 29) u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2245,(R Z6276 u104 104),Z2245,Z2245⟩,⟨Z3424,(R Z7195 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z321 71),(R Z4928 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1372,Z5632,Z1372,Z1372⟩,⟨(R u111 (R Z2449 u107 107) 111),(R Z6584 u104 104),(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,⟨Z3658,(R Z7523 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R Z545 u107 107),Z5041,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1695 65),(R Z5796 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2764,(R Z6793 u68 68),Z2764,Z2764⟩,Z3881⟩,⟨⟨Z775,Z5294,Z775,Z775⟩,⟨(R u38 Z1931 38),Z6032,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z3057 121),(R Z6961 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4403 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4825 u29 29) u76 76) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1113 88),(R (R Z5547 u29 29) u93 93),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z2261,Z6356,Z2261,Z2261⟩,⟨Z3471,Z7259,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4966 u29 29) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5676 u100 100) u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2512 57),(R Z6656 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3733,(R Z7589 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R Z620 u29 29),Z5218,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5826,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2848 u56 56),(R (R Z6841 u28 28) u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R (R Z3996 u29 29) u76 76) u93 93)⟩,⟨⟨(R u65 Z843 65),(R (R Z5424 u29 29) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2016 71),(R Z6082 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7038 u80 80),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4848 u76 76) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5566 u29 29) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2321 u47 47),Z6418,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3524,(R Z7322 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z424 65),Z4989,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1578,(R Z5755 u107 107),Z1578,Z1578⟩,⟨(R (R Z2586 u52 52) u58 58),(R (R Z6738 u28 28) u68 68),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3782,(R Z7734 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z663,Z5242,Z663,Z663⟩,⟨(R Z1817 u107 107),Z5939,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2951 121),(R (R Z6874 u68 68) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4073 u100 100)⟩,⟨⟨(R u26 Z882 26),Z5465,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z2131 u107 107),Z6148,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7075 u80 80),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩,Z4628⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z4876 u76 76),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5589 u100 100) u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2367 62),(R Z6534 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3613,(R (R Z7447 u28 28) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5019,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5774,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2648 116),(R Z6760 u68 68),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3859,Z7799,Z3859,Z3859⟩⟩,⟨⟨Z705,Z5272,Z705,Z705⟩,⟨(R u38 Z1874 38),(R Z5996 u68 68),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6907 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4346⟩,⟨⟨(R Z967 u84 84),Z5486,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2177,Z6208,Z2177,Z2177⟩,⟨Z3355,(R Z7131 u28 28),Z3355,Z3355⟩,(R Z4747 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4771 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5494,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z2187,(R Z6232 u119 119),Z2187,Z2187⟩,⟨Z3378,Z7146,Z3378,Z3378⟩⟩,⟨⟨(R Z295 u102 102),(R Z4885 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1353,Z5611,Z1353,Z1353⟩,⟨(R u126 Z2386 126),(R Z6544 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3619,(R Z7461 u80 80),Z3619,Z3619⟩⟩,⟨⟨Z497,(R Z5027 u107 107),Z497,Z497⟩,⟨(R u88 Z1643 88),Z5781,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6772 u68 68),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3864,(R Z7823 u104 104),Z3864,Z3864⟩⟩,⟨⟨(R u7 Z719 7),(R Z5280 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1911,(R Z6004 u68 68),Z1911,Z1911⟩,⟨(R u57 Z3022 57),Z6926,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4376 u29 29) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4809 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,(R (R (R Z5525 u29 29) u93 93) u100 100),Z1095,Z1095⟩,⟨Z2250,(R Z6304 u80 80),Z2250,Z2250⟩,⟨Z3439,(R Z7210 u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z327 71),Z4935,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1381,Z5652,Z1381,Z1381⟩,⟨Z2454,(R Z6610 u104 104),Z2454,Z2454⟩,⟨Z3691,(R (R Z7530 u28 28) u119 119),Z3691,Z3691⟩⟩,⟨⟨Z553,Z5047,Z553,Z553⟩,⟨(R u65 Z1704 65),(R Z5805 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2777 62),(R Z6806 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3886⟩,⟨⟨Z783,Z5302,Z783,Z783⟩,⟨(R u38 Z1940 38),Z6046,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6992 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4408 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4832 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,(R (R (R Z5553 u29 29) u93 93) u107 107),Z1129,Z1129⟩,⟨(R (R Z2291 u76 76) u107 107),Z6370,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3503,(R Z7282 u119 119),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4972 u29 29) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5691 u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2542 121),(R Z6714 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3756,(R (R Z7596 u28 28) u119 119),Z3756,Z3756⟩⟩,⟨⟨Z629,(R (R Z5227 u29 29) u93 93),Z629,Z629⟩,⟨Z1770,Z5842,Z1770,Z1770⟩,⟨(R u57 Z2940 57),(R Z6850 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4017 u76 76)⟩,⟨⟨(R u65 Z853 65),(R (R Z5430 u29 29) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2083,(R Z6110 u80 80),Z2083,Z2083⟩,⟨(R u62 Z3191 62),Z7049,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4510 u100 100)⟩⟩,⟨⟨⟨Z163,(R Z4863 u76 76),Z163,Z163⟩,⟨(R u120 (R u88 Z1223 88) 120),(R (R Z5572 u29 29) u93 93),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2339,(R Z6432 u104 104),Z2339,Z2339⟩,⟨Z3563,Z7379,Z3563,Z3563⟩⟩,⟨⟨Z436,(R Z4996 u100 100),Z436,Z436⟩,⟨Z1597,Z5761,Z1597,Z1597⟩,⟨Z2613,(R Z6744 u68 68),Z2613,Z2613⟩,⟨Z3806,(R (R Z7743 u28 28) u104 104),Z3806,Z3806⟩⟩,⟨⟨(R Z678 u30 30),(R Z5250 u100 100),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1825,(R Z5962 u68 68),Z1825,Z1825⟩,⟨(R u121 Z2956 121),Z6887,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4094⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5471,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2159 u58 58),Z6172,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3320,Z7087,Z3320,Z3320⟩,Z4668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4776 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1044 u29 29),Z5502,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2209,Z6248,Z2209,Z2209⟩,⟨Z3386,(R Z7158 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z314 7),(R Z4893 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1361,(R Z5618 u107 107),Z1361,Z1361⟩,⟨(R u111 Z2430 111),(R Z6554 u28 28),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3645,(R (R Z7474 u80 80) u104 104),Z3645,Z3645⟩⟩,⟨⟨Z514,Z5031,Z514,Z514⟩,⟨(R u1 Z1668 1),Z5788,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2723,(R (R Z6780 u68 68) u80 80),Z2723,Z2723⟩,Z3874⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z5285,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R Z1921 u102 102),(R (R Z6012 u68 68) u104 104),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z3032 57),(R Z6933 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4388 u29 29) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z4817 u29 29) u76 76) u93 93) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R (R Z5530 u29 29) u93 93) u100 100),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2254,(R Z6316 u80 80),Z2254,Z2254⟩,⟨Z3446,(R Z7222 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z331 71),(R Z4957 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1388,(R Z5667 u100 100),Z1388,Z1388⟩,⟨(R (R Z2477 u47 47) u64 64),Z6632,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3712,Z7548,Z3712,Z3712⟩⟩,⟨⟨Z561,Z5056,Z561,Z561⟩,⟨(R u38 Z1724 38),(R Z5812 u107 107),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u62 Z2790 62),(R Z6812 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u1 Z817 1),Z5309,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1977,(R Z6062 u28 28),Z1977,Z1977⟩,⟨(R u116 Z3106 116),(R (R Z6996 u28 28) u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R (R Z4419 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5558 u29 29) u93 93) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2295,Z6386,Z2295,Z2295⟩,⟨Z3510,(R (R Z7297 u28 28) u80 80),Z3510,Z3510⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4977 u29 29) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5697 u100 100),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u121 Z2550 121),(R Z6724 u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3762,Z7608,Z3762,Z3762⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z5231 u29 29) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1788,Z5852,Z1788,Z1788⟩,⟨(R u57 Z2944 57),(R (R Z6858 u68 68) u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4030 u76 76)⟩,⟨⟨Z864,(R (R Z5445 u100 100) u107 107),Z864,Z864⟩,⟨(R u57 Z2097 57),Z6120,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3205 126),Z7061,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4868 u76 76) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1235,(R (R Z5577 u29 29) u93 93),Z1235,Z1235⟩,⟨(R u62 Z2354 62),(R Z6454 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3569,(R Z7416 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R u26 Z456 26),(R Z5001 u100 100),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1602 u93 93),Z5766,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2632,(R Z6750 u68 68),Z2632,Z2632⟩,⟨Z3825,(R Z7750 u28 28),Z3825,Z3825⟩⟩,⟨⟨Z695,(R Z5254 u100 100),Z695,Z695⟩,⟨Z1833,(R (R Z5972 u68 68) u80 80),Z1833,Z1833⟩,⟨(R u121 Z2960 121),Z6892,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4200 u29 29) u93 93)⟩,⟨⟨Z917,(R Z5476 u107 107),Z917,Z917⟩,⟨Z2164,Z6184,Z2164,Z2164⟩,⟨Z3328,(R Z7097 u28 28),Z3328,Z3328⟩,(R (R (R Z4737 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4783 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1053,(R (R Z5513 u29 29) u93 93),Z1053,Z1053⟩,⟨Z2242,Z6264,Z2242,Z2242⟩,⟨Z3415,(R Z7178 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z318 71),Z4922,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1368,Z5625,Z1368,Z1368⟩,⟨(R u111 Z2441 111),Z6572,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3653,Z7497,Z3653,Z3653⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5037,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1689 65),(R Z5792 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2738,(R (R Z6787 u68 68) u80 80),Z2738,Z2738⟩,Z3878⟩,⟨⟨Z770,Z5290,Z770,Z770⟩,⟨(R u38 Z1928 38),(R (R Z6028 u68 68) u119 119),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u121 Z3046 121),(R (R Z6941 u80 80) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4399 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4821 u29 29) u76 76) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1107,(R (R Z5544 u29 29) u93 93),Z1107,Z1107⟩,⟨Z2258,(R Z6336 u80 80),Z2258,Z2258⟩,⟨Z3458,(R Z7251 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z335 7),Z4961,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1392,(R (R Z5672 u100 100) u107 107),Z1392,Z1392⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6639,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3719,(R Z7568 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R Z572 u28 28),Z5214,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1758,Z5821,Z1758,Z1758⟩,⟨Z2838,(R Z6825 u68 68),Z2838,Z2838⟩,(R (R (R Z3993 u29 29) u76 76) u93 93)⟩,⟨⟨(R u1 Z828 1),(R (R Z5421 u29 29) u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1990 7),Z6072,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7018,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4450⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4844 u76 76) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R Z5562 u29 29) u93 93),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R Z2318 u47 47),(R Z6411 u28 28),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3519,(R Z7303 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z418 65),Z4985,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1563,(R Z5707 u100 100),Z1563,Z1563⟩,⟨(R (R Z2582 u52 52) u58 58),(R (R Z6733 u68 68) u80 80),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3776,(R Z7645 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z653,(R Z5238 u107 107),Z653,Z653⟩,⟨(R Z1814 u100 100),Z5865,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6865 u68 68),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,Z4064⟩,⟨⟨(R u26 (R u20 Z878 20) 26),(R Z5452 u100 100),(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨(R u121 Z2119 121),Z6136,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3211,(R Z7068 u80 80),Z3211,Z3211⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4872 u76 76) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5583 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6472,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3610,(R (R Z7444 u28 28) u80 80),Z3610,Z3610⟩⟩,⟨⟨Z484,Z5015,Z484,Z484⟩,⟨Z1606,Z5770,Z1606,Z1606⟩,⟨(R u116 Z2642 116),(R Z6757 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3840,(R (R Z7759 u28 28) u104 104),Z3840,Z3840⟩⟩,⟨⟨(R Z701 u80 80),Z5269,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1844 u52 52),(R Z5984 u68 68),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2964 121),(R Z6896 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4315 u29 29) u93 93)⟩,⟨⟨Z958,Z5481,Z958,Z958⟩,⟨Z2171,Z6200,Z2171,Z2171⟩,⟨Z3351,Z7112,Z3351,Z3351⟩,(R Z4743 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4804 u76 76) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1074 u93 93),(R (R Z5519 u29 29) u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2246,(R Z6292 u119 119),Z2246,Z2246⟩,⟨Z3425,(R Z7196 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z322 71),Z4929,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1373,Z5634,Z1373,Z1373⟩,⟨(R u111 (R Z2450 u107 107) 111),(R Z6600 u119 119),(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,⟨Z3663,(R Z7524 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z547,Z5042,Z547,Z547⟩,⟨(R u65 Z1698 65),(R Z5798 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2766 u118 118) u119 119),(R (R Z6796 u28 28) u68 68),(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩,Z3882⟩,⟨⟨Z777,Z5296,Z777,Z777⟩,⟨(R u38 Z1933 38),Z6036,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u121 Z3059 121),Z6965,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4404 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4828 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1114 88),(R (R Z5549 u29 29) u93 93),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2262,(R Z6362 u28 28),Z2262,Z2262⟩,⟨Z3472,Z7265,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4967 u29 29) u93 93) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5678 u100 100) u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2518 57),(R Z6672 u119 119),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3735,(R Z7590 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z621,Z5221,Z621,Z621⟩,⟨(R Z1762 u100 100),Z5833,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2849 u56 56),(R (R Z6842 u28 28) u68 68),(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u65 Z845 65),(R (R Z5425 u29 29) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z6084 u104 104),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7043 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4859 u76 76) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5567 u29 29) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u111 Z2323 111),Z6424,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3525,(R Z7353 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z427 65),(R Z4992 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1579 u29 29),(R Z5756 u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u116 Z2589 116),(R Z6740 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3783,(R (R Z7736 u28 28) u104 104),Z3783,Z3783⟩⟩,⟨⟨Z667,Z5243,Z667,Z667⟩,⟨Z1819,(R Z5954 u68 68),Z1819,Z1819⟩,⟨(R u121 Z2952 121),(R (R Z6880 u68 68) u119 119),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4076 u100 100)⟩,⟨⟨(R u26 Z884 26),Z5466,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z2136,(R Z6150 u104 104),Z2136,Z2136⟩,⟨(R u111 Z3256 111),(R Z7076 u80 80),(R u111 Z3256 111),(R u111 Z3256 111)⟩,Z4650⟩⟩,⟨⟨⟨Z268,(R Z4877 u76 76),Z268,Z268⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5591 u100 100),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z6536 u28 28),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3614,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5020,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5775,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2649 116),(R (R Z6764 u68 68) u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3860,(R Z7802 u119 119),Z3860,Z3860⟩⟩,⟨⟨(R u7 Z707 7),Z5273,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u38 Z1876 38),(R Z5998 u68 68),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z3018,Z6918,Z3018,Z3018⟩,Z4350⟩,⟨⟨(R Z968 u84 84),Z5488,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2180,Z6212,Z2180,Z2180⟩,⟨Z3359,(R (R Z7132 u28 28) u104 104),Z3359,Z3359⟩,(R Z4749 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4772 u76 76) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),Z5495,(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨Z2188,(R Z6236 u80 80),Z2188,Z2188⟩,⟨Z3382,(R Z7147 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z296 u102 102),(R Z4887 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1355,Z5613,Z1355,Z1355⟩,⟨(R u126 Z2390 126),(R Z6548 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3620,(R (R Z7463 u80 80) u104 104),Z3620,Z3620⟩⟩,⟨⟨Z500,(R Z5028 u107 107),Z500,Z500⟩,⟨(R (R Z1655 u80 80) u128 128),Z5782,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6773 u68 68),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3866⟩,⟨⟨(R u7 Z722 7),(R Z5281 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1914,(R Z6006 u68 68),Z1914,Z1914⟩,⟨(R u57 Z3029 57),(R Z6927 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4383 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4813 u29 29) u76 76) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R (R Z5526 u29 29) u93 93) u100 100),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2251,(R (R Z6310 u28 28) u80 80),Z2251,Z2251⟩,⟨Z3441,Z7211,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4952 u29 29) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1384,(R (R Z5663 u100 100) u107 107),Z1384,Z1384⟩,⟨Z2467,Z6614,Z2467,Z2467⟩,⟨Z3696,Z7535,Z3696,Z3696⟩⟩,⟨⟨Z555,Z5050,Z555,Z555⟩,⟨Z1712,(R Z5806 u107 107),Z1712,Z1712⟩,⟨(R u62 (R u38 Z2780 38) 62),(R (R Z6808 u28 28) u68 68),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,(R Z3895 u76 76)⟩,⟨⟨Z784,Z5303,Z784,Z784⟩,⟨(R u38 Z1945 38),Z6048,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6993 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R Z4414 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4834 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5554 u29 29) u93 93) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6376,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3505,(R Z7283 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4973 u29 29) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1541 126),(R Z5692 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2544 121),(R Z6715 u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3758,Z7601,Z3758,Z3758⟩⟩,⟨⟨Z632,(R (R Z5228 u29 29) u93 93),Z632,Z632⟩,⟨Z1773,Z5843,Z1773,Z1773⟩,⟨(R u57 Z2941 57),(R (R Z6851 u68 68) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4019 u76 76)⟩,⟨⟨(R u65 Z854 65),Z5435,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2086 57),(R Z6112 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7054,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,Z4560⟩⟩,⟨⟨⟨Z194,(R Z4864 u76 76),Z194,Z194⟩,⟨(R u120 (R u88 Z1224 88) 120),(R (R Z5573 u29 29) u93 93),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z2346,Z6435,Z2346,Z2346⟩,⟨Z3564,(R Z7404 u80 80),Z3564,Z3564⟩⟩,⟨⟨Z440,(R Z4997 u100 100),Z440,Z440⟩,⟨Z1598,Z5762,Z1598,Z1598⟩,⟨Z2625,(R (R Z6747 u68 68) u119 119),Z2625,Z2625⟩,⟨Z3818,(R Z7744 u28 28),Z3818,Z3818⟩⟩,⟨⟨Z684,(R Z5251 u100 100),Z684,Z684⟩,⟨Z1827,(R Z5964 u68 68),Z1827,Z1827⟩,⟨(R u121 Z2957 121),Z6888,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4108⟩,⟨⟨(R Z913 u84 84),(R Z5473 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2160 u58 58),(R Z6176 u80 80),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3321,Z7088,Z3321,Z3321⟩,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4778 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1046,(R (R (R Z5509 u29 29) u93 93) u100 100),Z1046,Z1046⟩,⟨(R Z2210 u47 47),(R Z6254 u28 28),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3388,(R Z7162 u119 119),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z315 7),(R Z4894 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1363 u28 28),(R Z5619 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u111 Z2431 111),(R Z6555 u28 28),(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3647,(R (R Z7478 u80 80) u119 119),Z3647,Z3647⟩⟩,⟨⟨Z515,Z5032,Z515,Z515⟩,⟨(R u1 Z1672 1),(R Z5789 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2729,(R (R (R Z6783 u28 28) u68 68) u80 80),Z2729,Z2729⟩,Z3875⟩,⟨⟨(R u71 Z748 71),Z5286,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1923,(R Z6014 u68 68),Z1923,Z1923⟩,⟨(R u57 Z3033 57),(R (R Z6936 u28 28) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4390 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4818 u29 29) u76 76) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1103 88),(R (R (R Z5531 u29 29) u93 93) u100 100),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2255,(R Z6324 u80 80),Z2255,Z2255⟩,⟨Z3447,Z7223,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z332 71),Z4958,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1389,(R Z5668 u100 100),Z1389,Z1389⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6634 u104 104),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3713,Z7553,Z3713,Z3713⟩⟩,⟨⟨Z564,(R (R Z5208 u29 29) u93 93),Z564,Z564⟩,⟨Z1726,(R Z5816 u107 107),Z1726,Z1726⟩,⟨(R u62 (R u38 Z2792 38) 62),(R (R Z6813 u68 68) u104 104),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,(R Z3975 u76 76)⟩,⟨⟨(R u1 Z823 1),Z5312,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1981 7),(R Z6064 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z3117 116),(R Z6997 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4841 u76 76) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),(R (R Z5559 u29 29) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2304,(R Z6400 u119 119),Z2304,Z2304⟩,⟨Z3512,(R Z7300 u80 80),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4978 u29 29) u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1553,(R Z5700 u100 100),Z1553,Z1553⟩,⟨Z2556,(R Z6727 u68 68),Z2556,Z2556⟩,⟨Z3763,(R Z7613 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5233 u29 29) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1790,Z5856,Z1790,Z1790⟩,⟨(R u57 Z2945 57),(R Z6859 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4042 u76 76)⟩,⟨⟨(R u26 Z873 26),(R Z5447 u100 100),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u57 Z2099 57),Z6124,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3206 126),Z7062,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4869 u76 76) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5579 u29 29) u93 93),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6456 u28 28),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3570,(R Z7417 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u26 Z459 26),(R Z5012 u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1603 u93 93),Z5767,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2634 u52 52),(R Z6751 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3830,(R (R Z7754 u28 28) u104 104),Z3830,Z3830⟩⟩,⟨⟨Z696,(R Z5256 u100 100),Z696,Z696⟩,⟨Z1836,(R Z5974 u68 68),Z1836,Z1836⟩,⟨(R u121 Z2961 121),Z6893,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4219 u107 107)⟩,⟨⟨(R u20 Z922 20),(R Z5477 u107 107),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2166,Z6188,Z2166,Z2166⟩,⟨Z3333,Z7100,Z3333,Z3333⟩,(R (R Z4739 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4799 u29 29) u76 76) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1056,(R (R Z5515 u29 29) u93 93),Z1056,Z1056⟩,⟨Z2243,Z6268,Z2243,Z2243⟩,⟨Z3417,Z7182,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z319 71),(R Z4925 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1369,Z5626,Z1369,Z1369⟩,⟨(R u111 Z2443 111),Z6576,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3654,Z7508,Z3654,Z3654⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5038,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u65 Z1692 65),(R Z5794 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2740,(R (R (R Z6788 u68 68) u80 80) u104 104),Z2740,Z2740⟩,Z3879⟩,⟨⟨Z771,Z5292,Z771,Z771⟩,⟨(R u38 Z1929 38),Z6030,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u121 Z3048 121),(R Z6942 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4400 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4822 u29 29) u76 76) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R (R Z5545 u29 29) u93 93),Z1108,Z1108⟩,⟨Z2259,(R (R Z6348 u80 80) u119 119),Z2259,Z2259⟩,⟨Z3469,(R (R Z7252 u28 28) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z336 7),Z4962,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1393,(R (R Z5673 u100 100) u107 107),Z1393,Z1393⟩,⟨Z2507,(R Z6650 u119 119),Z2507,Z2507⟩,⟨Z3722,Z7574,Z3722,Z3722⟩⟩,⟨⟨Z599,Z5215,Z599,Z599⟩,⟨(R (R Z1759 u100 100) u102 102),Z5822,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2839,(R (R Z6839 u28 28) u68 68),Z2839,Z2839⟩,(R (R (R Z3994 u29 29) u76 76) u93 93)⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5422 u29 29) u93 93) u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u7 Z1993 7),Z6076,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7026 u119 119),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4845 u76 76) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R (R Z5564 u29 29) u93 93),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R Z2319 u47 47),(R Z6412 u28 28),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3521,(R Z7310 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z421 65),Z4986,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1574 u29 29),(R Z5753 u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6734 u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3778,(R Z7648 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z654,Z5239,Z654,Z654⟩,⟨(R (R Z1815 u100 100) u107 107),Z5868,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z2949 121),(R (R Z6869 u68 68) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4067 u29 29) u93 93)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z5453 u100 100),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u121 Z2126 121),Z6140,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3229,(R Z7069 u80 80),Z3229,Z3229⟩,(R Z4618 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4874 u76 76) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z5586 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2364 62),(R Z6476 u104 104),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3611,(R (R Z7445 u28 28) u80 80),Z3611,Z3611⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5016,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),Z5772,(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u116 Z2643 116),(R Z6758 u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3854,(R (R Z7765 u28 28) u119 119),Z3854,Z3854⟩⟩,⟨⟨(R Z702 u80 80),Z5270,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1871,(R (R Z5990 u28 28) u68 68),Z1871,Z1871⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6897,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4316 u29 29) u93 93)⟩,⟨⟨(R Z964 u84 84),Z5482,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2173,Z6202,Z2173,Z2173⟩,⟨Z3352,(R Z7129 u28 28),Z3352,Z3352⟩,(R Z4745 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4805 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1075 u93 93),(R (R (R Z5522 u29 29) u93 93) u100 100),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2247,(R Z6296 u80 80),Z2247,Z2247⟩,⟨Z3427,(R Z7198 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z324 71),Z4930,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1375,Z5636,Z1375,Z1375⟩,⟨(R u111 Z2451 111),Z6602,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3675,(R Z7525 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z548,Z5043,Z548,Z548⟩,⟨(R u65 Z1700 65),(R Z5800 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2767 u118 118) u119 119),(R Z6799 u68 68),(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩,Z3883⟩,⟨⟨Z779,Z5298,Z779,Z779⟩,⟨(R u38 Z1936 38),Z6040,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z3069 u107 107),(R Z6966 u104 104),(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R (R Z4405 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4829 u76 76) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1116 88),(R (R Z5550 u29 29) u93 93),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨Z2280,(R Z6363 u28 28),Z2280,Z2280⟩,⟨Z3473,(R Z7267 u104 104),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4969 u29 29) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5679 u100 100) u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u121 Z2535 121),(R Z6675 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3737,(R Z7591 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R Z623 u29 29),(R (R (R Z5223 u29 29) u93 93) u100 100),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R Z1763 u102 102),Z5834,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2850 u56 56),(R (R (R Z6843 u28 28) u68 68) u104 104),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4010 u76 76)⟩,⟨⟨(R u65 Z847 65),(R (R Z5426 u29 29) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z6100 u119 119),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7046,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4498 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4860 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u88 Z1210 88),(R (R Z5568 u29 29) u93 93),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u111 Z2332 111),Z6426,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3528,(R Z7355 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4993 u100 100) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1586,(R Z5757 u107 107),Z1586,Z1586⟩,⟨(R u116 Z2590 116),(R Z6741 u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3789,(R Z7737 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R Z675 u30 30),Z5245,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1820,(R Z5956 u68 68),Z1820,Z1820⟩,⟨(R u121 Z2953 121),Z6884,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4084⟩,⟨⟨Z897,Z5467,Z897,Z897⟩,⟨Z2149,(R Z6151 u104 104),Z2149,Z2149⟩,⟨(R (R Z3259 u119 119) u128 128),(R (R Z7077 u80 80) u104 104),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩,Z4654⟩⟩,⟨⟨⟨Z287,(R Z4879 u76 76),Z287,Z287⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5594 u100 100),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u126 Z2377 126),(R Z6538 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3615,(R (R Z7449 u28 28) u80 80),Z3615,Z3615⟩⟩,⟨⟨(R Z491 u90 90),(R Z5021 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1633,Z5777,Z1633,Z1633⟩,⟨(R Z2665 u119 119),(R Z6766 u68 68),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3861,(R Z7803 u104 104),Z3861,Z3861⟩⟩,⟨⟨(R u7 Z710 7),Z5275,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u38 Z1879 38),(R Z6000 u68 68),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u57 Z3019 57),Z6919,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4371 u29 29) u93 93)⟩,⟨⟨Z969,Z5489,Z969,Z969⟩,⟨Z2183,(R Z6214 u104 104),Z2183,Z2183⟩,⟨Z3372,(R Z7133 u28 28),Z3372,Z3372⟩,(R Z4750 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27488 ok27488)
