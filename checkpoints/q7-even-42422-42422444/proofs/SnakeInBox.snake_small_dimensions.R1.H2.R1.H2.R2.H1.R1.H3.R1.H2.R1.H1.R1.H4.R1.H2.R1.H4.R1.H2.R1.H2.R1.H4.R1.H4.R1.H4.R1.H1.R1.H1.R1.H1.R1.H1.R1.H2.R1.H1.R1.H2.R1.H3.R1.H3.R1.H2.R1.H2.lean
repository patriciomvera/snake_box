import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s37103 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473789) (lf 8781695110963702595632) (lf 57349)) (node (lf 123708011454623) (lf 918817892505059352) (lf 123708011454623) (lf 123708011454623)) (node (lf 46734412161093) (lf 105558888316992) (lf 46734412161093) (lf 46734412161093)) (node (lf 893033) (lf 828743704692031500) (lf 893033) (lf 893033))) (node (node (lf 83572078723204) (lf 136347495137291) (lf 83572078723204) (lf 83572078723204)) (node (lf 12550774955) (lf 112155286896668) (lf 12550774955) (lf 12550774955)) (node (lf 778319) (lf 126450683002964) (lf 778319) (lf 778319)) (node (lf 69826438225983) (lf 7305631310497920057364) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812127763) (lf 981890277923356683) (lf 1812127763) (lf 1812127763)) (node (lf 532529) (lf 1144008871808401452) (lf 532529) (lf 532529)) (node (lf 122610245066955) (lf 1071953476592713776) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 891813891356016662) (lf 3244315) (lf 3244315))) (node (node (lf 7969714099905612644488) (lf 1117015860944044043) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362592287) (lf 139646433148980) (lf 4362592287) (lf 4362592287)) (node (lf 61029942616103) (lf 6125057697579801018376) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457357) (lf 828759099465662500) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1204359) (lf 136348502523915) (lf 1044946176573243466) (lf 1204359)) (node (lf 6644097059) (lf 1143997876692238360) (lf 6644097059) (lf 6644097059)) (node (lf 113263053914246) (lf 9371981922920320254016) (lf 113263053914246) (lf 113263053914246)) (node (lf 2023635) (lf 7010456379322219577356) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017446539126980612) (lf 105557411659787) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068532857727317475340) (lf 126450682986524) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 647241) (lf 1144034160575987798) (lf 647241) (lf 647241)) (node (lf 1153061708849987774) (lf 8560036929110215540756) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 46731190542357) (lf 123154362794056) (lf 46731190542357) (lf 46731190542357)) (node (lf 102266595197074) (lf 8486511174787770613804) (lf 102266595197074) (lf 102266595197074)) (node (lf 53332690001999) (lf 828739306377019400) (lf 53332690001999) (lf 53332690001999)) (node (lf 3457321) (lf 6051252716781923729434) (lf 3457321) (lf 3457321))) (node (node (lf 120409073868947) (lf 918817891967795224) (lf 120409073868947) (lf 120409073868947)) (node (lf 1144019871287689390) (lf 8265006138411358617658) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 135805726941351) (lf 8560036922513145774088) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359067) (lf 7305703377987562766374) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483134469) (lf 83571944112152) (lf 8560181070686570725444) (lf 2483134469)) (node (lf 319523) (lf 1008900880973791260) (lf 319523) (lf 319523)) (node (lf 50032947060803) (lf 123151745466440) (lf 50032947060803) (lf 50032947060803)) (node (lf 974951) (lf 8560036924712169029644) (lf 974951) (lf 974951))) (node (node (lf 1433745) (lf 136347495333895) (lf 1433745) (lf 1433745)) (node (lf 846773498580074636) (lf 1144050653250650140) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569875) (lf 675614718748180488) (lf 14698569875) (lf 14698569875)) (node (lf 3482023) (lf 972881983049285652) (lf 3482023) (lf 3482023))) (node (node (lf 5838659603) (lf 119852807913483) (lf 5838659603) (lf 5838659603)) (node (lf 136352328261784) (lf 918839882200645684) (lf 136352328261784) (lf 136352328261784)) (node (lf 140202699612319) (lf 7305577260705321746440) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522869) (lf 118759605092378) (lf 3522869) (lf 3522869))) (node (node (lf 2214846487) (lf 837753097467363352) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744825) (lf 102260353433658) (lf 141300197744825) (lf 141300197744825)) (node (lf 8121032777) (lf 909828288926007304) (lf 8121032777) (lf 8121032777)) (node (lf 3539297) (lf 8781505954281794551846) (lf 3539297) (lf 3539297)))) (node (node (node (lf 188423) (lf 4832067595) (lf 188423) (lf 188423)) (node (lf 7046733833) (lf 102259413696540) (lf 7046733833) (lf 7046733833)) (node (lf 42336231399437) (lf 1035940071327039564) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835801273) (lf 6124994653782087483412) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214731785) (lf 102260353220619) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 864785691287486508) (lf 11745452199) (lf 11745452199)) (node (lf 15034163352) (lf 792721503602212896) (lf 15034163352) (lf 15034163352)) (node (lf 3211535) (lf 6125039690877872898070) (lf 3211535) (lf 3211535))) (node (node (lf 101715094462613) (lf 136347495612423) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911211163) (lf 112155823800372) (lf 105015911211163) (lf 105015911211163)) (node (lf 1013431976714764448) (lf 8559964864919107715080) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3506497) (lf 118759605141536) (lf 3506497) (lf 3506497))) (node (node (lf 12819095703) (lf 8043618169236979400728) (lf 12819095703) (lf 12819095703)) (node (lf 9445602263833815416992) (lf 9371981919621785370682) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8523735087) (lf 8560181037701221892104) (lf 8523735087) (lf 8523735087)) (node (lf 3391859) (lf 882806693846089776) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548869) (lf 3383707) (lf 999903583229689918) (lf 548869)) (node (lf 123708011454609) (lf 8486421091800106762264) (lf 123708011454609) (lf 123708011454609)) (node (lf 13758931077) (lf 1116998268757901376) (lf 13758931077) (lf 13758931077)) (node (lf 958547) (lf 7453151215494289850380) (lf 958547) (lf 958547))) (node (node (lf 221195) (lf 94561490010123) (lf 221195) (lf 221195)) (node (lf 6862972516324592599178) (lf 123151745351708) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 1035947767908483156) (lf 7449731147) (lf 7449731147)) (node (lf 14093884496544365527102) (lf 6272631656766815633428) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013707411) (lf 1116998269764829248) (lf 12013707411) (lf 12013707411)) (node (lf 864788446912544912) (lf 94563772039212) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999920078253867210) (lf 127555697860712) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3375389) (lf 1071957876451164182) (lf 3375389) (lf 3375389))) (node (node (lf 7969822190145161560200) (lf 1117019160485757030) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228341807) (lf 1144034160575987764) (lf 4228341807) (lf 4228341807)) (node (lf 61029808136231) (lf 972867688592605192) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260753) (lf 8781442902787499622436) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1335435) (lf 83571943833624) (lf 1044957171689521246) (lf 1335435)) (node (lf 11476983971) (lf 9371927857734559154200) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 981896874993221704) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 991349) (lf 6051252709085342334988) (lf 991349) (lf 991349))) (node (node (lf 112711552835717) (lf 112155286732811) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 123151745466396) (lf 97318390292621) (lf 97318390292621)) (node (lf 794701) (lf 1144040757645852758) (lf 794701) (lf 794701)) (node (lf 17249067233) (lf 8191120062033862934548) (lf 17249067233) (lf 17249067233))) (node (node (lf 46732801122309) (lf 126453166161992) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387172460461588500) (lf 9372062976718496792620) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825364451407) (lf 972854494452875272) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309867) (lf 7231844337501482516506) (lf 3309867) (lf 3309867))) (node (node (lf 981886983751221386) (lf 1008889885857382424) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1144019321196232862) (lf 918836583665827898) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1071984270166769830) (lf 7305676339897124077576) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3490139) (lf 855785095410728998) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9463472261) (lf 1035911486239457304) (lf 8560289158177139441734) (lf 9463472261)) (node (lf 1035923583015338118) (lf 102258474123292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175256455500754599946) (lf 1008926169741606984) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114783975) (lf 972874285930905612) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302663) (lf 139647037456436) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 94563637559340) (lf 4228259887) (lf 4228259887)) (node (lf 12544308434414017740820) (lf 891787500862357512) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178761) (lf 972886381095862292) (lf 3178761) (lf 3178761))) (node (node (lf 711652314142883974) (lf 126450682986507) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11585104751532957909034) (lf 1008911876090232884) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1144037465621381278) (lf 8559955857719852957704) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3522871) (lf 7305793443383040573466) (lf 3522871) (lf 3522871))) (node (node (lf 4228112411) (lf 83568521281560) (lf 4228112411) (lf 4228112411)) (node (lf 106115557171377) (lf 1116994970223018042) (lf 106115557171377) (lf 106115557171377)) (node (lf 1949898) (lf 1071957875511640072) (lf 1949898) (lf 1949898)) (node (lf 3424615) (lf 8191246172719034187814) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1237127) (lf 5637373963) (lf 1237127) (lf 1237127)) (node (lf 10920940892388130586632) (lf 1008908577555300380) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 121509793849541) (lf 1008918473160179788) (lf 121509793849541) (lf 121509793849541)) (node (lf 1121531562716496056) (lf 8559964871516177481748) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 270353) (lf 1116994970222805003) (lf 270353) (lf 270353)) (node (lf 16040452263) (lf 8043645201829859950636) (lf 16040452263) (lf 16040452263)) (node (lf 136354476007576) (lf 101166210785318) (lf 136354476007576) (lf 136354476007576)) (node (lf 3326223) (lf 8191075027137100775446) (lf 3326223) (lf 3326223))) (node (node (lf 101715094462601) (lf 139646433148939) (lf 101715094462601) (lf 101715094462601)) (node (lf 855787295844155546) (lf 1117004865827602484) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1153045214430691488) (lf 7305604282303086018568) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3195205) (lf 8191237162221244547104) (lf 3195205) (lf 3195205))) (node (node (lf 1318945) (lf 9371783742546483036184) (lf 1318945) (lf 1318945)) (node (lf 6644342851) (lf 105558888218688) (lf 6644342851) (lf 6644342851)) (node (lf 16040911023) (lf 999917873659625480) (lf 16040911023) (lf 16040911023)) (node (lf 3408249) (lf 1071957878195994672) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286739) (lf 3506559) (lf 909834889216999492) (lf 286739)) (node (lf 1008911880453079184) (lf 1008889885857841176) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 56629748359235) (lf 1144019866924793920) (lf 56629748359235) (lf 56629748359235)) (node (lf 974899) (lf 8781316788803793485836) (lf 974899) (lf 974899))) (node (node (lf 1269899) (lf 94563637493767) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 112155958018076) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 1117015860944044116) (lf 13893198023) (lf 13893198023)) (node (lf 141304358887615) (lf 972867689397911572) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14161207443) (lf 112159246352456) (lf 14161207443) (lf 14161207443)) (node (lf 105564995960976) (lf 1116987273641623596) (lf 105564995960976) (lf 105564995960976)) (node (lf 999919527894007962) (lf 127557845344360) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490077) (lf 7453367393773962166294) (lf 3490077) (lf 3490077))) (node (node (lf 50031738707987) (lf 1144040757645852683) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691405487) (lf 1117019159478976564) (lf 106115691405487) (lf 106115691405487)) (node (lf 108203214782563847118569510) (lf 6494001586253917896712) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3424597) (lf 999900283352629284) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597603) (lf 837753097467133963) (lf 972886383914434622) (lf 1597603)) (node (lf 1351717) (lf 94561490010140) (lf 1351717) (lf 1351717)) (node (lf 4899528713) (lf 1144026463994478664) (lf 4899528713) (lf 4899528713)) (node (lf 8523817079) (lf 7305631306099873546252) (lf 8523817079) (lf 8523817079))) (node (node (lf 918828891648401546) (lf 9060401204) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103915728511141) (lf 1035947767908483100) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396644405983100600336) (lf 9150621008329054142554) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 17248821441) (lf 8560081965106489327636) (lf 17248821441) (lf 17248821441))) (node (node (lf 83572884127876) (lf 139647305891912) (lf 83572884127876) (lf 83572884127876)) (node (lf 1396180759832051750) (lf 102260219002932) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 105785658228184424395685918) (lf 5682263782215928414216) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3457325) (lf 828753601236353050) (lf 3457325) (lf 3457325))) (node (node (lf 15944730714125) (lf 774702702281457688) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028256) (lf 1008908577555415098) (lf 175926223028256) (lf 175926223028256)) (node (lf 8121032807) (lf 7305703361494888349704) (lf 8121032807) (lf 8121032807)) (node (lf 3277151) (lf 118759605190694) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10000375941) (lf 94567060045852) (lf 10000375941) (lf 10000375941)) (node (lf 3288653861) (lf 5637570588) (lf 3288653861) (lf 3288653861)) (node (lf 13758980291) (lf 1035951066443415624) (lf 13758980291) (lf 13758980291)) (node (lf 1693419988264583272) (lf 891813890684928012) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695903) (lf 864793392365174842) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 1035922479140732972) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 101165002874900) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326217) (lf 999917874464931860) (lf 3326217) (lf 3326217))) (node (node (lf 1253401) (lf 139647037456468) (lf 1253401) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 112155286896692) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 193520556818464) (lf 6051207670890045292552) (lf 193520556818464) (lf 193520556818464)) (node (lf 3473723) (lf 6494001599448057430048) (lf 3473723) (lf 3473723))) (node (node (lf 6375858207) (lf 1035911484024455192) (lf 6375858207) (lf 6375858207)) (node (lf 141300197695665) (lf 1116994970223034426) (lf 141300197695665) (lf 141300197695665)) (node (lf 15973564586) (lf 7305793433487435923464) (lf 15973564586) (lf 15973564586)) (node (lf 3342703) (lf 1071975469710950438) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1677860873) (lf 119855827861532) (lf 1677860873) (lf 1677860873)) (node (lf 1400875) (lf 918839882200645660) (lf 1400875) (lf 1400875)) (node (lf 120960038027460) (lf 9150566957436944203852) (lf 120960038027460) (lf 120960038027460)) (node (lf 1007675) (lf 7231817312605183361044) (lf 1007675) (lf 1007675))) (node (node (lf 11879456909) (lf 105562444988480) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622125) (lf 9371810775139363586092) (lf 35737416622125) (lf 35737416622125)) (node (lf 12765696389844703002650) (lf 118758665314346) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227927) (lf 7305658333195195957270) (lf 3227927) (lf 3227927))) (node (node (lf 119307817394325) (lf 1035947767908483083) (lf 119307817394325) (lf 119307817394325)) (node (lf 12685107373) (lf 123151745450036) (lf 12685107373) (lf 12685107373)) (node (lf 15637979301) (lf 6125039683181291503624) (lf 15637979301) (lf 15637979301)) (node (lf 3227975) (lf 999917875270238240) (lf 3227975) (lf 3227975))) (node (node (lf 53330676293661) (lf 918817891968155672) (lf 53330676293661) (lf 53330676293661)) (node (lf 13356277955) (lf 1116998268757803072) (lf 13356277955) (lf 13356277955)) (node (lf 140203773452463) (lf 8781695088973470040072) (lf 140203773452463) (lf 140203773452463)) (node (lf 3506553) (lf 7305793455477668479024) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138821) (lf 9060286475) (lf 118760544862278) (lf 1138821)) (node (lf 2617548835) (lf 981868287690981400) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 8486511185782886891584) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811091) (lf 7453160222693544607756) (lf 811091) (lf 811091))) (node (node (lf 42334217707533) (lf 1116987273641295883) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403915789) (lf 1144026463994478620) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714439) (lf 1144050653250650196) (lf 16040714439) (lf 16040714439)) (node (lf 140204310257855) (lf 7305658332095684329492) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1220629) (lf 9328836680) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 1116987273641639980) (lf 3959857203) (lf 3959857203)) (node (lf 123160135155916) (lf 5903588682303826657288) (lf 123160135155916) (lf 123160135155916)) (node (lf 3244321) (lf 8191246163922941165590) (lf 3244321) (lf 3244321))) (node (node (lf 85232590957989897410068490) (lf 83566373601304) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200686117023) (lf 7527136375461634375738) (lf 140200686117023) (lf 140200686117023)) (node (lf 135805324288199) (lf 7305658325498614562824) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359063) (lf 1071975469576732708) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409359877) (lf 918817895927611416) (lf 1044953873557291070) (lf 1409359877)) (node (lf 11611185315) (lf 918828887084204060) (lf 11611185315) (lf 11611185315)) (node (lf 57729259970569) (lf 126450682986568) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523800679) (lf 7305649320498383061004) (lf 8523800679) (lf 8523800679))) (node (node (lf 81605370723245044590002182) (lf 119856096297012) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846773498580123812) (lf 1117015860944044060) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6107619411) (lf 9371981940512506298464) (lf 6107619411) (lf 6107619411)) (node (lf 3293443) (lf 118759605043220) (lf 3293443) (lf 3293443))) (node (node (lf 10201768068) (lf 1008918473160097803) (lf 10201768068) (lf 10201768068)) (node (lf 12886417560) (lf 1035930175722176564) (lf 12886417560) (lf 12886417560)) (node (lf 123710025195679) (lf 6493920521460625080328) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391797) (lf 8560036932408750424090) (lf 3391797) (lf 3391797))) (node (node (lf 1279038238836817932) (lf 774702704563159064) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691421873) (lf 918836584202731578) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047274569) (lf 8781442887394336833544) (lf 7047274569) (lf 7047274569)) (node (lf 3408225) (lf 7305766428382346068006) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221666949) (lf 9328558108) (lf 13221666949) (lf 13221666949)) (node (lf 7046832167) (lf 126450682724380) (lf 7046832167) (lf 7046832167)) (node (lf 8043708269824413548682) (lf 1144040757645852744) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905775456441) (lf 7305793435686459179020) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1140957193) (lf 918836583665713163) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 837764093523214380) (lf 11879702699) (lf 11879702699)) (node (lf 12618104422856248672278) (lf 882787998591647766) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260685) (lf 5903651740395191353366) (lf 3260685) (lf 3260685))) (node (node (lf 18143619751945) (lf 123154362794070) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916399648923) (lf 123151745351732) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025179297) (lf 7231799291609604079624) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375425) (lf 8560036935707285307424) (lf 3375425) (lf 3375425))) (node (node (lf 14966595743) (lf 837753098406936600) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933595545776) (lf 8486511182484352008250) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1957999) (lf 8560172030501967134728) (lf 1957999) (lf 1957999)) (node (lf 3457393) (lf 7305703380186586021930) (lf 3457393) (lf 3457393)))) (node (node (node (lf 84122371432581) (lf 126452897726492) (lf 84122371432581) (lf 84122371432581)) (node (lf 102816082665643) (lf 1008911876090232860) (lf 102816082665643) (lf 102816082665643)) (node (lf 120960037978252) (lf 9150621000632472748108) (lf 120960037978252) (lf 120960037978252)) (node (lf 2105533) (lf 6051252713483388846100) (lf 2105533) (lf 2105533))) (node (node (lf 792721505079361672) (lf 105562445086784) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4362477615) (lf 981879282807144492) (lf 4362477615) (lf 4362477615)) (node (lf 122610379350227) (lf 909823890007081008) (lf 122610379350227) (lf 122610379350227)) (node (lf 3490073) (lf 828759098526138390) (lf 3490073) (lf 3490073))) (node (node (lf 119307817394313) (lf 1035951068658057312) (lf 119307817394313) (lf 119307817394313)) (node (lf 4362592315) (lf 119852807929908) (lf 4362592315) (lf 4362592315)) (node (lf 1605796) (lf 7305631303900850290696) (lf 1605796) (lf 1605796)) (node (lf 3162443) (lf 7305658340891777351716) (lf 3162443) (lf 3162443))) (node (node (lf 87046201075363972919820304) (lf 1008889885857742872) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161600707) (lf 8043699256020504772672) (lf 14161600707) (lf 14161600707)) (node (lf 7449976881) (lf 6051198665889813790732) (lf 7449976881) (lf 7449976881)) (node (lf 3375485) (lf 8560181059691454447664) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 90117) (lf 3506557) (lf 882809992917844030) (lf 90117)) (node (lf 106113677861009) (lf 918817892639277080) (lf 106113677861009) (lf 106113677861009)) (node (lf 97926090784102505085681668) (lf 981890277923520576) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 892977) (lf 7010429357724455305228) (lf 892977) (lf 892977))) (node (node (lf 83572548509830) (lf 136348770959388) (lf 83572548509830) (lf 83572548509830)) (node (lf 11745452195) (lf 5637734428) (lf 11745452195) (lf 11745452195)) (node (lf 909391) (lf 136347495612500) (lf 909391) (lf 909391)) (node (lf 14093884496544902529118) (lf 972865490374623252) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5570224147) (lf 1008911876090232843) (lf 5570224147) (lf 5570224147)) (node (lf 401425) (lf 918828887621337132) (lf 401425) (lf 401425)) (node (lf 122610245066907) (lf 108864000188486) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 118759605059606) (lf 3277083) (lf 3277083))) (node (node (lf 7969822190145161576596) (lf 1144037459715145824) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8523358271) (lf 1008926169741606964) (lf 8523358271) (lf 8523358271)) (node (lf 57731273252903) (lf 6493992579054663139336) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 7305703376888051138596) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335431) (lf 83571943637016) (lf 122060287705182) (lf 1335431)) (node (lf 11208532131) (lf 8265123213309972791320) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 9372062987713613070400) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023603) (lf 7231817308207136849932) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017453136398098442) (lf 9060286516) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11068532859376786243596) (lf 136347495596060) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 794703) (lf 1035951066443415638) (lf 794703) (lf 794703)) (node (lf 1153061708313116862) (lf 6494019607249497178132) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 46732801155093) (lf 123151745351691) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387172460461703204) (lf 9150593961442522431532) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 69825498701911) (lf 7231754255613330292744) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162411) (lf 6125039693076896153626) (lf 3162411) (lf 3162411))) (node (node (lf 837756402512576650) (lf 83568521084952) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1144019871287689374) (lf 8486367067296275890234) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 131407143297191) (lf 8781397851398063046664) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391835) (lf 7453277330577507614758) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630618117) (lf 981868287690473483) (lf 1044953873959944260) (lf 4630618117)) (node (lf 385063) (lf 1035922479140667420) (lf 385063) (lf 385063)) (node (lf 99739700883462732043010058) (lf 126450683002952) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974935) (lf 828755799320117260) (lf 974935) (lf 974935))) (node (node (lf 1695889) (lf 136348502523956) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 864785690750517292) (lf 1433647) (lf 1433647)) (node (lf 119860928987282) (lf 675614719150833672) (lf 119860928987282) (lf 119860928987282)) (node (lf 3514795) (lf 7305793440084505690132) (lf 3514795) (lf 3514795))) (node (node (lf 5838725143) (lf 123154362794068) (lf 5838725143) (lf 5838725143)) (node (lf 136352328261784) (lf 105558753935412) (lf 136352328261784) (lf 136352328261784)) (node (lf 1144037465621479630) (lf 7453151213295266594824) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3359031) (lf 999900282681540634) (lf 3359031) (lf 3359031))) (node (node (lf 4228128799) (lf 864774695634239512) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 981886979388637242) (lf 106115691323553) (lf 106115691323553)) (node (lf 16712016103) (lf 118759604944904) (lf 16712016103) (lf 16712016103)) (node (lf 3195235) (lf 7305793449980110340134) (lf 3195235) (lf 3195235)))) (node (node (node (lf 319495) (lf 112159246352412) (lf 319495) (lf 319495)) (node (lf 7046832137) (lf 918836583665713180) (lf 7046832137) (lf 7046832137)) (node (lf 5167947789) (lf 1117004865827668044) (lf 5167947789) (lf 5167947789)) (node (lf 1153058410315186392) (lf 828744804740546580) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3288473609) (lf 981886979388424203) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 7527136367765052981292) (lf 12819226795) (lf 12819226795)) (node (lf 136354476007576) (lf 101165808181280) (lf 136354476007576) (lf 136354476007576)) (node (lf 3244303) (lf 828750302432985110) (lf 3244303) (lf 3244303))) (node (node (lf 88520954929289) (lf 136348502523990) (lf 88520954929289) (lf 88520954929289)) (node (lf 102816351084699) (lf 981896874993221684) (lf 102816351084699) (lf 102816351084699)) (node (lf 9445746397716005191840) (lf 5903651732698609958920) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522881) (lf 1044936279357980704) (lf 3522881) (lf 3522881))) (node (node (lf 14966579351) (lf 8264979098121896673304) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 9372062984415078187066) (lf 1597507) (lf 1597507)) (node (lf 13503584176538181550126) (lf 972888579313844232) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3424627) (lf 891813893100847152) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548871) (lf 3408255) (lf 1044939579503476798) (lf 548871)) (node (lf 864779649745617040) (lf 9150503878454858579992) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 112163408068740) (lf 1144019866924777536) (lf 112163408068740) (lf 112163408068740)) (node (lf 958515) (lf 972858892767887372) (lf 958515) (lf 958515))) (node (node (lf 352267) (lf 837764092583575563) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 126450682888220) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1117012562409111636) (lf 6375989319) (lf 6375989319)) (node (lf 141304358953199) (lf 6493992585651732906004) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14161191059) (lf 1144019867529101376) (lf 14161191059) (lf 14161191059)) (node (lf 105564995961004) (lf 981879282807242796) (lf 105564995961004) (lf 105564995961004)) (node (lf 999920078253867162) (lf 118760007491646) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3391773) (lf 972881983183503382) (lf 3391773) (lf 3391773))) (node (node (lf 1269787) (lf 1117019159478976523) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 1035951066443415604) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798918) (lf 8560027915313891016712) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342673) (lf 855785095276511268) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597579) (lf 83572212269080) (lf 1071984267011932264) (lf 1597579)) (node (lf 12013854883) (lf 9150593950447406153752) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 1008918473160097864) (lf 4899528773) (lf 4899528773)) (node (lf 958549) (lf 6125039685380314759180) (lf 958549) (lf 958549))) (node (node (lf 774698310208405636) (lf 9060384820) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915460059301) (lf 126450683002908) (lf 103915460059301) (lf 103915460059301)) (node (lf 794697) (lf 1144050653250650198) (lf 794697) (lf 794697)) (node (lf 17249067201) (lf 828759098391920660) (lf 17249067201) (lf 17249067201))) (node (node (lf 83417800140907063963435012) (lf 136348502523976) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3422871575) (lf 864793387331960884) (lf 3422871575) (lf 3422871575)) (node (lf 69825364451359) (lf 8190984947447971807240) (lf 69825364451359) (lf 69825364451359)) (node (lf 3375405) (lf 7305631313796454940698) (lf 3375405) (lf 3375405))) (node (node (lf 8043618172539877081226) (lf 1035911484024258584) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581121) (lf 102260219117626) (lf 1581121) (lf 1581121)) (node (lf 1108013067185733798) (lf 972870987127537672) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3539291) (lf 882806693175001126) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10000343173) (lf 1116976279532273688) (lf 1044953874362597450) (lf 10000343173)) (node (lf 126455045701766) (lf 105557411659804) (lf 126455045701766) (lf 126455045701766)) (node (lf 120410416455883) (lf 1035947767908483144) (lf 120410416455883) (lf 120410416455883)) (node (lf 139654621749478) (lf 8560081960708442816524) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1433735) (lf 139646432870411) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 94563771777068) (lf 7449485359) (lf 7449485359)) (node (lf 1531287650685190164) (lf 891787501265010696) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3211529) (lf 8560181044298291658772) (lf 3211529) (lf 3211529))) (node (node (lf 83573018345606) (lf 136348502523988) (lf 83573018345606) (lf 83573018345606)) (node (lf 11585104751532957909018) (lf 1035933474257109044) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1144036915530023070) (lf 8781316786604770230280) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3359035) (lf 999917874867585050) (lf 3359035) (lf 3359035))) (node (node (lf 6375596059) (lf 83568655499288) (lf 6375596059) (lf 6375596059)) (node (lf 106115557171361) (lf 1144016568389894202) (lf 106115557171361) (lf 106115557171361)) (node (lf 1949866) (lf 7231979435594699227144) (lf 1949866) (lf 1949866)) (node (lf 3457383) (lf 8560181054193896308774) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1368199) (lf 9328820252) (lf 1368199) (lf 1368199)) (node (lf 1333122666856742920) (lf 1116994970222805020) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 112713566560397) (lf 1035940071327055948) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153058409375531192) (lf 6051225691885624573972) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 401425) (lf 1144016568389681163) (lf 401425) (lf 401425)) (node (lf 16040583343) (lf 8265006130714777223212) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 101166210834470) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 8560009908611962896406) (lf 3195157) (lf 3195157))) (node (node (lf 119307280507017) (lf 1008926172358901850) (lf 119307280507017) (lf 119307280507017)) (node (lf 846779546229620890) (lf 1144026463994478644) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6913024067) (lf 7453178234893030866952) (lf 6913024067) (lf 6913024067)) (node (lf 3227973) (lf 7453376406470775062560) (lf 3227973) (lf 3227973))) (node (node (lf 53328528793625) (lf 864774696171208728) (lf 53328528793625) (lf 53328528793625)) (node (lf 5033746499) (lf 981890277923422272) (lf 5033746499) (lf 5033746499)) (node (lf 17114718415) (lf 1044953869933412360) (lf 17114718415) (lf 17114718415)) (node (lf 3424633) (lf 7305766433879904206896) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548883) (lf 3539327) (lf 118760410644548) (lf 548883)) (node (lf 8265006124671624741008) (lf 1035911484024717336) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 47834058006599) (lf 8486484164185122619456) (lf 47834058006599) (lf 47834058006599)) (node (lf 1007715) (lf 5682272791614206427148) (lf 1007715) (lf 1007715))) (node (node (lf 1400971) (lf 94567060373548) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 981896874993221660) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 1144037459110920276) (lf 14966972619) (lf 14966972619)) (node (lf 141304358756543) (lf 8191093040436098662420) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12013756563) (lf 9060384840) (lf 12013756563) (lf 12013756563)) (node (lf 105564995944592) (lf 1144008871808499756) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101305051) (lf 5460866824533992112136) (lf 15101305051) (lf 15101305051)) (node (lf 3522845) (lf 972885281718435862) (lf 3522845) (lf 3522845))) (node (node (lf 85231410240267290920763402) (lf 1144050653854679160) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405471) (lf 1144040757645852724) (lf 106115691405471) (lf 106115691405471)) (node (lf 135805726957799) (lf 828753600028393480) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473749) (lf 1044936279626416164) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7158066364012550996100) (lf 864774700399067160) (lf 8560181067388035842110) (lf 7158066364012550996100)) (node (lf 3557072931) (lf 837764092583575580) (lf 3557072931) (lf 3557072931)) (node (lf 57729259986953) (lf 5772050504) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121147495) (lf 972865489837752332) (lf 8121147495) (lf 8121147495))) (node (node (lf 918828891447050372) (lf 5771788299) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390243469) (lf 1117012562409111580) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 9371981937213971415130) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 855785094202769428) (lf 3162371) (lf 3162371))) (node (node (lf 10201768082) (lf 112155823800331) (lf 10201768082) (lf 10201768082)) (node (lf 1396180759832051734) (lf 102260353220660) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 105785658223678075989245982) (lf 5903624711100845686792) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3506477) (lf 7231871359099246788634) (lf 3506477) (lf 3506477))) (node (node (lf 18143888187405) (lf 6862963498122637312024) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441187619047604256) (lf 1035930175722291258) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7047274569) (lf 7453277314084833198088) (lf 7047274569) (lf 7047274569)) (node (lf 3318163) (lf 999900283486847014) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 94560953008139) (lf 11074117765) (lf 11074117765)) (node (lf 2617548809) (lf 5771788316) (lf 2617548809) (lf 2617548809)) (node (lf 14698520779) (lf 1117015860944044104) (lf 14698520779) (lf 14698520779)) (node (lf 206716307161204) (lf 909828289194442764) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695919) (lf 102263641669690) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 1116987273641361452) (lf 4228243495) (lf 4228243495)) (node (lf 65427317907479) (lf 118757188919316) (lf 65427317907479) (lf 65427317907479)) (node (lf 3178765) (lf 1044953870738718740) (lf 3178765) (lf 3178765))) (node (node (lf 18143619768341) (lf 139646433132555) (lf 18143619768341) (lf 18143619768341)) (node (lf 105016045559979) (lf 5637734452) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025212121) (lf 6124994647185017716744) (lf 123710025212121) (lf 123710025212121)) (node (lf 3506491) (lf 828753601639006240) (lf 3506491) (lf 3506491))) (node (node (lf 10805829787) (lf 1116976278525083672) (lf 10805829787) (lf 10805829787)) (node (lf 141300197695649) (lf 1144016568389910586) (lf 141300197695649) (lf 141300197695649)) (node (lf 893005) (lf 7453367386077380771848) (lf 893005) (lf 893005)) (node (lf 3375473) (lf 8560289140584953397286) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4899086345) (lf 119852807454731) (lf 4899086345) (lf 4899086345)) (node (lf 90067113590792198824411146) (lf 105558753935388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713499443340) (lf 8486511192379956658252) (lf 112713499443340) (lf 112713499443340)) (node (lf 1007725) (lf 7305604288900155785236) (lf 1007725) (lf 1007725))) (node (node (lf 10805715081) (lf 918839882200645643) (lf 10805715081) (lf 10805715081)) (node (lf 3288719405) (lf 918828887084433452) (lf 3288719405) (lf 3288719405)) (node (lf 12765696389844702937114) (lf 101166881873968) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3277079) (lf 972868789043773462) (lf 3277079) (lf 3277079))) (node (node (lf 119307280490633) (lf 1117012562409111563) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559213) (lf 126450682986548) (lf 12953559213) (lf 12953559213)) (node (lf 1900740) (lf 6493974564656153624584) (lf 1900740) (lf 1900740)) (node (lf 3260743) (lf 1044953871544025120) (lf 3260743) (lf 3260743))) (node (node (lf 53330676293657) (lf 83568521445400) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624713411) (lf 1144019866924679232) (lf 13624713411) (lf 13624713411)) (node (lf 1144045712428351662) (lf 5534689831825006821388) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3539321) (lf 972885283463266352) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204357) (lf 112159246352395) (lf 999907981276201030) (lf 1204357)) (node (lf 2885984291) (lf 1008889885857857560) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 9150593972437638709312) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 6051225687487578062860) (lf 811059) (lf 811059))) (node (node (lf 42334217805837) (lf 102263641554996) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068262641749675245580) (lf 5772050460) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040845519) (lf 1008926169741606998) (lf 16040845519) (lf 16040845519)) (node (lf 140203773386943) (lf 7453232284685629177876) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 46731190509587) (lf 119852807815175) (lf 46731190509587) (lf 46731190509587)) (node (lf 483379) (lf 8486484153190006341676) (lf 483379) (lf 483379)) (node (lf 1826911) (lf 6051162634893771505672) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 8560181045397803286550) (lf 3277089) (lf 3277089))) (node (node (lf 102815008776339) (lf 837753097467166744) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200551866543) (lf 864793388674187322) (lf 140200551866543) (lf 140200551866543)) (node (lf 135805324288167) (lf 7453232278088559411208) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408215) (lf 8781695104366632828964) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2483101701) (lf 83571944095768) (lf 8781695118660283990078) (lf 2483101701)) (node (lf 11611185285) (lf 94563637493788) (lf 11611185285) (lf 11611185285)) (node (lf 7047028745) (lf 136347495596104) (lf 7047028745) (lf 7047028745)) (node (lf 8523800663) (lf 6494001588452941152268) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187979) (lf 123154631229492) (lf 1187979) (lf 1187979)) (node (lf 792728653582860428) (lf 1144037459110920220) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839151123) (lf 9372063008604333998182) (lf 5839151123) (lf 5839151123)) (node (lf 3326211) (lf 999900282278887444) (lf 3326211) (lf 3326211))) (node (node (lf 1237015) (lf 1035940071326973963) (lf 1237015) (lf 1237015)) (node (lf 16644571321) (lf 1116994970222805044) (lf 16644571321) (lf 16644571321)) (node (lf 140202833862863) (lf 828743704423596040) (lf 140202833862863) (lf 140202833862863)) (node (lf 3424565) (lf 7305703371390492999706) (lf 3424565) (lf 3424565))) (node (node (lf 1279039888305586188) (lf 8043555118842196099096) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691421857) (lf 8043699252721969889338) (lf 106115691421857) (lf 106115691421857)) (node (lf 8121032777) (lf 855785093397463048) (lf 8121032777) (lf 8121032777)) (node (lf 3440993) (lf 972881984257245222) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221798021) (lf 102258473926667) (lf 13221798021) (lf 13221798021)) (node (lf 7046750217) (lf 136347495333916) (lf 7046750217) (lf 7046750217)) (node (lf 1679437) (lf 1144050653250650184) (lf 1679437) (lf 1679437)) (node (lf 136905775325369) (lf 972886380558991372) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214731789) (lf 918836587893719098) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 837764094328520748) (lf 11879702695) (lf 11879702695)) (node (lf 12618104419007622332438) (lf 118757323137046) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293453) (lf 828747003898052630) (lf 3293453) (lf 3293453))) (node (node (lf 1261025489527685140) (lf 123151745466379) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 103916399583387) (lf 126450682888244) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890961569) (lf 7305586267904576503816) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408193) (lf 972874287273082912) (lf 3408193) (lf 3408193))) (node (node (lf 10671579287) (lf 7527109335172172431384) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933595545760) (lf 9150593969139103825978) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8523735143) (lf 7453376393276635529224) (lf 8523735143) (lf 8523735143)) (node (lf 3482023) (lf 1044936280029069354) (lf 3482023) (lf 3482023)))) (node (node (node (lf 684626317392527492) (lf 126450682527755) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745468587) (lf 1035933474257109020) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 9371981929517390020684) (lf 1695823) (lf 1695823)) (node (lf 1810621) (lf 6125039689778361270292) (lf 1810621) (lf 1810621))) (node (node (lf 1204243) (lf 105562176667712) (lf 1204243) (lf 1204243)) (node (lf 4362477613) (lf 1008900880974020652) (lf 4362477613) (lf 4362477613)) (node (lf 122610379350219) (lf 118759067918384) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522841) (lf 7305703369191469744150) (lf 3522841) (lf 3522841))) (node (node (lf 119309428072601) (lf 1035951066443415563) (lf 119309428072601) (lf 119309428072601)) (node (lf 35738356244527) (lf 123151745466420) (lf 35738356244527) (lf 35738356244527)) (node (lf 15570862244) (lf 972865489569316872) (lf 15570862244) (lf 15570862244)) (node (lf 3195211) (lf 972868789983297572) (lf 3195211) (lf 3195211))) (node (node (lf 87046201075363972919787536) (lf 1035911484024619032) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161633475) (lf 8486421113790339317824) (lf 14161633475) (lf 14161633475)) (node (lf 909417) (lf 6124985642184786214924) (lf 909417) (lf 909417)) (node (lf 3391869) (lf 999917876343980080) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 891817192172601406) (lf 155653)) (node (lf 123705863905425) (lf 8043699234030272217112) (lf 123705863905425) (lf 123705863905425)) (node (lf 11953832472922519257092) (lf 1008911876090396736) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 860209) (lf 7231790286609372577804) (lf 860209) (lf 860209))) (node (node (lf 1138699) (lf 139647037456412) (lf 1138699) (lf 1138699)) (node (lf 12550791339) (lf 5771952156) (lf 12550791339) (lf 12550791339)) (node (lf 5302214727) (lf 139646433149012) (lf 5302214727) (lf 5302214727)) (node (lf 14093884496544902529086) (lf 8560009907512451268628) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10134659219) (lf 1035933474257109003) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783085) (lf 8486421102795223040044) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610245001371) (lf 14497022075) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293467) (lf 999900282413105174) (lf 3293467) (lf 3293467))) (node (node (lf 7969822186296669536392) (lf 1144037459110920203) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 69823350956079) (lf 1035947767908483124) (lf 69823350956079) (lf 69823350956079)) (node (lf 61029808365639) (lf 828752500516749320) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211601) (lf 972874287541518372) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597575) (lf 83564762955787) (lf 127557845844072) (lf 1597575)) (node (lf 11476967587) (lf 8486484142194890063896) (lf 11476967587) (lf 11476967587)) (node (lf 126457193447558) (lf 112155823800392) (lf 126457193447558) (lf 126457193447558)) (node (lf 1728691) (lf 7305604284502109274124) (lf 1728691) (lf 1728691))) (node (node (lf 95117487743109) (lf 4832264203) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292645) (lf 139646433132572) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510190665) (lf 1117015860944044118) (lf 6510190665) (lf 6510190665)) (node (lf 1148553160883421374) (lf 828755799856988180) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 46731190509573) (lf 126452897726536) (lf 46731190509573) (lf 46731190509573)) (node (lf 1387172460461703188) (lf 9371954890327439704108) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332690001951) (lf 7305541231908302716936) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195179) (lf 828750302701420570) (lf 3195179) (lf 3195179))) (node (node (lf 981871590588432522) (lf 83568655302680) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9371810785588751483038) (lf 9150449853951027707962) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1108016365787996358) (lf 828755799051681800) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3440987) (lf 972874287675736102) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483200005) (lf 1008889888475185176) (lf 999917877820375110) (lf 2483200005)) (node (lf 843815) (lf 1116987273641295900) (lf 843815) (lf 843815)) (node (lf 12175202411205714526218) (lf 136347495612488) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 17114800375) (lf 828759097855049740) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433739) (lf 136347495333899) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 94562832252972) (lf 3288719403) (lf 3288719403)) (node (lf 1531287650685304900) (lf 101164197519368) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3547567) (lf 7453367392674450538516) (lf 3547567) (lf 3547567))) (node (node (lf 84023517438318590189256710) (lf 123154631229524) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1531963) (lf 105558888153140) (lf 1531963) (lf 1531963)) (node (lf 1008928926708908190) (lf 972858892499451912) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408183) (lf 1044936278955327514) (lf 3408183) (lf 3408183))) (node (node (lf 6375612447) (lf 83567715975192) (lf 6375612447) (lf 6375612447)) (node (lf 141300197744817) (lf 1008908577555513402) (lf 141300197744817) (lf 141300197744817)) (node (lf 16644907238) (lf 999900281473581064) (lf 16644907238) (lf 16644907238)) (node (lf 3359079) (lf 972885282792177702) (lf 3359079) (lf 3359079)))) (node (node (node (lf 581639) (lf 112155286536203) (lf 581639) (lf 581639)) (node (lf 1333091880531165192) (lf 102260219002908) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 7315496973) (lf 1144026463994544204) (lf 7315496973) (lf 7315496973)) (node (lf 1153058410315186360) (lf 7305586274501646270484) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 139273) (lf 1035930177937129530) (lf 139273) (lf 139273)) (node (lf 16040452267) (lf 864785692092792876) (lf 16040452267) (lf 16040452267)) (node (lf 16644776088) (lf 1071944680499691552) (lf 16644776088) (lf 16644776088)) (node (lf 3260687) (lf 7010483406417541988374) (lf 3260687) (lf 3260687))) (node (node (lf 101715631349911) (lf 136347495612427) (lf 101715631349911) (lf 101715631349911)) (node (lf 855787295844221098) (lf 1008918473160097844) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1153045214564941984) (lf 6125012661583527231496) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3547567) (lf 8560145022098342395936) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 8486340027006813945880) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 918839882200711232) (lf 4765294659) (lf 4765294659)) (node (lf 17114718439) (lf 8191264170624869285896) (lf 17114718439) (lf 17114718439)) (node (lf 3252619) (lf 118759605272624) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155659) (lf 3441023) (lf 1071961177267748926) (lf 155659)) (node (lf 1008894837821472912) (lf 83568655761432) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1630279) (lf 981890277923536960) (lf 1630279) (lf 1630279)) (node (lf 1007735) (lf 8191020978444014092300) (lf 1007735) (lf 1007735))) (node (node (lf 614411) (lf 864785690750451723) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 136347495497756) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1144034160575987796) (lf 7449731143) (lf 7449731143)) (node (lf 141304358953183) (lf 828752501322055700) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10403111059) (lf 1144019866924613643) (lf 10403111059) (lf 10403111059)) (node (lf 97318457409680) (lf 1008900880974118956) (lf 97318457409680) (lf 97318457409680)) (node (lf 999920078253801626) (lf 118760544362566) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3440925) (lf 8191210135125922136086) (lf 3440925) (lf 3440925))) (node (node (lf 50031738724379) (lf 1117019160754192486) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341871) (lf 1117015860944044084) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563847118798886) (lf 8781388844198808289288) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375445) (lf 891813892295540772) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335443) (lf 837753097467133959) (lf 7305793463174249873470) (lf 1335443)) (node (lf 12013887651) (lf 9371954879332323426328) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 1035940071326974024) (lf 40136939708425) (lf 40136939708425)) (node (lf 958517) (lf 828750301761896460) (lf 958517) (lf 958517))) (node (node (lf 918813498284261508) (lf 5637570571) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 95119232770189) (lf 136347495612444) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510157841) (lf 8486511200076538052698) (lf 6510157841) (lf 6510157841)) (node (lf 17249018081) (lf 7305703368091958116372) (lf 17249018081) (lf 17249018081))) (node (node (lf 83418980732527781374738436) (lf 136348770959432) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228177943) (lf 102259413696564) (lf 4228177943) (lf 4228177943)) (node (lf 105784551419033653416149022) (lf 8559919828922833928200) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391789) (lf 7453205266386399789082) (lf 3391789) (lf 3391789))) (node (node (lf 18143888236565) (lf 1116976278524887064) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 102260353335354) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720617126) (lf 828759097586614280) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162463) (lf 891813892429758502) (lf 3162463) (lf 3162463)))) (node (node (node (lf 11074084997) (lf 1116976279800709144) (lf 1044957173837004894) (lf 11074084997)) (node (lf 126455515504774) (lf 4832264220) (lf 126455515504774) (lf 126455515504774)) (node (lf 13893214411) (lf 1117012562409111624) (lf 13893214411) (lf 13893214411)) (node (lf 2039929) (lf 855785093665898508) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 139647305891892) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 981879282806980652) (lf 3154468903) (lf 3154468903)) (node (lf 52232641470487) (lf 118756652048396) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227913) (lf 972888580119150612) (lf 3227913) (lf 3227913))) (node (node (lf 86871620378758) (lf 136347495596043) (lf 86871620378758) (lf 86871620378758)) (node (lf 11585104751532957843482) (lf 1116998268757737524) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843297) (lf 5682272789415183171592) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 1044953871141371930) (lf 3391803) (lf 3391803))) (node (node (lf 4228112407) (lf 981868287690702872) (lf 4228112407) (lf 4228112407)) (node (lf 106115557105825) (lf 1008908577555529786) (lf 106115557105825) (lf 106115557105825)) (node (lf 15973564586) (lf 7305766411889671651336) (lf 15973564586) (lf 15973564586)) (node (lf 3285391) (lf 999917875672891430) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1630343) (lf 9060401180) (lf 1630343) (lf 1630343)) (node (lf 1333122667527847944) (lf 1144016568389681180) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 121509793849485) (lf 1117004865827684428) (lf 121509793849485) (lf 121509793849485)) (node (lf 1040507) (lf 6125012668180596998164) (lf 1040507) (lf 1040507))) (node (node (lf 9731940489) (lf 105562176553024) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 8486367059599694495788) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 118758396878886) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 972867689532129302) (lf 3162391) (lf 3162391))) (node (node (lf 119309428007063) (lf 1008926169741606923) (lf 119309428007063) (lf 119309428007063)) (node (lf 855786745484361882) (lf 5772050484) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6913024035) (lf 972862191034384392) (lf 6913024035) (lf 6913024035)) (node (lf 3162439) (lf 972886381901168672) (lf 3162439) (lf 3162439))) (node (node (lf 35736342732825) (lf 864774696976515096) (lf 35736342732825) (lf 35736342732825)) (node (lf 5570617411) (lf 1008911876090298432) (lf 5570617411) (lf 5570617411)) (node (lf 17114718383) (lf 1071975467697684488) (lf 17114718383) (lf 17114718383)) (node (lf 3449251) (lf 972881984928333872) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 83571943604235) (lf 1044942878038360132) (lf 77978150488493595035746308)) (node (lf 1008911880453030032) (lf 1116976278525345816) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 56630687899719) (lf 9150566950839874437184) (lf 56630687899719) (lf 56630687899719)) (node (lf 1007699) (lf 7231799293808627335180) (lf 1007699) (lf 1007699))) (node (node (lf 1663115) (lf 94563637493771) (lf 1663115) (lf 1663115)) (node (lf 59926672416805) (lf 1035940071326973980) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714443) (lf 1117019159478976596) (lf 16040714443) (lf 16040714443)) (node (lf 140204310388959) (lf 6494001592850987663380) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14161240211) (lf 5637734411) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 981879282807259180) (lf 1466419) (lf 1466419)) (node (lf 14832853197) (lf 5534653800828964536328) (lf 14832853197) (lf 14832853197)) (node (lf 3178785) (lf 8560172038198548529174) (lf 3178785) (lf 3178785))) (node (node (lf 85232590831888008332066826) (lf 1144050653250650123) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117051) (lf 1144050653250650164) (lf 140200686117051) (lf 140200686117051)) (node (lf 131407277777095) (lf 7010510420318724866056) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490133) (lf 972886382169604132) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1089541) (lf 83571943997464) (lf 8781541996272953114686) (lf 1089541)) (node (lf 3557138469) (lf 864785690750451740) (lf 3557138469) (lf 3557138469)) (node (lf 7047028805) (lf 119852807913544) (lf 7047028805) (lf 7047028805)) (node (lf 8121147479) (lf 8191075021639542636556) (lf 8121147479) (lf 8121147479))) (node (node (lf 385055) (lf 119855827861556) (lf 385055) (lf 385055)) (node (lf 103915728511117) (lf 1144034160575987740) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839167571) (lf 9372063002007264231514) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 882806691967041556) (lf 3195139) (lf 3195139))) (node (node (lf 83572884127876) (lf 112155958018059) (lf 83572884127876) (lf 83572884127876)) (node (lf 1396180759026647062) (lf 981886979388424244) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 123710025195727) (lf 6051198663690790535176) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522861) (lf 7305658335394219212826) (lf 3522861) (lf 3522861))) (node (node (lf 1279039888305635348) (lf 774702703623634968) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926222913568) (lf 1116994970222919738) (lf 175926222913568) (lf 175926222913568)) (node (lf 860263) (lf 972874285662470152) (lf 860263) (lf 860263)) (node (lf 3342687) (lf 1044936279760633894) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221601413) (lf 9060122652) (lf 13221601413) (lf 13221601413)) (node (lf 7046750245) (lf 119852807651356) (lf 7046750245) (lf 7046750245)) (node (lf 14698537163) (lf 1144037459110920264) (lf 14698537163) (lf 14698537163)) (node (lf 206716307144808) (lf 118759604977676) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 7600842271574581133446) (lf 102259413696523) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 1144008871808237612) (lf 7449468967) (lf 7449468967)) (node (lf 65426780905495) (lf 720658412006014998) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195149) (lf 8560289130689348747284) (lf 3195149) (lf 3195149))) (node (node (lf 13745439023113) (lf 119855827861590) (lf 13745439023113) (lf 13745439023113)) (node (lf 105016045559963) (lf 5771952180) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025212065) (lf 6493929528659879837704) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522875) (lf 7305658338692754096160) (lf 3522875) (lf 3522875))) (node (node (lf 10805829783) (lf 1143997876691959832) (lf 10805829783) (lf 10805829783)) (node (lf 141300197630113) (lf 9150566947541339553850) (lf 141300197630113) (lf 141300197630113)) (node (lf 892973) (lf 972885280778911752) (lf 892973) (lf 892973)) (node (lf 3408241) (lf 8781695105466144456742) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4899151881) (lf 123154362794012) (lf 4899151881) (lf 4899151881)) (node (lf 10994466657705893576714) (lf 105558888153116) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120960038027404) (lf 9150593979034708475980) (lf 120960038027404) (lf 120960038027404)) (node (lf 208915397509228) (lf 972862191839690772) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 11879456905) (lf 105562176651328) (lf 11879456905) (lf 11879456905)) (node (lf 4362477615) (lf 94563637723180) (lf 4362477615) (lf 4362477615)) (node (lf 12765696388194831515674) (lf 101166881923120) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326231) (lf 8191102048734865047574) (lf 3326231) (lf 3326231))) (node (node (lf 119309428007061) (lf 1117012563684425818) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565801365676) (lf 136347495596084) (lf 105565801365676) (lf 105565801365676)) (node (lf 1900708) (lf 828750301493461000) (lf 1900708) (lf 1900708)) (node (lf 3342663) (lf 6494001601647080685604) (lf 3342663) (lf 3342663))) (node (node (lf 87045020344130017658339344) (lf 83568655663128) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161584323) (lf 918839882737614912) (lf 14161584323) (lf 14161584323)) (node (lf 7449976937) (lf 5682263784414951669772) (lf 7449976937) (lf 7449976937)) (node (lf 3187075) (lf 7453376415266868084784) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 9060401163) (lf 1044943977549987910) (lf 1335429)) (node (lf 2886000675) (lf 1035911484024733720) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 9371954901322555981888) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 679987) (lf 6125012663782550487052) (lf 679987) (lf 679987))) (node (node (lf 80999653353768227677749252) (lf 102258474123275) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532859376786292772) (lf 119852807913500) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 647245) (lf 1035947767908483158) (lf 647245) (lf 647245)) (node (lf 1153061708850118878) (lf 972868788909555732) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 46732801122323) (lf 119852807815179) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824099) (lf 9150566939844758159404) (lf 12550824099) (lf 12550824099)) (node (lf 53332690034775) (lf 6124949611188743929864) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326241) (lf 999917874599149590) (lf 3326241) (lf 3326241))) (node (node (lf 120407194820755) (lf 864774695634042904) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200551866527) (lf 864793388808405050) (lf 140200551866527) (lf 140200551866527)) (node (lf 128108608413863) (lf 972868788104249352) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424599) (lf 828755801064947750) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630585349) (lf 83568521052171) (lf 972886384317087812) (lf 4630585349)) (node (lf 94569074278532) (lf 94563771711516) (lf 94569074278532) (lf 94569074278532)) (node (lf 12101532526851584983048) (lf 139646433132616) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1040503) (lf 828753600296828940) (lf 1040503) (lf 1040503))) (node (node (lf 1187975) (lf 126450682724363) (lf 1187975) (lf 1187975)) (node (lf 846773498580123788) (lf 1117019159478976540) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6107586627) (lf 666607519493423112) (lf 6107586627) (lf 6107586627)) (node (lf 3350935) (lf 1044936278552674324) (lf 3350935) (lf 3350935))) (node (node (lf 47830836387863) (lf 9060401236) (lf 47830836387863) (lf 47830836387863)) (node (lf 136352328261784) (lf 1144016568389681204) (lf 136352328261784) (lf 136352328261784)) (node (lf 140202833862815) (lf 7010429355525432049672) (lf 140202833862815) (lf 140202833862815)) (node (lf 3473717) (lf 855785094605422618) (lf 3473717) (lf 3473717))) (node (node (lf 1302559) (lf 8486276976612030644248) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 9150503897146556252218) (lf 106115691389105) (lf 106115691389105)) (node (lf 991337) (lf 882806691161735176) (lf 991337) (lf 991337)) (node (lf 3490145) (lf 8191210143922015158310) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1105927) (lf 105557411463179) (lf 1105927) (lf 1105927)) (node (lf 3288637449) (lf 139646432870428) (lf 3288637449) (lf 3288637449)) (node (lf 5167996997) (lf 981896874993287244) (lf 5167996997) (lf 5167996997)) (node (lf 141303956185305) (lf 972888579582279692) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3288473613) (lf 102263641767994) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 9150422824656682041388) (lf 12819243183) (lf 12819243183)) (node (lf 136904298930329) (lf 101165405528090) (lf 136904298930329) (lf 136904298930329)) (node (lf 3326221) (lf 7010456384819777716246) (lf 3326221) (lf 3326221))) (node (node (lf 1261021641035644936) (lf 126452897726550) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015911276715) (lf 136347495497780) (lf 105015911276715) (lf 105015911276715)) (node (lf 141302345441441) (lf 972859992011096072) (lf 141302345441441) (lf 141302345441441)) (node (lf 3440961) (lf 8560081971703559094304) (lf 3440961) (lf 3440961))) (node (node (lf 12819095707) (lf 837753099212242968) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595480224) (lf 9371954898024021098554) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7449927759) (lf 972886380290555912) (lf 7449927759) (lf 7449927759)) (node (lf 3506545) (lf 1044953872215113770) (lf 3506545) (lf 3506545)))) (node (node (node (lf 684626317392527492) (lf 136347495137287) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102815948431523) (lf 1116998268757737500) (lf 102815948431523) (lf 102815948431523)) (node (lf 647243) (lf 9372062994310682837068) (lf 647243) (lf 647243)) (node (lf 17181671612) (lf 828750302298767380) (lf 17181671612) (lf 17181671612))) (node (node (lf 1543675923) (lf 105558888153099) (lf 1543675923) (lf 1543675923)) (node (lf 401453) (lf 1035922479140896812) (lf 401453) (lf 401453)) (node (lf 122610379350171) (lf 118759067967536) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162395) (lf 972874286601994262) (lf 3162395) (lf 3162395))) (node (node (lf 119309428007049) (lf 1035951068926492768) (lf 119309428007049) (lf 119309428007049)) (node (lf 69823350956091) (lf 126450683002932) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892455) (lf 8191075019440519381000) (lf 1892455) (lf 1892455)) (node (lf 3244363) (lf 8560036937906308562980) (lf 3244363) (lf 3244363))) (node (node (lf 106113677910169) (lf 1116976278525247512) (lf 106113677910169) (lf 106113677910169)) (node (lf 1613893) (lf 9150503900445091135552) (lf 1613893) (lf 1613893)) (node (lf 7449944113) (lf 6272559594774731063308) (lf 7449944113) (lf 7449944113)) (node (lf 3416479) (lf 1044953872617766960) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 118760007991358) (lf 286725)) (node (lf 123708011454617) (lf 8265060162915189489688) (lf 123708011454617) (lf 123708011454617)) (node (lf 13758931139) (lf 1035933474257272896) (lf 13758931139) (lf 13758931139)) (node (lf 1657385143260479536) (lf 7305577262904345001996) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 106507) (lf 139646432673803) (lf 106507) (lf 106507)) (node (lf 12550758563) (lf 119852807815196) (lf 12550758563) (lf 12550758563)) (node (lf 6375989323) (lf 1008926169741606996) (lf 6375989323) (lf 6375989323)) (node (lf 14093884496544902398014) (lf 6125057704176870785044) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10403094675) (lf 1035933476740448320) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766673) (lf 9150503889449974857772) (lf 106114751766673) (lf 106114751766673)) (node (lf 120410684874907) (lf 122058139721822) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326235) (lf 1044936278686892054) (lf 3326235) (lf 3326235))) (node (node (lf 7969822190145161576584) (lf 1144037459983581280) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 69823350956063) (lf 1117012562409111604) (lf 69823350956063) (lf 69823350956063)) (node (lf 56631493189671) (lf 7305649318299359805448) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244369) (lf 8560081973902582349860) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1204363) (lf 83572212072472) (lf 130856380727406) (lf 1204363)) (node (lf 12013838499) (lf 9150566928849641881624) (lf 12013838499) (lf 12013838499)) (node (lf 126457663250566) (lf 112155958018120) (lf 126457663250566) (lf 126457663250566)) (node (lf 16510501042) (lf 972862191302819852) (lf 16510501042) (lf 16510501042))) (node (node (lf 112711552868493) (lf 112159246352436) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511147) (lf 119852807929884) (lf 103915728511147) (lf 103915728511147)) (node (lf 630857) (lf 1117019159478976598) (lf 630857) (lf 630857)) (node (lf 17249067257) (lf 972870987932844052) (lf 17249067257) (lf 17249067257))) (node (node (lf 46732801187861) (lf 126450682888203) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716796102272647188) (lf 9150620983040286703660) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 69825364451415) (lf 7453115184498247565320) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244331) (lf 7010483408616565243930) (lf 3244331) (lf 3244331))) (node (node (lf 981886983952621706) (lf 981868287690506264) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1144019871287591070) (lf 9371810782835944980538) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1108016365787996326) (lf 7231889363602151653384) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3473755) (lf 8560081975002093977638) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630683653) (lf 1008889885857349643) (lf 1044953874094161990) (lf 4630683653)) (node (lf 95668720124038) (lf 1144008871808172060) (lf 95668720124038) (lf 95668720124038)) (node (lf 12175256455500821782538) (lf 139646433149000) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16712130791) (lf 7305703363693911605260) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695883) (lf 136348770959412) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 918828887084269612) (lf 3288719399) (lf 3288719399)) (node (lf 1531287650685304852) (lf 101164197568520) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3383707) (lf 8560172037099036901396) (lf 3383707) (lf 3383707))) (node (node (lf 711652314142883974) (lf 126452897726548) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638576050203) (lf 981890277923356724) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144037465621479582) (lf 8191020976244990836744) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3424567) (lf 8191210137324945391642) (lf 3424567) (lf 3424567))) (node (node (lf 2080595991) (lf 918817891967991832) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744801) (lf 1035930175722389562) (lf 141300197744801) (lf 141300197744801)) (node (lf 16040681643) (lf 1044936277747367944) (lf 16040681643) (lf 16040681643)) (node (lf 3408231) (lf 972886382303821862) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1122439) (lf 9060384796) (lf 1122439) (lf 1122439)) (node (lf 1333122667527847972) (lf 981886979388424220) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 12249124496039062568972) (lf 981896874993303628) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1153058410315055288) (lf 972859992816402452) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3288604689) (lf 1035930175722176523) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 864785692227010604) (lf 12819226791) (lf 12819226791)) (node (lf 136354476007576) (lf 118758262661156) (lf 136354476007576) (lf 136354476007576)) (node (lf 3293455) (lf 972865490508840982) (lf 3293455) (lf 3293455))) (node (node (lf 119307817394327) (lf 139647037456470) (lf 119307817394327) (lf 119307817394327)) (node (lf 855787295844221082) (lf 1035940071326974004) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1153045214564909216) (lf 828747002958528520) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178821) (lf 7305793446681575456800) (lf 3178821) (lf 3178821))) (node (node (lf 8191210140627843104918) (lf 9150422813661565763608) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033730115) (lf 105558754000960) (lf 5033730115) (lf 5033730115)) (node (lf 16040911055) (lf 8560199052099731406856) (lf 16040911055) (lf 16040911055)) (node (lf 3375481) (lf 1044936280431722544) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548875) (lf 3473791) (lf 891820490707484740) (lf 548875)) (node (lf 1008911880453079192) (lf 981868287690965016) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 47833655337027) (lf 1035933474257289280) (lf 47833655337027) (lf 47833655337027)) (node (lf 974931) (lf 8559955859918876213260) (lf 974931) (lf 974931))) (node (node (lf 1155211) (lf 94562832187399) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 139646433034268) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 1035951066443415636) (lf 7449862223) (lf 7449862223)) (node (lf 141304358887647) (lf 7305649324896429572116) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12013723795) (lf 1144019867797536832) (lf 12013723795) (lf 12013723795)) (node (lf 864788446912544912) (lf 1035922479140995116) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990912328639266970) (lf 118760812798026) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3473693) (lf 7305793441184017317910) (lf 3473693) (lf 3473693))) (node (node (lf 50031738740763) (lf 1144040758250029158) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341855) (lf 1144037459110920244) (lf 8523341855) (lf 8523341855)) (node (lf 108203214755541699262988326) (lf 6272640657369000624136) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391829) (lf 118759605174308) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597587) (lf 837753102634795032) (lf 972885284402790462) (lf 1597587)) (node (lf 801734203301724323) (lf 9372062965723380514840) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 7047028807) (lf 1117004865827602504) (lf 7047028807) (lf 7047028807)) (node (lf 2023543) (lf 7231844329804901122060) (lf 2023543) (lf 2023543))) (node (node (lf 7527046280383705464964) (lf 9328820276) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059277) (lf 1008926169741606940) (lf 103915460059277) (lf 103915460059277)) (node (lf 794641) (lf 9371954915616207143002) (lf 794641) (lf 794641)) (node (lf 17249018049) (lf 972874286467776532) (lf 17249018049) (lf 17249018049))) (node (node (lf 83572884127876) (lf 139647037456456) (lf 83572884127876) (lf 83572884127876)) (node (lf 7986274327) (lf 918836583665713204) (lf 7986274327) (lf 7986274327)) (node (lf 105785658228184424664121374) (lf 5534689829625983565832) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3440941) (lf 972865490777276442) (lf 3440941) (lf 3440941))) (node (node (lf 18143888236557) (lf 1143997876691763224) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028272) (lf 981886979388538938) (lf 175926223028272) (lf 175926223028272)) (node (lf 1908841) (lf 7231916385199915925512) (lf 1908841) (lf 1908841)) (node (lf 3244383) (lf 909828290939273254) (lf 3244383) (lf 3244383)))) (node (node (node (lf 13221568645) (lf 1143997877296545816) (lf 1071984269159415912) (lf 13221568645)) (node (lf 1035923583015338118) (lf 112155286732828) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410282221763) (lf 1144034160575987784) (lf 120410282221763) (lf 120410282221763)) (node (lf 1693419988264583272) (lf 882806691430170636) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1433759) (lf 864793387331960843) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 1008900880973856812) (lf 4228243499) (lf 4228243499)) (node (lf 47834326425623) (lf 675621316220600340) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260681) (lf 8560199058696801173524) (lf 3260681) (lf 3260681))) (node (node (lf 86871553228934) (lf 136348770959444) (lf 86871553228934) (lf 86871553228934)) (node (lf 11585104749883086422042) (lf 1144019866924613684) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510338081) (lf 5903633718300100444168) (lf 6510338081) (lf 6510338081)) (node (lf 3440955) (lf 7305649331493499338784) (lf 3440955) (lf 3440955))) (node (node (lf 6375596055) (lf 1008889885857579032) (lf 6375596055) (lf 6375596055)) (node (lf 106115288670369) (lf 1035930175722405946) (lf 106115288670369) (lf 106115288670369)) (node (lf 1654954) (lf 972881982243979272) (lf 1654954) (lf 1654954)) (node (lf 3309935) (lf 1044953871946678310) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1122313) (lf 5771591691) (lf 1122313) (lf 1122313)) (node (lf 1333122667527831560) (lf 105557948629020) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 121509793800333) (lf 8486484170782192386124) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007707) (lf 828747003763834900) (lf 1007707) (lf 1007707))) (node (node (lf 10805715085) (lf 105557948629003) (lf 10805715085) (lf 10805715085)) (node (lf 3288719405) (lf 9150449846254446313516) (lf 3288719405) (lf 3288719405)) (node (lf 12765696389844703002698) (lf 1044926381270302758) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211543) (lf 828753600967917590) (lf 3211543) (lf 3211543))) (node (node (lf 101715631349909) (lf 1035947770123173978) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953559227) (lf 119852807913524) (lf 12953559227) (lf 12953559227)) (node (lf 1594330349826490402) (lf 6051252706886319079432) (lf 1594330349826490402) (lf 1594330349826490402)) (node (lf 3211591) (lf 8560181050895361425440) (lf 3211591) (lf 3211591))) (node (node (lf 53328528777241) (lf 9150449835259330035736) (lf 53328528777241) (lf 53328528777241)) (node (lf 6644359235) (lf 1035933474257174592) (lf 6644359235) (lf 6644359235)) (node (lf 140203773452495) (lf 8560289124092278980616) (lf 140203773452495) (lf 140203773452495)) (node (lf 3473785) (lf 8560145030894435418160) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1106053) (lf 9060122635) (lf 909835988728627270) (lf 1106053)) (node (lf 1335331) (lf 1143997876692221976) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 9371927879724791709760) (lf 56630687883331) (lf 56630687883331)) (node (lf 1007667) (lf 7305586270103599759372) (lf 1007667) (lf 1007667))) (node (node (lf 1155085) (lf 1035922479140667403) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 1117004865827602460) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972615) (lf 1144040757645852756) (lf 14966972615) (lf 14966972615)) (node (lf 140204310388927) (lf 828753600833699860) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7748434236364146507923) (lf 9060401224) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 434227) (lf 1035922479141011500) (lf 434227) (lf 434227)) (node (lf 15101305037) (lf 5682227753418909384712) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 972886381230080022) (lf 3211553) (lf 3211553))) (node (node (lf 85232590957989897477251082) (lf 774702701744455704) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140200686117039) (lf 864793387868880954) (lf 140200686117039) (lf 140200686117039)) (node (lf 131407277777063) (lf 7231871349203642138632) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539285) (lf 999917875538673700) (lf 3539285) (lf 3539285)))) (node (node (node (lf 872488965) (lf 83572212432920) (lf 999917877283504190) (lf 872488965)) (node (lf 3557072901) (lf 94562832187420) (lf 3557072901) (lf 3557072901)) (node (lf 4899512329) (lf 123151745450056) (lf 4899512329) (lf 4899512329)) (node (lf 991351) (lf 828752500785184780) (lf 991351) (lf 991351))) (node (node (lf 647215) (lf 119852807651339) (lf 647215) (lf 647215)) (node (lf 103915460010125) (lf 1035951066443415580) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 9150621011627589025888) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 891813891221798932) (lf 3227907) (lf 3227907))) (node (node (lf 10000416900) (lf 981896874993221643) (lf 10000416900) (lf 10000416900)) (node (lf 136902151184537) (lf 1008908577555300404) (lf 136902151184537) (lf 136902151184537)) (node (lf 140202833862875) (lf 6124985639985762959368) (lf 140202833862875) (lf 140202833862875)) (node (lf 3375413) (lf 8191102050933888303130) (lf 3375413) (lf 3375413))) (node (node (lf 1279039888305635340) (lf 774702704428941336) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691421881) (lf 1144016568389795898) (lf 106115691421881) (lf 106115691421881)) (node (lf 8121032807) (lf 8560081958509419560968) (lf 8121032807) (lf 8121032807)) (node (lf 3375457) (lf 1071957877524906022) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074183301) (lf 3489890315) (lf 11074183301) (lf 11074183301)) (node (lf 3288653833) (lf 123151745187868) (lf 3288653833) (lf 3288653833)) (node (lf 14698504387) (lf 1117019159478976584) (lf 14698504387) (lf 14698504387)) (node (lf 136905775456473) (lf 1044936278015803404) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1187857) (lf 102263910105146) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 7084387488397454164012) (lf 7449600047) (lf 7449600047)) (node (lf 12618104422856248672326) (lf 101165137092630) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3244301) (lf 8781695095570539806740) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768329) (lf 119852807929867) (lf 18143619768329) (lf 18143619768329)) (node (lf 103916399648939) (lf 119852807815220) (lf 103916399648939) (lf 103916399648939)) (node (lf 141302345490649) (lf 828744803935240200) (lf 141302345490649) (lf 141302345490649)) (node (lf 3350935) (lf 8191102054232423186464) (lf 3350935) (lf 3350935))) (node (node (lf 12819112095) (lf 7084387477402337886232) (lf 12819112095) (lf 12819112095)) (node (lf 7121298999747529801888) (lf 9371927876426256826426) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7315497005) (lf 8191237149027105013768) (lf 7315497005) (lf 7315497005)) (node (lf 3441009) (lf 828759099868315690) (lf 3441009) (lf 3441009)))) (node (node (node (lf 79791760533807327459983364) (lf 123151744991243) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994520702000933650442) (lf 981890277923356700) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 990904631520952460) (lf 9371954907919625748556) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2105565) (lf 8559982885914686996500) (lf 2105565) (lf 2105565))) (node (node (lf 11879587985) (lf 105558753935371) (lf 11879587985) (lf 11879587985)) (node (lf 401455) (lf 94563771940908) (lf 401455) (lf 401455)) (node (lf 104576584825607806998102042) (lf 891809491497566256) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3408153) (lf 972870988067061782) (lf 3408153) (lf 3408153))) (node (node (lf 101715631349897) (lf 1144034160575987723) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564735) (lf 139646433132596) (lf 1564735) (lf 1564735)) (node (lf 15570862244) (lf 7231844327605877866504) (lf 15570862244) (lf 15570862244)) (node (lf 3490121) (lf 828753601907441700) (lf 3490121) (lf 3490121))) (node (node (lf 87046200935750735069642768) (lf 981868287690866712) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624729795) (lf 918839882871832640) (lf 13624729795) (lf 13624729795)) (node (lf 909421) (lf 5903624713299868942348) (lf 909421) (lf 909421)) (node (lf 3219847) (lf 972886382974910512) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 123154362793995) (lf 1071965575314260038) (lf 1597573)) (node (lf 3422871587) (lf 1116976278525362200) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821735768159698950) (lf 9150620994035402981440) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 111830139851395718072385586) (lf 828747003226963980) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81000833945388945089052676) (lf 105562176487476) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532859376786292748) (lf 123151745450012) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6510207049) (lf 1117012562409111638) (lf 6510207049) (lf 6510207049)) (node (lf 1153061708850118846) (lf 8191102047635353419796) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 29139004497941) (lf 119856096297032) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824083) (lf 9371927868729675431980) (lf 12550824083) (lf 12550824083)) (node (lf 69825498701915) (lf 6493884492663606050824) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424553) (lf 1044953870872936470) (lf 3424553) (lf 3424553))) (node (node (lf 120409073901723) (lf 83567715778584) (lf 120409073901723) (lf 120409073901723)) (node (lf 864796144299262110) (lf 8043645209526441345082) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 135805726941383) (lf 8191102041038283653128) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490135) (lf 828759099599880230) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409392645) (lf 83572212531224) (lf 8191246189211708604484) (lf 1409392645)) (node (lf 1368103) (lf 981879282806915100) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 119852807929928) (lf 1663051) (lf 1663051)) (node (lf 7986798679) (lf 7305658327697637818380) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302673) (lf 126453166161972) (lf 1302673) (lf 1302673)) (node (lf 846771849111306380) (lf 1144040757645852700) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569923) (lf 666607519896076296) (lf 14698569923) (lf 14698569923)) (node (lf 3449251) (lf 1071957876316946452) (lf 3449251) (lf 3449251))) (node (node (lf 5838675991) (lf 5772050443) (lf 5838675991) (lf 5838675991)) (node (lf 16644513944) (lf 105557948629044) (lf 16644513944) (lf 16644513944)) (node (lf 140202699612367) (lf 7231790284410349322248) (lf 140202699612367) (lf 140202699612367)) (node (lf 3506485) (lf 891813891624452122) (lf 3506485) (lf 3506485))) (node (node (lf 2214846491) (lf 9150359763266782461976) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389089) (lf 9371864826031473524794) (lf 106115691389089) (lf 106115691389089)) (node (lf 860233) (lf 891813890416492552) (lf 860233) (lf 860233)) (node (lf 3514795) (lf 8560145025396877279270) (lf 3514795) (lf 3514795)))) (node (node (node (lf 73735) (lf 9060286492) (lf 73735) (lf 73735)) (node (lf 7046832165) (lf 864793387331960860) (lf 7046832165) (lf 7046832165)) (node (lf 5167996941) (lf 1008918473160163404) (lf 5167996941) (lf 5167996941)) (node (lf 141303956185273) (lf 1044953870201847820) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 139277) (lf 102260219002891) (lf 139277) (lf 139277)) (node (lf 16040468655) (lf 9371783753541599313964) (lf 16040468655) (lf 16040468655)) (node (lf 16644833497) (lf 118757591572506) (lf 16644833497) (lf 16644833497)) (node (lf 3162383) (lf 8191048005539336503318) (lf 3162383) (lf 3162383))) (node (node (lf 1261025489527668744) (lf 126450683002891) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105015911276699) (lf 139646433034292) (lf 105015911276699) (lf 105015911276699)) (node (lf 1153045214564942040) (lf 8191029983444245594120) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3473729) (lf 891813892027105312) (lf 3473729) (lf 3473729))) (node (node (lf 14966579355) (lf 837753099346460696) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933327044768) (lf 9150620990736868098106) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449927727) (lf 8191246156226359771144) (lf 7449927727) (lf 7449927727)) (node (lf 3359091) (lf 855785096081817648) (lf 3359091) (lf 3359091)))) (node (node (node (lf 79174032212100) (lf 136348502523932) (lf 79174032212100) (lf 79174032212100)) (node (lf 11611234467) (lf 1144019866924613660) (lf 11611234467) (lf 11611234467)) (node (lf 647239) (lf 119852807929940) (lf 647239) (lf 647239)) (node (lf 2089087) (lf 7231844334202947633172) (lf 2089087) (lf 2089087))) (node (node (lf 1812111379) (lf 105562445103168) (lf 1812111379) (lf 1812111379)) (node (lf 4362477613) (lf 1116987273641525292) (lf 4362477613) (lf 4362477613)) (node (lf 121510733373595) (lf 1044931878425788464) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195163) (lf 855785094336987158) (lf 3195163) (lf 3195163))) (node (node (lf 6789122479188201341064) (lf 1117015861950873696) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362592303) (lf 136347495612468) (lf 4362592303) (lf 4362592303)) (node (lf 61029942616135) (lf 8560009900915381501960) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342667) (lf 828755800930730020) (lf 3342667) (lf 3342667))) (node (node (lf 123705863954585) (lf 1143997876692123672) (lf 123705863954585) (lf 123705863954585)) (node (lf 46734143692867) (lf 9371864829330008408128) (lf 46734143692867) (lf 46734143692867)) (node (lf 909361) (lf 6493920523659648335884) (lf 909361) (lf 909361)) (node (lf 3441021) (lf 1071975470382039088) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p37103 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac0168246a3db03c4188512180d644828f5c22323d30ba489951e783aa0352392c0bf0186152a372c72504ed02e637280b8a3cb013484751e3805a008c0a75141a282028252fc38314bd478616f8310a3bf0b741d451dd875a07d28edc76d0d911af602f808d0d7a47128ecc3eb0891475e3b7877b8fee1dea89bc09305b203523b8c0f704191b8e05c913702891b7e05c86df0dc61fd43f286c90ee201dc0048418a3ab01ac16d80d4a3a710dc25851d18186473e069830ca39b0eb4537424d80d609328e5c037014147260618310a38b11f402f83eb2389471e02f91c58862106a374c6e90171470e0b884e0a383017c0ab8144a37f02fc8dec0cf061946ee1bc81f4a3731b343c351b7819e032412351b58dbe02e23f0c7fd0fc2187a8d9c3f1081546c60ba812e8873017c01e843900ed46be1d58310a24f02e489381faa35b0a2c18451ab8de21c02897c015017244bc35a47298f661ca28d4c105234f01a40f18148a34b048408f8b308ed71f943b5414b80d2052a3bac7570ee9468e1de8310a343193419f5141a28202e28cfc151067d467602982ad0dd7089411e46e18dc202e2095c03900be03840d680770dd604aa8cdd179076946668a681f4a32f017c06c809d00ee465636686d684e70d1c139519389721474278516d80d645b28c8c0cf2309463e0458272a31b099c39087eea2d318a48b4518b85f60ed28c4c37d075d461e405874d8ffa1d328c2c0bf062145de0789176a30703dc18851818f161d5c36e517f80ae04d236dc7290f661b6a8bec0f105660c228bdc2db0621451e04780f10566451a8bcc7eb0eb91ae639480150f661ae28bbc2b3061945d616d82468ca319448b9c6750fd21ff43fd51718e7a1c863ed8720a2df01a4082814a8d871b0c3ca516d85b644828b5d0cb0aa145a63188650a2cf202c3d1c7fd0f451d2e3a588090eb2459618083ae8fd71fb43f546e78dce02e28b1c79f0f7e20423c7c7fd0f1d458631683190649457e1d79105a20a1d2a343c63b0a461a1a8aec3190645456e18d838b0695201e4048807221d1bae37587f70d954566314831906961d2c40487e70ca1455e0ee83a8a27f03b489f515584ea1c9605c912f0e491c8e3fa8722a2a70134040515181a2453e06983a8a29b1c64366c7e50d99452e404874a8dab1fdc36a51498d8e1a1a8a3c053015545163fb8724a28706fc0d780b9013e450636f87f50da544fe047804901551af63ba80b90d7a1ba289ec6e3017144ee3f28770a273013484246f18fca1bc289bc6f10fca1b8a376c7f50dd944d6173913380d6091a381c7cd0e0544c63b6871480f7019c03d46ff8fee1bfa3b6c7f50ed944be3fb86e0a25b1c540fb5127a24e1c520d3c091034d44ae3fb86eaa25303a40fa41ab812204340d551278fea1b7a892c0bf01820ea2891c06b05ce448611182468fb3181c360c6c10fb1447e3188685223b419c327511b80da0fc42125119803e00c411e51178d0a1b1e40386c70ff31fe433a5069812206aa3a4c63120d10e8e24b855e87430e8c06783a08d8b1b143a450f1a1e21d2a88ac22b0c4d444e09f82451de51b0e36187f0a22306340da510f8c6243d2886c7e90e731ff439c46bf8fd61afc3ae83aea21718ac25a84c6a21318fc20a84d6a20f428401951058d8e1d62881c551220318ac25a87bb0f22131a87fc63d0d0d43f63ac874390121d0a87dc30120f143e63c787fd0f7143de0f883b0a1eb19b4343473b8e760ec435f875ca1e7201c878c8090e6d43be19290a38cea428c39d46538c52194a876c5150cf943ae09f8332a1d30c5c12283308fc71f8c30f50e78e1a1e463f687908f431e844048708a1cb191434f46f98d861be2871c0751ab943863d487bf0ea5437e3c690dd90121e8286dc61f0f4a1fb43f150d989ae435e3c6879990121e6286ac70d21a71fb439d50d18c8604fc26c50cf85c60a22866c51508a611c2865c7eb0fda1eea864c6a70cc9431e31e83830661431631584b50989430e00d802f08154306113822506d542fe11282ab051142f61ca8366a177019c07a807a8103019c04050b9821204ba83ec3f720f942de2178ddca16b1ab433550b386e20daa858c0bf01861512857c6ab215b0dcc33e50ab81860344106442180da1082854c7730de71f3437944238846429e2cc8626a14b078c0a750a38fda1ffa850c2270c4d427e0368491084142763228542a13705bc09750998cc205ec27450978936035284ac51708e9424e0ec8544a12300bc09b508f81e6019c0bb807a80fb03cc033817900f91eb63fa87aca11b145c23c4215817a0324108420f842a02fc107508b8c8a199a844c0cf0421421e03380f500fd4216033807ea10703dc1e78310a10312c43b687f50f0541fe16f85f2a0fb02542488458a0f70764105820d0d62155433e454780da0fc421145438a8e03442a150798cea0ebc3fd87fd0eb541de27790758cea1e8440487f8a0e708a41445071853a41be33a87310fb62002836c5170cf941ae31486310cda16ac2d685af0bb241a6328868520cf1f9c832c809100d418e31486350ca5418608a81a4a0bf18a42e08654a0bb18a431b8652a0b718a4329861106454166338831b06f20d22127c22905c2093a82bc66f0a3a12e4277505585fe175414e5053848a099a327c6290c9d414625384ab18e9) (ReplayFast.packedGroup 6 0x22404592b2a55f022404592af11ce19c445e862d25614ace45e92b18ff20c648a5834ea55f1824956c36f0cf94aae044808b06ee0d341ca88e6a5534a2c4a4460b85020d92304c87b0c162414044808d253a1c2438990dd255625c433784f50c1219d2305d2970c16239c1ca86a10a364ab4044808d0cde13cc3d492a70ff5182e33892970112023404592a9069a0d3c1bb860b0d421fe428d90dd09e64ab64b892ab8952145449d52a98eaa19d4953c62b12914a961b792a391ce22f4950c319069d4a7e8b98652a53b02240439298a5370224043887b253307c40db52978c8a262c317895f10f6252425a86530fd21e3c2639295824e22f2949c5af25230ff42b9528f83d20f6a946c7eb0ca50d4618d838b06a14a2e25b84f4a2af0b8c1b09156a513023c07780d4a50f006c11e52858cf611c2917c5150a1d3d1e0fa922f01393c3602a80ac9dbf3b7c0e38f0c9dbf3b7c76e81cf1e8d3b7e0e681c903a23b7a786c1cb03923c32941c6d50edd4a060d9809ca4ff00f4216841b23b7476c03b527d9fee10b47f9527b8a26145c0d2801b015949e602480aca4ef024429d853701aa49d601081a4a4e7076c08681a28acf140c83045618ace19dc2b05271813a48bc0fb526f81ea49b60279084a4d7037c0218463014149a60d181a7022a1422933c4eb0a89167e2cf8626a4cb0b7418752638d5a19f2930c1d704150fe61fc86268dcb022c16783470dc9497e8a4840a87ab0f541e6867ca4bb12dc277524181ee490292dc4810ef1496603481e101a9456e02b915b0fbd495e1e4867ca4ab00dc21b846300ee494e8ca809ea4a343f41d7524f8bd61a72926c01b00f544b6376912ca4970b7c184524985be0c328f3c06923cd491e1e1924585ba460a921c2d1227949061e18310a47f07941cf523d877a0b74188523b8726035284bc1e5212d48e61f28418a46f04140a7523580b6102a919c149005e1082918c1f7013e48be36a8716a44f126c913509785d6425a916c497084d48ae8a681f6a453125c21052278d364842912c3190691488e231809ea443030405f839ea43f0c8c39c875b075d48762ca8428a4370adc33e43c1878219f290cc31b0696452c3fc521787e2108290ac66109c9484e3bc912ca4230bac2f9520f8d2619f2906c145235606528e5d1cb073d47661a28192a3a7013403d4f6b88fe3daa8e5c2eb0d39471e1f2841aa3831e0c25851b58d360bac1d3519783c205328adc02d026d456608081bf0da61b6437e871b032607d41a283ab073d45261fa8626a287072c3bc469185d61a441d3508b8d4e422a8a0c3310e861cda363c6c70d05447e025807aa1ff04140a450a58cc21712848c01f212120260439140900b19b48a448038c6e4562400c0db2285108e03684228d7b121435e4273811609ca3ffc0e523a51ff604691d8825703fc09547f7810e465a3a4c66d0e9101fe036807e8feb07048e047ed88fe471a3f2c08723951f8e338915a8fbf015c11e47db8cda447a3e8c66d21fd1f3e03490a480ef017c03b44f78cde13da279c66f09e513be33784ee832702240c940a1810e028213ac08b04e906560448194833302240cc441b80ca106a04ec0870139111604684448833019420c441f80ca107a20ec0650839065e0448196828b01840a24443811a110a223c08d088d027e043809e8147021c05143278c5a0c9a192c62d06490ca63168328899718ac26544c98c561322263c62b098d0c8e316832284ef022c13b4449811a1122341c66d0d050d26338834889eb19bc27a44f18cde13c21a8c67106a10d3e338834e869b19c41a6434b8ce20d2a32ac6290ca9131631584c48d0b19b434246898cda1a223e6c7ed0fc51f263f687c88f3b1fb43ce47478fda1d1a38fc7ed0e3d1efe3fe87de8e5b1ff4396470b8ffa1c2a35bc7e50d6d1de63fa91b48d671fd435947658fea1de23b1c7650ec51d563b287548e831d943a047358eca1cd2389c7650e251bee3b286fa8f7b1efc3de47a98f7e1ea23cfc7bf0f3d1e563df87948eef1efc3bb47118f7e1c423e5c7db0f951e063ed87808c3f202430f47c590121f123abc7570fa11ed63ab87b48f171d5c3c547b38f661f3a3d8c7cd0f611c6e3e6871a8adf1fdc2b746b58fee1ad23b4c7f70ed119d640286748ff7200c33a47df8ff619d23e1c8010ce91aee3ff86748c3f1f7c30f456f8f8615ba00ac6bb00291ade35b80148d6b1ad400a46b38d660052902c1bf2409482e076804900f545d60359174a2bb18b48ae51938cde464a343c66d0d0d433e04990cea173015c85c50bf812642fa22cc09508b102ce04780b2815f023c057424b80d6092a124c06b04910a260498288a0e7024c839414f80d2053a041c067010502b604780ac8157023c05540b1811e02c20a4c069029141860489060834b02440d241a38122068a0d4c091035110960368424884f01b4213509f87ee427a843c04d210d4826027807c849f01ac127516f8d5219f20b0c16122dd051e03481d502ca051a903c15122dd481604480ff035a064a901c73d0e631f6c398520183aa0536034814ca3ff1ac483651fd8d620dcc83651fb80a204e28fcc1d90ab20832214c06d085147de2ac91f583b215228f9c37106d10f7e33b867b07b10f5e1ef867907ad1dfe3ab877ea3e3013485d51ef8da61bf63fa86fc848f)) (q (ReplayFast.packedGroup 6 0x1e38287030e521b64139800701394f062768198a6030b1498053bf80c2073c37353bd8222053a906c1c7020206b40a9920ca77703b484253b9904620ec0938828a76f4edc42a812310cd4ede090811f11554ed63d081b6a767192434e53b18c66193a9d7c6b121594eb60258080a757183c3089360a753075c97a53a78c32131a4b8c5cf12e217229d2c45308ed4e8e2ba857300b621ea9d0c27b0b954e7e28f84eea73b0e0c1d8539b80aa02ca851c62d21454e6632386af0cc94e5e77c8f9f065a3f7a7edcfdb1cae0a3c7f353958f3213629c2c095011e4252063c0c7018a025404986470c8a4e129c9c12122154e461bb869ea71f0a4c7214e1588be117470a538d805244ca9c5c3210c4d4be697c8550a713081c0c15387a0ca1a129c2c5f30ba14e0e2a286a29cdf39f473781af1c014dc62899370a6eb4dd41925381811e024c15e537f862e047c192537d862e0c929bdce79035e37e2710c62907161d22709ce131c3a0cb471048e791ce19d2851d0a322b94de63f493778e7245729bac7410fe6194a9b9c63726d94dbe31b936ea6e3025404885370a194dbe338936d8c524a7a457c5af0ae921ae9ae883e90b3048c41fc4b7098d209e41388591056049c41f48598242047c4574827904e2164091886aa6d707bc74153698c8643aa9b3c73f0f2a131a9b2c73f0f2a442a9b1c643027e048426c90d7098d4d86263935f864a4d763a08796a6b7023c04982be8fb31f643e1535986f20e2c4875357857a4d5606280bb06214d469a8864ea6a719c43df53418e824d029a8c6c50fe54d3e04a80930b9d4d3618c90eea697147c2785195806e01dc8ca87e4a6931b0c26353478d821f0a482c9050d754d1649d84c4a68719ec1f053418fe6193a99fc1b11c650a6631687390f7e0a64194533d845a189a99dc2230491475e8eb8448a67304043715337811a121c3bc533584c63ed2999c2d303a244f2998c0dd01ce3462997c0f1055202ba996c1dd06c2068a995c6390d094ca607b932783ae0352992c0f72647076406a5321886e3ad298fc499084d4c7616c830ca6370894144531983ae0b741e1839ea62f03cc8e953159cae00fc75e505b8fd6416a403c8070fcd4c4e25b84f0a6234bd406a809106d54c3e22f845d1c094c3617f9078a617181c36087eea3b7476c20c5309a2ce13c2983c3390ccd4c1601b845f013d4c0e2768442a6030a3c9804f13886e3c4a8d5c15523554c0604e86db231d4bfe38186d9013d4bf616e839ea5f71d8c3d552f98f7a1fea97bc0e508fa1b8a97ac09305c60352979c55504214bc608990688dc7018437151ab81fa06c40e3819323560512977c05b00654bb6354869ca5d70c1c1b980a705794ba6162821b051a09d2973c1db021a053a493c491124d0c4e0ee836105c60e7a185c31301820c2a972d0d30eb94b8e1c592e1a0ba419c87a52df87c207848ef52dd8bb616d430352dba0ca1a0a951c377251d42fe25a90bea52f1a1c94ac5510f7a204285fc687098e1e4440649918d5e19f2099c139003604ca4c5c3fd098925ee17183a692e30b9485f495f8d5e252619b8666924f0fdc21448e78e2606e2304c9270c1212ac4bd48bd80aa11ac43dc3f308151c3e18b874106451826493894911ce4a5c4c586ad0cfa18243878089010e22f49514609929218ac4af84b50c12131c94a887a8c1318244c8866d12771e543fd48e7895625ec47385170a261e9449d897110f61e4420084b7252a132296cc51f0aa113de29384f6a5a712d495cc78f09894a5e304899125721fa43f3878f0f464194969893b252e25c44a492cf0966131496bc3fd21994b561be834ca5a74ae43f58609132218a433692d18ba61aea967c5150c62114c28485c90bb2146c34152cd862e0e0c19943f58aea15cc02d83f508154b2e3a790d322c14b2614090b2a54b4a9426352c78f221d3a957c515255d4ad62fd8682a553147c27952a58f2a4a6e3f88652a51b0224046928b096e1e94482c791098d225e31886528f4f1fa432946098c121a9c4c586a912f61aac482895f0c6a1e9c386929a8f4f1824353928d13151826304897b0f4e25c428992a88f4f1e9c33792b50f5218244bd8517127625242e9862b0ff51e9e95a87a70f561d5439892a50baa225c951867ca54b0224043808b0cfa4a8c44b829f05fe4a9448252a38112022c1b892a2a58b021c04582fd053d4b0e1b8867ca58345e41d852bf8fd6417295ec2ff053d4ad6304897b11ce4a5c4b892a9a5524ad449d48bd8ea622f443d87112577049c0dc52b98b7a193c31a895ea56b129c49352a98c1225ec29b92a9255f114c28452a988a618244bd85370a1a188435081dd0cfa0d5493452978112023495448e78112023428992ae8c130224046860911ce4a5c3a987a925694a5e43d88e70c1202240469297120a4a7438490dd256b174c49d8515255f4aa44b852ab86ee0ec294bc8e70c124a5c044808d25561a8428d92b50e12437427989710a2a4aba95ac089010e06e445e812712914abe2e9893a91cf4abc473887b0112022c95a8897215e22f44828319253a0d3c95bd14b0e114ad62ea8608a55f182433e83710e1d4a9e14085ca8e1f175444b46098c124abc48292a711ce1c3c33e52b38cea1834329470f810e022c94d83710e1e225c45e8731046a0a82953d2a70ce2) (q (ReplayFast.packedGroup 6 0x34bc65e805d103a258c197832d00ce352c65e8748865f162416a913d2276107c1f783ed065e0cac327861f0fcd4ede2ac8d4489ab019c69d84d51a6605ec6a244d580ce01ac69b8d4700d234bc69d806d03d206049ef85530aae1374217842b0cfa4f5c6a5858909aa16b432493b7065a34f29ebc06700d207a40c085530aae510440c867d004a005c205842b085e13746978d3b017a0084a12841509aa4f5c2618501212a173c15780aaa84b1764033806b1a6e01a46978cbd12c60cb43a4cd3d0e921a6c4b344d59312251c4ae84cf09aa1324361864ea7af164c9eb8626801b1dcc89d86f3227a00340a253f9a7f236823bbc7770fe1506e43f81f11211200604488009e571ce41944e318042005c09b4e259c4a3cac0d88e309c4b06cc0d68e24a80b187430884d6a80718c434153f388a617229f3c2b506114f861df8212a7bf099426f53dd87d6110a99cc1c7267149d60649274a7af0084011832106de0cea9dbc0cb01920edc1d350d78fd21ce419150459a2e34cc68981af1a61345e68b8d190362358a68bc1b3035a345a40dc067010e023440d8d2108d637024a1c81d0dc50996822894304ca198486b80cb017a01b403593b71f5a0c449eb53b7819602f40358067086210ac6c98dbd0ae20c449f35103a87a36fa86bd0451286099433088ed019602f4035831106024f847cf4ee180da019c6df842f1b8d206603680671a9210bc6a042659032435c0648943017a09940a8821300d601a48818eeb04b63b82881c15100d601a4010801702b204d4734825b1cc1435e132815100d2019c0108017103204d49db8d2e903320649f98264a19301b403480671ac210bc6ad4def80da019c6bf842f1af1099613288199bde506c255895908734f6c4bc942527bd09964a180cd019603241328417074e24bca0188ec882f191486442659286411432d88ed1242244c48b88a3062e12d420b93dd06461cfc3ca87bd098a154439b80e911460c5c191873d0e42190c40c806d00d601743a1879909ae136423f814304ca16ac4924265848a0cc41bf83ad0ef2414c13286c90871105e48984b50c860c5c40c805d07fa13149ed878d0f2e1e3c49287430f321d043dc824509ae136419183250aa20cc423f841702860504022823301d20dfc8974943a842250c19b883512860cdca10943692871abc4a186650c8e506c6f78925280a01aca1d8fb2928750840358067220604642e189431242244c49284af0952245c88584b50c7e1e343cc84d7082e4f8486b8d93288b00f403b93e5880a1da436550d7928624842548911019a032c06480bd00d64f847d58fb30ae215149f28515061a42bc2a449438b86440c08c944521ae12ac4a150d78956435aa22c4372889501e25a9108a1af25644bc84b52212435c2645103a80e440c2e184ab00da25644bc84151d6d440ea03942100d2019c41a8921122605fc48b81e92205511e489812710bd501ea2393e100da01ac7d68431280e244aa23c06b00ce4f846c9544580da019c2158dbea88301b4a209443886210dc761544180da019ca1fcd41085634faa0ac06900ce5052a1ec431086e403aa1dc58320514126036806700ea16fc6f04def80da019c6f790490876377a6f7c431085e37baa1cc43120355086822941d82a21382822c069283a4114a1086af2872198c41a941b122e04fc78e5439a08a50740358069106a4f849f98ef2a857048c2655421a83a0ce4a105045a83a019c0359045283650ac3538663287601d4a1b504580da019c6f48431208950de2558844a83b50dca0e941b28560cdc353866300da01aca1c943d08624f847e3543d80d6019ca1dd3e11b3950e606580bd00d64f84476831106023e92a1bc06b00ce37a47e6825b27c24132a1ac317243d50ce1888db0a8630c041da53e18b864f842559424a4ff0f9493f542f80da01ac0338d991ef33de412e8fa0a7c3170c9f0542d84a2094c6da54299b3a50a47bd542b819a03242a4542984ba3e92a13c245128d506e06680c9283550961228978a847019c6f44fbd87063ef2a10d41d2045507e122895ca83b0334064941d0d4e1522a0ec0cd0192199ca0dc6450a9150660338dc2a82b3b8ca0a8d3b00d2019ca0bc1531aad50560348ee300ce35d2771cee302ae05647314ee39cfa055477154138042005c09a5411819202f4106540f9b8a3c140aa8ebaa81b24f409188b0a5b74b6c3db540b8c8e16aaa04c78f2216501e42f812711455016036901aa8070e0c2a49008a803176c34153ff87061f449fec3af27f71d8c40953f984a236da9fbc73906494fd607e86e2a7e704fc48b53f19ae209646b953ef819602f41884f5184b6098c7a853ed86de0f729dcd3b727714fae7588d3904b63a529f4d35d22c14f9e6c282511b594f9603580671b263e7c12e8f76a7c7095c1298f80a7c3091449253df80da01ac2dc84151f954f76118857aa7b701b403585aaa7b301b40338dbf04a63e329ebc06d00ce36fc12b8fe2a7ab12d49e990d721a14f4e091910aa7a3007489953cf8d9e1dcc2188419001201da9e6c625045d47be0ed816b02911c1606f81cb036213b491191ef0e094f2e0278080a7931dac3be53c7893210a27aecf5d04ae3d629e2c5e70b494f0e235930187e61162382c0ff03620652008d1152265001e1a3828f000e064c00280112601) (ReplayFast.packedGroup 6 0x10e471280ab056e3cfc4b5849e903f0fa41108159099a19ec33c85690aca146c40f443980da009400b92750e2e141421c8e58909319ec33c84cd0aca146c2b483e9044205640d9881f90461374433886d10fe12d431a84d70f3e4a6a266c849103e088403684cd1c4a1dda266c67b0cf20fa4824849f07a2133240fc3e900da01ac38b881f1c7e21d4665c2571c8d332606580c906aa0e7a43ac06b00da38fc33d80cb017a0f441848253056238e2424c3e90442056408c806900ce05fca1b481f844206cc3bbc4ab10e91c5e06480bd0042005ca1280aa899b032c05e93e6893f512c0368f83285d0fa60368067044236fc1f48ddd099a35e424f854d00ce01b40348d5b038203f40a981450de21c6437a87b5019202f401080e903ee1c5c0d981ad1a4a35a40d2927b09d619f42ab8ddf090214b224fc06700da01a46ad82211b7e0fa42668d79038203f40a981450de21c6407484ab03ee06cc69280e900ce01b40348d5b038203f40a981450de601ac6cc80bd00ba005c055828b093e36a415484ab094236c440f82c70171127e074806700da01a46ad81c101fa054c0a286f10e321bbc8a2806b1b320324010808b059a0874371918f093e0d140fb81a3035a35a2269c1b309a51c1605e8017055a02aa269c0db013d133603680671bba05ec035806d00ce36640348d5b019202f410583bf065a37321f4c06700da0fa46ee4439a12a102a1f4c06700da10e411080691ab636fc1f4815102a635e42ae855b019202f433e843d8796082a1f4c06700da10e40348d5b1b7e1c143bb85591bbe073c26984cd09020fa4330865b1bc24f6c2d9884887d3212c40a843d00ce01b411080691ab603f40358d99199633246df80cb00ba011c21a864f21061f9c6d8821f058e03ac89e86b706560fa430f47778e0a019c03684390a9a36fc1108d7901d21c5c3bb4839894e20e23bbc4e50eee376e356906c8e0b019c03684391b7e088406680c9017a0094010801702f650cca1d85530a26145c6ef81a5081611640568d691ba2376c69280470e0950ce033806d1b7e10e40bd8d7900d2356c26e85571bbe134c21c86a90d62019c0368ccb1992032c05e94330c0617fc94f87bf1212264c40583ad0d0950ee110806700da36fc21c854d1af203a433e871780ce01b40348d5b038201ac6cc80cb019250ec0fb87170dfe0cb46e683b7073e0d141aa92051ad150ee03680670366349406480bd00da019c0108017035a50ec0555231836648c2824c0170046486c11e4777907601b40338025002e20e420584011ba110e6033806d1b7e41246ee817b1af21ddc2a7945f0cc2196c21c545f80ce01b426f8ddc8eef01b403393df1bb910f62dd864f0eee10f2824c06700da37742738661209250daa2ec06d00ce35de6bb842b1af15156217945388563762a20c42b1a4546c62158dae8cbb021c16380dd0dd1107e2158dbc8443107c03382210cb91d269968d6684431d241108021002e46c4a20545180d2019c2158d58883f10dc20f500f8526028220fc43104421d2421d806d201e41043308ec302ea1392110c2210e92008400b91b1083d513e035806701d235c292bc763075d426e3bd84449a8737ec69ec2571bfd331e12b825d1d0d32fe1298e8a92d74fbc1e8c3d124ad107e20f822100ce10c42178d4900ce15c469a806700d634dc0348d2f04a20cb469c8cbf1a79107e4b5806d00ce350421d8ecb00da019c20f8d40998b19840bd84e4997f0ef49f7496b8442350c3a4458b8bb6162a4b3c6c30ca920663a083288cbb38c469d432f9a7610c475b4221844225ac2458025002e102c22d881900ce1d2428d806b00d210c42178ee11a76364c6628cc71aae206c65f81cf09a235d4074854f2136159432e86a900ba0cb44b1832f12cd426e033806928a2355a65fc171282525ae033806d197e36fa40cc749044201b401280170816145c28a846924ea20642188eb7202e3cfca0984ed02e225ac2a78f5e9033019c01280170816145493a84690a2e34ec6e08d67282613b40b8896b0a9e35d23a4c22100da5064a2a909b289e1d2426a8437103240f284dc51b213651742189452a8bb032405e816f0419426e01080172136158277dc2571df5516e327910da21a0c92a2cc0cb01921ac435483a6a8af095c7f2432f865e1f6aa2ac06d28aa10c4764545580ce3512a0cc06d283210c480c545380d2019c6bd8d5d0a9e51462688958a89f01b40338ddca89b3f3c12b8ffca8970bb412b942e9f07094c7c14807900e45a2a24c025002e145c205543b9ad250961b881a2a7b309446d853d78c8a198a6c7c06b00ce0b1c1628d8ea76f4d049be4e8f819602f418642219c62088265fc06d00d610c465f4d4b88623d9a6a1c175282534c6010801702a204d265fcfad087640742b893d8997b1fa439c937c903315c41298f948e9301b40358fc689ab10ec8234221844201b40338d4108763b2ca20841f80d63a642b882531d1d0fb601280170815088621880671a8e12ac26a822104ca139c6a2422180ce01a46978d3b019a01749db8d3303823514a20881908fe10bc074866107da107c1108087011a02246898d431a6214149e1441f80ce01ac69b80cb017a0b4c1638d3d234634e2110c1c101721c6c0e0813f06820eac0fd421f8442087c30f43ed80ce32fc0358d3700d2)))) (q (q (ReplayFast.packedGroup 6 0x103ca278d9b1a3a12ac0468867082625ac6c8441380ce01ac0bd8d710382054407e80210826051437186f10592363c38c8d9503ee06b49968d648827219c033806b02f635c40a880cd019603242688d9f08260b241658d951b461a6c2a485570cfa260c1db83a48827070407e80cb019201ac033805d12f207ec0fb83ab075a06b46ca8d65074e3324907440f87da0f4c382880702f6019c4ac9449081e37bc2b8896b1ade09446b9440f900e009400b83d312b2102c22d822107d21c144a1944908ea13742a6842f08fe054407e8067103a103c26884cf0486104c68d808d011237946b585570e2e19f268dc0e9038203f402e89791a330c040fd441384420fa41f68705128603a40e0847f02a203f402e8d19011a104c4bc877b03f607dc1968443035a0ebc97d84f09a33019c4b58db2903b03a40e0854d103a258c0a286f1065a1b8c38c82c703f61afc32a495987d20f4c255895909a24f7a665c45b0815250e4038025002e102c40383ed08d225ac403846b0e0a0fa403580671286021c68e8d1f085e34b42b882511a35250e403846b08b60f4c38283ed02f60fa411080c900ce00844a18d731a3211fc6f780eb1996073c0e38d7d1aae358a665c03f00ce01ac6b882c700ba202414985711add250e403846b08b60f4c38283ed02f6054411080fd07d20324035806700ba00840e08ccb1a3a347c23f80e909560b1c4a1897909a207dc6958d171aaf14140d24ccb83820544110803f01b612ac9184983817a005c1b880aa9287070407386e288271bbc20986e0900f0fa4382880700ce250c8d882c707a60fb40bd945d01ce07040a8822101fa01744c19441199610ac25581fb12f2022c6d3919d0af1332e033870512860fa418091b093070fa4382880700ce250c8d882c707a60fb40bd945d01ce07040a8822101fa017404381b312f212ac0fb49798e321c5437887790827104c0a249438e0a0f4c1f6817b02a20fa4110806728ba070474793ef0af20a2c1d582b3288200fc40dc1b301b63d1a403c06b00ce10ac6cb47498986189a1e9c3e908620f4a35ac1b3035a389a266c12712790f4e1e98067099a01ac6ce832d1b9e019c110811900d206041f4842b09563754422944928b215a2266c06707d210ac6ea874928920fb435a806b1b3a03241968dcf28b2157c8da84cd100e36d2266c4cd07d9201e03385ff1bd91d261f682150d6b01ac0338d9d077e0cb46e744e78f7a1d821e9c06707d20f4c2158dd487a7019c11081531af6054406480bd041a08841f6806702a635eca2484e707a60f2c33e44e780ce08840a881531af6032405e820a87db088403383ed09ce1ad40aa8dc28d6b139c0348f0289cf019c1f4806909ce10c46ab44e7844204641f6941502a20fa403381550d6a13446e285592842139a35ac3ed281a08821f6c3e90442019c382842b1dc236f41f680450ae236121f6c3ed08b6206c0338705044201a46ab80fd07d211fc2158dbd100e073c26889431b5a25e437786d50e923b840358d93019602f402e85711b0a086435a83eb1b8211a423583d51a42037c8d680a087db019c38283e908560fb46de481b8e0a019c1f4842b1b7a206c22d83ec9287019c0348d5700d6364c16380eb1285201e3a4870500ce0fa421794191b8a1564255826512fe019c6e280691aae01ac6c9806d065a201c6dd49798e921c1403383e9085e506411080691aae03f40358d9300da0cb46dd84391b8a1564255826512fe201e40389830d361a646e485890b5a25e23a4c70500ce0fa423f822100d2355c07e806b1b26046406580c9017a01740bf8d75102a070407484ab108a1d24378832d028a36ec2688dc5199602e438d81fb03ee0eac0d683a724ee359a665c06700d6090c6c9474980ce01a46ab81c100d6364c02e80210e3244f40fb82d3059a06b46dd87491b49219e012801708de102a382c43107d110e60e784d102890fa603683e9087250f41f4806d08721c1421d901c8e0b01b421c83e900d63eb412985711f19127e12b8fca88731c141f48439099a219c2b8849e998b0a4c04e4867899a01b4035843b1f96095c7fc470587d201b440f83e900da10e46628704903f10dc21d90408e0b10dc81e44cd879e4fba21cc3e9087201b40358f5504a6096c7a78f6f0ae210dc7b3443988720fa41108159023201a4033882303020fa41108159104610dc21d877709ba219c436887f096a18d432792b90fd110e611081b307d201b405e806b00d2005c21b84391e023bc470b8f0f015a11bc4b58efa88730084064822107d210dc21d84cd034a06cc21c806d017a01ac00b881f1f5a38fc7e18fcb10ea02ac4b58ccb0e0a127a665c87512d615c415c481f8442032401083e9086e13340d281b300da207c7288e5910ea25ac6654875804a005c28a840a9093145423a481f819200840d283e900ce088408c80bd00d2005c056881f109205fc9dc48498a2a25aa40fc81f017a005c056843700da11ac12b8ff0903f2124064802103460d1403688750942207a43ac08d04ae3fd2424c06d00420b1c16982cd1fd64cb47ec481f817a005c055828b03820384036805d0dc2451412b849f04821c148c78fd8899b06b403680bd00d6005c7128f351e7e3d24056846f12d6095c79d443987d2088403680bd002e19e433d84cd0aca212440f81ad086e) (ReplayFast.packedGroup 6 0x527e09089d4a93b1344706549b872a35aaa4cd35f0995525e1288dfaa92b00748ba54938a461a0aa48c19f073a142c31086a0a91f09142c8548d84620ff4864548b848a10547d04cc183e20ed23cfc79f0f2a18ec25a8523198152263b1918aa90f08c42ba5485896a520e9b3937c8a0f141c31353458c564d12a40c123133d435e86b905ca8ff4d7c9e9547d83e207b44e7547b8c8a1a72a3cc317064551de1fd8626a8eb206433a547386de2642233c09b08cd1c3e3878674a8e3014c056546f85da0ae29d2d3ab274951b61c1932aa8d7137c7d8546984620c8aa33c4c10342142aa32c6231b51518e39f87410f2a19d430a84c8a463049c918502fa06210ac8174d6b9ad61a82a30d0b306ca07740d2545f867605fa86bc31721ad517605482bca8b3439c88554558c8e16b2a28c52709dd513e06883a6a1971544865864ea8970dcc4c854498d4e3fd2a20c015125d50ee00a892a91db005447652238706488aa1bc6290c5a230aa19c1dd0749139e27383b4a85f00bc00f8134a84b4574a10d35d098950660918324a337466c32954118e721874191540d8c7a0e0c34254018d561a729f3d0f124494f7e338934d8c5a4d329edc6490b594f5e1f98572a79f08942ba51ef8b624ae48f7880ca76316c49d853c183b604340d253bb846215e29d2c65326c71fa499fc7390f1e3e0a999c23126630ff42bc532b8e764df293cc39524f14ac62e192b0a65307c40dd52fba17a131a979c5c30ae54b8e49d84c8a57318e4a0052b18c8e1692952c383167d438e09f90e2935f049c09189aea35713448d55297824e4a5a660c4c50856135a26ac4d51981437e25b928b21be131294dc52719452676093812313394a5e0f89281a6fa4b941da5179876a45e43275255896a495293dd0d30f49074e0e983dca4f31aac8245277a196195293ad2a121e24572938c52306fa07c494b5255824e18d49524cbd997a4172918c74126f9443618b8127221a4172911d2c120b9483e204823b0af13afe7598ebf0d023aea8f7c7eb22d146d6314862b16e946c62ed932aa2fb074c06a5173a1a64df24d4c123024e26a288ec66d0f7e1fa48b448a3802a228a872c1272191217e00a885ea193132c85ed35d065142de00a8912836b07c40da5099a10a05fa839c1f3133141262e386a2a01f049c0f88e829feb19143504feb820e04da7ecce830a9e3b427c1c4c70c3a0c927bcc6712561239e315812711cd3d9e8b986549ebb148c4b540078592001a7a8c63d25c53d3e06d92708dcb072437248038ce2200a21ec0e708791c5e06d87168b1718e42c54f4981ca4f3a7a3cf511eb93cbe03193328d7b039435e4f018082403a32ec0630cb93bee0e593c09dc314549d24e8f81be488a72cc1d925e5391e16e93289c7f12d49b14e39807e4a0227bc4b909ed389e06f925484e70b3c139412b82b204aa3fbc0370fed385e115824a92b311f44ac4def82f221126f3c1df1aad201e078880689a700fc2694de585be420a6e4c10d23dd36f607193309b6f0e0c3e84db383ca46d203fc0f500fd1f9606c87e49b530dbc85e4da78d4e4f5a024c0492775159e0ef85669b4b1a9c8724da385c241ca6cdc08901164a826cac49b1b1f0b9406a4d7d892e485a6b9d0d5064935be336866f12ed35ae31183649ad30bb41ee46c38d86418a6b2c5c30b4e16941738497242e44842bb4d55a0de0a7a6a9c3950d3d354616d824c8dbf1b7c001800f23b534ae111824a9a371aa43504d1780ae04da35ac6b5267e3cba68ac0f70ac13326218881e98af16f42da8c5689ab135485b4cc581ea0c42660cdeb09ab10c426a4983824e42fa4bfc0ed24f125e606f8483101125ae318911d0d0525661f3845d0885250e1d483a706de0daa43ac595278d219e7bc82571f0521160798082907311442e4481d85020ae240ac5db0d0a20343a387c90662186c2c6480785521dde02a80aa881f022408081c7225d04f61f2847f08c6010c93588090dae04f489d841887db013c03d43e981ea020a1e9c0830102030c110c01f08410056110801507d210c403480671ab908860348067002a0fb41f4840f044210c46a79099219108861f4843104420054034806707a634540d9840f0eed0f4e033801500d23304661840f07da0fa41e98867085e4324255866112d625fc6aa86550fd2180c3df47058da611ae3b28444887b06cc662440f802a1c141f683e907a64324a24806900ce15c46a8840f12d63552207c06700d201ac1288d5287a710c4a28401587d210c400a840f07a60fb41f484e500ce1984a2a4413896e131210cc68320ce194a00ac40f0442104c0a988390442104c0a9840f09562114a24881501d207041f4842f08620fb4065806b00ce116c38b843d1a5a36842358de7043236dc00a83d1008a45f46c5421982a60b1c68d401587d20fac0338431085e01ac6d0822102a6070407484ab0e2e34b4207881508fe03f41f680cb00ba36dc1e8917d1b16086400a877f08891c5e01f9230887b0f4c1f68661081e1392209c3e9081e0f4c1f692150862009400b840b0826032405e8def0aba10f4836441389d21984a088dee881f0f4c11083ed00ce05ec3828807081e025c209944910ea49d468b87768827250c403840f012e009400b84750815103e1f4822107da0f4c3828807128611fc0bd806b00ce)) (q (ReplayFast.packedGroup 6 0x582625b8121098e439c888560787b2581616f9324ac070e641cb80d4ac0314dc2b254e986de53a2ab3d5672bb157fe0f88550abfb3ae46e181551e0546ae28f87d09cab40647818e551b863d0475c91ab204557eeaf6830cabf3024404a850e822f18843118116800f037400355f78ec64e72afac4b7099157ce28d8562874b07941d255db847215d2a0bd5db18453b8e7d482531b7535d67718d75282e34eaaf7c3192bdd57c614683ae97af19bc3388bd6a71f09c49124f7f9fae4e3c7bf55e3812a578aaf7c37d069557b616c82df0b95572e2ba95cb2bd7016c2b94e8f80863a3aaaac2272aa957a60ed95e7821a0522af2c1dd20d14a1e0169286abc70fcc019511d8c5244726bdcd7b1d0635140ab8e66abc3091464755df81fa05126bdcd7b1aba05647734d7b82a605546bd43fb87f6116239dc73b064546d631691b4abbb0b9c124544da89a37aa966c63d25994ce62689338abb70de45f155d986fa0ec2a55d4ad2956322a511ca231d81571e1c195c6abaf00e403b55b98bae0a8a9f1d5b91b0a4f8c7bb55d5846a099aae9c23522b95746604837d1791573e0888626ab9b10bc21d8dbeab97173cae2c6eb0ae956e6ae295b8ab930ba412455538c62554a10cc6310431571e1c58ba4ab8b09741288d92ab8712e42939108ab83371c7f382571f6956fe5e5915d16ed3de63168f78ab7b273429389ca9447288c785556f86fa0d22511c1551b9d286eab78a230a4e286aaddca290a3a2882adccf9f27c636b2adbc32122911b7e03286deab6b016409a55b387162e6a8c3cbcb20b2302a344c37d0692461c3444bc19782149c5e155b18e8e2032ad7c1090216189aa05c5c328155696ad28f9f04b636b2879d0f3281956b612290c68dcb087437255ab848a32daad4c5d30ce93cae79587d4ab4f174c32854b98c9e45a4a5c55a584b2098c6c955a387162caaad0c38b20d5567e1228b38ab3b174c9b6559ba2e2414a3ecc3010fb156661808b4cab2f414c5b355958d2e189a91dc64d0b893c3e1c8923a9ab335642188f0ea04f3f942ff9026ab27030405f83a6ab230ddc6b4558f827e3c0aac6c383075d562e25b84b518193eee7f68dcf04ae3eeaa9fd53f0ff155fe31d957f0d054e1e25c9386ab131ab426e8948ab0f18ec88b55859b4e105cac1c4dd067152b625b94aca9cf0e6ca738364ab0308d486b557fa2c61362abec61d09e155163f487e70fe21e3c3cc87bd2a894b8631892e0a72b4e543f3434182a20d023e6c3170c7a1f32abdd181096155e6138829ca70f190c9c35577a6ba1322a4dd53f0e6d4e1e09f949b09e11f4e9c387d2a61318ec25c8527261243d2abac6a71fea55842a25419862e506294ad29521e955ce0aa8efca5b74b6c2a855719b6e43ce8799478aadf147c2918a18aadb55441d7556b85fe4c34a64c7bf06ee1f54a648da4aad30b946d25567a5ca0c92ab2c7390ded558e122858caac31a9c6d2849b1fe9526ea4d84d8aabf124c2a2555d82465472983c645260d556e09f815caab30fe42145557848a3e929afc12326bd55562b9805b0479554e32990670d095546360875ea707034c1729382aa9f126c2a253838d564e0aaa6c1110295552e324869eaa930c045705547a936415aaa2d10b09b2054c2a85489a91219d2aa1c2fd0c0d550617f87d8aa7f4374278553d81b61b5471c553b8cc654e619b84e0aa6f148c95c47dd8f7a1f72a9ac51b04c954ce1bb9164aa6312e428e90d0aa5f10049a25469862a51a2a96d4eb12f70dac4bd8366aa5718e46215529805a00c4261547f824651faa8ac62d2a29549e3e287d2a9c700c4a71552585f6181aa91c231054554860618548aa3f1004862551d862e43baa8dc6b30ecf1d9c20255198a361a82a8bc51b0d39545618b86bb21a6536283ad0752625544e00e803108154a7e95987410646185c308929ea69712dc9a555118b8a15caa87c2ff296154362038578aa17175432855098c7a1a12a83c2fd0539205631e8814aa0b0c5c31b8330aa070bec1d75501802a20d27fdcffb04a23f32a7fc543204553f617e8b12a9f73dcc2a7904ca9c700b426194e2a9f353ac1b245a9884216a2a2bcfb128ae370aa7bc631297153d625484ab16a153ce249849528f52e06a798b890a3a2e02a79c5230a3e2de27b3c6291ecd53c61b38369012653aaa77c09101260da2a76c49b212553ae18e831f00654bde04692f6a1df18b48775465a8ca5392a74c39507b54ace3f992b2a60f1a9c98354e785ca1a7aa72c6ab072a1a82a71c31d0c4d19a62e18668a9c30c5419154dfa7fa1a12a6ec5272805536e9859168a9b308d419154d78b56169ca6ac4990841534ea06838327f953462938682a99f428411e5451897251421d9c1e90765533611a9478a94b19bca5254cb8f7e53063ad83b4837707c4a6081baa993176430354c785260ca22c5c4150b15526e3ce87a4a8f71a9ca3d527986de49e4355949aa98b014405554c38e5a1fa2a60c62d0e1a1c4c86986750c2e0c92a5fc4b909dd52f61c18686a97701d40af54b98c6618d465446518c5219428bcc1f122f152de8b586529ae70c5c08f8d73037152d6316870ea9670e0c83c54b18d7e193aa57c383286952b625c8c82a95712d464f54a98c561efaa53c123098d529625b9344a94709c415f546d83e251b2a50c0ef0155) (q (ReplayFast.packedGroup 6 0x1d8ca3c84d9076a0ec4196825d1ae118664c980cb019201ac1d38fbc842b06d449082152c5a258a10ac619036a2484b13821f0c92262419d892100da2154a0d82151ebd2156035806909a209147774619ac5a2482290c92112120994322890b0a4623ea0dac21f036a227c31788fb21ae08c432987e90f1e330c47a437fa662104a0f9c4e31af506d61bf892103e607c441181b50c5e087c1bf831726ea04640f4864d00d2019ca2f437f8c5e194c3f98763286106d630c851b124218bc02e881720ba1fa43f9870b0ec622c4292851d0a4222d443c837706fe0de444d885503e2466c07586e10daa0d9c0c59299036a00fc442845b23160282442c4a9114d0d9e31186210a1619ec1b34879a1ee215225dc0fd0976136230cc9210c5e194c3f887bd11261fa43c78619043e21e4455864d00d2019c442910a90f32484317821f0c32194c3f887bd11ba0464326806900ce21e246ec31726e9224e4908619043e18bc32987f10f7a1934034806711620c5c9ba8885823221e62a881e928bd218e1c188fa8c3318bc490821f0ca61fc43de80bd0192084c30c88332bfe208a30cc64d067a008400b812f2829136e03580691f9a0cb478e421f843e136c45189211eaa510485b86190d33005448b46198c9a192c2be83ab0c5e194c207c4b50fd21f9c3f895450f1e41943cc87bd0f3e442c862910f2806135c2a8812707ca070c24680e903ea44c420d421f89b6228c7aa8921019a0324355821f0a8a1a64207862f0c421864428c453245d186632987f10f7a02f400b80ad0aa20c5c9ba88790952218a207c4fd2c49087e7aa89211146136c30c821f0c5e194c3f887bd0c42032405e8021002e068c28585110cf614542a880ad03d218bc18b8021002e04dc355806900ce435c9ba8231277205fc11a840f05820afc1de9048881f224c0938850843f02f400b840f06e602ac10f4871831a464a10fc0150c5e194c3f887bd0aa203a4064802120d21f9c3cc83ab062e435c9ba8045043e0ddc0e1887910e221b425c84d921a20cb44aa487980d601a40d681b31c25087e31786490ca61f9c3a1821f0fd1103e31786490ca61fc43de87e70e861fa443c83770aa2087e07488850cde1e643a187a30e9a1ce4314805d062e0cc4199824512ba239425c9057232645848ae922509ae087c1f58485008a0b342074885a1d225ba43cc0c9004241a40348edf0d5618bc32486530fe21ef43f4878f0e7219341d5855103d203a41ed8015067e0544442887911ca2374122910b0252255243cc01522c24574118804512aa4cc443c495580d6019c6cf8f3700ee06b48cc4885802a01b40358067127a2554a0f84130952367c7fa8fc890f3507c86294268c331aac26d8f550c5e24841b783951ad61a8c1ca836f0d5602f432987f10f7a15440f483dd0502492226dc8a31eaa136c44296390c3218bc32987e90e723a6443c563d8462330a43cc64910f2251cb1dc12726f93a6600a84d12c72073c28d8e99122542a693c85089d3300540a883ab00da01ac85482451d323f1a854c2452c4518660a886ab0c9218bc18b86530fd21fbc3f3878f0f961d0c30c893c8207040c07e84c68c3300544ae81cf0a36507c2db833106ee1a8c2ec85910b1a122c30c83ef098e106485495deac7318bc32987e90e724ee49be560d862e5832b1ac31906952216442935191463d54317886d062e13349ba4cc3a6624312442cf551242418c3f4878f0a4615bc45144db9242136cb15456f92a2442c093888489b7228c7aa862f0c92136c4ae8317283e16dc9a8833489b7192445189211eaa18a431785212c6a0c5c83187e90fce1ce43a1833509b612d44a344db99861e6400a84db043e187c1f7841b0ade1dba661c06900ce330ab1acf55114618bc32987e70e860c5c12283349987330c1298322ac630c6c19853958bb20862970d2e1065a4e54831562f80d20cb47824f55ac6a58bcb188649131201b4035824509be3f1a43fc12710fd3a66036806700d636640ba817b1d323d54b1bc1270252453607081f5229a01dab1ad62f12c658c43248989082a24aab19c6f31b3d58c6b1789631296248406680c90a92264cb1384df00d601a47e68f1d2c6220443cf892aac6318bc19690f4ac5f2484132962d8c8a58ae00a9628909f213c2918840ac53245c291892eac4f264c2918962ac4b032401092ad0345588e036806b1f5a13447d9562182aa054c6bf561f9cc201a40338e6904b634ba9a4d3490c9d53a62688004a9b70c6c1bc8330a98f08c413882b8a9834b4c3f4460b86e2182aa05c06d00d6502a490c0151241476e2de82fd0baa536a7fac3e5288910f601f843c8feb054c3fa4f018d5653a240ec3711039037606e8f009cb303bc72c4e3981b638e27a4c6a71fe92f5e3368bd6827b018409e400d80c200326b2c6471ac91fd60e095de8de710dc01e8076800b055c7a484310de61fd4009800523b50a66a6382978ce60a5c14c94c0a98f1efc35d875b21a6531c1da561d860e0c1406a56018d52144cb00535fa7a60c649af561b8eb645927fac6450d3a0bac7fa5619a18656d2b0bc6e90eae178a2f8c6490be21a7ab0ac62b21f5584e0939160ac23016420551118a7a159286ad11121aa4582a73c69f05ca539c1b481130349583e1049602a5834b04327560d823e4dd2b05c5b12b4d) (ReplayFast.packedGroup 6 0xcc0d094f0a343112c29a8508a33f00bc140831f254e173c8598495034211628cdc28106e2207415f80f10159466624a9210a32711342e4515f8a0a424a898c637268251e2887cc37024e2a2287bc1cd2bbd436607286f2a09318dc96050239572049c6484ff59546048c52d4a2d939626940938a0c9437286cadd8a2c9fe71904ab14fc9a2e257527ddc3952ac251246d2836f0d563eea7dec3630ace189a3e2c3170c820914a6c858d0f8a1cda7ddd6071e013df62f285ca9ebf0de482c83af04e251ba7abc3791eab19c483c4f3785c216b2794c39507b13c961d785d927213c662f285a49acb17946b24ef58cde1aea774c0f3041935966d28d6528f53b9e21b8ff29dbf126cb024edd8bca51ea760c49b0926172274cc6490bca169a73dc2452c6139d673a93f91b1539d673a825704a63e1a73acf7d04ba3e9a739c05f00c201946ad4d4f838e06fc6a741f98a9e07e2736c05f01c60b1405c4e658a3e500a718c513034938be33d82bc9c5b0f9c2228e23a792101270fd0c5096a436270ec38b06360d22283c50706d5384e140836906ca044c6f385ce92ab18ac31689c89297384c4a589549c2706cc4aa4d9f836606b470e4d7198420e2c5d14d5f838603a43744d318c820914a6d4ccfa0b20de48af49938d56580c350498fa7f64e724c4c989036206b471749899c4606cc794495f92be381a4aec95d1bf5260e2d585f292df382c73a81af1d05258e73881af1cfd257e74081af1ce5257673681af1cf5255671681ad1c3d2546017814e929706c47924947809a533a49ed38d01a9248612b8e40921700ec03b4909806e02720a2c101028923eead7812e91eb04040ca42838bd20a0c2e548e5a67a0a2246ec4930a0a4c02464c1dd06c249a2461c4311d9522d62499300916308a42cb824891570b2489348a783863b7244fc3eb090a106a44dc03700ed224e2e98af2910b0c6c1a5487f83be068a43cc1e3029921b6018802f2b6d218e0a98e0090ab06bc427c041013d212e35685689083091455b483b8b8615d2170c22905c244ca419c04b026920be0a6814b017e4932414d1b110470c049fe482185be472483f448f891e178a40bc5130a6e142a3dbc2e904991e6e09193f68df71bec3cb461f8926116230cc5db0b6238822c3c4570a11161602d95e28adf202c95a4521a1c213c226dd4c1112d13662c4858120390f56106820b0a2e0f52266d1150495103e0798568878f12141f58418843f03fc0df8194842b04346f34213878e0eec33e41b58d3201740da840f04260994353908b0a361a8410a82651242153c10f4215819202f49f04213899a0854490813f081e032405e8213067a20cc7b081f110450856266813f081e01740358215072a0cfc267cfb1065a401a266c40f00d20cfc781440f80ba138c4519501027e1a9c0da82650a361a841bb8643002a0c5c19987450f1e4f4c48943efa6ca4582121c3772a310856414884b042a20ba10fc06d00d23b9c2688f6c842b418c3f487390f1e4574b1e883a80bb0fbc49080cd0192152410f82431192017483187e720ca133410a405da0c61f9c83286870a46086416b88170f321fa43c7863500d6019c02e8151115612d486294b709b2135c0e080e908fe44f436692e12c650fbe0da821f0486248483187e720ca18d431480cd019215240368069062e0fbc33685230d0e52f410c85d9081e133c19685891e31133e036806b00d23f2477a8585099e187a207c5230c6a103c036806b0b5a251a266d1a1043d0fbe10f824320c61fa43c7856e842b01ac29182150d0d090e10f88b1127a4e94266886c843f1a64490821f118623242918264843f090c10f84db036a2484036806b00d218b43218317027e0fbc132852312a212d409193d31cc6333c7328e610f1a198430f85870b56263a1f7c21f027e03340648549124201a4b13919f1e09090e698821f89b6033406485491242148410f824304ca230c0ba81191296264c42090bf07de0cb4b114243ac56248210fc52109b60334064854912421edc00a821f2c52099210fc17b00d601a4a1b89932c4e230c4a5821f0486242430c957104a24ffa30cc6191211090e1f78821002a01b4035806700ba0eac0a18243065a367cb1b8e9e8487050418b84b5130642fc094824287df12d431d806d00d601a403384d92afe357c77a8f190f3612342c480e10f1e49fc8624243828645346ef8d9f028618ec336832d04860904343880b01d211fc3f083ef225d087e7ab821f1dd11ede290892100d2019c0bf81e90f6e589c461894b108315443dc878f10fe442a3dbc9212c560992290c7b71241136e06680c90a92248471884db0a411ede425884f04c914860348067030a57f4427902289b7033406485491242510429088970fce419434c852309b61a1a290d4411c6203340648549036a01a403385211162258c49e88551082048c73387b71af5215606580c9017a01ac033895f06220e9c4318fba8f6f032405e806b1082084c09183bf1d820cb474e4521924201ac03480670a460994a118fcd1e3a3b440aa884b030207a410fc5230aa21edc832832d0d0d0856b178fb2836b087c49081b5042a09944619351129614840f4855110f21ee2290c2650c5e2484290894b00d6019ca0d885490f31ce43c7963d28f1215625a85510f721eec3e087390f3a))))) (q (q (q (ReplayFast.packedGroup 6 0x36006841880ff48a41148e0f003e01fc6ff8e0b292e58946fc4229a4520fdc1f88e0508e6505421a952b13e10786114847d1c12078484f8e06845308a49f05215803e01ea114c2291bf648540448df503b60774b285215845237ec90a9452ac9b1e2c258521583c2381c90a8e110b2a38048528e0aa42b591c0f08e07045237ec03181bd01a2485416a913d0d9a1bccb265651ac9e37cab23c0e501d2591a9fed3fd0961514e12d8e0e83c308a46fd96511be6078470182d3037a076c6fa808903aa37dc074806328a6344c218847f227a44ecb2c85892cae3842b2cc41b04a6096c1f28df91c1e15c47025657aca237cc1148dfb03c2078c06880cf0afa160c2f98e0f28921712a29d65128a637cab2ac42b247159461148dfb2ca2134470681e52c9d594e05f8082aca359446fb847f01d200149f0cd131c1602fc9f08e00aca308a46fd81d72c9f0cb47015453817e514ab26d2171c09038e07380e32c8f37dcad28d12a93b50dc03d4229817e033c899801d044608a40a8807b1a264854a4e8e108453033c899801d017e08a4a95807a8453344c05f80cf2266088c6fc825d1bfe0c446898e0104ba37fc1e783bd045237daa4ecdf904c20974707949d1bfd58e68998dfaa42b382c0a896391c1e4854700563982a2033c12d8dfb2c72591c6f9563982ae37dcb1c8e00883b134420e5639819e420cb1bc5ff1bfd08a61148e0f1a26038470181bd019e017c89082e1049a37e46fe859d0b2e381c708848d2c4e1b34218890aa93b02fc067859724920c441278373057d08a61148d12a36f0a941864229a36e09841118df8805337cc03780290452172a014c2231bf200a401196370b4658e4a4e8e06ac6f08a46fe82231bf200c40148023278e381c2688e0d1c16126c84b869b2c6e47dc07c564b83c2053ab24c4931c19591e899802d029559168b68df8a3cf03dc8f3564388fa0f9c222564185b637fcb1fc2e92acd58e62cb8e0f018602fc06080bb2c72344cb169562ac73165c1308e0eab9f043cae75637ac6e03d468982531bf60304b1f8e072c720922b1fc0f71bee03d468981570382022c02f80d708620014268890b1c1a1b2436687792c4e0b4470192271c2158e601880c3085158de23e847f2c6738244938e06ac630ef46d9562f82a2055c0a48df2a683079434d85c72682152ab16c06701ea0352b15c2a5061558a60e182c90ef1589e04582cf22794bbe8a492eeac0b18147075267ac4603a41f5806508fa02349fb8dff1162499c3be913d038206fc6f98df508fa112427593c0a7ef382c9fb8e00a35f46bc0fd526788fa0fac89d841b0afa0f1c0748065011a22c49338e0d038a153c2688779017237cc70587830f6205acb0295e90bfe03040618df51c2217cc276867f0a5d499e93381c1037e37cc6fa94372bd15896a8c9152a4cf22c4032808d08fa03a4370877b0ef2382ca8c91531bf2525c70396250a9a4f2c0418e05017e030c9338958a92f48b42ce9496ac4b11f43c193cb1c0a4c3c21584b091630b0c16282c7059637f46fd88b11c21588e2158e05009e581e70595190101581623f84b1078e4c3c26883ed286e37caaeac3bd1c01571e0a78df2ab8337e412f8dfeab7710840619084a93b425ca4e55b784a237e2ad2cdef1c15560e1e78e00aacf17fc70855638c0a37faa4ad4952109004e37486e10efe1bfc2248013033155166fe83131be954ae705951982fa3802a6dd46f1c01530612e8df8a93f05b4705546fa8de05946fb81bf25ce37d2a37c1bd0299517e07a9453810650de0b48e00a84f4b2cb1a542382fa454aa0fc5930c4d39bea8192e529b135c621584311ba9252e4a58e6e97c335c41bc8be095bf0e0c6b84ad795be2b5c1c58af095bf0e0c1bc8adea82f571ca0b541b87162e8268fc3711a3d28c66048a7d024e2d3250bc9af142d265e4cb941b1476048c518541b823e04845644997936e265c09389b0a82b118c22e8e08a32b03648ca540380a204da9fed09b0f094fc602c8136a1671b8c0068e4b8026106212ac2551f263ed41298dc684ab392c12d82551b09392e7bb82611b2534b633195830cc9347e85981dd06c934760ff8560954326ac550812314b124864908d2d1a3e096468e4d2d84b6098c71d49219c96248469653ebab4a57029c8c1df09fa069a7a3cf4727e235fa4d7c9af293e297273ad3eb1cea352412b8ea0a6a3044c0d14e75a722096469b4d839cea500c9a893fd1cea500c9a88d8298232f2c1bc8c0a97a72f4c1bc8c10a80739d412f826104aa36429fec2591b010a862eb82a0a7f719b43388bb6a37718eca95419382021b4c36c86fd0e3646ec0c953f98862514a9fbc0f527c305f404148b588d213ec45a53c9846251d29cec12721dd25be25b8121098d1ad635a896e931f263c6db539184b6098c74a538da21618ac49d537b85220a3c74550e1a1c213d29bac09501261742986c5d526193c860aa8eb29cf30c64ab3481f8b5e10cc40f4e6ba6f639aa714ce291e4206c473c535184b6098c1308f749c5712e42784e25836238aa4afce2512bd4d062a4933d8a26143a098c173026120161c58804a5c31c1c3bf8448a58306bc0fb52b58126024495a51f3812602448f952b586de0da278cc6491e314a66018802f0641493601784bf245e21fc284427d86e2493413e94f8a49b) (ReplayFast.packedGroup 6 0x37dc0ab847f1c024ce4706832d2c62380a299c2471c2201c46f981c7011201fc70380610e0e11ec24a849b0dd2382470687750a6514c61238e1100e237cc0e3808900fe381c03087071bfe038c69e86e90eea14c424a849b1c123834299c3eb09a24b8420c45319bfe038c0388df3038e1c1c04480611a7a1ba43da86e1228a04446fd8e01065a380c3fe82471c22062c017801b0042009c0f08d431c1a14cc6fe8943022237ec10e807f1c0e01c46f984d1038e1c1c0f0867f0a6209dc1a2839f077e153c6fb453380fe381c0388df303c2062c1238e111bfe1ff40888dfb065a380c7008d431c1a134407181c70e0e02240308d3d0dd21ed437086ff01f63bec33f853309da517e2e38e089df707841d485c7068a588a6a1c027004200bc00d869b1b660ea41db94eb2cb60daa69ec0711be604446fd832d1c061ff41238e11031601fc703802f0036008401381e1091612147068e090d36171c4a1c3a929d6250a3fec2471c2204442d2cdfb00e237cc175964e848f58dc12381111bf612360388df305ba593a123d6472c6e01c46f981111bf638041968e0300fe381c24681c70e0e022403086e70f6616240f083bd2c660e9a114d1c51c110446088802d0495045e34d8724822304447078597022b0b842e5411180e201fc0c585af02220ba41234111822e169203fc7fd1a2601c46f98021004e08a46fd832d1c0601fc0e781c11c1a37dc24b8e471a7901fe0388df3045237ec700832d1c061ff4689807f022215f40308707005e006c010802703c2350c77d8dff077a0e9c1cf96470cfe1924a75825b1c1e16543138e11022a37d404496169df71ff4b2b4d4385ba34f2114c111005a168c2ce917504511ff6017801b2b750666061842080ff006c0cc8d13089201fa244d641226501fe0cc8d1300fe1204706444982a202020ccc47b0222009c01681e1089203040cc8e0f04c6096c6ff91d51bf511268998dfb04b6383c0ccc59509063842088c02f084901c600d8199018201c470882df1bfe0ba40888dfa86db05a403d411184ae52746894071889206640868df50112044408787070bfe37fc16d8dfb0ffa01c4a2f8d1304b6383c1b690a71c0d0db66fd8063091a591c37040718ffa06642ff8dff05b637ec031810d1bea0b7470182d91bfa0d1c087836d0892022438384890dc2350c703858928be380468980e100e237dc0b289e49a870664069802f08511ff60868df5033217fc6ff82dd1c060b646fe834705b637ec10e8707228a09da224c19901a604346fa8021004e06fc0e48df71c06569472382e71a86344a211c3451df506660138449048e37ec088810f005e1b9470781990846381a0ccc0270042078422480d501ae066470182471bf6018c0868df501121c1c3fe8e110b1217fc2468dff1c8e37dc0df8e010dce0ef43d995932c6719fc2f147fd804e091c6fd84490dca383c0cc8e030222043ca0f85f3021e0444aca4449ac8e536c23d80c30332380c1238dfb00c604346fa80890e0e1ba43bf84491c2217fc6ff95d50621112623d8499093612547038e0d0ffa38220ccc2471bf6018c0868df501121c1c0e481992c8e112423d8499093612543748e071c1a38243bf87fd89da1ff2224c199048e37ec088810f004e1124a0f8e0f0dcb078412c825b1bfe58b468944498332591c0868df5048e37ec088810f005e58cc22486e51c11112601781992cbe4f1c7039647021a37d404487070392091c6fd8063021e0444b1986e90efe0fac0f0844909d6189c34a854aacbf0664b23810d1bea022438381c9048e37ec031802f021e0444b1986e90efe3834b308e0909da11241f5965eacc337d4372c0630b8e1b946fe5633ac663834245965fa78e381ab2ecdff2caf095c68956338be6527e34a86268333591c7088199021a37d404487070392091c6fd806309121b9c3d9802f293e3834b198589084a381ab19c6810e0e123aa4fce01293e21e2244c48d091258ca0ccce11048e37ec031810d03c2573c324814d090615f47088df50392022438386e701721ecc381871b0bc61a047068ec102a2072407d8021004e078406a854b0a9213ac2a68205033237dc1be81fa8e0f0b0c01691330e0d588e77d8e08a5c310c4b118d128e0f37ec1668dfd05a6380cb2b836125c20b5470881e10e0e3834b2dc69b268213042a547079bf60b346fe82d51c22171c70482d31c06595c1b08df5068a4b8405b80fb09da3bec383877f0892111c1f5930f2cb3485c70356579bf60b1c6ff81e1004e0b0c97082d31c06008406a82cd1bfa00b48678307073d4b866fd82d31c060b0c0f0965707520b5470884951c12126470383eb093638341668dfd05a6380c05b80fb068a0d846fa84ed25c23beab2bc2d50bd63842b28d6470de638148a48077086210ec7038e0f0b3a1092b12c48305ae44f2a4bc0631bfa022c36487791c02514e70181cd1be607246fa810d038637dc0f0816502914f862ca8926a48b12640f082df269e58b2852c57d0b06429470751a385d603d48d145fd8bfa07440e28e031bee575492245fd891a0b44045945327c216242fe53e181160b4424680652c8e1ba43ba87790d9210c40f093e0a8a70194b2386e90eea1de4364843103c215f49f0c7ed083a00246f9807702a2053213ac2d104e917f66a88dfa845337fc70785fd1c21)) (q (ReplayFast.packedGroup 6 0x3dc2ce8df71c0e00a40024275845601c46f9807f01ae030c0068d1300be095c6ff8e0101ee0ef46fb815703820f443bc913d0d9244ec37982751c0a002412287ed2cb10f4604580892a8909d603f80d70186003468986f300ee38142189658845701c46f98e03128609d46ff8e0300770034689916d1bf200ec03f8d5100e237cc07b8df702ae073406b805f04c245d41708e0f045637f42cd96270d9a594213ac00d1a26097412b82751bf2088c6fd4277818244ca13ac07f0182003468982572c7108a62ac848c83c3088c977407180e207840a7407f845201fc6fd800d2cad01fe114963f0452003403f8d12848f059c0a442299bfe1c1c7078229048e37ec2ce8d50848f37fc114806d03c20f44123848308fa384470482df012a0352123c3d11bfe08a403681e1048e384416f934f01a9091e6ff8773048e37f41669647001a344c02f844901161b9c39486e90eae087413a82dd0bc609dc1c58e02889338046ff923d28a50f461238dfd043a0b340068d131c02591c6ff822900be034c23d849709323834708827528de073c6f9427581161b9c3948448848f003468982530ff908a61148e070ee607841238e0904ea37f4049913723aa37ec45880691be6003468983d10d7a0b4c2fe43d18382073429842759c0e1dcc0068d13048e382413a876f1bf60b341e886bd29b637ca3b7c22903c201ac16d893c84eb091c7048e0704ea45ec6fd42758ee6003468991c50ede451410e82cd0d7a47847008e1128a609d416e91ac848f08a403881e1012a47546fd824706220b74701832d2b8d22c60f093ef226d091e11481e1012a47546fd8e07048e384416f80d500d237cc1e8ce01077a593a123c47f001a344c21896470ee6017c03881e105aa094c6fc8e01079e0ef46fb8e0303860b646fe94972c4e44ec20d80092c5e01da114ce0701a60f4418891cf08f61dcc0068d13116237ecac18df701c2091c708849b092a08a47068e092276023479785fdabaa380a123c00d1a260b541298df91c020a941de8dfd28a617f435e8246845300346898495045122c68e7867b05c245b415f43d181a60c441e88e008a6314c47014875892a173a3b9c773048a37ea3b9c57d1aa11c1e0068d1304b60984b228dfa8b4b44541244531878637da006c5a50afa34f400685311bfd003600696048b4b003470788b110ea381c0068e0f0e0e37ec2c1853104b237fa298c8751c0e1694708800d1c1e4d3cad28df700ce078416f85310622035470483ab2c8e11fc217849b07d6383420d81c50a9e1dcc89d871b0f0e07ec258815107da4c3a69ec00d1c1e22c607a956290eb003470785a51c224914ab14863809a1baa3fecdff1bf20b6616c91b68e0f00347078d511a56570237fc2cb22791126186828b04e9091eb248e08801b1694708800d1c0e21d400f9606801b169470893f71bfe22c4b2395a51bee11246f981c100c211fc705800d02a2218c9e591531c0a37e437f913d2276091c1a090a51bf51bfe0458dfd04a237ec2cb824e801b56946fb92671c1211246f98071001a134470686ff0112379c6fa46ffab4a37dc2248df32c8e4fdc6ff88b108fe0704030913d227654ac12391532b6e37ea006d5a51bee11246f9964727ee37fc4588e0b08fe070400686ff216500369fb8dff116211246f9847f2b4a37dc0e096471c16003c00686ff88563814a8c93ca8b4b4fdcb1b4531892a0b7cb16444980e20784a1b8148868311fc21591c6848f11fc04193cb01020304702801d08560f94124857d083509066a884971bfe10a401895c92acd04461f8887481c7071499b407fa2425302038c07f1c0e11fc1208e11068237ec0718e0d0042009c0388df72b4a3b7cb2e4071848238442989647022201fc70380711be61c1c07d801b0382001437184491a2509060718e0d0482591c088807f1c0e01c46f9870701f6006c01381e10bfe37fc1238df703820014689962d01ea124c03d8e0902a202343714247848217fc6ff80711be60d0437f8dfa84830d046fd80711be60904708832d1c060b74b1b424186821692088d64700e237cc0a18d3d1c06044416e82eb2ace37fa088c1110a621ff4708411180e237cc1a08dfb1c0234f47018e0b022237d4030870703c21b848a28241048e37fc1de8313073e37f41a2918f05160c2a123c25104ae091c6fc4d3d80e237cc1a08943865a37ea3fec07f1c0e0d046fd85890bb2038c70681111bea008401381e1011a182470484930a0a03549ed87248a67126c34d91f6891b124c8af44898626455c35593b281c7038c6fd8341805a1222071c0711be60cb470187fd1bee038c6ff807f1c0e14cc246851b022237d40388df30e0e03ec0f08e01077a0c4c1d38dfd28f6022c1a080e1198a344a1a0c1cf09a20d0437147fd81c637fc24680e31bfe01c46f986ff865a380c70083bd230514ce0718dff00e237cc0e7807f1c0e134438380fb03c2591c29886e30a6605441968df71c060f0c07b820a8a67038c6ff964700e237cc0e7807f1c0e134438380fb0dc6055c431832d1a26468c70140e380e237cc0e7807f1c0e134438380fb0036038c12b8d130bfe384429884490dc514c6045808d28be37f2088c1110a61091ea118d128223091c70881111bf601c46f9808900fe381c3838021004e078416f96470a660354b1680f71a26) (q (ReplayFast.packedGroup 6 0x4de69bc864eac6f0e54b19c36f06c9419e82e9067281952d633694b49dd707140e78eea84ef09dc842563195ee26d4562815b146d136681584d91f694dee9bd8004aa5b54b41d0562d8d3e3b7c350521f81160b1489e5171a8c60c923bbd17104dd11d623a877708e10ece5568643151a0ecc2558ab887670dcc53e837114d60de4551963315662ab4b188a9714b60dc453583b3243e104c3c69065229658b49128ac104e23df290fc37314fa296c1b88a6b06320ff42bc83010462487a1d9caa32c662acc546837314fa2ab41b88a6b0ce22af41d98e1f87fa54421d9c415096a19ec33c8413268a387c3cb851b0c061d8c1d98564ac6758c454b82af08a64252b18caa3155a0dc4535867114b618b42e987fb0f2a547c546562f8ba61fe2b16c63b0d0a43d42ec852727e62acab11c3f90b59585e2e28574ac1307bcb04560b8cde19c459a525186f24944698560783be069a15bc74f0f2220fa157c2af056e15e445e85ceac0b18dca2d55d987062edaaeac0f322713f967c78fe504a23ec2ab2c0df2ac94cc699884c4931f146c4c755c7892a11624c7c1e9131d570604782ba874719ec33c83a2942f092412782db057526be4d78a17154a047c5bb55bb97960ca2abec0170042019cabe55b78bd21722a4dc18d293556962e9939ca937526c8b04521831a12dc2908884ab07193419d4bcb967a29b40938bca94bf55b452f557d826e0612003c1b1000d55b61bc838b14fd559e86193f0aa5707240e38f0a9a7b34f45078127139946968d2952b1381559622f847d10114fa69f4883e9feb55947fa8121023e2dd2ab2ca15135a049c4e9556386f22cf2aafc3791109551674296211dd54d36093934caa5754ac5328123133554ae093811f13b94cae0f88127265545ce8b9870c859f0b4c1678f9caa4b06b4aec551ba6ba0c9aa8cc10f2c95541e859850e9ae306fc6b854938baa549220ec48b08394fe631d9492a49b10bc9fc444f889e4932709c3711c2539b60458e6c90ab036c42a47cd8cda1f329c1c0cf2705001e0e48006a66b095c99a53dd890a4f72a74c45d2c8525263578948a92b11fcb2a51a181ea525288fc173223d091e0ea8246a2db144c8d0489b81b2226a10fc1ad043d076e354916c8357076c0d554e78736539a09ec42b02794a7e316929ea56718a495954638c56518a3e6c62d0f994e0e1cb9382a9231504a4854db987e313c2918c48a583427c23a4d8f8b92173c24c8d8ea20f03bc78648758a0a21d281ec057220d35c606d92c0828b071c0a24909851e24221e2c3b9078a19f23fecd710ffa40f2a65c2e704995306319960aa86f16e4a1b549d8602532aa4bc6250c4253942818da8a91f15b4a8d546f87ba0bb4985515f8d56457a73dc6411cf551761b1945d29d520162918804a2d745ac83154618c8e4ac42d5945fa3d615d20f5c1eb1011514e30d8330a86f190c20a948ea6d30c6c9b454238a2e45ba9fbc18d2a7d4c2e985864e8d7f1afc3294d438c56350a9f7c5f9075d25263238948a673175435d53378b7209147e553278baa541a991c12709954c760bb8082a6074bfc06a854113254bfe29f85eb28014bbe04d906f05454b862f285c8a5b7173c2e4926785ca17ca8aac08b22a9496e180875b2311495e122813f0669056e09f815a845f0a1c1175245872a17946d2523d86320c9a90ecf531dde055c6c951d586023f9a482c62b1209473e0d692f8a2bf457c35051cba22a57228e3c39522be53928e2c23120a546de1228f9ea35b19041984f298d560dbc79451a3838207da8bdc11f024629ca1eac0f707a9165e2cb87b6a2db192429d85ef0d39457e35583db07b23b7c34f512390160d2e3a687a32afa0d2a859c1a30352077c2844dd388be374a788ce151e21429604b828f1efd0fe61fc8420a0eb0b9c91f4aa1954241d4090812713a141d6509811f16e502c607780b09e5f1ac49564863854a218a77dc6490d4138468e586a09c1f0de41c58bf29c1b121c9814e0b86e20a048cf94609c13041c0d2405180a202b20adc11f02b655949be4e0787f21092702c51f25b5380e2e782bf092a4f0a700c03105120b9441c4dff8086036c0d792ff032937f61408371057d37ee31690789bf316f43298301231937deab686069beb0aec160867b0b8e11d26f9c5d32a5d350e09089049a7b34f454e811f16dd34f6090812314a9344e59184a9160d250e04a8493264524f664e8523195922c633d83da90eb077caaf47fd9ae210dc6ee477386de068a0f0c06b03c11dbe09393e909951c1e14d920306451bfe2ec85ca8de709c42e546e7887e1b962ec85c88d7b0c0492b45fd8e82175433a45a38706540a2cec1e50a9114c614085ce891b114c2e744498cde18ac83a43f7890207443bc43d185d64c9a13ac151026635d2120c0e70dfd08ae074925a816f0154af1407f90ea17ca038c029000900ee07094e8805303c4154931c801b0ce419d866103010016014800d1a2600146fd82c705a60b341298dff1c0637f46fc8e01077a58aa002c029016e001470182c9007637fa002c029016e0012014c02908fe381c03f80c3018202ec2418e1108fa01c47048dfb07ee1b9490e8e0e80e311fc70384810906383470885a3048100a611582751bf600160388df300fe035c060800d1a2644cc12691231bf209741308dff1c1e) (ReplayFast.packedGroup 6 0x2a1ca04812716ad04d603583950d56512477d946525ce0dbc6b5824f0193137c6858ced065a336a036d4e50c42144c854406b80da07a43378671175e4fec0359601176102f62f293b280d719c40358b970cde2ebc30b80bd0a2a2eb459680c928962b645308bab019b049c88587970e8208d419340c98ce24fec0358b97017a19bc5d78bb501920e64066869b27e50326338866f175e2cb49f9806d03d24fec338806b172e1aac30b86730bb217945d985b127621fa43f787390d82181c17683dd06e6536456c40bd8ce25982036d3fb0ce201ac5cb866f175e01b45da80bd28920e640648bb12cc2033628a8453255e143426081a281930054338806b172e4fec05e88d70cde2ebc0368bb50c8a4bfc4c994492b1208244ec8bad232e04fc66a40bd802a19bc3388baf27f601ac5cb806d176a191497f88d70a6e15045d880bd019a36942f680c901a9033600a86712c060326078966108a6212205ec0bd002a19c43378baf27f62eb429b8bb10a82146c0358b9700da2ed432292ff11ae18542f6869b01aa032410189d90aa21eec3ce90d0819319c49fd806b172e1aac1ee8ce106e60bf456c40bd802a19bc3388baf27f601ac5cb806d176a191497f88d71b4a580c05e8ce10bfe339205ec537077e080c270908a80db01b4338866f175e144c28a9661176101b633893fb00d62e5c355867d00da16bc2d88575176625c484f8f1880db19c4596867114c2185c306945b024e2eaa035c671165a19c45d5861700d61ce4192812714c101ae338806b17621d6c3dc806d0a3657fc530406d8ce201ac5d893fb00da2ed4a248377076207c4530406b8ce201b40358bb480db19c45d586150c1a19cc94f865304621fa43c7933080d719bc3388baf0a264fec29b86171e4e13744ec8bad28fe2eaa034c5130a2a30aa033c66f20ed01761b081a6804b0104148821b013a1b6c139402389a24702010d5cf0291005e6e98d22802b03247e6805d066e540400b80c91f9a017419b8021026a00540118067277234e200ac05d002a03247e6833700d601a401080170cc220d448988a30d3204d4091813f2c3d008e0648fcd00ba0cdc0da8fcd28160054492801701923f3402e80bd0d5e008c28b80ad066e504c9dc8005019a00942898459002a08c403588a310be244c4888317048a59442308e9a80bb017400a806d106901760648fcd27b6099428d805d002a51241ca88a3216e245c469944707dd100e1f2840280cf032403480672bfa0f3c6bd54098c1a18549a44fcda8761a6400a9063216e50243f44e959f2e37a41298fcc9d17049ca424e87867e0f5a40ac2450b6a2052011c01700463a2c11e4d3980d6019c7438e951a6e094469c4e9584a6097474a4e8ba15a0322743c06b00ce3a1c69a82571d1532fe74a8cbf1a7151060908e60a7b71374a47406d82a242dc00a8917017a01b403480670042005c09a88a3288257f409191f927b53d1eab98eae92433d1c0d98920a06b040481a553588fe106281dc4eb08b140d627581949f831344779492f862e51fa495d03b1f82160c81a48ed86f257c482c40cb8b621942064c0152b0624ac06580bd00d6019c06488ed0622360a476c0150192228c18b88ed046251e4a058737124a1d0c32082452b5a0cc449783770c8a1a9ca248d2d2a6903260648661002a23b406580bd00d60c44180940b2aae2492b02c3172c09552e354954a8d871b0c8625583ab060322abec1c503ed523e034957ca7b7398c75b84d11d75133e2678f0281934f6ca208119019250ec45193a5216d4f6e0f480c9287623b4451905d0fe61d8c86b83b504620bb49ed544180d2019c0bf8d752a01032606580c92cca0e9c47680bd0622523ca2056678c8e199ab32d08b0042005cb3284dd026e032405e806900ce08440bf5665819202f40348067282654041058d74a91f0e0c1808fdea7b701ac03393e2a06f17949ed456b8ad6523a785d0371e15598e313836311c9471e1b7839529de471a926c5c90b9e0b944724cc9999249346f05661895612a45d4565f90f2465ca2452e3a8c60c9430b861d25c5549ea938606acbb092c111c2230ae9425e84b89430b9139ae22f87e4807740a480e848b203a3d8c783803b1b8d386e70d8e6aac7f25fc28b8470a2fb06347bc4e29812245f270dce29036606b470d4b81970258fc5c1565b8a26130ab2cce5703663d8ab2bc09b0009595684f85c89c6f0a3471b419987e20662b28d323024e546ab27c6710ba6428ab24c6272c8f140424983fa81c7153c07151d58b7a4752b22c18d2611460623e845f096246040505037a06e134481856418972300a784d6410a893be67848ef89e23189c70cc4c11c313c262ff8f089c3312fc0194e159c2a3c442318e18ac83152c354869ea3d747ac08a556dab6e4b6a793c6a90abd345e68b93f10af13b962378f0c9db314c424a92a68d234a9c298828125920d9468f869105d619f41d384ff0c8a41843134d63840a03e26a7c66d0ce22f8a346c557018602fc34685489a9b353c6b181c11a99229e45381c70382073479348a7914e06fc0e48ee4914f229c76c4f219e4236ea9a8c37105020af2941c62d024e51d28e0d495250649aa6cac0931b29450e044914281c711f407480e3238129b60ee835f26a1297e52f956d14d958fe5c7852716f558e628f851d188d)))) (q (q (ReplayFast.packedGroup 6 0x2d6c2da8b3f16b2293456295ff0fba524a1c0c615024e0e021b3c135004a512442786170c2a1a4444f88a306ce2a24464c4a91501228ea7a8b58909f1454229848d11921432348c02528f63b7498f94490d2201ac1ce85d9026a1a9c009866f0a2620d49319467258613741aa8353029e345c427850d091a4e8c2d786611a06335c6838cd119ba13449068332913f30dc349c4a918490d9e093936086af19bc1f5889f090a475a012c025036b19242f280c98b92172c84f8f36804b228c09a806b019209941ab868f004a19ec2e281b486af04d42e493f310bd009600a81350192234c9a7806b0d1e1a54961867d2a220094142c48d08120a1c1ab8f10804b005409a853f0a824d3c2f680d501ae01ac1328d0b21864fc4a89939b19a6333414285050b8e161466f8cf119ce06c4012428580d6173c687835b08be337c0d88a8084cb1a4c34d85c90b9613ec13240c9914604d4035828511ae19dc33d86a11ad6093c1b392e70191235e09a88d727e6244246bc015026a01aca88828511464d3c46b868b12224abc24684090c4a0a1c7884911826a01aca339511269e544c2c3805b2c2d235e2f6806b026a519ca4886a1029e188406492af26760924a89857891a7137c451c1350a6e1aa428980bd050a346c31092af0a12217e2e293a28b0f005470c8587006520d62898834909f2b844da963103da28da097c31f025d20d629b8f26850b004c19d869106ee04d43398d05050a4acc3b183b103d2580426f47c596aa2a14b1d8c32850b34141428d07188a01ac1ce8a8d0f8a335c2688d03213e17242f2931e8f8b48dc973814d02ce334466e81ad19c50a1609a806b0d261a6c29b82850dd3314c35fc4a9185d1a460098b3f0d22004c5f886150c1a194c86b87e904621e3c9988be68d23004c59f86bf002601ac1bb86170c1a1a4419187370e860cc41228d6517dd1a4611a8ae106e21a4235fc01300d604d4312835f10a2205c5f284a917d9184e2f292a68bbb0c2c67a44af8a6e4bb2251c3010d7d0e0626390f92bfd0a1628a84530b9a09961a9867c82874404aff4135826a050c132947b00d636941ce85c929e6151209ac28504ca19bc0a18c4900262fac48e891b00d618343398c4d026a193c3f487f30e5a1d8c9538af905fe462c1d784a9094612bc0e181f105ae1b842e586d504e24154427829e850b19bc132838115f217ec1424381a54e01aa142c2650cde004c5f5828b05fe0c2c68042658cde179462585b50cde179462585d90c25050e33781430c92191462682850bb21a5434b826502690a160358381050a172a1c0c0150cde01ac0a192a715f2004c5f58645189a19246258c3f0d52153448e891b123e183442f88350d4614f406a80d70b620bfc3e281350c9e0b5c1c085dd0fd21fcc37487790e5a1d8c3c58715076a12c422d86730b92172c980845904e200bc14f814f0136118c66c813f03ed20d6337806b02864a9c57c801317d619146268649106a312a42fc66f00d6050c9538af900262fac3228c4d0c92312c354853b0d4620d61bb87c58c1a16c4a8741438d5201ac3ab81430f7714ec9274757873617b434f4333a3165544a4943278ab251ea0a1c66f064e31340a183330cde179462585d90b5e19bc309c01317d6178e33986130602549c7f943338cde185c6d384dd066630fa266c5b50999050e00a866f064e313448f861728f6369461f853d01aa035c0a18da709ba0cce61a89f728fe2d5a0a1c5af0cde0ddc61f801317d60c04337801317d6247448d86170c1a19cc33683af0eba1d7c3a386c106660cc4303814305aa120c3748757048a178a193c6a90cde0c9c2d785b118961a662f296551e310c9e337801317d601ac306864f0fe61d8c09a85d90d3e0ddc1d782ff254e2be209ac60d0cde004c5f5867306024c2a009c01500d61834339866f0d560dbc1ca92b5026a004c29b853d0a760c9c62686990d3e17642f285ed189603542d8930b041235a234cc135002614dc193866f00d6188c32496371896093c62b85c5099b09146774013826a01ac00986230d2a36a443a85c8802719bc0098327189a04d4035839506de1aac30686730d3e17642f2849b189616c498582ed21260f72193c66f026a01ac1ca8613248a36945ab8c4b0bb216d43e28e1315f1004e00a813500d60e5495a836f292e14fc2a08699064e49143228da5066e13342f6814d01aa035c00983690a0a173a009d22d0ce219bc2e38fbd09c233b46868d0f19be342c03182d308fe0234a9580128d3300541ca92b5238e3ca47808623264a0a14b1b4327864e0cfa230c51525590c9e00a806b06de0e5495a81350a7e150419386ab0ce61a641ee82ed2c3a1eec95984610e822beca668b588f77185c3398b5d15fe536411a873d0e621b0499386070db709c437f4699802a1aac101817b01aa34442f885c488c3005409a85410a7e146c0358395256a0dbc355860d0ce6193c86592b30fde07a43a086c107ba0bb4b0e86730c0e12a42ec93f316a25334579432780d60c9c00a85af1b4e0e5495a95391f750c9e09a806b072a0dbc35585af036b01ac2ba85730cfa016c28a84fb09be384c9cd840b1a1e3334848845f19a62d446128127150104d603583950d563bec0da826500da04d2132d4490cde31342d88c4a836b01ac1ca94490cde04d40368c35189a) (q (ReplayFast.packedGroup 6 0x61aa3ec59907f1083606080cf041946f68de820c9e1f3c3ca6d963918a9365e6cb842b1b313f0e21b84311f85519e01c803700093496691842b1a4936be6d7842b1b61332607081fa903f207c6645103ab9a519a20fc41f2205519e6e3843120395196916931f28f550f6a32901282bb01d40ae514f8b864e6220fd43d083d16760f2914f0b3951966e1842d2031518631a8650a8bb57bca929160a8b70ba434f54478c9e50ee3f487392999504e1c591b0a6af024c0479356a817144c8b754098092364a9fdc37922c94fde024926f058141261bc955f035a4122791d58b1e454f6e1809188a2f709c470e49ed85fa2b9a4cec99d22f627b29e2c24b003a02029dcc245169548de3108d1aa0e748dc5c748d391a635a4526419ba8fa41ca013c0270335242606c890883f303a40fc405d83ba0172227c515089d4ed60b88132853318b414c4e038ce24fda670ce030b950d661ac8ce09a5b1ab4696534189364d020c9c1c903254ece06794e6827b037c09e53a98b86518294dc6372c19429617690a4a3e7039cb14422b838a08aa0fcc1c503f1428e33890a284fb47cc13e4cdfa9de337a839d07314ad477e80a842b2039363e3108d8e9e4b13948124f1f82aa3c7a48dc7f30ec61fbc36082ff1e4a524a1cec39d0736246a791d641180109e60f291de830f061c13c964a9c4b049c668939c9b3f081c0c44ccd896a44da5f0c317275109e60c48105030d066e1b8802f0036337c66682790336035256fcadf17c125764ae8d9f1c4a3c8a49ec93d0a3e4a6a5dfcbff06f22efa8e0d1c105714ea60939498a6930c5c9ce533181de0af2992c18d069d159e0ef8566903f207c21784351ba14c4631886848c1f4bd4307530390da102a97fc13300094bd630a84c4a5df144ca8352ed82e205d41ed52e584161582969c6350c662df2963c4070ae54ace2e585cf0bd61162944ccdd04120dcc1ee45ab8b560fc4a6b4b058baa174c58252559a0614221e0c3b70781493e15285cea38f471c2625237966e0df45a451d7849257249d051c7896e12d45bc861d096e12d4b288aa6a38351c415e517193ea49544f9457ba2a64f2c2bd515faaaa15d2108c0c301a2084289bc1271209448e289867ca21f02fca905101a5a6202a5e5c671179543461f894d48a9315240ef850ea1971c5c15150b783ca0352854c5d725dd425e8ae92e5231142262e98ef48adf148c314856e8c030b241fb456f8ade18043df5077896a049c81ed51b098d40462548c2c9f9b08c4a514fbd867e40927ddc28106d13cde1c591ab0a3e06348914f198a2e15a2788c4570b913c3ea6d851f0a4e3102780c80b0e9a1f8a76fc18d1dbd3bee180958c9dbf1fe48a587e29d37179c2f480d49c1f3a6c7078b969dbb179c9e284910b913a6e1bc95d88b5b16b42e44e53a76a13d20adc1ef02b5393e06090888417030c068820a9c8f1aac1e18cf09a4f349c22f845d1c9d349e80884631ca5005e00b845d08c6349a714c6a129da1a7a70cd2e52315374e22992e09b2b4a641fc4d8f8c4a588a6b4c8d32901350e00990ee9a730e5435594e52a9e1a7a687c4b51a85159e2b381a5063e189a036c53700d9005600a90969a1b00546ca4d0b802a38a2683c0151e21340e00a8e189a0300548e34cf9802a40f2678c0152c5933be00a952c99db00546c74ce7802a3eea672c0152605338e00a915e99c30054a2e4943802a250a05bc015016d161600a858487a300541e8427d802a09f24c9c0151325337e00a94f899bb0054b0e4cdb802a583a66cc0151dbd335e00a95e299ab00547874cd3802a53aa666c01529e1315e00a93a895e7005489b4ad9802a4c92492c01525e9246e00a9310922f00547234913802a4a2206ac01501a900ce00a8032922307c4009949c91af07c4a1848d3824e04844e248c98a3a45aa3eec537255d1cbe09383ee8b5b427c2d64693a4d21432348c0131ecd183e9a2860f26d914d60c6896f258e22121c0c37726190d9e0c6809b03710d5e31083fb2c8e493a0d0c5d3294904d61b983e0816717aca3d406b8bca1742012cdb30b95004e00a866d002619bc627893100d6009422985cf050e433420484071c3200cc0d08850804b19b400980250701014e059939b00a615e2012c66d002619bc627806b0a260d9c29a8f2f17e6009422985cf0a624b6c580857d212a433417f8807080e33e4210835719ed009633680130cde313c289806b1e5e2fcc61e86170ce630c40128c5b0d5a4b0c5478b0116be026c17f81272c7645c439e83fd0e62548c2bc40258cda004c3378c4f06ce30f4618851300d63cbc5f980250c2a18347098a8f1602026c09a93a30b5e2d7c0939348826b0bfc33985cf04e20a7c95f872e804b1a440f280250cda004c3378c4f0d2604d49f946938cda004c012838187023152348c0250cda19bc0098c4f109e31543368013070312a4618402586ce0094009866d0cde313c289806b1e5e498c6d983530b950d9e336866f0026313c28980250d5a185c61e8b5f0abe311c26e947f13fd09962899262826b126c2a44025802619b462d8b5f187a19b400993a5024e2a3a009c0250c8a1a9c09a801300d60d9c28d853704ca36942ec85e51c261a4414280130fba0e042548be4870323241c08692850b00549a790ed050a43323eec6170c2a30dc88793608d23) (ReplayFast.packedGroup 6 0x174c2ea8a3926462b1a16ac1fd0406580a117c5750c9a15e416a8407045e483c9a78f1114e2114c9f9848d04fe00cc681922f0226341ca0f864a94e319342bc8575045e3c44a76833b07fa33d41d0944f14e24fdc7714a718af229c41538d769e2353b42d685c49c9b114c9f985150a624b6c24d80d10d2533d61b8828119c12a6622993f3091a09fc0198d03245e4abc089949e94e31d2477142d585aa1934117907d0af214441d083fd0aea4d3c2de8637067653b432787e90f1e2a6480384df14e2013c7714a99982243145e94a71a186544c2058d031e851d26024926f0575166e80284311b750b5683e8579045e14445eb864d07420a2c1fe85750b7a18dca8990c3064206a4a9587490b36164c19d85c9289e0fcc30f88bd19ae40247268fa91e7a403432880350396018c23282d512f11b9633d82c08a23466c02a8dfc845f15e41fe85750c9a48ec19d94ed06162a642d68511080e10249f98593045e0e84a278d76845f4d3c669822f1a0d14462bc85752476430cab39513273653b454c85ad0616193419d934f0b7a4f8c7f2926d009e01f40608d0319ae536c78885932cc6144499e850f12961b94538961f19ea3d9a6bbcf8b1f5209447ef4a998aea48eca76864d06760c2c2de857907fa2a6483e93e324da03cc9e5913f0812101c7f2817309be19543f987632b2602fc28b9095213e1c942b2867920d619543f4878f0fd618a46bb85f70c063fa2835c64d0b26171c66f81a7289e252c8359502a0fb48ec2ba94ed0b592a662ba830b29da193419d8a9909be3f9254cc64d247615d4a76896b206e15e49cd830b067616f49f193cb24da02fc06182052602559c86185c9034a17644a5907d1532476c51c422f863a08ba0c4c189030a07540a75621a4da03cc0c14a37946e58ec562447588a64fcc2f98474a47748ec2ba52f5a5ea1efa83ec5d3094e1a424b5c59520fa1722372c51b09f61b944b5422f8aea53b411747498c961d22b0fca990bae291ab0ec6b12245540e523950314fd583e289850a9dc73b8c7c55115aa524452b06d20b08e5580e9a785eaabf7013c8478568abe321d493c55e58bd61a8a9ecc86727b23662adcc3012b7116b632485e50b59578e2ea930aabb3154c0c045eb8bda17ac06a55cd8d1e3c42581c5d50ba62c0a2f8c6ab072e17c2adcc2fd15dd56ce1a7928b2b5b09c4ac5c43f0b9d551632485e52a8a4b82ac1c6ab0c92179497080bd0d3e124c1cc8544aa8b55148575573aae62a6c25c8a9caae712dc25a8aa68447092ca76822299eb0c0467a4a7194e212a453c555182f605f4490554f88a625c2985c2fd2615551627d9400a883091409f9440aa8317542e98b06a7074e0c98d55258bca3c4213dc6a90bca172c05e954b04f65492a9cc649017a59249704ff18baa55026d7cff11b5d54b6337867113c154ae3a48578a4cb10242bc43a5a4ca1a8a171c62105c60e92a93c5cf0b9217b498d4989a5660fcc2e749639312258c002545b84925774a2d55238ab2548aa92c53d073d548e70881d70d4107ce0a581f28d4b0a2486780cf01a617b478486a4a0d3579483481df0d4554868cb88790d41543e0d381dd03be1a82503c37913cd27e650389f89d134dec7444749a2921d22a19c6950c3e1722a0dc4e320490e96a1983a50a153c462e580931e2200ca171c2eb05c6172a427c49b25b51f7629b87dd109e48da78acf150706506a461c8c31a9135de35d860f2a1d352e6bb84371a95546e2ec93f29c2b0d94a7883a6802f3b1400b81551c2953c61b281dd06d5513e6088bd30d86505a72dc0d30491055e0ab94f11a9134a672d8d2887470e8c2134b9987160e0c5cc4fb99a06142a2c0c0d3289d15fe2c0857f1f71380670084509e2b2f741bc8c1c8be7030406185f297a72f4c1c5838317391b1e33686c6927b24f478a550f8cda19bc6464c1198224bbe1c195b2a0a3173c8ba85c88dd341443744dcf9b9e10c4818502d8b763d9a7a6c42f20093d0e22b92ee9e43073c7a14f1f8a4e3f0a49ec93d196614746544f15927a32e277fcf211dfd114622885ce9dcf3b9c6da4ed39da63c7c6f54e69813656e270dce1b208937362188f6e82af55140ac81571cd1001e7fe8f4d1fba40e476980071cbd372e6e584371b99372e6e584312059358678a8d609243248473a5501848a26aa738c95f208a10b44c480052a0206bc738530fa6024b6a7f8c43708623fc2762d415261e3b12a80ce7f085a3a0269acd3504a234da789cf131ab953e678e81551da137566ea8435086e37aaa78d6211ac127e64f884a913f1386e70d825312b93c5621b8f149b9b10ac6e64e5b8862396a503c4ab094e281aa77d09f263e1722a76c2e10b2e172aa4bd4971b2535666ac84370856356aa75c6af2ccd407ea7585810b06407aa75cfad0afe3edaa73d01508c6395aa6dc57919ae173a7e2cfc708563f12a51d0190862370aa4bc4311f59377e84f85950b91375e6eb842b1bbd50b607b95faa2eb0b94144504380fe172a6ead0430876375289ad175226a0f72a14d429285a362412b8f84a9231a5c3254f479b1210c47ca4ef39de6095c7a34ef39d3a0554779548f8ae21ff2a3fd47f1b3952062188f8ca8ff10dc7e2512781b6449a7f0cd9d08623f1a6d6cfe31fc210b46d64fc3a0123c141968fb29b2f3f0c6cb41878786))) (q (ReplayFast.packedGroup 6 0x311c1d5862d1232004c1b88d6b1a3e0ddc87d85d3184d032e4098c470c5a032462180130bb21d2c57b80cb188a0e046d240cb8baa18cc065474ba54e2eb42e582711026311c0648c430e960ddc6d28c450b8a4ec42ba87e904624dda3a5c74b2449204e0648c430bb643cc4098bad019246ec118838329be0bb417f881d15ed204e06491bb06fa47a4342881328ba2a128f4c0c90bb6310a064c0c915ee1754009951516a91f162de95e2819303242e18c4520ba1fa439c87c4819303242ba85732bb608c45aa90d7188a191c8f485aa81932d540648af72876592482e8c448193592462285cb254e09c45d680c920ba19243f48c470e9a3872b25c301295d5926b2a92b0ac8310c46bf563981e649b2a2ec7630e821d54a2e4dcd98b62fc41be8bb49b3308ec11c803299a319b44d78cd09aff519c03b449f9b9a35fa12cd639093e378412c8d98893f098c24f56399ff236c412d8fa0ac63189c85081130b0951c60779470a47b0f9420250758b2e41d223ac5151c9a11d2838d54b0db641c21a7c319031a48f415b843f069e58b613885cea12f0c0484b55298b9e466c98d5463896a37ca93dc235214548f6093818d247a49ec94552c98ba6518a7f1c25304a236fc9378fe2a0c3427c88d84709a3f0dc49d592a70502483c2288cdf19a60bac9648d1f289e4184aca54758baa41c47f888af846222ba6cacd950841420631694748683118c8408340a73f1fa43f387a320ca4e7a97ec595263d45fead7917ea5e311f422e87fe86bf0d7c9784e4b8dda1db4268848b1c9610e28c2d52921410db60a5814d003602fc1b64ffb83ae0764a244f979ff63e5a81bd2fd05ba461277bd4491b4a14f42f54ea7860228d26d5cea71b56055477b49ed860227b2035c06b213e40da83acda520ea51ea8e4c0d3239158a61228a42a5cb48b497284269da73b4c7798d9d04b236d2b11c2e11aa20aeaa3bd47708b13d0e9058f43010551062078082a2471ab4836912327464c3c42792e49c0f37543fe86591c0d485616e8da4a08b532c3db8da4802f005c5408c25185a51046134e61848a04fc7304f3fa08a10c44af4e51884e109406192149acf359c2188f3e9a4339442188d20ac4348b498f869ca87350e46e253438cee4d0ab0fceb508563ada332c5c30cc9455610e82cd22a90616ab38184abbb151434e496392c610ac4af55c9abba57246d2503fabb600cc11d85749baf375c2188437207d518611c8578a6634cc48e04f5d8cda51842fb8f5cabf31454a2550f9a5b243e441f55c1a41e2a62abbc4532b95458e8b192b8aa2f1fe47f887990bb2545ca03556d8baa2b4aa83c51508a6541a9a3c5d50b6a176c9a3554b8baa4d1e9a39542aa7f18ac3168b52aa7317544cb45a5849254a42d2552b855a11daa81cc95024e2af2a78cb11024e2912a6dc51b1c054dee05380f89d4700149bd82931d45527e2548b68a88706345c3543fa88650fa3e9c7d32925440688093f8a2db18fc2ed916ca697114c926516d8a461b1a458c677116140ce9578453109d3efe0248478830b58840c24f218a2e57e48b680d49e0b024cae0484f909e172224cc49709321a8a76dcf051e423b6a782c1c703963c122e6c5eb232511360d6934a873b40cc2c48fbe81530dc41408dfd0152029c228808f19a6337ca78839d0bd611342e64803831a200aa27c2811c294fdeb1d8a76a7b31ac41b7906ca73f3994373939ea757114c2984cd58502182c76c92eb19a94cf641f933d26954d8e5e1963b14cd4cf60d692d8a5eb0a0495385e91c294a8eaa2958284f7184c13d50c784a2431a944c66d0d75495618b866d21dd4446354911099db4d3c676456f8c7615ba76fc6711dbd48be337953e900b18ec40251db81764a22012c35d0049178e2da85e28b0f3f7c2c3519b81a655b215bc127056d0d6604883589bff06fc6ff4d6b8502384c6b551818bca552a31ac6350cde4db283ec281254e347c74d9042a0d71764953500d85fa0a8a804d2a325b13fa694c94769fbf024404a850c8e4b1c9468a4f8b99ae495279ec0df23012b8e2ea85d315c538863c792f49b0f174c62f4d77824e29ba433c86727b2361a68bd5af1a2d31964b59036979719347884a9186360d3a538ce2114731b6c70e4691824e4eac9b1864e8b5b049cabb963a845f19342ba85c5045e29c42d686910c6e16f432785790a221fa43c7873907fa28e4aa28a910c6e193c3f4873926fa194488e8bca9523174c63290c52c762a42632cc5f0956309251cc5790a220dcc1fe85bd0a3233848578a388d23193453885ad0aea17141178c651e7a55142de8691223a12ac5c74c65a9ea35da538c5bd0c9a15d42e285792186544c1fe822f0d6229c42d683730a2258741908ce12a7228e61388bd70c6e193c3f486510f1e1d3439c85d3147258ec2098a929473319470e8bb88b5b16f431b864f0fd21e3c32685750b8a15e41fe94ed147216b2538c637045e29c41b9961d1e7b08bc1b9857919c215d432685c512d61444b0585bd0c6e193c3f4874d0c9a15d42e294ed1ece174c79e4a718af20ff42de864f0fd215d432685c529da3b8c2d6c5ad14e13d0e07a82c09e7b09c41409037165e38745b548a3894e228a771c5d30baa2b1a6bbc5d316c92c0e5bc818d14a529c63c786290f7e447430a8013098a129c6324a399606) (q (ReplayFast.packedGroup 6 0x3ddc74b817322a53cde2b88f769aaf06bc79881071aad3c7e1478f1b8b8e3e72785c151243a05648d48e969e13364c7a98cbb9136054465d4215842a3eba764c0a1051e4cb47ce4cb182a232c490e4ec58ae24cd26f2cf311ad34b9c7774d1d89a63a5a677cf531b2632ee90e8cb782b232c687f8e96994f1a9c322947b247e1a7a64ad119250e130a60fcc1f0ae931e632083830bb6537a60fc4532a512f7e3308ff69723544ca304abd85fe52ba142d0cd050a101cae0837495074334246827f259e1024681498d8c8e198a469c8d313e62a0c08f8b528d1724946868f0884931a2c2e541d7ac261cdc86e914b251656b4950416582ca307c1248bdf157a075c64a898d194e32da4c6cb9103ae09245ef83712a062634a11940b18f232c42e9866f2a3926360eb824917be263465d85d3175a31e265dccbb0cda540ca8e4ca79722540cb1d92970e7e0bb43889351012e4ca2613d5ed23812c9e2ea897b85d64ccc94148938c2a185c9b0445186ee337a124cabd1722092464a43df8baa49ea1acd51b0d090d2e28f818d06950bae31592e28493049cb09873f0f2a442c65341658492059215bc3730c160a0495385311c261144311836925d612544c9907f06b1092615b824917be075c4c6920f0c160a042288cd282cb2af45c882eb18f2174c18b8164874f0dcc14092a70a62384c93c84950be641fc8e042eb856e09245ef81d706e619b465d86ab1ad50ade1248bdf03ae0e441ca82812085092655e81d706e609243558b9105d6174c63c90ed196232540c6834f056e4a84118827119c215e2175cb91157a0c6c3388164849309243388cbb0c7a0e2c17591170cea17643aa917b0b950bae65d8abd03ae0dcc2e98c791c9a32c479b91ff196d06162ea8184849318b45c841d79722325455e8b27062e03346534185a99a08d439e8731201905be138958b09e905969ce8c9482c719b4a59414781c2484a063c561018e051c0b1882e828f419c0a386ad018e157c85a86ad0cce164c2f991390a2e05940c2857882cb17cc04140c7828e46eca518147216a1ab4333859320ce157c33d85170a2646ec31180c702de075c0b2907f0be615840648249040e0f0c09995fd13fe3c7c4fb424985be492c2c0944f1e35075e174824f208505be2b081d5278205340a78207003600bc861897b19de1ff4707900682cb051c9f18147216a46ec2b887fd0192419c0a390b50d5a199c2c986230b5e46ec2af85170cf615840f485d902de0f7c78581651c1e0ccc1b2828107062c020b7d47103ae466417583a7040e04cc2b895fd1a4e27c20b2c3df184e3f0a0a3d1bb20ce1ab42af85130a2e19ec2b090fb2752051c6f287b70492410c2e38165026648040b7942928e215c400b89c513e627c46b48ec482cb1584356855f0cf6145c289906721f646ec9d481471bca09243db816f02c90926069919b05ca4c3c22c9331223215e20b7cfc90ff9059683386ad0abe46ec2b090fb2752410c2e38d1d040e0e9c0b2816f028e1edc6f285af0a2e07a42ec953f01923c2c7078281016250a42b88ec921aa0ccc44941478d5a157c9d485130a2e19ec2b084d50cc615cc9d180c90c46559c8619513261e466c0a3824901a238c47e982070b0225ec78d4fd3819215cc89183cf1cea3dbc4d78aa10a4e09142da8fd2a3771ab497e86630c8e4c7a87dc0f32639435600981e92939419e2b0944921160efc9838ffb040a580a7e4c57128513b265f28b3f17ce3b245374f6f986a2d5c0938a869edb4a945af4f1b9c1e3c2a78bcb69046a2c1a764c1271d89358683385f92b190db6282861e82c3054409f8d610cc23c4c78b836d240205846ee8f6d02b23b22789ce5122361094017814b1e2535860a88f1b1ca2446c212802f0296358278dc1511e2e48040b0882f1ede3b2c0ac8de09e2f3c6c3308f169d472d2417f8ace9d133a8c7444d798116490a24fc49f085e10ec6bc4019803200ac2054cf58d6219ec1dd856499cb06bc72b4ce3a9e22b4a66ac84f0a11074e8df81d2988f4adc95d4c4386ee1482620c5d5226d30fe0f289248cd3191c3344c338baa550a613cbf30a36149c5f585130abd2fa69f39160975b483c1b88281254e14c42288cdf19a6466466a92f48ccb191c3324511850215e467a848d0a212d5631e83312b621f4257bc5c30c8e535c89080d305d210849584a858d4e27d61ca836f1ad51d2e122874a90270dc46b5474ba99a0bec7e440cb8e721e3c40940c996aa03246238af68193032462180cb0e95246611896168197032c5f48c3321f624641cc837706e62eb418b80c9188639ec3a287390e9a0c8c912823104e2172c15c83072c05246661980cb17d21aac5d694492ac2246405f91db21623104afc84a9184d24660658be9186636942f689190c8a0dcc671833713ea3bdc6728c41187e2a1408f81ef21a943ee0658be918661aac1ca836f188e35ac57b4c478192310c622c5b505fa09147e494cc986730cc54280c91886311c2ed80cb17d218b400981270b6a552c57b837321f63114357963b2a3a1cdc2e99065184e41b47268f0f257143ee0648c430b6a46ec9db4813864a1874a5340cb8192310c065874b988a16c42e28575070308c489840cb8602032c31680c91886004c2da83812a962bda1c0c0c91886204c62386a7070249445d643819026) (ReplayFast.packedGroup 6 0x11fc21a80d719d607a420e80f902821b5c38087190efa1e1c176889b0d92100c7d58197096235c422d845f06f73cc446e8fae832f021c23f806501ae33a42a690b109d6106422f84651f5e141479881af037e07d40cb877906f63d5220cc0d7017e134c04f93dd1b91100e44d86cb0ed21b243b6803708c649aca4a84d3080617549c64341816a003c07680f101de364c7cf814106823eac9f182630ae23ed21e3c377075a47cc1eb88ee868303bc7a980f11f3e03b46c98fad08fe019421a80d7007a49fc03b857d0d921b343b285ff1f6e489c7d481c32c4e53a43d88f9c82833d4c7858d92816b003c06180b51f6a050471e80f10c0a3e7a0a0c0c3001e02d47da8d7d1f56118c1a08f9f01ee03d47a98d93083217ec7db81412ab21a5483f41419f56118c04b8fb5001e10d406b80bf0b3e0f1c7d7847308fa12c42a6910f2162105c27585030b7a3cc463693bd1bfe050477744199ea61e1c3c286cd0daa32c468e43c78a02591c84690b08683003c06182c5016b51f4916400f81863ecc007854f1ea603dc7cf80b51f5a0b1497e84271b1e429a162c6051f6902d67d984a9016a3ebc05f80c10186153c7a989131c7a03dc7cf82c5051e1062162c0bf0182030c2a78f53122638f40798d93006e017c07b8f9f0902035c3f286d722764cd49f182f710121494a4a81ab8ae23eaa05ac54f1ea603dc7cf80bf0182030c4898e3d01e6364c240843507d6117c17e8e6b0dae1b4c89d8765078e1474221400f9f6610d405a8fad001e38f40d58f5301e603dc6c98f9f006e0b147d790fb05de3cf2162c0f31b2603dc7cf8341090210d406b82c509621e1436a8f1f0fc90b1607b8f9f01e6364c0438065090210d406b80bf08c6171c7d58f9d058a178439391450e521b3437093bf1136072c77781512bce3cc22f0d2e91d8a3dda0d5c341010e0194240843501ae07140d5822b227a1b843c1841d228a12c46c9845f08c603d47d78fab1f3e18147e18fb483570d0424084350bc2364c07a8f9f05920b147d48f9d196e1e1c3c2913b0ef6171c7d783eb08be0f1c706844309a23cc42758eef06c206aa65bc43501ae12c422f87b18b8e3eba2f0c1c506821764240843501ae030c6748ceb083a1e1c3d784b108b6117c23284631f5e3eac98085c709d60b3c29795870a59107603781e9086a02fc20e4341890210d406b83411f5e0fac22f93fc86833edc2ff8f9f01ea03dc03283410f6110763668cba868317fc7cf80f71ea6071407a8d93090210d406b80c30bbe17841a08fab083a1e1c3d784b10a5e116c2759300883b10d405f913b0d9a107444d8eef02a232da3d8cf53010e10d405f822b0d923c22007c0b51f5a3ecc00787b092a317fc7db47b19f5e03b46c989510f623eaa4a8d2f10f0a1deca7447b18b9e03c407693e3055a15c4ae544198bfe3c6a0ccc5c71f6d003e0778f53038a03c47cf80650902035c0cc86050bfe3ed47db85c71f3a0b1490f800f22761062007c0f11f3e019406b800f07ca1b847d591451f85106621a80f11f3e17fc7db848101ae12c422d80ef1ea607140768d93018602fc20c87ed09a215f477785c70be63e7433f8e6d0f6214bc275895108b106660778f5301da364c0328481086a035c3c190d501e2419a05acfb3224606647d780b51c7a03c47648f9e816b3ecc89181991f5e02d46c980f520cf3e7c16582c51e373c6c7db40b583323ebc05a843501ae3b247cf80f71ea6419c74b8159036648ac44d5067890210d406b80c319621b443c59066996301bc21a80bf21fe226a0ccc481086a02fc88b87870f0a1b343bd86d503323e7c07880f701ea38f47a98d9308be134c658889aa1ff054487f921c83330b241628fa91f3a44b40cc8faaa25b256427584ed00ba3cc288bc43501ae12c422f845d1c7a3eac0788f9f0596445a891cfb3001638f407680f101de364c7cf91230bfe18147648fb71f6a3ebc08892f11f55448e6c9805f1ea6120421a80d70f064356001914302a24874af48f308007017c3c387830d9a08ac00180769d9317fc3028fb727c23ed2005cfb3090210d406b80c3010e002c7778061039e1de486a400b810e3ecc24080d70186030405d800b1ea603cc8f38d931f3e017c891914307ee3cc47648fa8a22f18147db81111f693b260868d93006e3e7c21a80d7266a44b444d86cb0daa3b242ff9116a25b0544af45123886a035c3c184b10bfe4cd488bc4631f6e04447d550fb9b2600dc02f8f9f010e120421a80d70182117c79e84b105160a3c3c193e31f3a450c1fb931b1e620d847d4400b810e3ecc24090fb0eca08ac005909f1f5e117c22250fb886a035c06190d58f06419e258846321a910d621a8fb09b933a5c6ab8fae886b030c6e490671f6a10d486a50679b924bf46e480c31f6e419c86ad2171f5542d60d9912d0fe9419e21b8d9301ea3f4e2ff8f9e9b93035ca4b8fad01ea03b4079806508fe10ac2178f9f1c7a3d4c7d58fb5010e21ec36a8fc91f6e0b2c37081bf03823cc46e48eee9f9303d47cf806508fe03cc7a980ed1c7a21ec36987650e461b547e48fd31f5e0fac2224fd381ea3e7c0798f5301da38f404380d70b8e3e741628fd30dc23ddc0e09153200f05ac7774fd38e464ba27e4c45f1f5e3f0e2e38f9d0ae24ba47bb487b809e037422d845f10f63eba06ec0dd09a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c05f80c10186244c71e80f31b2600dc00580d724d639ac0508fab1f5e116c98040b780ae3a5c05f80c10186244c71e80f31b26003c21a86cd1136055477781411f61015e05f80c10186244c71e80f31b2600dc07b800f0c46189421a80bb0212015c05b822719f20f8c9f5823d0ae20a2c7d58463080a49aa05bc0f301ee4f8a02bc0f701e6015a005c4eb016e002c798812f1c7a06bc0d88f531d2e03cc07b813700af015c9f14137801e13ac05b800b1e6204bc71e81b11d2e042409b412f801e13ac0058f31016e03bc7a981ad09a63a5a005c0b51f66120400780bf022629b40d18fa906c607447ce800b1c7a03b407880ef1b263e7c7a98e6d0a9e0eb438d8cc901bb0544677400b801e29b47d48113017e068c1b18f9d016a3ecc0e8848101ae002c7cf80f701ea3d4c6c9805f083a589a005c00f016e044c05f81a306c63e745368fa9059e02d47d981d101ae0bb414780dd1b2603cc7a9854f00160eb40d981fb1d2e0544025812e81bb02d47d98481001e188c31280d700de017c01b956510124f8c7d784632c623eaa05bc0b51f66120400780d7016e38f404380dd1ea603cc07b8d931f3e017c01b8fb1027a0504777819711ea3cc41628149013a3ea430086d2832f00dc02f80870e061b6405c82ef01390526536800e8283043c123413d816a3ecc0e581cf1bc9037605b8e3d016a3ecc240800f086a035c0f4854f038a03747d495191dde04047d5813d0a5a1ebc3da86f10e3a1fd40fb8e97243a065c7d8413d816a3ecc06184d1242e3eb2080c4632af63a3a06ec0b51f6607142a781e9016e38f400780d7017e002c0fb81f902a20eb47cf80f5243a043c0a4400b816a3ecc0e2854f010e120421a80d70e2a1c743d6878b0a5e12c4340845f1f6e3ebc2e382cf00161de40328fac816f02d47d98481001e10d407680f101de364c7cf8f5300be02dca8c8fa9075a07e41e38714816f02d47d980ef1ea6153c0788f9f01da364c21a80d701863bbc90e91a30e321c543668e4b21b206ac7d685ff1f56151c2ca8fb6816b003c21a80d701ba3d4c12080b71f56110c6c9813d21b200f436486cb0d9e1bf436a871b06823cc405a8e8f229a07dc71e854d01e242c47cf84eb075a06547d48101028102d605a8e3d01ba3d4c1a08f31035a3a5c00784d38212500a1a0c0b71f56110c09e8d9321b21b243b2800f017e044c0d28de7068102d605b8fab01ba110c09e8d9321b21b243b28f53001e02fc0d780b51e623ebc08981a509d62562221c0dd1ea6003c0768e3d088606bc0d98f311d2e044c0258136888702dc7d580ed1c7a03d47cf800f01ba3d4c1208e8f0da61bf42ff8fb70886546453681171dde40d4798444381ea037421a84d2832f05cc9d640b781ba3d4c05b8d93009e03b471e8fb1088603d47cf800f086a035c05f80c109a654645368eef1e62065c8ac887a89a73e7c7a98fa907ae4732221c1af03663cc47f58e968483070c0e08fa90283546477740b5836602d205bc0dd1ea6110c77781c100de04f402f800f01ae35f47d6847f028203c47cf84d30d9a487c7ce822d048202340448faf1e62044c05b4241801e01bc06e8f531afa3eb40a080f11f3e017c2218eef038211fc06b813d09a61b3490f8f9d0c4a140c7d482411f6e4d04089932c89a701bc269450380de03747a98d7d1f5a05040788f9f08fe04f402f91f30d92134e9f185710355110e00780bf0833043c0a7413d81ba003c31180bf02a2008490e40dd81ba05447d8855909c1037609e8fab0176030c0608ad91f3e02fc4898e3d01e6364c00786230c4a10d444d86c90e46037422d845f1f5e0fcc1b68f3108321fdc0d88e97021201640198cf9045a3ddc9748f9c8833003c06080bb05160a4c1478f771f3a089c02d8cd30511037621a80dc827b02ec06180c115b23e7c05f89131c7a03cc6c9800f0c46189421a80d708c61064798813d1c4e46540d882931d2e3ddc0848cf907c6511209ec4191e6202fc06080c3122638f40798d9301762b647cf800f0c4605440108eef1f6205540e38e970bfe3edc2998fa9059204f414990b91eed04f602f85ff1f6e003c31180bf02a200847778037027a55947d68faf124e165499a4419817e030406189131c7a118c05d8ad91f3e03cc6c982c50fca1b4c7d887650ab242c443a834189d60d02162c00f0c461894060828b051e0b121a0c9591f5d0b16b318f9c8357364c21a889b1c7a03c49f5419782a24f2c0a8800f1b26055474b81092b6904c6a748fae81bb46541498f770ae20b1205acd571d2d003e0078fb080ff3824798400f801e02d47d683411c7a01fc0cb8fab01ea3e7c4a8806508fe118c06e8fa90262045a06ec0f31ea603d47cf808723e61b4c06e41318086118c1f2843509d604c479885051f5e388c4ac413188c603cc7a98dff01f603fc74b804b0261065e03f80f51f3e02d47d685ff1f6e18147e48fb480ff0d0471e80b51f5a003c06180c10176364c0a08f5315b23e7c03f82c527c606ac7a98037086a0f940cb889b02a21064202c6d70ed6101220cc0bb0186030456c8f9f0ab21f94145828f1f3a083c98d8f2923ed065e01b93e480ff003c1a080bb0186030405a8fad02823d4c56c8f9f08b60d0471e800f08be3ebcb2380c10c0a17fc7da8fb70b8e507c313869500fd050671e8d93006e) (ReplayFast.packedGroup 6 0x2c0308fab00b2364c86c86c90dda1b34072805f000210e47d9855910ea250c79882c30112071c89e409780123a5c07d80fd0141016602c8e3d1f6205e4905405980123a5c02c8f310362003a02ccfb100b23bbc1148fb300123a5c07e80611f56002c04b80bba13e3eb204bc42b08fe10e426886f50eea48e2030cfb100123a5c00588bd1c7a427c7d6800f01be06cc0d88f531e6248246c994971afe1b2402c8eef1c9608a47d94059821a091a007c0091d2e003c07e8eef01fe0142007cfb10176002474b803f001601646c9800f1f5e117c062949708760fc47da80b5084a170c26f400f80b2364c05d80df00123a5c01f80970016427c7d694972c82031436486cb0dda1bf4895812d00c23d4c254800f1f6610e406eceef016f059c900400f8012002c06f8097213e3eb4b2086d10f1611fc1f980950ab2003c43a80dc80c3002c0048e97007e031423280bb07fa042c05b8fb30a9a21d4a52821f1e61016605d80091d2e002c027920927963d4c0b58eef025e3eb423f80591f5e0fcc03081c119961c5a030c09501be15342a78fb3092621d479884a900c2002474b803f0016000404f880103260b0c85b8fa880b311fc06f803f08be0162097c0bb24123d4c9e5816b1dde07040048e97001635f47d9909f0a9e3ebc22f871681773eac74786d30eca04bc21580ba825f3eac23180091d2e00fc04b812f1f5a427c2398a80825f3a3c36b876b08c648f206ec4eb01ba3cc2085c0091d2e06cc2a780b681bb002474b81b101fe1b2436586fd0daa06540048e97036200040e581c91f663ea42498c57122e0372083ce4b1ad1039e07391dc80af13440768056820b03f421c40ed89a2401c7d840b5816a0fc484f842101a2000467640eb80123a5c00581e303b2077c7778f531e6206b48d140b59f623eac2a68001016a028c6c980d982f2020a051c00b014502d67d88fab0a9a002c7a980b51b26028e04980a2816b427c05a8eef02d6010205acfab1f5e11742a680091d2e002c0e087172c7e38f2049d0d923724bc2028d2e71e61003e249861f2786116c71e80df096100267d8803d0012003c0288fab07e2584428b92c080a30024000911f1b26024c23e80a2801f00f400080510a2e0024007909f08e1003e0078009016a4fc2007c03d0002014428b94c5223e364c0059147055a03b490d8f9f1f3a3ecc2ae80eb001e3d4a004c001007a447c6c9854d00163eb4a4b847f01ca024c7d580d908b612c43c386cd0012242c79b40ed8aa6155c90d40d981263eac072803d0a9a002c0008f0d2c2238f41f9889b1f5e1b4422f964c812700f42a6800b012643648dc87fe816f0364005889b016e1b3c7d9871b2af903767ce89091f3d031644d80d924a502de074800b006e226c36586cf0daa1c6c04f93051ae2116c1bd4003838a03a400587870f12000c366871b1136242c6648e3d05ea3ddc8a38f9e80133ed42068d93001644ec366889b00ee38f400493eb04aa1fb480f82df22ed024e000845b08c6014471e403d9f6200f48e18f52807b3ec4000911f1b2602dc7d5803d0016024c86c86c90d961da4062805108b603747d7909f247a3eb206ec76529d103160058fab21b21b2c36a86c90eca33ac71e840301773eb484f8130816f4fc486181051dde041c08580b71f5a3ec427084df02e6364cad786570c8a3ed421980c909a23ecc4288542816f4fc488d95af0c8e51aa05ac3f12b5e15d42cc84248147427c7d74093800210dc88f8d9280b3027c1f587048087177c7db400b8086054490580430016016474b400b82a2002c7a98d9302aa024a02cc15123f5010e0a880431f56028c77793cb1b26055474b80590271028e0058f5302a24802049d2011ddd02467cf811112a101fe2b893e280af57a4777404382a2000402184370106364a021ce3d08c60ff40058f5300ae010c03f80c5248e02448c1407f80163d4c03f8d9308c60544049828b24d61b743c587ff0a9a1dc40ea8eef1f6205549da8e96812705440058f53248e3ea403f8d9300be118c06f80870002024c3c287830ef60c34161877907ee07340e48fb329d23bbc10a8f3081271ffc2a691bc81233ea40488093012a4ad47988f9d08e60d1c46d404380ae364c71e8f9f01461dac02b80431c79028e23186d70efa1f942ff828f1f6e3e742e396431f5d010e7cf8d9308c6010c99a923d1f5a17fc97e8fb68143091c777407f890612047db8cd91f65002e0058d9300af0544020c0010105002e03781e902b23a5c903921c800302fc02b80011c7a03b406e80011c7a03b46c980f11f3e02d47d980571ea6035c0078f9d00160ab49f1400f838a153c2408e6d0e363462005c0011c7a03b46c9805f01e23e7c05a8fb300ae3d4c0e2854f0902003c311862501ae030411682892cc60d747988fa901120eb44554001816a3ecc02b8f53038a153c240843501ae021c05084b10f0a1e0c3c486d50e36002c0fc81f7013e05440008041006e08ac7bb8d9323e23e7c17880a2801702dc74b80571ea6002c05f81af00fd028623180a11f5502de05a8fb300ae3d4c2a78481086a035c01f81b302023eac050957b013d028600580c308b6117c9808fae80af02d47d9800f018602fc060891301ee38f47cf80571d2e02dc38080a105160a3c1628f9d1e62072c1168289036203fc8ec40a1816e)) (q (ReplayFast.packedGroup 6 0x3594647405f96e201845b8805f180a19b43388c93178a023c6489245188a323a047c05f180a19b464986ab0ce22f143378c8716e244c41188461045d01862ea951480bf175417d805f07560a2c5b8833b0bba545202fc0590cda324c30b805f1b4a0ddc7378b7080bf19b464985d90bca178c64740598baa54545b840578baa18b411a907080ab0e0ca6f4051abd221e4aa6850a8087145c1174029849a1924008400fa78e4a64aac400b8d56354a004ce8d1d56097469d40039b06472c00180091be209747cd400984c6097c6c64003a00236e41308f888003000c7d780091f560f9c0008d930016039421b845d288900267d8804307e2014421094d52236003c7a98097016e010c24b8fb31f6e11ec2be8eef001200a47e94009839e00046c980e51f6e017c0018faf011a002474b800b1f3a35e416886cd277e1b84aeb87b30ef6123c29384a7088d00a602184971f663bbc0e780011b2603947db80d101a6017c0078f5300063ebc04680290d921b3437e96251f520f0c244839f08463cc2014c043092e3ecc77781cf0002364c07280091d2e00e402f800f1ea6002caeb80551f520b5c25391d100520a2c4bc8e3c80ab034c920405180aa010c02881111f6e0fc40008d93001e3d4c0018faf0016108424b8fb31f62025c27081671dde073c97b809105ae47241e18fa880ab02d402140519f6a00046c9843b019100067d8800f1ea6000406c4043801e3d4c02081d51f62059c0a640419f5a003c7a980011dde010c02084d11f663ec40bc91f8808301040018faf1f5a0fac242805100063ebc7d68eef00820fac242804300123a5c07e8065001e3d4c046800b0002577c21c814521ee06f47d98f311f5244e47bb8045088a1df435b821b1f3a315c8ab83610a7e069a028d09b0ddd010e6c98041292e002474b803900063ebc7d683eb090a002c072805900ed010622d80031f5e003c7a9845f08ba38f48838faa801f00040078e3d00ae3eac020845b1e1901060078e3d0082017ca0440418086153c07480031f5e121c0e2808d00123a5c005806101c608ac89e86e124261c543789145035a07ec79880551f5a0144a4b8eef00824fd202ac00f1c7a015c7d580011dca015405580030086146c6748ceb07e2023c77780931f6e485c2ff85f701a23e7c83c9269100e0ad4228408f8002003c71e80571f560154055828b011e04349e09273006609f41a28361042e463c7ce406180ae3eac0308eef014201448688fb7059602547cf4051801e38f47d680a3292e014490540a380063ebc1f586cd227603a40048e97001654d402095d71b2502860078e3d00ae3eac02a808f0086153c07481c50a36000c0048e970016000438c81f703f606b417c80ab1dca3cc47cf82a9056604349e08f8b279a1422030c2c30086153c07481c5001600040308f9f012a3edc04986f10e3246ba049c0091d2e03f402b8fab0086002c04940958586003c71e80571f56015400082d705a23ea47ce932f055211bc1e2830e80c317fc0308fb6812710e48688fac80c3002474b80fd00ae3eac021854f01d20714005860505f23ed40fd81110e323eb4378843880af003c71e80430a9e000c7d7800b01265022020c041008501460b58fb080873ec47d980570086003ca4b80491c79010e00580091d2e3ecc0308d930072038403b86c90dfa000c7d780571f5a1214032808d001e38f40288eef03821de402181df03ca3cc47d48389240901467d9800f1c7a015c7d6800b00123a5c0308d930072038403b86c903c6010c0df80508087023c0018faf090a0fac3b6841b00ca023400087790586035424d804280c30184000926c80c3000c7d780571f5a12147d5845d00123a5c02380031c5a3eba02cc46b0d91015e05a922d1afa4bcc26f40278a92150a001c0031c7a01647a9800f80123a5c0d9800e800702ec0048e9700b23d4c0138f31037e022400180af0146116c0308fab012a000402b82c301aa07940508fa880af10ac23f83e500ca03a402387790ecd009e0578001012a000c0ef80d50a0a379cb03801b0156009c1cd854a8007028c0308fab085611fc02c8f5301d2116c0048e9700163ecc06e81c50a9e07dc25881ad0f0e000c798913b1b26015ca4a40af814601847d5842b08fe01647a980e908b6002474b800b0926112c7d980dd038a153c0fb84b1035a1e0c7988e4b27823bba051c0591ea601847d580091d2e002c00080e90146034423d8491092612547d68fb301ba3edc0e2854f03ee06b44bf80ad1e62364c00d90d924fe069436484eb0f5a176c29740a38176028c4bf8d92814711fc0308fab07ca019406280a30a3601647a980e900123a5c023843f001633a467590d924fe1b243b686fd292a18fc057854d10ea3cc404480ff037e06b40958195240a1acca5f84b9063215b486d40af801601847d590d90d9e1c6c23f8065014601647a980e91f6202540048e97000203ac06a82c301da3cc443a850506da155c2a5802f003e17ac83492a7015d03b604481bf035a051a051c0591ea603a40308fab00123a5c0058fb3038a153c06e81f7035a25fc7988d93086e436436480a3020e3eb2051c06101463eaa06ec0bb001601847d587190d9a43646c9913b1f665254020c0ed008103160308fab085602ea050c2d703320b3a02cc0bb1f62037423f8fb1012e) (q (ReplayFast.packedGroup 6 0x40fa0ffd20b279611e20fcc77722b9075e17e82350eee53620e8c059176207445ed85bb166e1a4453441d183a2170c0eb85c3042a07fc5d889e300ea07e42bb93cb1b1507e65d889e300ea170c323821500b2454c8bf8d4902462cda0e8c1ff00b2086c5d08b3703f207445e68119043f12d497d41f9966e07e45ec421b86022f6410a81ff166e566ca3c42158b7e2ec20fcc1f913c507fe59b805914d2049c11880590af20ff418b949883f309143208317179a04fc19a87450f3601620ebc1d71aca2e845ee8b37290e592a0fbc33b0001075e5e68059096a2cdc0e881192905074619b81d1229e2f640ead4cb0189074619b914f03a22cdc02c833717b2091400090450f6e35441268bdd07ae034c8fb8ebf024e29a20e8c3371292422c5ec8bdd048a2cdc00087b71aa20934a6583d701a647d45348ebf0337049c02c4101885e3a02036c5370d5202f4b00806d276a20d206fc0df0201008ea33819b000a34fc6a38d2f004635020cdc03f008e348a096d0bd099101b603685370d52144c09680f7033619f41b893190d460b7c0eb820b03ed066e92583a4825b01b429b86a90a2604b428685090c421a8418985ce825b01b429b86a9025a12bc3518621102e0c4c2e5412d83d201b429b86a90a26176424a85c70bda1f7422b84290cfa075c02881f7017e035c2af80f301de066c32294491c224e8c1aa92c30b5e19847398edb03aa07fc4698997025a0ccc0e7c99d1495066e28980511ce614dc06b87dd0bb201b49b8867f0a9a13ac19e81f90c6e08bc118933b0002073c10a828b01c6488455085b10336503c77f848103a214bc8aa87b51c8619747eb41cf9cc63aec0e781fe842b54e455089970b624c2a0ffc0051d4a3aac75d8481051e45520fcc06d067a07e47fa95b91d5507e615d8d2b00023fd475582571a7507de9b885371a160f4491b881683af08140ff960280db4dc429b86a900da58041008cdb041203542f686a280db034429b806d0a26115434941c78b7a05920dfd5472a61066e89880ae832f422c1df9448815f02bc0cd8d650392066c4e280a1015e25544e9905f0fd606fc4e6866f267226c48578517032d06fe0578dd30391066e4e489550336071c05081c9015e075c4e0867113a216d4aa589b1215e145c0df41d793a216d405780a103921aac95689f50a2a26c44e6866f2a95071e05081c9015e26642ec947b1b4a146c1bb839527e6270429089cc833727444e993b10fd627140cb80a1015e072428b87dd27b242bca9681c6814302bc0e489c30142274c4e2905f0fce1fcc3cc87631392075c4e881f7076a07a40cd85170d52272c27295f3280d07de18089c283af02bc0e489c30142274c4e489c520be1fcc3b187e90f461e3c4cc92e11ba610fc4e6928b107e06b4a1840a1815e07244e280a12846065a050c0af039202842ea89b11056191435389c50266270c18089991aca27441428371055e272ca3289cd2a1e270420a818d12be3cec9238cf08143271405081978956273a050c0af0392270c4e28301014227444e48955032e1a9c28b89cb28ca10540ec89c12586075c1858cf683b30c0492841d7839202bc4e585170d4e191496195171361075619c90450001073619c81cba08a0312057c0af0393271c25389c4832f16fc4e240af93aa272c31d81c913a6065c32787e90f1e272486283fd12aa1fac3369339136213944e281bf0a2e3efc9d78343015e50f46ef85c48393271405089d108ea272c4ea89cd2b7a458cae141c7a67226c20dfc9cf09562712050c9c50142271c0df8d6513a906fe2e989c9139612d4336952e835f170c4c641ab8a2e4b0a0ccd5ed23d9065e2dd89c4832b48048cb83dc83271914272416795a62c4467182ea82b3049c175414991a62a8420a8a2c828f054c6ad414589a242d20a0d10b285604f620080c8827357ac2ba41379e8a33947b14131a10e523a097c2b10cf904b66908d6703620cba086c2ab0dd5042e0c681d6820f0e4c9f640ffa03e136207dc209040217c40ed80d481db08c483b40eb9fea4bfa072c7a50e9e56ca05ac6ab0bca17c405e86490169038e29882390476467c22b803281c312dc9cf40dd9dc6447206cc5270972537437384ee818b091400040bb89ce57fa05bc573242e4ea205acf7d1d82368c6c788e4815f170479240ab86b61432051ce931d3e094c6a3405980b22dc202fd1531e85016602c805e812f4f2c049d1530af1017e62f84a7186d016602f8093012e57841118001066e284461b807500b22c349078a9f0266020408f8d36812f017c04b80a19076170c9638af6812f017c04ad2f310764ea402d91b281273014180809316e2017ca1a831704620ebc41d875d191e57843a391ac81270164586805f06ee0e0c1bc8c93178a1a9c409405f992216f4648805f045e08c48988b7080bf324402c8b0d16e2017c6498637128a16f454f864f0fd21f9c898874d20ca08c42888a83178a321c047c18d0fc5017e648863700b22c345b8808f178a017c54f85bd22624edc32782310fd21d348248c0506e642bc28a8c87031a4a8413882bf08da173a02fcd8700bd023e5b88c91011e024611890d6811f01642888b0c80bf2dc46488059161a017c3098c8f0a2208c42d8913080bf32449b78bc480b3017c02c85bd192101660478c930cda0162047cb71188a) (ReplayFast.packedGroup 6 0xabc4f4866d081a4bcc2b9857913ca454c4b885db124e552c4d993af025e275c4ef8301082a0ada20dc34f094e276a1eac3fd25e50abe4aa841b03a201b41fb86a70c8a0d3c20e85d30baa276c4d9851728464ebc6b294ef13be266ca8789d713ca469418082af026610544af8ead1ff60f5220ec34f08360744036952d13ba1aec3c8879d0f92106c0e8806d13c212dc1fb86a70c8a277c86283fd25e62794884851b0d3a1764a1b43c78ae60ff42ba823113360f1c4ee441b89560d3a206c5bf069d100e226883e87ef279c05789dd221a266a1a7c0af069e27f48b8899e87e72eb41d28d1e874f434c82d434f87e602bc1d389ff1aca27ec62289b5074a27641fb82312146174c4f895f9133e27dc1a789f287ef0e9c4ff86451aca27ec8228245000215d43308d1711a63a721d3c0af00260e9c03089b4874f0fcc33f883707ee0ddc1c589d906262eb41d343f7902a0c4c4fd43f393d602bc18b83f313fe0e0c1808e6f136a0e0c31e8055075e17643ad92a70b961d348bd89d887e735940e689fa87d718b46fd90a30cea0bb41188755271e0ae2189c31310750f8e1c59508856f36c493e86611b59058e33686bb0e8e0adc0b143d185da46221e3d0e5015d0f16435937c874b1aac4fa4229a69e08a2073c1c301cd0e7e2cb945e871305ac417437f9a56588a1bdd3cb2c190db62eb846686bf043c0a541dd83ba0d7a1b4c5e7232507ce0a881f286c7159cb03436182ea55421aec087224d0d6e3158e2086ab1574a91434798ca3a621a1c5d52579090e09384b7031a526c121942686831374425429585260a540dd433dabee1e5a199c5c30aed0cc62ea902c8627170c57b92c701290c3e62d8a8f221a30f2178c2fd0026015a168d5891a590ade18b90c72969098e65c8383183109869a785310b0a347c8cf425fa9963672123c24703c2098c5c592a3056e2e3c31e824703c2098c5c582612896097c4078373254e0a0429885d90d0a1a0c1bb836909fe2e0215bcb8f0c7a097c407875103a20e2c51c868484c7098c5c6824703c215f4111824500020cdc057825f0f260b44afc8b8314ae25bc02c426384be1fbc9d8425f84c62e3431b8261171616c415b81d10ce2097c13182b703a20c6c1308b8b171a295c9d882f10fd2172c9f9874d04e24c945c142f1856e07441318b8d04c22e2c2d882470e4207841b982452762186491d822300021f9c5c78231067e1d0c35582d504ce564473d42b784c62e341308b8b0b62091c31b87cb03c222ec95385d9048a4ec47f987e70c361d0c198837704d30adc1d34261971a078445d85bd20ba1fa43a682690c2614442988ed9175a038c130845884d3091c0f0826925462e3a134ca7103a1098e1688263171e091c0f0805914ae57e45c186af117609a45c58bad0cca074419b838b0a6a02ba134cb8f14ae078445d8bad03a20634780941284c7091c0f082d100b2295cafc8b830d5e19146b289f51716088c0e8950f16b216d43208245031a0c6c79c80e50f220dfc11885711e6616d43e58721085610dc2c885ff04d1091e1788b650ba62d241238b8b04c60744338830f1efa09c41898b8d0c5219d43aa905886270c3c1238d6517150c3e131907303a219c41788b650ba62d24b0a805885f3063487092d485eb41aca0642f185e22d241238b8b03c20c047be861304e2333c0e842f19692078445d8b8f0c7a0c0477d80550eb617643a68bad0b9645ec0e8424784c62d24180824684c7098c168c8a316c9098e45d8d1f03c1097ead38b64848f091c5a441e196b2097c5a481e117162b3c2d98263171e0ad631c85db0569098e1318b8d0d4e191475181e117162decb108415061641141228fa084bf2d640f08b8b04c62e3417885750af2097c19b866129da02bc9e5824500ea367212fc2f10aea53b400082f105a207842bc911b1716097c7f142f183c22e2c69580c505e2421c0f09119084a2e2c1318b8d066e02bc12282ab0ae2365a178cacf05fa07845c58263171a0bc419b80af22a6091403a8d9085e3078456782fd236e2e2a168c1e1171616d456782fd05e23e1ca7682d085e30bd4178926f0af10bd60f08b8b04c62e3419b8d51015e0fa412280751b010bc60f0857922360bbea408d8485a32b3c17e81e1171609147ba41e183c2098c6b28b8c83c32d642df8acf05a22d2417f8263171a170c5c7866d0c8e22ec76e85750ae60c2c9439555223233fc0f085a90bb2552a168c2d104c6453c5c642d184c62e34357864705a2170c33142d184c60b145c642cfa37e0532162c6610c8e3b7405b42b587061f4a155c5b900ea15ec6d0426394ae098c5c586330c522b3c2ea85b10c9e1fa43f5872d05560ad45b2822f013608c480642b5a19a0ff45bd86c300b10aae5c1866f26710aa619d80c4851f16c4142c64f0fd21fbc39686c104fb415436d949284c709f413185bd171e18c456785d50af208c482e82fd26161fa42ec872d2af2172a13ec5bd016a3df41388acf0baa09f47b382310cde08bc6e98b82816b1794324800b016909f631b8b4920aa530c327426387fa2e3c02c84db16f509865ac8261094e2d92130cb8f11764b1c5d6883929da07442ca85932b41097e20a8b7a848f49440e84241889e2a62116c62d0baa1fea115c94325c108a60718510844f55dc2b890cc8437095c6f54215a58e)))) (q (q (ReplayFast.packedGroup 6 0x1042129c3731bb5065690088790ac504c60ca8130846f088ca144195807a145c35791ff079615a2098c195051a011401e83370d5e04c411b81af04a63a4455088d3082a09147ca80a31ef5094e11a89971d5e09741288d45278a3a7211bc28d032a08dc2e1828d032a00f419b813107d23544167825f069e47442138f471fc208d412989971a890b3e01e8337059d08de01e833707d20f3c35786630c8e08dc1678d7a846f0fa41f0834e826300f419b86af22324a1c8a981af0296109411b83cf1af60d3c09883e0846f00f488c86af035e1094695833722a64a1c0a582590ae212120cac28d007a0cdc3578373046e10cc1af8663258e191c2128d2b0912065412cc2591cea3b4c0a444898d5e198c3238da7060a0a94821435f851a08dc21995f906e600f419b86af0cb206bc2b88d2b09120f3ca778131069e35ecaa6835f0c4d1226022803d066e1abc0ca8471090a5194239947f04ae3b9a242c7fd08e111ce2a18de91aba04fc50d4471869e234c7798d44886700f419b9152846f0dcc01e833700be08da208cda50b8e0dea11bc373289657e4145828d007a0cdc357841110f2150c84e90b11b4e41ec6bd843328520ef4aba8da5069e4bf40de8dcf1ce63d1c3fe8fe1046e11bc234825305a634a4ab28de28867445489a441186e61abc0d78411086611b61708d51057110ce022803d066e50a41e78e95143624f47878d7b082a01d409d8f131bb9104601e9449077a4114a14428d807a0cdc0994273841a0932022c0450d5e06ba12fcd7b079e50a20f7c433049e0ae20aac38b102905068d28a48808b01140a08245044600f419b81331d39011601e8337145a03240a0803d066e01d40f78245008a4f2c0418e51018209347e240458232032401e833704be36741278e17049634ac1268d51014658cc0168217019e068c0a58a231ce637746ae81551b5636246b6841101fa022c14680450d7209ca0f7c0c9007a0cdc0f7813308cf01d46a241ef87d2020c9d69153105e0304079824d08363a741288e908283032401e83370d5e287403a8b7d143a2aac9bf873f0f2a1be408f8c81078a057c0a08c9d03d207bc63585150ad2328a232d1bf020d11562559010889719b403043e189aa446c6ea43918cda4d1a1b5c37710290d061228fce861b482c8e982c084f33e641298dec83133cac619403d889600f2051c425084e00c472d403d8d5e19ac2d794eb04f20c3401e80a3062e0d04037818903ae03cc07a813516410d0662894ef2879062689c8578814712ac357908b29d60dac186803d0146199c31180c906820ddc1c5818917650d0685f8c3883130dbcb1983d907b603dc16c8578814732e42558c58807b00f418682790d5e19aca7585710312028c5904189a9d600f413c836b0956004c57e85d52a39028e11a8f8e807b1abc335837307c253ac226830d06d6422c2b8803d031257e42a1893d014506268618189029657f44fc403d8682150c49e803c868357e4ab3403d807a3e441298dc4861b09e41b594eb061a174c2ea834107222c141b9961d078a31ba1c8c27929d647f458b846d125e26f21a0cc6123fa2c3a186c27906d653ac845925505bb32a4a428c9684f309e4a758b7284f353ac5be836b29d6422c3578b9304f2091c291910b217e1e3c1bb838b0f722ce42a8836f251d09e635794eb0cce18841b5908b17260e4410384550682422ca7588bf0d5e199c311851311624d0c39282dd04f241f41864455840e15821c8ca59015e04cc09f8e3f1cce146c291852725ce091cb078b8486d7112ca75836b16b6112c08c94eb06d629645508391088f12ac1234391840e4e246cf92e7088d0dae232844b29d60dac1c88059095231821c8c12706d6119422594eb033612a454a436b88ca119c08c86af0cce188c84582072712367c973897f068219ec28988b126861c9422a839106d6218c6fe830c88cb119c22594eb08ca066c236c517040e0d02232d08b29d6112c235854d08c911ae55f8127192d066e0cd8ab688cb119435786670c4253ac8458523206653fa233c44b29d62a82232c44b29d63204a75844b16fa049c55543e1a4de58e41f0445d86e6113222ad08b0d5e4b7c0c14451818a1136a658d5107b1112e357866b29d609140008597049e172a223c0490d69110e4b896168873245c6784435a2c207420aacefd02aa36d2219ccbf198e34d216fc2df2429108e17e9548883b16d4829441b9eb63bf40a98eae881b11f47b543c7862e55c41c193ff04a22d521a5d15d03a10cae254832b07160f1c291863b0cfe1a1c40588110e721d341a587bd2bfe4a54255840d167e0d145ae8b57056f57e415b440dac6a06b48b0432ba4e2103419584ab17c90cae19586470b861534357953b273110361e3854d0dd10f1e336856f1eb90cae19584ab185a54dc405873916a2584c612432b89562a02157c5cb208617cc613412f862e45049be4047808e0fdc2e183c6808f279409781d1055e27a420d82af13d2176c31c812f03a219b42068831105a4ae4405880d0f1e1e743e484a9095627744ef862b221612d486284bb008e55fc2b587e10656163220dc52313bd0ade60f85c308e904be09789dd07fa0fdc057834f055e27a4206899b13be469425a90c5025a1e4ca4c82310f96186c41d858b13c904be20d851707ee1ab433e834f12aa) (ReplayFast.packedGroup 6 0x46aa146c08b0e5a0d0a0ffcd9b119504f6043808b06861754837407180e204f400b84dd0112021c0ff88ad107a35cc43441ff802e13740ff8857002e13740ff8825002e13740ff82b70246442c43741ff83fe1c348698791051a049c7c1428d815e4e4c45941ff8112021c95d81b9037f0484057413d918a22040448087027a0dbc4748d9b0ea61c44146413d910201c4044808d010e58744b9894d25161e8495d407181120234043813d03fe01c44b9894d25161eac38988c525762202038c071059e0c3441e830d011a06fc49f435f89c2005a186c30d015e02340df88b2861b0234044928b0f4a1e449468859024e2092167c2cf12ad0b869658d9a859f01c442188b7125e250215bc7970e825062038c0850112021c19b82b7116e25040388ce711c6366c3a98711257621ca038c017128224744ab83370d5e021c04589770a86148c3cf87531022366c34388e306ee0dbc1ec92ed10e6049c0388ea8856f0cdc3578089010e09443d58713056e0b3c49f92bb10dd0b3e04283370d5e09443d587551b360b3c673836f0f461ee404482e112a6402498442e18a3a12e412887ab0e261e943ce8089011a021c86f92bb07fa4bcc304910910c10ade12887a50f3a22cc45282b711590b3e12887a50f3a237c47088d5056f1474a0386650c110946044808d2516415c49f41ff827a26044b6895b09720214044808d09ea091c3d587551b3607440ff864519ce539419b851b270e211a0ffc98512b618f4044808d0972149c27b87a50f221e7426b892300b2105486283d50c1104f6044808703fe0b3c128813d048e256c491805928e6145443b89392576439ca8f413d84a204f4a39825f8a2a21942528860827b51cc28a825f027a24cc2528914827b0224043812725761c343c884cb221604f449a425184a223ac33682b711be2274044808711ce216a15bc5d50ba6222cafc88d884a30adc12882e1048d094604480870116366c3a98711257621dc2548f790baa094215bc05909520adc49942e1919622cc1958856859f220446281ff132a19b40448087059e0b84473894c85c3175444c42cf929a022404392bb0e12452c6cd88e9041b4eac11441ff83fe083412e428da576253212ec965110223140448087129a049ca2c92ba841b083412e425f895222a212ec4ab114908361068259810e0612128c8652bf2214a106c645041a214cafc886510d20944412833710de340443084b510b619c46f9425184a2216ca0c90f11b35094632294e50a364f54437420d8112021c10691730371083609384ab122907fe0448087048e21dc02c8127257651644ad41978a2a42ba0cac5171321054e21a82468257528c1a74117a8862cea056d04b08be397a051c03104fe01162e595c70b9d00f631e86431955005e35781af007a0cdc05680170c8a0114ad78832808b00f419b8045015a005c8228117105e06540ff4017807a011400b8117066e02b44178081275a020c8a983e9108a0f4c00e910f0836054c12580a304a23f047e34117807a0cdc00b812b13f102b600b812b008a00f419b86af022e065c02c89f927a6048c3c68743015a3144321831724ad02b6233942f2c2202b20cbc03d066e01140958017022e27e418b8643027e12ac22a8245066a1d143cd889e822f53d412340ad835e10943fe40a39f2e3bb42688f94802f00f419b8017240221e42b040178d5e06bc01e83370256011408b83d3213e109c051911b084a030c00f80ad032e005c1a7824528fd005e09990e3002d065e0998aa1032e119c0f74117807a0cdc099812b008a045c550819703ff04fc73341ef96b624bc61c4197954202bc1a78a09142604c618b84012931045e01e8337026604ac08b920b02621ff41a788d31af60f3c1e5947103de02c2098d20b0266544c786824b01e250a42b88258822f00f419b813302560114357811721864f2ca89824b032e0d3c1f084151fc215c44339501079e15a470d81310ac1065e01e8337279635ec12f83cf0ae23b4a08bc117032e00f419b813322a634ac3fe8d7b079e11c20cbc03d066e04cc08b8045032e1ff412f88d305c235441bf8e89158a24bc57a4197807a0cdc0998117008a020c060824d032a398208bc12b007a0cdc357834f0ffa5104422808301020fa433d85130ac2007c1ee861f022e17220cad113154104c60ef8e30825700f419b86af0256145ca2081308297145c0ff4131851a1abc01e83370256145c0ca8131015e35ec1e5906c825700f419b814b2ca600f419b812b0296482c9e5837b09263b842a2414b807a0cdc0958879026202bc357828d1af60f2c33e8515216241ea095c03d066e04ac28a80510262091c35781330cfa011401e8337015e0edc1e5944902a6148c4d7936b14b904ae01e83370266011401e8337026202bc12386af0256482c417814b02a62e0428e864529ca2954a8786b482a73b4478e81531ee1052e01e8337079e08340cb91e5211e2e049e88f96825700f419b813102560c348cb814b029a51240169287019e2e048998e94825700f419b81312bf2094c123813304ba0b3c186919725ce4804a248fd917023dc46f48f4b095604aa186c03d066e04cc02280af1af6065c5c094f908e50b3e01e833706e6017a12ec03d066e04cc12995f906e604c405788792162150c83d8d7b2416474c18682bf077a)) (q (ReplayFast.packedGroup 6 0x57d204dc62d2791022e057808b03ce011a045c09b13de02bc04583a5137e02d4071408b811628ba071cc4502c9026e0718a270cde02bc316809b141604f41fb908921a606842ba823106460c5470589bf05fe42a44d641a18b5e038c04d80af0c5a289c3378a0b0ba61efc3ea813d07ee0c0402b860720d626fa09ec0e30136282c5138a15027a08c42bc83fd034104f604d8a0b2c9e02ba04dc13d008e281c04d41ffab164a2a09eca15135a02bc09380e3144e19bc42683f3164e26fa071ca1501c628bc0368a2b075602bc271813c83cf28547fa83ef143d04f64d6820f0266403a071c0e307ee022e05789ad0cda19fc0458a151fea25ea071c37d013702bc4d691650eb61ce4b098a14811b18ac33a408b909a17542e989bf175a282a044cb6914b6026c56940858c9617aca4881e680e302143f4905d00e1021e1148e0a810b1d34042808b010e0224499829b07e6237a044c08b011a02243d1928b010e1d3407188a9126e366c1db40e3810a0fcc0ff40878e160224043825d010e0a3409e408b80e2116c045822f0e721cb411882a104b1022e22d80e30462022a071c22f00e1022e22d873928f21e8c3a6813d010a022c128905901c62272150c08701160a8209ec071027a194c31b80708537366c45642518112023415b413d8fd204f4128829b074a07fe3a68089011607fc548889c853709443f39065010a0a6c2ec82cf11960f8c44e83f31152129c45242cf84a21fa40ff8739010a0fcc28880e30462538470541ff8e9a366c3858089010e07fa15ac28107e60aba14dc2510fd21d3415a87e90e9a366c3858089010e0a6c95d92a711bd0ad6044808b11964a9c1a8889c85374a9c42d425181121fa4385808704a2097644488952576214a12cd479111109462ea87e90e5a4b120ffc85b2576237a09ec8a100e2022404392bf0e1a23dc95d885c80e304f403888a103fe0964446413d83fe04f4444813d04a207fc1678894827b097409e8231046a0bec0ff8071011a021c41d85750c1216bc1858245056a232c82285791f4622f471d413d827a094417d808701160a6c3998711253a1cc43af872b21ba022404682470b46232c03682b7916e4a2c456413d8c5a0bfc043808b0279097e882918884a307fc03880870116214c42e88690c56215c1288235027b1c1c30b813c84a301c442e81ff05f6214a0ffc25f03fe01c4044808d010e094445b88a110ae091c45684b703e2394a128c2b704be07fc03882cf1282016447b82510f424a72167c089010e0d0a15bc1ff01120234439886925161e9486983d484bf0224046825f0e1a1c2486990dd056e07fc43988b72c76250212fc1ff0112021c167825f10e622dc95d8940859f01c4044808710ba0d64450425f8112023412f885710d24a2c3d287ab21a61d54a3c8d9b0462144442d425f8112023412f82b7a51613d425c893e84bf1e943d590d30eaa097c45694791b3608c428888de84bf1eac3aa90dd0cde097c0448087011618ac95d9059113a0dc4a11962f1151097e0ff8089011a021c12f8977110e254c94587ab0e260dea12fc25f059e0adc0ff805912da0224046808725161eac38992bb048d0b3e15b81ff00e202240468087059e2404170928b0f561c4c95d88a085c301c447b42cf856e07fc6b782e1061a24fc170830d01120234045862b251612dc3d590dd05f21c4c167962f05e90b8612e86ad03fe0224043894105c2145c49b85d311ce22da170c1ff2586238c45b812705c10c36044808d09ee1ea440885271b6d0bd612e8089010e376c17a92bb11510bd612e8ddb12650b3e1b888e0856f0adc3d482ce856f07fc15b8872859f01c442e875310220bd416742b78112023427b886e84bf07fc038825f10ba221c15b887284bf01c40ff8089011a021c12f8977121a07c472984b912d1097e0ff8089011a097c94e870921ba4aa445b8941024e51b212fc1ff00e2022404680871142240495487ab0e260d620ffc30d03fe232c0ff825d00e201b442b88a1048e4a740f887110ec24aac1bf41ff80e20224043825f03fe23dc1a1d2bb024e45ca0ffc25f068609741a686a703fe01c4044808d253a07c4386871121a61d84a3c963b076a0ec411882ed06ee512446f837125860b0427e84fb1cb23cb21a1c34d00da097c044808707c21cfc388834287c301b4b1d8058869b097c1868071121a0f841a6898487c34a7438690d32c76254a1a6c1ff061a23ac1b8826504b9097e186888700da21dc12e86a703fe216c12f92c283ff07fc42b834d10d10f56a3c886f04621e44661434d9b361d3c3c88089011649d4b1e886e83ff0d34044808703fe01b412383d500b107fe1868089010e254c0ff87530e220dee95d88ca83ff0c340ff434d861a0dec12e808901164a74384914b1b360d341bb88cb06ff4a7438987c12892146caff437b80e20224043837b10b90c36038837f061a21741f093ab119e0cac47e43e1861a01c41bf84a911e50f566238d9a876f08a446c437f84ba01c40448087061a217448186ad0a264b0c467837b9142366c3a9871106b34aec47b430d841a0c3442d88e1113a18ec1c1866d0112021c1ac88d90ba6239c46f43598112021c46f92bb0e1241941ac4343a5760162186c08901164b543a6925a859f01c4044808b10b64b5442e42b78706022404692a922ce) (q (ReplayFast.packedGroup 6 0x5bc950422d9a5611b2074cb1900e2175417f8dfb0c5a19d43b1918b03861f0c398822d0f52258406482e71fe2129c07484a10bb20b5c63686e10b9617249f986d504e210fc64f90551aaa21549458c8285cf16fc06442db85ce0b6c1eb437f86de55541b2437b8cda518a1a8c661083d0d363228ffb0a7a158419c866105a10b2e5c28e7b166905760b080df0d4e057426e81af28ca41141a682cb06a10d0e2d78317046a075c93e85711f090b2e0b0816b09ba037c35381af208a0b2c1a18c128597037c35384dd035e41140b582cb06b3105412283011f410d466068c9d0602555a1a6c16b01be1a9c0ae84dd035e5194322816123924d5421c8f19069a31fc6338b79154e58ec093840125910d3626e80df208a05ac1658343882a09147e342cb970a2ac47458c8882bb05840ae418385960fa40c142cb97be3fe2128c1ed154d060e6ee86611bc1057606f86451a5a0ce42e1904502ba0314512415d81be4114128816b28ca1a9c322952102ba060a0b0c0df0c8a05acac482cb015e2de41898b850b7e1054822816101890b2e00b816b01be1914ac482cb14320c4c51294650b7e10545129045048a0c22165c0df0c8a562400b831305950c2600086611f950b2e0b580df28ca1a9c3229521208a057463f8251193a16fc03a81230cc2091475093ad1b41057618b813f0596048c3cd86f702b90b2e6448245082a3bc2161c5b90e950aae00b9306852738a423242918fd21ce412e416b82d62d5c61a8f6f274905ae06f816b189907d61ca861304d107ae17f9474838328fcb0281271615060e0628b8482f3319c502892f18b905ae0b581791aca312a0bccb57062e0c0448f9251188a2ebc57c83f31ede350c2e98c2882d719145f5816b2b120c4c0bc8c4a82d72fac0b580c882f32fac00b89f702f219845ab8c35024615f42da8245208a04cc75041798d4e19940e58c4a82d7005c61a8b57123e138419b8ce7175e3dbc1f74145823e4f7a096c2fd06022ba206fcc4f01be32d42e08b89191a1a4455a40f38b7e075a06fc0df171203cc5148c8d0246328425a883b04624bcc1fe812c820b0cdc8a740f3820a1374079410581be03cc07ec6ad035d03ce2558cae81bf03cc06f80170d5e2e243308cb3188a031422e8b1e81bf2e2406f8a29182e03f40f68ab481fb28a460b94310eb6032c64640f381be28a465982452cba0aaa06fccb30b7212ac65786ad09ba005c60b82450602088c7e78fa500020c2c8e488212bda196484192db254e3c6406dcfe908b1032e09180ca80f317540f8948880973dfc85282911f0100d601a804b02e64092025c04b006a01e40a880f31ec603d47f380d70092395c75e80fd2cb238e436c871b01ce402c06d8f07030607048d183430a9a0eacac9841709bd036e0b59024806b0f4c02580f31ec603d47f380d70092395c80e806508fe036c0409153275a4f2c01a8f931d7a4054a7391df052659641a780df05ee07aa06dd02500e2012c03c815108fe01940798f6301ea3f9c06b80491cae05ac0b98f071d7a070406d902901fa0d0c71c83ab075a1b4c80587791b660b2c81540fd9fce395c14582931fb61bac7c940db8382153c0a2404b80e2012472b8083210a44e40a8804b1f263af41a89029069a407424581050dae1c64812816b02f23c1c7758f632cb203f426880db087a38e40fa86e31fce0a2c1d582c306110d36812908500963af4936801f010601240bc9659069a10821a8c0830092421402583511d7a0d64b2c4351a10a007c1bd8351084240721bdc49706a240721acc179204904160a886f1204a05ac0828f0686a349b480a83e5210a00d40248e5708c63a3c2158404869b11ec80a8e5709224084a7383e70e0a3a3a1a5c4e31d710d0e0a8804902e6395c98a881b1d790c361cc8307269e17ac2e542fb8c92532c17d413d834a1dcc09e42fb8c8a03fc19f813d0d5619243108d5100521edc1ee80d30d46081c84942f58c921914170c1650676088c06242cf988a291214dc23128f104f6324934f00da04f40cb828d04d2191414d82b7a93e091a14dc64505360b3c15b84a915710b3e2548058856f191409384a9194a4d940a942a1a21648c43cb429b952e31b4631872f17790a362de806d027a065c11782310c5e194c3f4873901fe083c12e87ef0e42191419f86ab0c92078416a84a907ba0bb486b959684bb0d2c123420f8c46182a09ec13d0c8a03fc19f86ab21da08bc11885bd0d560784876862f041e1aac2ec82d528dd09667b3820fa2623b8a0f0c6a3038f172427d867c827b1aac876864500da19240b2867f027a3114a4f81e081ff03fc3558649089a000433e86450c92083c12281c6841f14543228649048a059411782312262192428a806d048e07f62548b6681ff1aac07f83d9269e0f6c10080f7285a4ebc2aa95e4834308c491d40ff8c921aac22680ff0a361a8c1ed83d901ee4d3c0d081fd0bd506863248645034216f432286490b8a506a0d0c0c502c903fe35583db0c9211340d0820f03d2192431780ff296e328a07fc6ab0c8a192407f4251818a3272107c1a103d21924107916b018a32b2107c1e90342232412381e78c8a19242e280910ae9068635586450c92059407fc5c5000219242b981e7093203fc34a81a083cf424c2a381a1a052160c80d413d9a2601b459440e387fa) (ReplayFast.packedGroup 6 0xee00380510d5608bc01d952706ae3fa485086a525650216003805100f74a1c8c28c95271500ee117803b0d56014428c92ac8077001c35583950452539468092b506de0144326853d27660d8c06a8da921820824312831f0fbe251c0a78f2f2bb20cfa003c6ab0c46001c117807b06de0e546d4803b03a6006c09e407b800e0144042801f00f64aca042c007045e014488c86eb008901ee003822f00a21aac98d822522ea0e5c10d403b8dd658da003c0070c921934355906d007608041048207079605340428409026601ec0c995fd069e16ec2e2812a810b1934a88403b8c921934a8880070d5600ec20485170dd6172c34a85648077192491d400786421924028864d0d5648ec88c952727064acc003867d08d20ee2003c64924764a1c042814f00a20c849c185cb2c06446495985bd0d2e1a54a9389270352193433d834b0282456c0038181067e00ea003d13f01ea11e42b8800687733c442b9403b87ae03c423c857100750d2e324923b010a014419093830b9634ac32682d50ee23ba41e5834a810b1924028923b06424e0c2e58d2b0c9a46fc07f808505aa0f2c98b834b89c6515a042c0510642192491d93830b9646fc05f85bd0d2a1a5c94381a9269e19341eb8085067e05b40b48649247634ac32691bf1e22513207fc6970c9a1aac07f83dd05aa0cfa190c6230c9a36a4af88f112b950af635585eb0b9a5772146d2770aa109661e780fe84531a8424d869e843750cc35141f3806a440a0f0ccdd060e14f44c941418c9a137a028c06d0c9a137c5e585bd1a2215d411880510282123412c414182725712028c57500a21aac1b981972bb608a40a082a503e6078416a83dc83e704e49a78d03039315cc190959503474e8c2e44141aa8a15d46958fcf032e050418683731ffa0af44bf821a82830dcc355828d0d424d3c29f854119ba4cc41ee412b8c9a3ef2028c06d0c9a138c099864d00a20cfc75c405180a208c409581a3028255141148aa10c6616c4a60812126f21012090c1c9149e04845b041418ce619c494f82290281068e05a8aa12a7218cc2d886510c9a0cfc682412b80a21aac28a90ed255a553a028c575045e15e420486ab21da145485784890c420144a5083bb0d4214044244051845e145435590ed0c9a04cc956844f0af2102403684e909121884260812b215e13ac028849107320f040d1834b03e6563c7b08f03241a3d020f9c8d3132e19341fb8671066104ae036864d09d21aac1e483cd077242ec35081f3245204aa244c64d091e1222144c289005a541a248c64d1d0d123e32485c4891308bc28a86ab255a42bc9a54485a19642021cec39d125511fe6a0843b1d9511ce88c857488e33f7c7dc446d85ba2e4a233c0c90a46316a230d15d2b750b2e230851d059511860988e7b166507f61238ad10baa4dcc337860d170a194c3f4878f16e6183c1fe90cd03f9117625c816e875f0a049d185ce82632aac0798c6b19022df40938131019103ce5be8461181e03cc5558c81024e0ebc88681650d4e1ab46548ca303e243e473c8c9d27562f3a1d7caab1902049c1d78515078a32721d7c0f31556320409392c3179e4fa43b792d719390d0e1c183170ec61d0436283af218e51e2079cb17068628745be80c900ea0c5c079434388c2303c58b846705fe117426e830b16fa08d455e8ca928ca369c1a180c888cf2c5c5558461181e328c0f8846716f91186238846d195211cc5be862d0cda118458b85fd29b11186640847108da32a42398b7d0cda0dcc2308c6b2b4a2aaa230cb7d08e21abc8768461193a2aac0858bce88c311c45be86af08c232045558c9d024e0f12239c31716f911c65be816519024434555446d802e2df4064846d194601b426e8c9d143a320409180750b7e4fa418b81d7179e2a1458b446d89560322233ce19299911760b2958116f90b7623582dc873b15fc1ce4455846220ea035cbe700d6129c5fa406b80d6301c22a8ae5188a2d0a22ac8f908aa2eb40358c07181605545cd445594e608fc604806b180e2f9c353864508aa0164822806d2846145c1228c0306e241846008b9b2a1e10540c68f34847f2d0c18b806b180e193422e406b80d6302c1898c090c6e2f9c2dd864f0fce419447c823f168644c4118822f0a222a0c5cd8c1114e6200c601423f96862b941898c090c6e2f9c2dd944680d70c4c604863717ce16ec32787e70e861fa43a6873916860c5c23383772a0a08fc0358271244a2e6c30994d915c9119e8c0846589560162231c5c30c8e34b222fc1150b4d0b16162866488bb15f460485c527621fa439c9487064511562558be6859343bc30e8904858729d451e8a5305862aaa073c1c30592039c21ec71b017110d65458b5b1872314494b8bee828f055c24f843b085e051c6a0443382721baa20dd265045d10461b882811db214c41f9850728ed10165dc869114c50fa69e585788787004c61d8b5d185e049c2e9951c875b20ec2bc867b0c921aac93783c307d208bc2f2869f28020ef468b90c30f9e0eb21e1c6ab078603dc678869f26b649221f4c57908d24b82190d0c32a260c821f2cb5f07162cb2038c07124250f86038856a87b701c46af43d980e244ba1eac0710d6502e603880b8876f01c43bc43b180e21ada1d6cd7502fe022a173c2fd06022bc216bc53b0d1505be8a590dd031a))))) (q (q (q (ReplayFast.packedGroup 6 0x28c09ec64d0676000486b93b88257435cacf40a38b7a19543f9876327f5014605182870b9617b49a7800f063a10440da94e3091a08bc99d80508147001c007934f036a04f42e78bcb0aea04e42b993d704620ff41308cd30c6e189c68384b30ca61fa43c780a3098a0504095413d836a0a0409e40518462001c3268051036a0cec00090d7048a07f209ec64d247617142194091848e48940e8405181221aa4836800700a20dd40ad813d0289056e7be83532301051602886a900da001c007867f0c6e05ac2dd864f0fd21ce40a2815b12362b343488a3e82b74fdc5a3414580da19fc0b585bb00a21aa4003800f047e246c585413d80a218a40a2815b257e04f20adc66f0b7a18dc32786510fd2175439c8a36828b48ec11885bb0c6e193c3f48739000e01440369479028902461178231000e014403680911dc616f47b3866f0c1a2d1c1428acc827f252c6938275134102f60be8034814701ac79184c480a316f4003827b0446193419d8001247608c40078d170c6e193c3f4913100a2091452c4051800e09ec354864d067648ec11c934f00da01440c9851707e6486c2e2950f1cae3af40d88f4480a3193431487bf0b8a3422007c6450c9246d4007806d017a01440ad8007027e02b40c3800700da028c0c9c24b0676174c000824516cd061eb0587f90f7e452c3f49063168a2ccc581955e827f056c003800f00da02f402886490c5e08bc7718231030e16c4328866f027e2d1a0c3c1310c6a2e120adc0510c8a02f45b484a716b9014605e8051001e056c0368645170e2dfc32482e127b2296c59d8117063603943c88e1f2189056e31787a70f1e1914324800f00a201b40a6d6170462171494891c6828b05145a58b47158616c4337950a828b08c409f866f26da175456882451bf104fe5c2828f159902f60f380bc8123024411740bd8c8a003c03694ab0c9201442e285730aea0ff4118942128f10146322864900a202f40b28b75188a2c4205ec051000e08fc324862f0282193c3f487ef0e5a1b040d080bc827b004c99c8af48257193c3f487ef0e5a1b0405ed13104fa2b22028c00f00da1924322862f00a2001c11f80ad24760cec11885bd017a508c15885c523a902f605e91312c1502f632786510fd21ce42e9947916c10146007806d0c921914a558c8b16ea2a8c0288bc902de1cdc48c9478801f036c09e862f0ca61fa439c800f053608ba007c0db001e191405e862f047e01648da86490cfe04ac09f81418b6216ec61c413f8ca61fac9a784ab02d619bc77a950b0c0652c48bc8a3b07e60de4532413d817a01642558b52817b036c00780bd027a091c254822f046218bc32486530fce1d0c3f786c10fd21cb45b38b410b6209f456380ad1a622cba09ec0bd01b618bc32987e90f1e04fc09e84c4827f08bc11894110fd102f631780db0ca61fa43c7812b017a0ff420990c516f24434553413d87fa02f2095c62127e61a5495740ff8cde147422491cf271903ee3a38e7a81b7191432481650b6a091426f85c52cba3f3a05ec6450c925442056c6230c161a5c953408587e6021a028c2f5072a083a025d11528b500de1a8881e80531aac01b86490be202f42f2869f072a0144061804b00523654a2a4029a5c2591c014404b806e014410180070096022a028c6ab017a17c4115404b806e192435585e50d3e0efc1ca93751c8e03ec00382b700a2012c636405182a2174c9008051027e3be2028cbd1028a2ab2025cc7502b62a5a021cf7f009638dc72240378d56010c32280370b923694a3d94f3072a0eec0e380da806f00dc02182d506bd010e01b80070dd100de10082092c0617249a7806d0d5600dc85782130d3e1a8c77b94331e2211ca01bc555274651ec2e240078d56193400390af001e47f401b855504020824b0180bd10be172201bc007215e003c021823923fa1aac1b98051006e44d41a3403b887a07ea01bc007001e19342e291fd007600dc1fa81c8806f1aac003800f0c9a1714857804323fa0dcc02883dd060e0b644c48572801f003c1188036801f00dc86b85bd0c9a0144003800f0476091c0428571210a137caea90b129f5021632683b8806f0144ac1923a802b01248438e2e801f001c042800f060e005416c830c802b003c00390af075a48ea007c007215e0dcc007822f058211bc2bc400f800e0dcc9c08085073200dc8578051001e14649bd82bc801f16f401b803b010a0efc0f48007047608c41b9938107320e5c00a90ab11f602b448980370d56014401d950f010a0e641bb864d2b0618dca90864f0a8a1fa43f394010e721d0c007825d059645742718e54802b0e5c355820305aa005434e40ad851a0a4432a40858c9a137c00380370d561a8411490af00a2193471485451162078c19f80659a2e060201bc64d0c9254440038649247615c4042830522ee0c1c16c837305f642bc145864d0b7a421c88d84df1fba397c8238fcf025637ac09e82cd00ca03fc01b8695116a096481c904f015a3dcc0e18978827b001c324923b010a421c2de830522ee0c1c16c837305f60eac7ee8e5f208e3f3c095904d059a01940a8848b01fe096481c94fb1ee6070c1ae40ff877a061a042c64d1e22001c324923b06e603fc2e48573215e11a411c90c30b0900ee1d28007810a00ec9ec8395000e014435582931a71021604280b52475) (ReplayFast.packedGroup 6 0x1cdc3a087432b52025462e93d91785041606d816100260dec25a801709ba040c336817923fa24bc4d38c411375040e3368a55015e2dbc5bc8d0f06f617545b191fd1599036e00984ab048e2abc02c8e8b193503265dd925118dd02de2c8858f0d02514a051ca85254e06842f380b680ab19b4ace40059a2e001201cc0591352091a009c10301b6005c02a84dd069e028c01c88d322c2004c06483190e6e1d0c04ac63b071643aa01cc05501b6040c00b80c909ba0d3c01c81051e5e145c04a81ee820b015406d8103002e1374469834f0192028c01c8bb314c22eac9c987971032115406d4103830e015423180da8027028c02a803901b605ac62c864502062fbc69683010b5e30e406d803900aa01b46258645125218b4356801300ee05d457e85d3185a2a2c1f982431765040e02a803902d6316406d86452b12064a051c0db00aa00e45ad80a316be076c05bc5c3016d028e0648b5301b600e45ad80550146145c04a40a381462cfc01c8b5b01b601543568a4d02060d3c26e81ae820707b419e9392814719fc01c8b5b01b6191c02a94732b120f94596834f26d21d143c7810280ab036c0c38055020a036c1af805580aa2fb453780a317e606d40e58b96836b036c0c3883b0462015453788f1002601ac59f92830baa174c5708d1f17c901560518055030e31545af8a8f062e18b449883ab01b6004c0f88079160206d42e98c3110760fcc1188e0f0e7506d6316891080ab061c31e80db0c8e0c0402a85d90b86117a0cbd0f30bf252ba0c3c03916b6032461c8e8b1515028e06d8d650072028c5f783010869028e06d8039019205ac5ad8929030e0d3c19b80a319ce2ecc1f781271515061e06d941d002d05ae18980da82074e4c52640698afa114201cc069020600e42be80db03422edc0c38b5f032e30c4afc816a832f2d7c06d80170ba612a49ef8c5509ba26ba0c3c069007215f408181a1176e07645f9416b951e05ac0858c3c80d3040c034857d007206d2034c039269e040c2be8373056a040c0cb85d300d22d440e691fd048d01a606d81032896065c2e981c700d2061c8fe8a8118522ea40858c24830f061c0e88a89021601620e3c10301b6065c2e981c72bf22a040e58ba8838f071c5d781cb150d071e2ed86390a3e381495c880b0f1e1e8c0aa8bab080629820cbc197038e07240e6cb2d149a072e19580c8839300e4081857d0341071e316819722da03220cbc1970072040c2be81b5834200e4707881483434d3c1b882b4832f00e4081857d032e01641238373269e004c15a8a89269a07420cbc0db020616d400b857d23fa13745c888d30266475c0d0418798561454624410381b6040c1d5818705fe065c18585b5072233cc67f866119f5065e081818705fe00e400985b500ae2d7a0c3c10300722c041c18828820754fc0818ac500720e445af4103830e16d41788af502060d3c57a892f0191040e06d80391602176c447801709ba032457d84b50a4654dc880957f10162034254878f2216040c3e6812907c1061e59f8ae100722fcc316839082eb532483c4039832e00e406d857d208a108c18585b5048a3e9c00086611f4901de2ea956a807315f406d9045032e1a9c322867f002600e412280010cc201dc59f88f100d629bc18b939d0ba62f9468f920f172e0904121816a80ef54fc03b830124a216d459681870a221c7c8e2407781b60c04928864502820ddca248d1702ea01dc7098a6082eb384c5d54077848a049c74e4039832e036c0da834f0b6a15f4822828b1b4e105c0be817502f603240e383010392091406b8da11d423d647d3803900ee03c4365953d1c81072606d81970192071c18085b50afa41142ba823103920ddc6d2824523c23e9a0e4c3010b6a45943ae871f20a5071e59f806b1d1629ba0dac19701b605442be81cc832f036c00b857d208a16d40cb88d30266068612280c50cc23a820cbc57d01b6411419b80c4832703240f7834e82c730cc36d932681b7064c0b180da8327036c0cb86370c5201442de864f0fd21f9c3f987eb0e9a41940c981a106862c020d0c0db032e01440d085bd0c6e193c3f9876307561444707916483430eac11885bd20ba44c43f98f6d0d79065e06d85bd20ba058c0cb8b3f2c0a35dc03541978fce41943f4874d0fd6036c3148007032644c4118822f0af20ff40cb8b0115ea136c064419787fa036c00387e720ca1fa43c7874d269e0dcc288830f150633841388e1d14c24c8c5d54193958a2d7c0c38b2d14720f8a0c3d34f00260fcc9688b5082c71754009937281b7036c5ae415b8c5a058a06dca8d02b6061c06d8bf1068a37348b2875b0e72064a0c3c15b032e314c0368186832f056c1a280db17e218b4496801300f22bfc0cb84a9185e483c120419782b6061e626810b1875056e5da818702b615e41fe81591875061e009815b04624a0c61d415b830e175457f40db96ba2a3406d8aff1876049c2ea815a81b7036c6298a8d23fa0f0a06dc6bf125a068462d81f5176a1aac2a68b5d151a065c62680db048630ea0d0c67f151a2d7431680c908ce18ec1958bb5030e41ac3634193ac2630ea0c3c92d0ba60fcc617415b802654720a2c8c3085e11fa0a0c64122ca43f4874412b8aea572c2e3837e81470cdc1898465039630e2028c64d000e06d4028833b2476088c00082310256)) (q (ReplayFast.packedGroup 6 0x7040c9806a8383049c03541b580da01f20c9c01311fe064c2e985d517ee2b9c1f98b9d02161dbc96b807c83270bac16483fd080219bc5fb8187a19a01f20c1c573291a15d20bcd1a514ca048c524416b848e296c59d887116fd058620f8571220502ae1c0808e804f023c009857302720ff405c807d004e440c8d98d7d0a2a43b4229848d0156553a0aec08f0c9a0cfc009815f02ba02ba0afc013011e08c40af415d80ea05720afc5c1226105768a984e51b8504466ef94ee8173259c209408f845e16f49a785790aea106c1fe840700a2023c336866f0ce6183403e864f27e605743f487ef0bb20d6c36094fd0c0d023e009808f045e4d3c2ba841b00a215e42038cd3022201f45d685bd07fa19543f487e70fe21fcc3c787a320ca1ef43b1833108263d9c58980b91ac201649ec806a822311d424693f3050e340ca0f408f8b7a01442bc83fd022219543f4874d0f1e057c03e84130c6e542c0478b1282bf16f432a87e90f1e1d34028857907fa08bc24693f304e20b9414484b30c6e542c2628b131c3a2b6a050ca47014228ca047ca3b011e2b6a088c0130af20ff4117934f0aea106c203805102ba04442e5827102bd044602885bd045e4d3c2ba841b0af2101c0ae86550fd21e3c1fe807d08261934088815f095609c402c874923fa0cec1d08c110b35057e2de86550fd21e3c03e84130e9a014411784ab00b247f411f8c1102be461a0aec475091a4fcc13f85930066340c683811310a1053628a807c817301445648891162602e465e412d88ea0532079c1c500e102e628f8f510a3e46ac73292d9094a0e3c1c68483095a0f6c05c877f0e06481495484f1097a1112013c07d004e03ca08ac539033a11c2079c15d279e172c2ba80f307ea045409685732236004c2f991392205057607983f5022a04b433b81390ae6335c66a412d8cee04e409695cd0b0d04b62ba93cf0492428208ac0f3218615ca079c1390aea4d3c22993f3091a089468192af09361a3c96d40278cee04e42ba934f00fa0454aed8d0301e60da4229848d1ba64abc8ce9095004d03ce08a934f0272576c2b980f3041a430c68186772a4a00cc66b85871d820fc400986790cee21b409680272c3a07cc7a685c1282d0456abb8114825b19dc17186b10b39045633b934f07ea4e8c970919b0b92173c284850f03be598c8ab8e9b0b421a3497384ce820b0e7c08a4101a03a096c6df40f38cf2099433b841701e604049d18647082e04041fa8edd004e1422080c6471dba15cc2ba934f08a6089c9f9919b042a0e7c4c184c11afa4aba079c41708ea0fd49d18cd481bf107c00940db8b66004a065c6ad058a06ba064c37d07d502868b487e90e9a29c204ac4a7002501f60658161012a032403e80a102b503260ae80da80fb025403e80cb01b62e1c35684dd060206bc06f8b84812b02540658c1501b6057404a8b47062e29dc050866d273a01aa050c0db00fa028406484dd0d5a02540d7812d0baa2ba458d80df98f20572064c0cb0baa2c72050c0cb01b6025405086a90d5a037c5598c15170e25d42e98c7107e604145ea916106fa1ce4b0d40a18196036c05081ab0192174c63840c981b601f426e80a1035603241b88095035e4d5c2e98c6f16c60ad46b583770281032604a85d317f1028603e80cb01b602540508c15173e13740d78c1302aa0572050c0cb01422f540658b87156604148b0873f193e1e548858c8a8143174c06d807d09ba06bc18080c901e6028459a9251170903ce53392511561028606d807d09ba06bc0ae8c7919123a2c079407d80fa269c69e8a0f012a0284a428a188197040404a80cb14ee443411f40cb80a2037c31b80ca82bf19b431487e90fce1fcc3df90650ec64fbc988410180a2037c31b8095168e032e1c184a280fb004c080807d012a032c5a38b8703da014491180de819705440808d3d00fa02540af8c15191607b4065415fa536040603e8a55156605ac9d28a9c80fb04040af8ab1012a29dc03e815101b62a9c9728415203216cc03a83010305057e03e80fd01b504060a8813302f2047c03e80db0d5a01d46a2920b0102020c42294410d6a006c05f8e3080fb05e406d86ad012a05ac03e810102be07b40358f23294e4d7c3cb8b9f0e820ca411a84a715d206ac5fc415f81b655cc54e815f02ba2a4c3368df282bf01d40bc80db02d60544099814b1a7616fc3308d48820302541288c0c8197032c37b94ba80fb01d404a8151026605e40b5807d0cb619840af86f70e720c9418a81011a66082c1fc8144820321141e981011d0901f673e820b030e34ec904807d0442587a0c3c06f2642485c197417996f202545a38a5503da01d45b781790df64e4a0bcc1511a7a057a0bac4ab002505ae08f81231539040e0078d00812b02540818161970e2acc0828c8b290a327a082c1271915040e081800701be18c43368161117204141f98897166a1fa418d838b0e9a554c36d834882c3001c06f86310cda0584082c5bd020905860818373000e037c2de934f070245a43f4874d0e7215e41f98ce104e238749b14105845e08c432885d322622d8a081c00701be18c433685bd0206542c0e04103aa162b3204ac095002e004c06d84dd02c2040c3368c7f143255742ea85d3162a094c6334095802e004c06d84dd02c2040c316866d020a2a74507831726fe) (q (ReplayFast.packedGroup 6 0x1ac40098151269e01ec2e4805d1e5e4c6c86780cf0aca48a46cb8dcb029e02fe1968d5880bb1ac42a6867b0a260f744b584590c3e017423d8d4b1b2e36bc79f8dd700c636f416380f280f7081c3589175020e358c74d4035811e041400985c10092009c11885cb0bb2164c01a86370c9e1fa439c84a70f8a51e456340358a2e089c797807a804f057410386b100a2004c2e0857302720ff40138035017e1bac23995cb0b96102c24688bd0bb2145c03e8f190aca02e41b0851b04322a9205fc15d040e04e401380350ae60ff43588051002617048fe90ad06e60ebc9d195670a260f742e485cf00fa0ddc89285d9233a02e493687db12422a9201ac3c923fe4e8c92795ca804f004c2e080351ec64fac8a380271cae02ac528813703663fac75e4049811e041400985c10c9a0cec05f85710caa1fbc39080ab0462044420f806f009209bc84684a706022d0205fc0130ae600d49f591c9242e0582059cdd50025029603e851f272a4a9a04bc8970fe21ef43f487a30f1e4cf2049c2b903320afa03bcbc727b6325a036c27f0919006e00d84531a06045484a80a71e41013e284807c80972e645df40418b7e004a01fc401002500de5e493df16e900c60188299037500c614b93290e1a1c44869876106520a541da402b8c5a1fe2010c25f2bdd000e0018041007e00ac0098021006e48b49148031003e08f4199404180561374049803f80561374001803f2186469cb0c8d7d0ab2008403680410182013c9e591190095013e0609619081648d4027804b8c8a0c4c2d28180808300fc00c80030a7614f406a802b0006156401f84dd0042430c0368d7d0d5a154c1f68645234e544c16f80410be20e5ca3983d72b92198443692351b050106b0c80130c8a4ea402580770ae2010201fc03f01824e1401086450d5a41b43ab8ef7072e0dd203bc13300fa19bc0a281471542265c05789550b6601dc4ce403f807e025c204802100da19140598574812f00ac0018d7d09ba04cc2ac806d0c8a170c2b880a5012e1694020403f8056000c0098021211a4bcc89f922d006d000e01584dd007e4f2cb2f947b0bb2191468d806d0d5a0c4c88d804b017e539467a886d026647fc014923521861594020965b082e0ef400140bf80da1ab401586450626012c01f84dd279600846968339061601fa01fc02b09ba004c32286ad012600dc18996208057039c15580f70056422c01f820502ee005c1a6864510da02fc6d386ad038e14ec21c80d5073603bc6d2403f81ee00bc018803f003e422c00b80e7069a053c03681a50c8a452418a8da70b5e00843568f1927e24e6c006806f24de09dc00981af0d6a0b0c07e8a3506b2290a07ec1d705fa522c52c40f7807e039c845801700421ab41a680f71e32102c9cd804f01f903de07b8021002e0aac8458da70b2e0c2c05f8177285103de00b81c081e318b43ec40ef8b2e50a2073c579017f369c84580210c8a4a1c88c8571007e02748f289472cb6212a059cc95299d008601080b3007f1ab40d79464804302cc01f809d004202cc2b88da6813b1ff4009403f804202cc8458da705161914356854d23d6479478c884b0ac225fc0d785712c42004c8a990872272005468b815102d24d4406b80c1002e4e4465392210b8e258c81788a71f8a018c16980bf007e3a0c757809d1d9902fe7248e331cba027623e80e6807f00fc04e8f4f0da610341db40b3804213748a980b328ca076c90b92f28167191405985591a3602fc67a837106a902fe05986ad0ab619f2059c31309ba04cc010806d0c8a461400995c9006e15c40a28aa10b6602940ab8149266d029626e965e804301b432280a505be02cc05f80f501ee03c408484dd027e145c96080ef02663df42d285750042010209fc10909ba029405980f101ee03d418380c3017e072490b909f084248cc017942f09ba01b40d295850cc204fa0e4c1090026029405984dd01e203dc07a80bf006e544c86195b51076285c0a781818aea010600980370cc20cbc177804104ea05247f14109814a02cc07880f701ea030c05f86ad1e3203f4a329217039903f6009884b0d5a3c64036807d0cde1ff486195671c62053c79f81811af626844d19463134902ce05282df0166005c18840b3814a03f42a980b30cf64d6c16f86451326464406a40fd85be42bc18840ef854e45ba052c645014a0aec07780f901663c1405286e50c8a0aec07780f91a36074c62b911081f301b429e82d681df029437286ad01de103c07780a51ac60aaa077c0a501fa03bc07e801309ba029415d806d00fa191407c80290ab2346ca3d805d0b8e0ce420b92fd2872359c2768dc10862405a07cc0fd014a03e207ec4dd07d103be9bd8df5064d02960e5908b002e072433d82b91e0a0d3405281d30a76071a052c1cb002e422c1a68645014a573c0a740a58392145c4bf81cb01fa005c8458da701de0294006908b12fe1914a0181090026497c70341d381aa2494ab441cd8026369c036896b0ff9072e0e485170aa63d2441d897f00da19142d281cb0ae907260e484dd2416191435692c3215e34b4330907527c5072e33093e2839301b43228f270a7a14ec0e586ad03920dc49d941cb9226212a0e4cda7002e41d40249428838f031ca3d41c1a8f614ec6d281e500da19142e485cb124a48841a980251bb651da0c9ca75168a) (ReplayFast.packedGroup 6 0x146210ac4eb0985069e27581a680fb143c03e421388a601f20cfc19f00f9083e22b807c833b067403e420d8a8201f2105c4fb00f9082627c807c840b12fc03e4203898201f2100c51300f902169a7808483fb190487441f7826633420f9d34f07e507be338921883cf04fc070951f002505de8da801b03ce04540b6820d00fa07d4309816521121c7c288823102ee10720f3c16d07e50796687813e8037006c0e4c0950229045e0318114803700d403b816d07e6039c00d81e5048d006e0b683f301ce483c01a807723fa006c07781ef00f903960b681c90ba604541f9920f01ca01dc0f381f30036091a072c16d006a174c08a81c907e6483c120807d01c212dc08b81f70bca039427a816b087e110ca1140e5806a174c08a81c902da0fcc9078241022e039407781fd01cd07de07280ef0ba604540e4816d07e6039c01a93f3022e07dc0fec7ab03f71d54aaf41f78ba604540e4816d07e600d49f985c9087e045c03e84f5097204fa072c5d3022a07240b683f301ce483c01a91fd048e079c03b82410d5601f4070800f01ca1a7434f851b188503960b680350ba604540e483f3241e47f412381e700ee090403e80e1022e039c1b9960901160c6c07287470d56003ca878d170bca0b541cf81652c2e39ec122837712ba0acc1ee41f380fa039c2e981c9022a079c123803523fa03bc0f7c37d2c8a04fa00dc51708a611d422795b70035079e0e4816d07e6079c07341ed82ea091a0f3c03503cb0cac09f41e386d609a20efc5e50c92002a036c1270269006e036801b0065032606480548337066c12341dd8e9a1ce48ae8fcd244900c60f88030800f001c8114037800e00da0b5c00702d50226003808881d3001c07441d9800e0b3a045c007011500f6003803c822f001c08b41d3800e56aa075c00701d5059e0038166839b001c6714165800e05920e5c0071e2d0726003956c838f001ca7841c1800e55020dec0071a9d06ee00395b88367001c7fa41a9800e0eca0d2c0071461066600395d08303001ca564177800e56620b6c007118d05a600388c082c3001c43e415f800e220a0aec007129d055e0038c82828f001c5e84145800e329209fc00716fd04f60038ba4826f001c60d4135800e318a096c007160d04560038b688223001c6364109800e2ff2083c00718e903f60038a9681ef001c55c40f3800e2912077c0071699039e0038b3a81c3001c5ba40dd800e2c4206cc007164503560038aee817f001c59440b9800e308a05bc00718f902ae0038be2814b001c65540a1800e326204bc0071779023e0038adc80f7001c5e44077800e2e5202ec00714f901560038a6a80a3001c5604049800e2c6201dc00715a500d60038a5a8047001c55640159546001e024801500a20684011822f0462001ca7b80350b7a52e43f4873922ba118402a8a62806b014400a94f700920684011800700a208bc11886290ca60e9c3f4873922ba1184194866d024e4b445dc4023802a19342e280130b82001c02480150ae615d41fe823100a2008c8fe81a108ea52e403e87e90fe602e439c876300d64574adf8077178247ba011c0510aea08c400985c100920054a5c87e90e7206840114007806a005402e822f1a564b4c01d80070ce20144ace8b6a8077012400a80510341001e00a864d167a567c00381f6806b005402e822f1a5608c496980490c9a19fc03d807d011e0684acf8b2f167200042db93b1006a0cfc3f487ef0fce05443d187210f9641943a180d904d647bc18182f7094e00ea047c05d0cda0054969808e80f719b402e801525a601ec047c6192b3a2d9a03dc049041a005402e822f1a561934acf8b2f00020cec1b9961d00c712a4123405d80ba014402480151c9901760288049002a19349a7822300ba47f42de923b07e60ceca5c823100021fcc09e959f0ec645941be956280bb01f40288015048e017452c8a5d14a203849d8405d848e0054028864d00ba2e4c5bb93b10fd21e3c096405d80fa01240528097002a2cc430c8b72809301440af805d009216f400a94b90fce41943f786c10fd21e8c396923b08ea08c403e816301b22b2a02ec5bd045e08c489880490b7a0372024c5bd002a52e43f786c10fd21ce4396923b0462058c5238ad50652049c589404585fa0c04576403b8a5202dc29586de806b16dc122918d2761009e3138ed90a620fec1b885310502141a00ac0130b8200540558446804712ac12e401582ba004c04781050092009c2b880152bda421c8a3803b006a4c6c8468f2f0a2625ac20f809d1b2e0ef4011403ba10e15c43588013020a4d3c8fe90ad060e0a9428985cb0b9e01144b585931d363fa420f809d1b2e0e4c011c16d017e372a00ac08f020a004c02480270ae2057410386b1075615340a88051269e01748fe8135215a0dcc28983dd12d601ec2f385e90b26345c01185cf23820054a3b80d703ba02746a58d971b5e05b42a98063058e095c6eb8d4d090200ea011c28b002646741409125075244e461f9259037a008a03dc28b00264d3c2e485cb254e4e848ce9151224a0ea422c9139187e49640de9091004750fc6a58d971b5e008c40d82571a49017604781050026170402480270ae205741038051250e44648ad8035233a1bac026805d0a2e089c79781a91bbe3cbc5eb8e711ece1754050405d811e08942b8815d040e)))) (q (q (ReplayFast.packedGroup 6 0xdc41408093046204dc013806b032e0282013c137014205dc316866d0d76434c0f980870c46009a09bc17702da04dc04283150c46345c0bb833b1c4905b60b685d303e602da0b6c17706e20a040f985cb012606dc2ec823121e504de028815b00b9045e09a812701f903e608d80a0816b1aac34e85ef1325022e07c808b016a059207cc5d9068a172c354816d001e488407c869c811717642e5827108b607040da917d03b1019e0f686a900ce146c8da800f0d420ddc045406783da06d40c0800f236a0d147008067087e4144926802d0429019e0da80e500cd023607291b50d761e440f34025811a009408484a9026d00960468117038a02340d381c90cee003c012869d0d4217641bb81bb05fe036499580dc837737dc4579434804b003c0468219041a082410586270b9e4b84926831f004a093c0a7830b03760cec9cb41a7811a07140f58671063207249ce81a683d702349a7821903d6467c2888531041e36620f5c08d03c7025c25481d0815b02b4013408d840202340f5818103c507ae0078d1700ba0694084813d03d6014cb2b80d483d74a9c309839f055205920f1c1e3011a003c10081c503d619bc8da86750e8207bc01381f980aa049c03d4027804e51a428841efa36a19bc35d87910cea1d048778329062a08c4013857901c601ea0f5c1e3038a46d4100866f0cea1d040078d170cee07ac3508377261a03ccb1d80dc83d7014c100866f0a36019c21f85cf0b9209c42ec81eb025a03cc06e81c7282a05620f1c2010cde46d40e2806301de08bc0c0803b0112146c17f8d552b5a019a046d1b504020714046803501de08bc0c094da811b080433781c50cf6078c02e8015011a428c3b1875503de23b407941efa14608c47af41e3840219bc8da81c50ff206040b741c5838206dc07281c5050206c40f182010ba603f40f2c10b0269078e07281c9034e584c39c875b0ba6235c08341c981ee12a407e41c5838219ec0498f7d038207140d885c5075d07160e08231001e173c21f80e5036e19ec33b8345038a082c3509221206e47020e2d15d0e721d6c39b90dd001e06e428d95330d4106e692e84f3031a00520dbc5d3021106c62e98096834f016425481348347077c0b240e981d2064a0cac205041e01f2074c0e9027d0616180810881b712d426440d782ca171406d80d682f33664b0b40d7a3fa01b43588179036a003c0ca80d70d42539434e8399034e061424a93d72075035e0bc8195215e01b435885550a7a14ec1b980d7269e337206bc3dd0d36035a0cac00f1a2d05e68fe837300da1ac4856857303420abc100817924ce171c068849b034e559c0c2cecf1daa13b473b4179a3fa068a0b6c00f0d3d05ae8da806282d334ec1148eb6823701dc093805080e7480c734406d823604848da8073012a05a48fe806d00c505a608d8121039a05a40c2811b024202540398169024e04d428b8157039a0bf42ea8041236a081c35881b10aca146c0b587a5251238ac0da80a082d708d4869871f0f3a53641378227280905a608d812101c204fc25a8095022a07840e682fd0baa4d1428b83fd044a004c8ff8579211a4a147df9147213e36c208ec6b1013f080485640738236048400a8023096a01cc0da80510cda027c0b580fc813f046c090803523fa4f640b440738236048401a8015025204740b0804102da03f48fe81cd0baa0bf411a93d900aa574c0fc873d0e7e01cc39087310f2a099c151829d0826087404f822107aa1b4a0b6c66f002a008c25a816b8ba600fc9a2416980aa0f7c0e6412189ba005a08dc1b3000626bc336811b06de05a44cb819500c2025409041698366046c00189af104e05a40f18aa082d30c4c0d9411b8366000c4d7812502aa046a092c179008d046e1898aa081d7038411a80dc81af3ac42ff8ed68163084c0a6905100fa013c016887e8117035c11780ef0d620784031803501ca02c428b8565040e022c0f280e08163022408a803b006a038401f86b10162081c2b2820108261e4c3cb87810e260db40db84ed1c6a4e6c7b440b181d606cc099939b016239fa06bc1c900c608bc07780d703c200d407287f920ca01dc072863d0d0a05ac76f93d901cd035e0da81e90d6200ec01a80e502da05a40f780e1001e0e541cc869d01ce06342908885038a1d443a987310e221ea4945848704720454044844103fe06e41389175024a046c2f5829f042e035c17983d88473145c2b2422f80c600ec0f681e1261a07b41bb81ef070601da0f7c00f1a350786336866f036a01da0b5c5d90426172207dc75b231600ea031c03501ca05dc00d80e703de045403180ef26a61d6c07d86712c5e452c0da818d2abd03ee46b824680c707bc07d8115003606d403140fb80361aac0f7817701ce00d40c6816b001e08bc0b287bb02da006c0bb80e70052003c1b986ab03c20f741bb888501f61d3a117c1db25c207ee7f4903a82d705dc073867101ca1fe486e816a83df05dc0738671003600d407287f921ba07ec35590af029a0384007818d2626146c350837703dd07ee0bb80e701ca07ec01a93530eb6091c46b80ee83f7006c0bb80e70ce200d407281b523fa063407781fb0ce9004e2158012845710bc0094229885a004a113c4310025089621b801280e701cc00942238876004a03ac075002508861ff801284371054009421989d6) (q (ReplayFast.packedGroup 6 0xa40cb81b902a219d43a087fb0f2a0d141d581811c0613c400a81610046063c0c8910b218a4be4894812907ce1c641d8823300a5012606e81cd22160122014c0290c5a008433886750e820c641a28053273a03aa01dc01b0ce218b401087bf0e8a1fe48a5800f007619d43a08319068a014c075939d014900ee35586a106ee48941389635000a065c975818d02be39ec05a8164806f008401b81bd059100c6042951d027d006e00d803b034a01740358021006202e43369348806300140ac83fd03264e343378186803700ec316802100aa0244018801b037a19d43a080528063024402a8063007600840188051017e056494182ff07fa19bc0398187016d00c6048802100760154031862d0cda19d43df928321021d8c39a880b02c203cc091918b00620bfc98681c305460e142428099093a01c2048c021007608c4048857907fa08d40b3409180aa00ec010801b037a024402881a90191024601d802100aa006c0de934900c5015600280630076024404b866f0c2a185c02a83230e7e1e544c5818680ab00143388055046202a411a80f2812f024401d8021012e0296a8a80f2812f024400281a9284605d407b40918076018c0108127011705641fe808b27764202045c1271125018e031808b0462024400280a901d502460458063003603aa045c30100c600ec00a862d0042022c050801b0cda037433a90811bf601e485487630e6a047c1c384850769022e010862d0e1e51e43378739036a1d6c660805880c700ec03d83010c5a00847ab403b81c200d4077862b0042018c117803b0a360bfc0488097027e12d404580a52952078405d8246814b18ac03180fa812f18ac117851b004201dc33694a9101636da048c62b045e146c010813f0122050c123409183c24e32045c1f1048e06b491781b4811300840528ccd00ed021e3368617010a033402840318062008ca5e8050810b19b40524065824e036a027c21f07de08d40474031824e00c2019d20f029a084c03285c90b9e022401982030226067402786271a1a003c8874053a2ba07e4194402182ea4d3c010805306e6039404280e500a600842e98135020e03f4088811d0216025c0438511062a03b2042c1f323fe024402c4053804217540e080d90a2e01b479785d5011e039406e80f3009212d49b3961280431754339802101e6037407281c7054203a2010c0e5269e014c00d808b00420214048c0f7011b074403ec07d02160532045c01b0ba602dc09a81b101fa0424b0987390eb606148c44085a69e006c04280210a2e022c02a805d0352014418c8091011a17242e785d904e21a242938022812308c484b408d86fa15e445e81dd05821d6c1e8408b80364d3c03e80ab011a173c37f843f024e029c999808a811b4d3c03e8127096e023421f80a7046215e41fe84c901221e32053c3290e6e024686e9451028d02369a7807d0b92176404583fd2a5615e2045c127096e13243c6879720ca1d0419281470c225342044c4072a565432042c517241e084c2e485cf04fe019404290b3040a00ca042c517040606740279095014e343203ed20f2c26042c39b82132296173c138827f2542062c032c19500fa080c019402180360284035801500f6066418c830122ca00843ad818d0e9a084cb16956e80a7001400781f300a606d428b916f030206a4042806b00f605bc39b875922ba01948b24085836a1aa41218127027a20fc3cb87630e824594194806586ee08c48c0961680a700140f9934f00b2051400380f700a6074425a873f02161e5410984c925c20ff40158203040a05e2029c00702a500ae0a682130af202c423b82ad0b9d009600285170d524ab2002c025000a02140568671005612a409a8117271900ae00284a9022100a61ef80f2804b02b4338808d0229001600280ad048e021400393de800b00140b58005005200940d480ad036a19c4042818102de00aa012c6a9004a19f2014c005015a05ac014808901ad00a600292a3000a00a405681650b6a05940a2863f02d60c643558373020a074c062833f00a60f74176808b0e7a1cdc390874304da0cd4037813b09be003c032408b800e4582029c373068a0ddc1de8e7b0e8a1ce43a6915d298e0242002c053000a022c056806d22c21cdc39f8711011205940da80ad01e2076406a816f09720122078c0fd08ba044206ac06d036a0d9c0ec408980da06d41a286490bca076c8c0837717d209c40fd85d0800b091c03680890009014e056808500a600ec07782ff06160cec6798f5680a7014c045c0d9046a02b404290a280a702b41ef80ad0ce2021406a812d0116428c11885750b5e03c2002c00f00a60012039c61700e60c8a056c0ad012a072c096811502ee185ca6c873d0e621b040db816282ef025408a8061025902b60cf866f034e05dc31680850cea1d0405641b78b5e16d434c8164834f0214073819f001e07e40f7419f836a078c9a781a6810b4d3c0e08085033e06c40d3c5310c26467c1078178833f174c09a80e5033e03f2042c0e50ba603f404281e5036102160e08613074a0cec08280c502c9009e04280270a61067e18c8671273a049c1f785d30221041e2e98106832f0534857416d8456089c6e34137802608946df411b8036046c0cf839306e23eea08dc01b103a3b6466e4093814a028408d910a804f083c669401b8036) (ReplayFast.packedGroup 6 0x2360048310811700245a5408980122d3a043c5c300090216004830a81071984002408180122b0a03dc00915d901de0048aea80eb0024487407380123082038c009183901b60048b2a80d300245d1406380120ce202fd04500090176004962a80ab001435680538a2e3c644c7855e809300241c195a2808f00241c1806a8077001432b95ae807305d40154037800a1ab40d785c9109e031a015c2471576002c093808b130e17542e98b2518ee07cc0464017812a2d9a005c063000a000c0058b77000a0024001801718221ab42318c97188a2c4c0d5837105020aba00bc0050012000c00b81fd08c6325a00bc00900d61d1c3ae916480170014004806b0706002c2318015902a2dca005c005001201ac0058383062e0f1c73785270402118c00a830118f22c3a00ac009000a1ab4231867d06e20024035838306022054a698bc70bb21bcc667400b800a00240358b6d00163214001806280170014180964b18f208c441d813080130054002802b0012002c19b8017012a280200bc00500da005c0048661066e00e41b9805f026600da01cc06d00ea01040058049062e4df40eb873f16121be4aad402b800a01b400b80090cc20cdc8fe814b00a204cc01b80050016002419b8049136e3114509401580760022005c005002a00e4338866d002e002432d83370cc226bc092802b072a04ac00540398c2e18549b08048805700143368009066e0e944d74015800a002419b8049002a01b40938123005600e425489a080570054015800500120cdc0248061132d00ae00a80530092048c002804900120cdc01582312146028c0234053800a012400b80090cc20cdc2ea80532896053425b80a30ae615d409283fd04625092029c00500120cdc4cb402b800a002400b86610ae900560028009002e19840c18048801301540048015154201b4062800900aa09cc015401580aa0024099805300ba005425a800902660154024801f1a76019c75b8169043616b44d5405d802a0024099805500ba284c00f821b1a763adc033d11b044a3ad202ec009026601540294015802a0dcc033401580ba00546428055026201a40248b09046a176c2da818880d301740048049141a047c54d4053803e014a02ec005001200540fb813300aa0124316801709c204c4036801f1a7601d45108391059226e42e991fd1405007e9e5808301023ad4061801f002610a475b4009800a002402e812100aa0124062813102ea521402c4009800a017402a80171a5635440158def02e2002202ec00500aa01a4090805d06e61abc226800102ea2102034c00502420124093806280cf001402a86af00d204c202ec04900ba049c033405d800a0484024805d188a05d45204067800a0484031c17500b1017602a801500920b742258a4280ab453c002402b85b6093200ac175000a000c0158aa9000a00ac0018049229e2adca77821b002a3e342bc82351fc6290400083730459005600280030056453c69580148057001400180590092049c08181d12c261cfc3ca84c7096a12cc3b783fd0d5e1914121803f005631a2024c0050092001400b80af09c201b409980550cc201749e5803780ea00da02ec005002e0154330813309c201b4057807500ba3b1c69f83d304563b0a02ec005015e01d400b80550cc204cc270806d00ba4a4c6a4405d800a19841e9801325263b2a02ac0050266005c270806d015e015475a80751a760f4c0098eb680ab0014099801709c201b405793cb00a701d469d405186260012027c005000607b2024c12103d900f669d82271d6d00ee002833706bd00de0208d48806b00d411192930456374201ac0351bb2004c6f04035844a089c820403182da36fc0b68223203900a600286470b8616ac9794025849a092c06791e280470014890883a8043446c11290028037148c098401590820002003c00102da0402002c007027e001c00280770cda0084070801b271a01b40f64005802a001c07091b50036008400286ab00ce039c1b7813f006a009412380ff007500560b58007803600843168007002a008c0fc808f005200dc86980051dea065a014c007004607e49be4023806200a431680210cea1d0401180592c7603da011c62d004200c435d87910f7e202c00d8049074a0a049a7803d01261bfc9fc86c702ae008c28f81270136046a024c031002a18b4010893b009100c600d836f002a19b43378031017e013c0024031802a00c430b86150cde19b400d83a5269e03e408d8231207900c6336801b02ba03740fa80a0802b001c00d828b0062005403d80eb06de0bf4030866d0cde01cc0508135009f1aac01dc14d0cf900c6003803b028e00ec00d80210046049c62281a3006100ee0148007003600ec02781d103be31140b2404f8076001400d86ab051618b4010804f03be4ab40b2814d01fe0762027c28b000e07e4027403b896a0a2c0108087226e0292014c01b005200ec358866f013d00a6014801b00da001c0108025036a01ec0a3866f271900a6014801b0d62001c02880a101560224337820125590146336803b803601b4010951c80530084028866d0149001e31680210ce20c6401486750e820c9400d806d000d00a6010802903664f7a014c0290c5a008433887fb0f2a0c64049803b100a4e74011403b802a0cac0ab40298ce218b401087f921ba00ec28d801b000a))) (q (ReplayFast.packedGroup 6 0x540048575046219b4007801100c2592c40a801c8023004c00a80090cda003c1c18061002200760d0807a802301ac2ba8d2b0026004400a8009001e16d42ed82451faa03840d085731f4e007c1fe91010249004e00880150c5a00242ba82310cda003ca3c873f0e821ce43ca86750eb6174c2ea80130202035c07480ef01f6235c09395db006200cc0718572802715d4118801528f20024336862d0e8219d439b9065001e023c31e86850bb217d42fc8fef00ba172a008c015001215d41188011001e0474054862f00420804009801d28f21cdc83290f5236200ba009c01300220474054800f034100860098011015e005400485750462003c961811d0c5e02e400e80af28f21cdc83290f50a36157a00ec0d701fe51e4077873f0f2a4a440324013802602ec06485750462004c00a94790e721d6c8698741015e02ec836862d001219b400782010cea4224083804b22c9004e009857500220474054801d0dd6003c0818019a422172a009c5750022446400e86eb017202bc66f867b0ae600b4008857522b6021408e80a91a56005400482310cda39d400980612c96024200ac575001200440078175048e02e400c8014803b013402d801c802b00440048175048e04740548015102a022a00ac01102ea091c004811d0152005431e800f0aea00842ec88230d0900862b9805b1a5602bc2e585c904e204343758281087e249c33e808f073a08040458a59167212dc17c4019809200643158021000a0682010c377004e00841c883830101009e09086792aaa04e4375836480430e0c0454009801e00d40448b770c56009c2b9857500b600243758ad50b961764010824700f22972010cb770c5602240658b930b6a3fc2004c575046215cc04483012bb6046c59e8009011e4fec928875b17261ce401080cb14ba09740f880411ec9009e01a800f0ce22cf433788cd005615cc2ba810500b613340138b9322be08f43758121050619e407e4035801e014401a803d0b6a00ea01ec5b5192d00d601a95db00a2092c015800b001e0d0401dc13108d6521201ac041010a003c08f8ffd0057004400780b9007100660238b76801f0104005800f000a05d402f80f90186000c1238019024e066c55488410436048a00cc003078a091a007c00f029a02c401592c3003100ae058800f029a084c33e89710ae9006610995ca801f030c008802b006a001ca898019001e15d402d823d004e4c0a01ac69901f100c60728098805f149c098400d815e06aa000c00d000100b6afd8000805705f40004029816a0002012c0ad0001008e04180008043021c000802102f6018a010c0a9016e02bc07680cd01e6485a00fc077089601c200ec0b9016500460318000800f000404e80830069000601080010022008c00f8007003a01fc06f40078002008c00f80110042001a011c0290023000401280a900224ef406780228023004431380cf083100960128000804300041c480da803f1094213802f01a2053a00ec0db00020444089814f277a109c08780310156189a009c1270015001600280290ae6034c174921701a9001606e91210051000606d801f000a0104010803d000205cc8488425008200f406d8175026e037c123805921924fc4118802d0076092c12a4001800a0104010803d003e00740008175048e0164420802b1d6e004c5f0402b81f248b4213931f0056040c75f403d8152021c68b8ebc8043001402080db003e04640108087005202f401180f102fd008608c8005003e00740008175048e01640938840803f001400f401d800a093412580c101e2007484c401f89c2036a002c0af0212001406d80b90006007c7288427020600846dd401f81b602e400f8aa1000a00f4021814903aa4012021c0db017204cc00182751dfe0364094403d81b602e400f8aa1018a482c12791eb2342010c15d8996803f036c05c8133003e036c05c8133000a3acc0018103084e00f2002c0db017204cc0018005003e34ec033800301b602e40028133003e00f2002c9af070603dc00281bf00d5036e08580db0226109c80c8013026a49bc80940dba04e036c07085f30f6e515c89c8fe4822f05d408b413d82ea028a09acdc3044a089c8098547203101564148055156d01260248009aac60222002c009039d000e0018004808b0024022404b8012012a096c0091d4d04ae00493b88197032c002412980124982092c00913d9048e1848004824306bc002411f80120b9a08ec2d10009046e0048260822f0024131400d8012003208acddb0009044e00491c8822300248c8410b8cd20012084c6650009041e0048ae2820700242c0410180123c5207fc00917a503f60048e1481f700245cc40f9a8ca001207bc009133903ce004821081e3002472740ef8012297a076d3a9000903ae0048ade81d3002456b40e780123312072c00926b10386004882081bb20ec00240dba116001206cc0092b25035e00492ee81ab4ac400240cda5e60012064d2630009031e00491828187369c00240bf9b4a001205dc00906e902e626e8004816f198c00240b58cbe0012058c6a7000902be3568004815b196400240ab8cae0012054c6470009029e0048bfe814b002453c40a380123062050c00914f5027e0048ba68137002453f40998012234204bc009120d01ae004806a812700245fd4091801228d2047c0090741) (q (ReplayFast.packedGroup 5 0x240358007012600fc2e98159014100260078003000a021c00380010012002c2e98c7b152a0e0c00a961a801700040048005010e003c0058003000e056c63d8017157d00260078003000a021c0008009070611b2004c00f0a2e0c0400480130192001404380850006006c08183530031006e00280231fd9004e05d81148013003c28b80070006001404380230002003400480eb011e459409882dd07461d743ac90310e8e419496684d10fa1003e0078005010e16bc00081750146006c1bb8379017e07442ec80130faa524c04a8b2103e631ca009c001000a021c0098006803700040028087000e028c8b2875b0027005455b401180fa01a2007c00f000a021c00080eb0072008c00383170022028c02c81d112fa39bc04a8b2118e601f402a4011800a021c000813d000a021c003800100360f1a007c005010e000400781a10089003e01c866d000a021c0008007027a045c6fd85f729a50026004867c800300040038013002200742be81a100d6176c00285af048a190440a80ef002a049cb1d87c726ba003a00ec0110002004c035857d000e026c03a81a1013e01f404a80a68023000c00285af0026001c00881750149005e01f81588027001c0008013002e000c00380010026005c002802500120c040a0925106ee1a84709817503a1005e2be8141034203ba009c007002600543ad91652862235c04a800903d2000400280230afa06840808f19009500560058127267d004e00285af0023002c0938641048a58ec097873d0e7e0ddc3e58795017e1764007d3a70b190006007800b000e00040488127000a0094011824529da345c74e4001800a008c042857d000204b4b1494ed1f490006003800b0002049ca4281248003002c0038127000a00942d783170c820914b1d92810e7a1cdc0f487210e8609b419a806f0276345c000400f800e001404282fd004616bc67e8056801300a40024007800e002400280230052021c0f680031726014c00b40078afa002418080050046001c0078d510f6e3ffa007c005004600241809557000e00140118175048e000c2be80e11fa2172c0888113000a008c579805d01ea09e2003c005004600241808175048e000c057857d0bb200dc2e58927049e003caf680e7011a031c0038d15116a15a2007cfa50b123fda004c00901020014043808500460bf4007805f02563e92007c0090102175417e8005010e022c020808925ba1f5c38f800f025609b2007c00901021754002808701160bf404492dd0fae1c7c0078231004602140378236801f002404082fd000a021c020812b04cd00260278089000a021c04581a102aa01b2002c0050026) (ReplayFast.packedGroup 1 0x1e000c0028087000e0004004806b012e01cc336800b0142018403d800d0021002e00280870002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37103 : (runProg 6 (evenMask 217) (s37103,get4 s37103 0) p37103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h40 h44 h46 h56 h64 h78 h84 h90 h91 h100 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u104 := (R u40 Z2030 40)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37103 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3877,Z7732,(R u1 Z3 1)⟩,⟨Z794,(R Z4849 u106 106),Z794,Z794⟩,⟨Z1723,(R (R Z5608 u106 106) u107 107),Z1723,Z1723⟩,⟨(R u56 (R u40 Z2890 40) 56),(R Z6891 u28 28),(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4115 u78 78),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u117 Z1058 117),(R (R Z4991 u78 78) u100 100),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z5756 u106 106) u107 107),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z3231,Z7075,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z398 1),Z4439,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5257 u100 100),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2332,Z6531,Z2332,Z2332⟩,⟨Z3445,(R Z7250 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z594,Z4667,Z594,Z594⟩,⟨(R u27 Z1559 27),(R (R Z5389 u90 90) u107 107),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2620,Z6793,Z2620,Z2620⟩,⟨Z3675,(R Z7512 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3967,(R Z7757 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z827 1),(R Z4875 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5646,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z2956 121),Z6923,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z270,(R Z4263 u90 90),Z270,Z270⟩,⟨(R Z1101 u30 30),(R (R Z5016 u78 78) u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z5795 u107 107),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R Z3260 u125 125),Z7105,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z453,(R Z4486 u100 100),Z453,Z453⟩,⟨(R (R Z1282 u90 90) u91 91),Z5293,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2406,(R Z6721 u28 28),Z2406,Z2406⟩,⟨Z3512,Z7293,Z3512,Z3512⟩⟩,⟨⟨Z644,(R Z4740 u78 78),Z644,Z644⟩,⟨(R Z1601 u91 91),Z5514,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2657,Z6816,Z2657,Z2657⟩,⟨Z3733,Z7581,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4014 u107 107),Z7801,(R u1 Z41 1)⟩,⟨(R u27 (R u20 Z919 20) 27),(R Z4930 u78 78),(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨Z1876,(R (R Z5673 u100 100) u107 107),Z1876,Z1876⟩,⟨(R u57 (R u27 Z3033 27) 57),Z6969,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4305 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1128 u118 118),(R Z5056 u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2128 121),Z5961,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3335,(R Z7141 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u27 Z509 27),(R Z4559 u106 106),(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5341 u90 90),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2443,Z6741,Z2443,Z2443⟩,⟨Z3570,(R (R Z7358 u28 28) u44 44),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z710 7),(R Z4785 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1639,(R (R Z5542 u106 106) u107 107),Z1639,Z1639⟩,⟨(R u20 Z2686 20),(R Z6842 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3764,Z7604,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4075 u78 78) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z986 20),(R (R Z4967 u78 78) u100 100),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1931,(R Z5712 u106 106),Z1931,Z1931⟩,⟨Z3117,Z7040,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z339 7),(R Z4387 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R Z5235 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),Z6307,(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,⟨Z3384,Z7189,Z3384,Z3384⟩⟩,⟨⟨Z575,(R Z4613 u107 107),Z575,Z575⟩,⟨Z1487,(R (R Z5363 u90 90) u106 106),Z1487,Z1487⟩,⟨(R Z2502 u104 104),Z6762,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3618,(R (R Z7449 u28 28) u44 44),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z748 71),Z4818,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1658,Z5580,Z1658,Z1658⟩,⟨(R u56 Z2834 56),Z6867,(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3835,(R Z7689 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R Z7738 u28 28),(R u1 Z7 1)⟩,⟨Z804,Z4854,Z804,Z804⟩,⟨(R u114 Z1757 114),(R Z5615 u106 106),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u57 Z2936 57),Z6895,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4191 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,(R (R Z4995 u78 78) u100 100),Z1070,Z1070⟩,⟨(R u7 Z1993 7),(R Z5763 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3235 u64 64),Z7083,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4462,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1229 u84 84),(R (R Z5268 u106 106) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2342 u125 125),(R Z6563 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3451,(R Z7256 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z598,Z4702,Z598,Z598⟩,⟨(R u27 Z1564 27),(R Z5396 u90 90),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2632,(R Z6802 u44 44),Z2632,Z2632⟩,⟨Z3692,Z7521,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3986 u90 90),(R Z7766 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),Z4882,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),(R Z5655 u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6932,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z292,(R Z4271 u90 90),Z292,Z292⟩,⟨Z1105,(R (R Z5022 u78 78) u107 107),Z1105,Z1105⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z5810 u107 107),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u126 Z3293 126),Z7115,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z460,(R Z4496 u100 100),Z460,Z460⟩,⟨(R (R Z1314 u28 28) u30 30),Z5312,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2415,(R Z6727 u44 44),Z2415,Z2415⟩,⟨Z3524,Z7299,Z3524,Z3524⟩⟩,⟨⟨(R Z650 u78 78),(R Z4744 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1605 u91 91),(R Z5521 u100 100),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2662 u113 113),Z6822,(R Z2662 u113 113),(R Z2662 u113 113)⟩,⟨Z3739,(R Z7588 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4030,Z7830,(R u65 Z62 65)⟩,⟨(R Z966 u84 84),(R (R Z4938 u78 78) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1897 u53 53),(R Z5680 u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z3055 121),(R Z6988 u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4310 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),(R (R Z5198 u90 90) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2161 u46 46),Z6001,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3351,(R Z7154 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R Z541 u107 107),(R Z4571 u106 106),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1469 u30 30),(R Z5345 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2452 u107 107),Z6746,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3579,Z7370,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4789 u90 90) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1643,(R Z5549 u106 106),Z1643,Z1643⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z6847 u28 28),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,⟨Z3787,Z7615,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4083 u78 78) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z993 20),(R Z4972 u78 78),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1955,(R Z5718 u107 107),Z1955,Z1955⟩,⟨(R Z3121 u122 122),Z7051,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4415,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u71 Z1174 71),Z5239,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z6409 u28 28),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3390,Z7199,Z3390,Z3390⟩⟩,⟨⟨Z580,(R Z4619 u107 107),Z580,Z580⟩,⟨(R Z1497 u125 125),(R Z5371 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2506 u104 104),Z6772,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3633,Z7465,Z3633,Z3633⟩⟩,⟨⟨Z758,Z4825,Z758,Z758⟩,⟨(R u1 Z1669 1),(R (R Z5589 u100 100) u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u117 Z2864 117),(R Z6878 u44 44),(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨Z3859,(R Z7696 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R Z7742 u28 28),(R u1 Z15 1)⟩,⟨(R Z808 u78 78),(R Z4861 u106 106),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1768,(R Z5624 u107 107),Z1768,Z1768⟩,⟨(R u57 Z2941 57),Z6900,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4213 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R (R Z5003 u78 78) u107 107),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R Z5772 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3246,(R Z7091 u44 44),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z428 65),(R Z4470 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5275 u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2347 u125 125),(R Z6695 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3456,Z7266,Z3456,Z3456⟩⟩,⟨⟨Z618,Z4707,Z618,Z618⟩,⟨Z1581,(R Z5410 u90 90),Z1581,Z1581⟩,⟨Z2638,Z6807,Z2638,Z2638⟩,⟨Z3710,(R Z7528 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3995,(R Z7778 u44 44),(R u65 Z33 65)⟩,⟨Z864,(R (R Z4921 u78 78) u90 90),Z864,Z864⟩,⟨(R u40 Z1825 40),(R Z5662 u100 100),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u57 Z3019 57),Z6939,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4278 u90 90) u107 107),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1113,(R Z5031 u78 78),Z1113,Z1113⟩,⟨(R u40 Z2052 40),Z5830,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u126 Z3306 126),Z7126,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4512 u100 100),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R u27 Z1363 27) u28 28),(R (R Z5330 u90 90) u106 106),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨Z2426,Z6732,Z2426,Z2426⟩,⟨Z3531,(R Z7322 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z657,(R Z4768 u90 90),Z657,Z657⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5525 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2671 56),Z6832,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3754,(R (R Z7593 u28 28) u44 44),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4054 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z971 20),(R (R (R Z4942 u78 78) u90 90) u106 106),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u117 Z1903 117),(R Z5688 u100 100),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6994 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4372,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),(R Z5203 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,(R Z6131 u28 28),Z2207,Z2207⟩,⟨Z3359,(R Z7167 u44 44),Z3359,Z3359⟩⟩,⟨⟨Z546,(R Z4586 u106 106),Z546,Z546⟩,⟨Z1473,(R (R Z5352 u90 90) u100 100),Z1473,Z1473⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6750,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3594,Z7412,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z725 7),(R Z4794 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1650,(R Z5557 u107 107),Z1650,Z1650⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),Z6856,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,⟨Z3825,(R Z7629 u44 44),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4090 u78 78),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1023,(R Z4980 u78 78),Z1023,Z1023⟩,⟨(R (R Z1971 u104 104) u118 118),Z5730,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7060,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4424 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1184,Z5246,Z1184,Z1184⟩,⟨(R Z2318 u46 46),(R Z6479 u44 44),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3425,Z7220,Z3425,Z3425⟩⟩,⟨⟨Z585,Z4631,Z585,Z585⟩,⟨(R u126 Z1535 126),(R (R Z5375 u90 90) u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u114 Z2602 114),Z6780,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3645,(R Z7483 u44 44),Z3645,Z3645⟩⟩,⟨⟨Z774,(R Z4838 u100 100),Z774,Z774⟩,⟨(R u65 Z1689 65),(R Z5596 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2869,Z6883,Z2869,Z2869⟩,⟨Z3863,Z7705,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3927 u100 100),(R (R Z7750 u28 28) u44 44),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R Z4868 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,Z5633,Z1787,Z1787⟩,⟨(R u57 Z2945 57),Z6911,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z263,Z4247,Z263,Z263⟩,⟨Z1095,(R Z5011 u78 78),Z1095,Z1095⟩,⟨(R u71 Z2022 71),(R Z5788 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3256,Z7100,Z3256,Z3256⟩⟩,⟨⟨Z440,(R (R Z4480 u100 100) u107 107),Z440,Z440⟩,⟨(R u57 Z1242 57),(R Z5283 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6716,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3471,Z7275,Z3471,Z3471⟩⟩,⟨⟨Z625,(R (R Z4735 u78 78) u90 90),Z625,Z625⟩,⟨Z1589,Z5510,Z1589,Z1589⟩,⟨Z2647,Z6811,Z2647,Z2647⟩,⟨Z3716,(R Z7563 u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4006,(R Z7792 u44 44),(R u1 Z37 1)⟩,⟨(R u114 Z897 114),(R Z4926 u78 78),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1834,(R (R Z5667 u100 100) u106 106),Z1834,Z1834⟩,⟨(R u57 Z3029 57),Z6952,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4284 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1124 u118 118),(R Z5040 u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2095 57),Z5846,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3325,(R (R Z7133 u28 28) u44 44),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4527,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5335 u90 90),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2431,Z6737,Z2431,Z2431⟩,⟨Z3564,Z7330,Z3564,Z3564⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4775 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1634,(R Z5532 u106 106),Z1634,Z1634⟩,⟨(R u20 Z2676 20),Z6838,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3759,Z7598,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4060 u78 78) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z977 20),(R (R Z4947 u78 78) u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1919,(R Z5701 u100 100),Z1919,Z1919⟩,⟨Z3106,Z7009,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z335 7),Z4379,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R Z5223 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2212 u44 44),Z6203,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3376,Z7173,Z3376,Z3376⟩⟩,⟨⟨Z557,(R Z4594 u107 107),Z557,Z557⟩,⟨Z1479,(R (R Z5356 u90 90) u100 100),Z1479,Z1479⟩,⟨Z2487,Z6756,Z2487,Z2487⟩,⟨Z3614,Z7421,Z3614,Z3614⟩⟩,⟨⟨(R u71 Z740 71),(R Z4814 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1654,Z5567,Z1654,Z1654⟩,⟨Z2825,Z6861,Z2825,Z2825⟩,⟨Z3829,Z7636,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z178,(R Z4102 u78 78),Z178,Z178⟩,⟨Z1051,(R Z4984 u78 78),Z1051,Z1051⟩,⟨(R (R Z1976 u104 104) u118 118),Z5745,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u126 Z3203 126),Z7068,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4432 u106 106),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u56 Z1191 56),(R Z5250 u100 100),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2322,Z6511,Z2322,Z2322⟩,⟨Z3437,(R Z7238 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z590,Z4654,Z590,Z590⟩,⟨(R u27 Z1554 27),(R (R Z5382 u90 90) u107 107),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z6786,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,⟨Z3661,Z7494,Z3661,Z3661⟩⟩,⟨⟨Z782,(R Z4842 u100 100),Z782,Z782⟩,⟨(R u65 Z1700 65),Z5600,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2882 56),Z6887,(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3873,Z7716,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R Z7733 u28 28),(R u1 Z4 1)⟩,⟨Z801,(R Z4850 u107 107),Z801,Z801⟩,⟨Z1734,(R Z5609 u106 106),Z1734,Z1734⟩,⟨(R u56 (R u40 Z2894 40) 56),Z6892,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4116 u78 78),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u117 Z1062 117),(R (R (R Z4992 u78 78) u100 100) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5759 u106 106) u107 107),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R Z3232 u64 64),(R Z7078 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z4443,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5258 u106 106),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2334,(R Z6543 u28 28),Z2334,Z2334⟩,⟨Z3446,(R (R Z7253 u28 28) u44 44),Z3446,Z3446⟩⟩,⟨⟨Z595,Z4670,Z595,Z595⟩,⟨(R u27 Z1560 27),(R Z5390 u90 90),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2623,Z6795,Z2623,Z2623⟩,⟨Z3689,Z7515,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3974 u78 78),(R (R Z7763 u28 28) u44 44),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),Z4876,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1814 u100 100),Z5652,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2957 121),Z6924,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z271,(R (R Z4266 u90 90) u100 100),Z271,Z271⟩,⟨(R Z1102 u30 30),(R (R Z5019 u78 78) u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z5797 u107 107),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R Z3261 u125 125),Z7107,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z456,(R Z4487 u100 100),Z456,Z456⟩,⟨(R (R Z1310 u28 28) u30 30),Z5296,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2407,Z6723,Z2407,Z2407⟩,⟨Z3517,Z7294,Z3517,Z3517⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4741 u78 78) u106 106),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1602 u91 91),Z5516,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2658,Z6817,Z2658,Z2658⟩,⟨Z3735,Z7582,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4019,(R Z7813 u44 44),(R u1 Z42 1)⟩,⟨(R u27 (R u20 Z922 20) 27),(R Z4932 u78 78),(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨Z1893,(R (R Z5675 u100 100) u107 107),Z1893,Z1893⟩,⟨(R u57 (R u27 Z3034 27) 57),(R Z6972 u28 28),(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4306 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R Z5195 u90 90),Z1129,Z1129⟩,⟨(R (R Z2131 u106 106) u107 107),Z5963,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3337,Z7145,Z3337,Z3337⟩⟩,⟨⟨(R u27 Z512 27),(R Z4562 u106 106),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5342 u90 90) u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2448 u107 107),Z6742,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3572,(R Z7359 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z713 7),(R Z4786 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,(R Z5543 u106 106),Z1640,Z1640⟩,⟨(R u114 Z2694 114),(R (R Z6844 u28 28) u44 44),(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3767,Z7605,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4078 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z989 20),(R Z4968 u78 78),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u40 Z1937 40),(R Z5715 u106 106),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z3118 u122 122),(R Z7043 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z340 7),Z4391,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),Z5236,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2291 u106 106) u107 107),(R Z6311 u28 28),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3385,(R Z7192 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z577,(R Z4614 u107 107),Z577,Z577⟩,⟨Z1490,(R Z5365 u90 90),Z1490,Z1490⟩,⟨Z2503,Z6764,Z2503,Z2503⟩,⟨Z3619,(R Z7451 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z749 71),Z4819,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,Z5586,Z1659,Z1659⟩,⟨(R Z2851 u53 53),(R Z6870 u44 44),(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨Z3837,(R Z7690 u28 28),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3882,(R Z7739 u28 28),(R u1 Z11 1)⟩,⟨(R Z805 u78 78),Z4857,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5616 u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u57 Z2937 57),(R Z6897 u44 44),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4199,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R (R Z4997 u78 78) u100 100),Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R Z5766 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3242,Z7084,Z3242,Z3242⟩⟩,⟨⟨(R u65 Z422 65),Z4466,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5269 u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2344 u125 125),(R Z6587 u44 44),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3452,(R Z7261 u44 44),Z3452,Z3452⟩⟩,⟨⟨Z599,Z4703,Z599,Z599⟩,⟨(R u27 Z1566 27),(R Z5398 u90 90),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2634,Z6804,Z2634,Z2634⟩,⟨Z3696,(R Z7522 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3988 u90 90),(R Z7768 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),Z4887,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1819 40),(R Z5656 u100 100),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6933,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4274 u90 90) u106 106),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1107,(R (R Z5024 u78 78) u107 107),Z1107,Z1107⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5816 u107 107),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u126 Z3294 126),(R Z7118 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z461,(R Z4506 u100 100),Z461,Z461⟩,⟨(R u27 Z1355 27),(R Z5327 u90 90),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2417,Z6728,Z2417,Z2417⟩,⟨Z3527,Z7300,Z3527,Z3527⟩⟩,⟨⟨Z651,(R Z4746 u78 78),Z651,Z651⟩,⟨Z1606,(R (R Z5522 u100 100) u106 106),Z1606,Z1606⟩,⟨(R Z2663 u113 113),(R Z6825 u44 44),(R Z2663 u113 113),(R Z2663 u113 113)⟩,⟨Z3741,(R Z7589 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4042,(R Z7838 u44 44),(R u65 Z63 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4939 u78 78) u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1899,(R Z5682 u100 100),Z1899,Z1899⟩,⟨(R (R Z3069 u91 91) u107 107),Z6990,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4311 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),(R (R Z5199 u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6003,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3352,Z7156,Z3352,Z3352⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4582 u106 106),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R Z1470 u30 30),(R Z5347 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2453 u107 107),Z6747,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3589,(R Z7392 u44 44),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4790 u90 90) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1644,(R Z5550 u106 106),Z1644,Z1644⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z6848,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,⟨Z3789,Z7616,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4084 u78 78) u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z4977 u78 78),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1957,(R Z5720 u107 107),Z1957,Z1957⟩,⟨(R Z3123 u122 122),Z7054,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4419,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u71 Z1175 71),Z5240,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,(R Z6411 u28 28),Z2295,Z2295⟩,⟨Z3413,Z7200,Z3413,Z3413⟩⟩,⟨⟨Z581,Z4622,Z581,Z581⟩,⟨(R Z1498 u125 125),(R Z5372 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 Z2521 57),Z6773,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3635,Z7468,Z3635,Z3635⟩⟩,⟨⟨Z765,(R Z4826 u100 100),Z765,Z765⟩,⟨(R u1 Z1672 1),(R Z5590 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2865 117),(R Z6879 u44 44),(R u117 Z2865 117),(R u117 Z2865 117)⟩,⟨Z3860,Z7698,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R (R Z7744 u28 28) u44 44),(R u1 Z16 1)⟩,⟨Z809,(R Z4863 u106 106),Z809,Z809⟩,⟨Z1770,Z5627,Z1770,Z1770⟩,⟨(R u57 Z2942 57),Z6901,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4214 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R Z5004 u78 78),Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R Z5773 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3247,Z7092,Z3247,Z3247⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4474 u100 100) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5276 u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u126 Z2377 126),Z6713,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3458,(R Z7268 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z620,Z4730,Z620,Z620⟩,⟨Z1582,(R Z5411 u90 90),Z1582,Z1582⟩,⟨Z2644,(R Z6808 u28 28),Z2644,Z2644⟩,⟨Z3712,(R Z7529 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3998,Z7780,(R u65 Z34 65)⟩,⟨(R u20 Z866 20),(R Z4923 u78 78),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1828,(R (R (R Z5663 u100 100) u106 106) u107 107),Z1828,Z1828⟩,⟨(R u57 Z3020 57),(R Z6942 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4279 u90 90) u107 107),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1114,(R Z5034 u78 78),Z1114,Z1114⟩,⟨Z2083,Z5831,Z2083,Z2083⟩,⟨Z3317,(R Z7128 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R Z4515 u106 106),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨(R (R u27 Z1364 27) u28 28),(R (R Z5331 u90 90) u107 107),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨Z2427,Z6733,Z2427,Z2427⟩,⟨Z3533,Z7324,Z3533,Z3533⟩⟩,⟨⟨Z663,Z4770,Z663,Z663⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5527 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u56 Z2672 56),Z6833,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3756,(R Z7594 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4055 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z973 20),(R (R (R Z4943 u78 78) u90 90) u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u117 Z1905 117),(R Z5691 u100 100),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6995 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4374 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R Z5206 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2208,(R Z6155 u44 44),Z2208,Z2208⟩,⟨Z3372,(R Z7168 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z547,(R Z4587 u106 106),Z547,Z547⟩,⟨Z1475,(R (R (R Z5353 u90 90) u100 100) u106 106),Z1475,Z1475⟩,⟨Z2481,Z6751,Z2481,Z2481⟩,⟨Z3595,(R Z7413 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z733 71),(R Z4797 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1651,(R Z5558 u107 107),Z1651,Z1651⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6857,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3826,Z7630,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4091 u78 78),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1044,(R (R Z4981 u78 78) u106 106),Z1044,Z1044⟩,⟨(R (R Z1973 u104 104) u118 118),Z5733,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u62 Z3181 62),Z7061,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4427,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u56 Z1186 56),(R Z5247 u100 100),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R Z2319 u46 46),(R Z6493 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3427,(R Z7223 u44 44),Z3427,Z3427⟩⟩,⟨⟨Z587,Z4643,Z587,Z587⟩,⟨(R u126 Z1541 126),(R (R Z5377 u90 90) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z6782,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,⟨Z3647,(R Z7484 u44 44),Z3647,Z3647⟩⟩,⟨⟨Z777,(R (R Z4839 u100 100) u106 106),Z777,Z777⟩,⟨(R u65 Z1692 65),(R Z5597 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2876 u120 120),Z6884,(R Z2876 u120 120),(R Z2876 u120 120)⟩,⟨Z3864,(R Z7708 u44 44),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3931,(R Z7751 u28 28),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R Z4869 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,Z5636,Z1788,Z1788⟩,⟨(R u57 Z2946 57),Z6918,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z267,(R Z4258 u90 90),Z267,Z267⟩,⟨(R Z1097 u30 30),(R (R (R Z5012 u78 78) u106 106) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2023 71),(R Z5789 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3257,Z7101,Z3257,Z3257⟩⟩,⟨⟨Z447,(R Z4481 u100 100),Z447,Z447⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5287,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2401,Z6717,Z2401,Z2401⟩,⟨Z3472,Z7276,Z3472,Z3472⟩⟩,⟨⟨Z637,(R Z4737 u78 78),Z637,Z637⟩,⟨Z1594,(R Z5511 u106 106),Z1594,Z1594⟩,⟨Z2648,Z6812,Z2648,Z2648⟩,⟨Z3718,Z7566,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4010 u106 106),Z7796,(R u1 Z38 1)⟩,⟨(R u114 Z909 114),(R (R Z4927 u78 78) u106 106),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u40 Z1837 40),(R (R Z5670 u100 100) u106 106),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u57 Z3030 57),Z6960,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4288 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1125 u118 118),(R Z5041 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2099 57),Z5868,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3327,(R Z7134 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z493,Z4535,Z493,Z493⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5338 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2435,(R Z6738 u28 28),Z2435,Z2435⟩,⟨Z3566,Z7346,Z3566,Z3566⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4776,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1635,Z5534,Z1635,Z1635⟩,⟨(R u56 Z2683 56),(R Z6839 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3760,(R Z7601 u44 44),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4067 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z980 20),(R (R Z4950 u78 78) u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1924,(R Z5707 u100 100),Z1924,Z1924⟩,⟨Z3107,(R Z7018 u44 44),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z336 7),Z4380,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),(R Z5225 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2213 u44 44),(R Z6219 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3378,(R Z7178 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4595 u107 107),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1481,(R (R Z5358 u90 90) u100 100),Z1481,Z1481⟩,⟨Z2493,Z6757,Z2493,Z2493⟩,⟨Z3615,(R Z7440 u44 44),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z742 71),Z4815,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1655,Z5570,Z1655,Z1655⟩,⟨(R u56 Z2830 56),Z6863,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3830,(R Z7650 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4103 u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u117 Z1053 117),(R Z4986 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1977,Z5746,Z1977,Z1977⟩,⟨(R u126 Z3209 126),Z7069,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z387,(R Z4434 u107 107),Z387,Z387⟩,⟨(R u20 Z1193 20),(R Z5251 u100 100),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2323,(R Z6517 u44 44),Z2323,Z2323⟩,⟨Z3439,Z7241,Z3439,Z3439⟩⟩,⟨⟨Z591,Z4655,Z591,Z591⟩,⟨Z1555,(R (R Z5383 u90 90) u107 107),Z1555,Z1555⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z6789 u44 44),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3663,(R Z7497 u44 44),Z3663,Z3663⟩⟩,⟨⟨Z783,(R Z4844 u100 100),Z783,Z783⟩,⟨(R u65 Z1703 65),Z5603,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 (R u40 Z2884 40) 56),Z6888,(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩,⟨Z3874,(R Z7727 u44 44),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R Z7734 u28 28),(R u1 Z5 1)⟩,⟨Z802,Z4851,Z802,Z802⟩,⟨(R Z1735 u50 50),(R Z5610 u106 106),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u56 (R u40 Z2897 40) 56),Z6893,(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨Z194,(R Z4118 u78 78),Z194,Z194⟩,⟨(R u117 Z1064 117),(R (R (R Z4993 u78 78) u100 100) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1990 7),(R (R Z5760 u106 106) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3233 u64 64),Z7080,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4451,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1210,Z5263,Z1210,Z1210⟩,⟨Z2336,(R (R Z6555 u28 28) u44 44),Z2336,Z2336⟩,⟨Z3447,(R Z7254 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z596,Z4671,Z596,Z596⟩,⟨Z1562,(R Z5392 u90 90),Z1562,Z1562⟩,⟨Z2625,(R Z6796 u28 28),Z2625,Z2625⟩,⟨Z3690,(R Z7518 u44 44),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3975 u78 78),(R (R Z7764 u28 28) u44 44),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),Z4878,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5653 u100 100) u106 106),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z2963 121),Z6925,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z285,(R (R Z4267 u90 90) u100 100),Z285,Z285⟩,⟨Z1103,(R (R Z5020 u78 78) u106 106),Z1103,Z1103⟩,⟨(R u40 Z2041 40),(R Z5800 u107 107),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R Z3263 u125 125),(R Z7108 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z458,(R Z4494 u100 100),Z458,Z458⟩,⟨(R (R Z1311 u28 28) u30 30),Z5297,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2408,Z6724,Z2408,Z2408⟩,⟨Z3519,(R Z7297 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4742 u78 78) u107 107),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1603,Z5519,Z1603,Z1603⟩,⟨(R Z2660 u113 113),(R Z6819 u28 28),(R Z2660 u113 113),(R Z2660 u113 113)⟩,⟨Z3737,(R Z7584 u44 44),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4022,(R Z7827 u44 44),(R u1 Z43 1)⟩,⟨(R u27 (R u20 Z926 20) 27),(R Z4935 u78 78),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨(R Z1894 u53 53),(R (R Z5678 u100 100) u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z3045 121),(R Z6982 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4307 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R (R Z5196 u90 90) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5989 u28 28),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3339,Z7146,Z3339,Z3339⟩⟩,⟨⟨Z515,(R Z4564 u106 106),Z515,Z515⟩,⟨Z1447,(R (R Z5343 u90 90) u107 107),Z1447,Z1447⟩,⟨(R Z2449 u107 107),(R Z6744 u44 44),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3574,(R Z7360 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4787 u90 90) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1641,(R Z5544 u106 106),Z1641,Z1641⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6845 u28 28),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3784,(R Z7608 u44 44),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4079 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u20 Z991 20) u28 28),(R (R Z4969 u78 78) u106 106),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨(R u40 Z1940 40),(R Z5716 u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z3119 u122 122),Z7046,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4402,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u71 Z1171 71),(R Z5237 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),Z6347,(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,⟨Z3386,Z7193,Z3386,Z3386⟩⟩,⟨⟨Z578,(R Z4615 u107 107),Z578,Z578⟩,⟨(R Z1495 u125 125),(R Z5366 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2504 u104 104),Z6766,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3620,Z7459,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z751 71),Z4821,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),(R Z5587 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2862 117),Z6871,(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3854,(R (R Z7693 u28 28) u44 44),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R Z7740 u28 28),(R u1 Z12 1)⟩,⟨(R Z806 u78 78),(R (R Z4859 u106 106) u107 107),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1765,(R Z5617 u107 107),Z1765,Z1765⟩,⟨(R u57 Z2938 57),Z6898,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4203,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R (R Z5000 u78 78) u100 100),Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z5767 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3243,(R Z7085 u28 28),Z3243,Z3243⟩⟩,⟨⟨(R u65 Z424 65),Z4467,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5270 u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2345 u125 125),(R Z6639 u44 44),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3454,Z7262,Z3454,Z3454⟩⟩,⟨⟨Z609,Z4704,Z609,Z609⟩,⟨(R u27 Z1571 27),(R Z5401 u90 90),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2635,Z6805,Z2635,Z2635⟩,⟨Z3707,(R Z7524 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3993,Z7769,(R u65 Z31 65)⟩,⟨(R u65 Z854 65),Z4888,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,(R Z5658 u100 100),Z1822,Z1822⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6936 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4275 u90 90) u106 106),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1108,(R (R Z5027 u78 78) u107 107),Z1108,Z1108⟩,⟨(R u40 Z2048 40),Z5818,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u126 Z3302 126),Z7121,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z462,(R Z4508 u100 100),Z462,Z462⟩,⟨(R u27 Z1358 27),(R (R Z5328 u90 90) u100 100),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2423,Z6729,Z2423,Z2423⟩,⟨Z3528,Z7301,Z3528,Z3528⟩⟩,⟨⟨Z653,(R Z4749 u78 78),Z653,Z653⟩,⟨Z1614,(R (R Z5523 u100 100) u107 107),Z1614,Z1614⟩,⟨(R Z2665 u113 113),(R Z6829 u28 28),(R Z2665 u113 113),(R Z2665 u113 113)⟩,⟨Z3750,(R Z7590 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4044,(R Z7849 u44 44),(R u65 Z64 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z4940 u78 78) u90 90) u100 100),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u117 Z1900 117),(R Z5685 u100 100),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z3071,(R Z6992 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),(R Z4312 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),(R Z5200 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2202,(R Z6087 u44 44),Z2202,Z2202⟩,⟨Z3353,(R Z7159 u44 44),Z3353,Z3353⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4583 u106 106),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R Z1471 u30 30),(R Z5350 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2454,Z6748,Z2454,Z2454⟩,⟨Z3591,(R Z7393 u44 44),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z722 7),(R Z4791 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1646,(R Z5552 u107 107),Z1646,Z1646⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6849,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3823,(R Z7627 u44 44),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4086 u78 78) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z4978 u78 78),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1959,(R Z5723 u107 107),Z1959,Z1959⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7055,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4422 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,Z5242,Z1182,Z1182⟩,⟨Z2310,(R Z6435 u44 44),Z2310,Z2310⟩,⟨Z3422,(R Z7211 u44 44),Z3422,Z3422⟩⟩,⟨⟨Z582,Z4623,Z582,Z582⟩,⟨(R Z1499 u125 125),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2522 57),(R Z6775 u44 44),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3642,(R Z7470 u44 44),Z3642,Z3642⟩⟩,⟨⟨Z770,(R Z4828 u106 106),Z770,Z770⟩,⟨(R u1 Z1674 1),(R Z5591 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u117 Z2866 117),(R Z6880 u44 44),(R u117 Z2866 117),(R u117 Z2866 117)⟩,⟨Z3861,(R Z7701 u44 44),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3895,(R Z7746 u28 28),(R u1 Z18 1)⟩,⟨(R Z810 u78 78),(R Z4866 u106 106),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1773,Z5630,Z1773,Z1773⟩,⟨(R u57 Z2943 57),Z6909,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4215 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1089,(R Z5007 u78 78),Z1089,Z1089⟩,⟨(R u71 Z2019 71),(R Z5781 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3254,Z7096,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4475 u100 100) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R Z5277 u107 107),Z1235,Z1235⟩,⟨(R u126 Z2382 126),Z6714,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3469,Z7270,Z3469,Z3469⟩⟩,⟨⟨Z621,Z4731,Z621,Z621⟩,⟨Z1583,(R Z5417 u90 90),Z1583,Z1583⟩,⟨Z2645,Z6809,Z2645,Z2645⟩,⟨Z3713,(R Z7548 u44 44),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z35,(R Z4002 u100 100),Z7781,Z35⟩,⟨(R u20 Z875 20),(R Z4924 u78 78),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u40 Z1830 40),(R (R Z5664 u100 100) u106 106),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u57 Z3021 57),Z6943,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4282 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1116,(R Z5035 u78 78),Z1116,Z1116⟩,⟨(R u57 Z2086 57),Z5837,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3319,(R Z7129 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4519 u107 107),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R u27 Z1365 27) u28 28),(R Z5332 u90 90),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨Z2429,Z6734,Z2429,Z2429⟩,⟨Z3534,Z7325,Z3534,Z3534⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4772 u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5530 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6835 u44 44),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3757,(R Z7595 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4058 u78 78) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z974 20),(R (R Z4944 u78 78) u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u117 Z1911 117),(R Z5692 u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z6997 u28 28) u44 44),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4375 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),(R Z5207 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2209,Z6175,Z2209,Z2209⟩,⟨Z3373,Z7170,Z3373,Z3373⟩⟩,⟨⟨Z548,(R Z4590 u107 107),Z548,Z548⟩,⟨Z1476,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1476,Z1476⟩,⟨Z2484,Z6753,Z2484,Z2484⟩,⟨Z3596,Z7416,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z736 71),(R Z4798 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1652,Z5564,Z1652,Z1652⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6859 u44 44),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3827,Z7632,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4094 u78 78),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1046 u53 53),(R (R Z4982 u78 78) u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5736,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7064 u44 44),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4430 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u20 Z1187 20),(R (R Z5248 u100 100) u106 106),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2320 u46 46),(R Z6495 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3430,Z7224,Z3430,Z3430⟩⟩,⟨⟨Z588,Z4644,Z588,Z588⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5380 u90 90) u106 106),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z6783 u28 28),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,⟨Z3651,Z7490,Z3651,Z3651⟩⟩,⟨⟨Z779,(R (R Z4840 u100 100) u107 107),Z779,Z779⟩,⟨(R u65 Z1694 65),(R Z5598 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2879 56),Z6885,(R u56 Z2879 56),(R u56 Z2879 56)⟩,⟨Z3866,Z7712,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3939 u107 107),(R Z7752 u28 28),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z4871 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,Z5637,Z1790,Z1790⟩,⟨(R u57 Z2947 57),Z6919,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z268,(R Z4259 u90 90),Z268,Z268⟩,⟨(R Z1098 u30 30),(R (R Z5013 u78 78) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u56 (R u40 Z2033 40) 56),(R Z5791 u107 107),(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨(R Z3258 u125 125),(R Z7103 u44 44),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z450,(R Z4483 u100 100),Z450,Z450⟩,⟨(R u121 Z1279 121),Z5290,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2402,Z6718,Z2402,Z2402⟩,⟨Z3475,(R Z7287 u44 44),Z3475,Z3475⟩⟩,⟨⟨Z638,(R Z4738 u78 78),Z638,Z638⟩,⟨Z1595,(R Z5512 u107 107),Z1595,Z1595⟩,⟨Z2649,(R Z6814 u44 44),Z2649,Z2649⟩,⟨Z3719,(R Z7568 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4011 u106 106),(R Z7799 u44 44),(R u1 Z39 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4928 u78 78) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1842 u44 44),(R (R Z5671 u100 100) u106 106),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z6961 u28 28),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4295 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1126 u118 118),(R Z5049 u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2100 57),Z5957,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3328,(R Z7135 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z500,(R (R Z4554 u106 106) u107 107),Z500,Z500⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5339 u90 90),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2437,Z6739,Z2437,Z2437⟩,⟨Z3568,(R Z7353 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z705,Z4779,Z705,Z705⟩,⟨Z1637,Z5540,Z1637,Z1637⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6840 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3762,Z7602,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z88,(R Z4071 u78 78),Z88,Z88⟩,⟨(R u20 Z982 20),(R (R Z4951 u78 78) u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u40 Z1925 40),(R Z5709 u106 106),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z3114,(R Z7023 u44 44),Z3114,Z3114⟩⟩,⟨⟨(R u7 Z337 7),(R Z4382 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),Z5233,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2287,(R Z6255 u28 28),Z2287,Z2287⟩,⟨Z3380,Z7179,Z3380,Z3380⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4602 u107 107),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1484,(R (R Z5361 u90 90) u100 100),Z1484,Z1484⟩,⟨Z2499,(R Z6760 u44 44),Z2499,Z2499⟩,⟨Z3616,Z7442,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z745 71),(R Z4816 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1656,Z5571,Z1656,Z1656⟩,⟨(R u56 Z2831 56),(R Z6865 u44 44),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3831,(R Z7683 u44 44),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4113 u78 78),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1054,(R Z4989 u78 78),Z1054,Z1054⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5752,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z7072 u28 28),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4435 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5253 u100 100),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2325,(R Z6519 u44 44),Z2325,Z2325⟩,⟨Z3441,(R Z7244 u44 44),Z3441,Z3441⟩⟩,⟨⟨Z592,Z4656,Z592,Z592⟩,⟨Z1557,(R (R Z5385 u90 90) u107 107),Z1557,Z1557⟩,⟨Z2613,Z6790,Z2613,Z2613⟩,⟨Z3665,Z7499,Z3665,Z3665⟩⟩,⟨⟨Z790,(R Z4847 u100 100),Z790,Z790⟩,⟨Z1712,Z5606,Z1712,Z1712⟩,⟨(R u56 Z2885 56),Z6889,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3875,(R Z7728 u44 44),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R (R Z7737 u28 28) u44 44),(R u1 Z6 1)⟩,⟨Z803,Z4852,Z803,Z803⟩,⟨(R u114 Z1744 114),(R Z5612 u106 106),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6894,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4119 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1067 117),(R (R Z4994 u78 78) u100 100),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1992 7),(R Z5761 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3234 u64 64),Z7082,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4452,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1222,Z5266,Z1222,Z1222⟩,⟨Z2339,(R Z6559 u28 28),Z2339,Z2339⟩,⟨Z3449,(R Z7255 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z597,Z4672,Z597,Z597⟩,⟨Z1563,(R Z5395 u90 90),Z1563,Z1563⟩,⟨Z2629,Z6799,Z2629,Z2629⟩,⟨Z3691,Z7520,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3976 u78 78),(R (R Z7765 u28 28) u44 44),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),Z4881,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5654 u100 100) u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z6928 u44 44),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨Z289,(R Z4270 u90 90),Z289,Z289⟩,⟨Z1104,(R (R Z5021 u78 78) u107 107),Z1104,Z1104⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5809 u107 107),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u126 Z3291 126),(R Z7114 u44 44),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z459,(R Z4495 u100 100),Z459,Z459⟩,⟨(R Z1312 u28 28),Z5305,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2413,Z6725,Z2413,Z2413⟩,⟨Z3521,Z7298,Z3521,Z3521⟩⟩,⟨⟨(R Z649 u78 78),(R Z4743 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1604 u91 91),Z5520,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2661 u113 113),Z6821,(R Z2661 u113 113),(R Z2661 u113 113)⟩,⟨Z3738,Z7586,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4023,(R Z7828 u44 44),(R u1 Z44 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4936 u78 78),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1895 u53 53),(R (R Z5679 u100 100) u107 107),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 Z3046 121),Z6985,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4308 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R Z5197 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5991 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3341,Z7150,Z3341,Z3341⟩⟩,⟨⟨(R Z540 u91 91),(R Z4570 u106 106),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1461,(R Z5344 u90 90),Z1461,Z1461⟩,⟨(R Z2450 u107 107),Z6745,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3575,Z7367,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z716 7),(R Z4788 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1642,(R Z5546 u106 106),Z1642,Z1642⟩,⟨(R u117 Z2761 117),(R Z6846 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3786,(R Z7614 u44 44),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4082 u78 78) u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4971 u78 78),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z1949 u46 46),(R Z5717 u107 107),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z3120 u122 122),(R Z7049 u44 44),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z342 7),Z4403,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R Z5238 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z6387 u44 44),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3388,(R Z7198 u44 44),Z3388,Z3388⟩⟩,⟨⟨Z579,(R Z4618 u107 107),Z579,Z579⟩,⟨(R Z1496 u125 125),(R Z5368 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2505 u104 104),(R Z6769 u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3632,Z7461,Z3632,Z3632⟩⟩,⟨⟨Z754,Z4824,Z754,Z754⟩,⟨(R u1 Z1666 1),(R (R Z5588 u100 100) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2863 117),Z6872,(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨Z3858,(R Z7695 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3884,(R Z7741 u28 28),(R u1 Z14 1)⟩,⟨(R Z807 u78 78),(R Z4860 u106 106),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1767,(R Z5620 u107 107),Z1767,Z1767⟩,⟨(R u57 Z2940 57),Z6899,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4205 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R (R Z5001 u78 78) u100 100),Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R Z5769 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3245,Z7088,Z3245,Z3245⟩⟩,⟨⟨(R u65 Z427 65),Z4468,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1232 u120 120),(R Z5272 u106 106),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2346 u125 125),(R Z6659 u44 44),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3455,Z7265,Z3455,Z3455⟩⟩,⟨⟨Z615,Z4706,Z615,Z615⟩,⟨(R u27 Z1572 27),(R Z5402 u90 90),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2637,Z6806,Z2637,Z2637⟩,⟨Z3708,(R (R Z7527 u28 28) u44 44),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3994,(R Z7772 u44 44),(R u65 Z32 65)⟩,⟨(R Z859 u113 113),Z4903,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u40 Z1824 40),(R Z5661 u100 100),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z3018,Z6938,Z3018,Z3018⟩⟩,⟨⟨Z296,(R (R Z4276 u90 90) u106 106),Z296,Z296⟩,⟨Z1110,(R Z5029 u78 78),Z1110,Z1110⟩,⟨(R u56 (R u40 Z2050 40) 56),Z5822,(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨(R u126 Z3303 126),(R Z7124 u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4510 u100 100),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u27 Z1361 27),(R Z5329 u90 90),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2425,Z6731,Z2425,Z2425⟩,⟨Z3530,(R Z7303 u44 44),Z3530,Z3530⟩⟩,⟨⟨Z654,(R Z4750 u78 78),Z654,Z654⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5524 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2666,Z6831,Z2666,Z2666⟩,⟨Z3753,(R Z7591 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4046,(R Z7851 u44 44),(R u65 Z65 65)⟩,⟨(R Z969 u91 91),(R (R Z4941 u78 78) u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1902,(R Z5686 u100 100),Z1902,Z1902⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6993 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4371,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R Z5201 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2204,Z6103,Z2204,Z2204⟩,⟨Z3355,Z7161,Z3355,Z3355⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4584 u106 106),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1472 u30 30),(R Z5351 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u40 Z2463 40),Z6749,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3593,Z7404,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z723 7),(R Z4792 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1649,(R Z5554 u107 107),Z1649,Z1649⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z6852 u44 44),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,⟨Z3824,(R Z7628 u44 44),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4087 u78 78) u107 107),Z141,Z141⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z4979 u78 78) u100 100),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1968,Z5727,Z1968,Z1968⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7058 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4423 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u20 Z1183 20),Z5245,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2316 u46 46),Z6443,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3424,(R Z7217 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z584,Z4630,Z584,Z584⟩,⟨(R u126 Z1530 126),(R (R Z5374 u90 90) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2530 u50 50) u53 53),Z6779,(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,⟨Z3644,Z7472,Z3644,Z3644⟩⟩,⟨⟨Z771,Z4836,Z771,Z771⟩,⟨(R u1 Z1675 1),(R Z5593 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2868,Z6881,Z2868,Z2868⟩,⟨Z3862,Z7703,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3911 u90 90),(R Z7748 u28 28),(R u65 Z19 65)⟩,⟨Z811,(R Z4867 u106 106),Z811,Z811⟩,⟨Z1779,Z5631,Z1779,Z1779⟩,⟨(R u57 Z2944 57),Z6910,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z247,Z4235,Z247,Z247⟩,⟨Z1092,(R Z5010 u78 78),Z1092,Z1092⟩,⟨(R u71 Z2021 71),(R Z5782 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3255,(R Z7097 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z436,(R (R Z4478 u100 100) u107 107),Z436,Z436⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5280 u107 107),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u126 Z2388 126),Z6715,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3470,(R Z7274 u44 44),Z3470,Z3470⟩⟩,⟨⟨Z623,(R Z4734 u78 78),Z623,Z623⟩,⟨Z1588,(R Z5509 u100 100),Z1588,Z1588⟩,⟨Z2646,Z6810,Z2646,Z2646⟩,⟨Z3715,(R Z7561 u44 44),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4004 u100 100),(R Z7791 u44 44),(R u1 Z36 1)⟩,⟨(R u20 Z878 20),(R (R Z4925 u78 78) u100 100),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u40 Z1831 40),(R (R Z5665 u100 100) u106 106),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z6949 u28 28),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4283 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1119,(R Z5037 u78 78),Z1119,Z1119⟩,⟨(R u57 Z2089 57),Z5845,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,(R Z7130 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4523,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1439,(R Z5333 u90 90),Z1439,Z1439⟩,⟨Z2430,Z6735,Z2430,Z2430⟩,⟨Z3563,Z7329,Z3563,Z3563⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4774 u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1633,(R Z5531 u100 100),Z1633,Z1633⟩,⟨(R u20 Z2675 20),Z6837,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3758,(R Z7596 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4059 u78 78) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z976 20),(R (R Z4945 u78 78) u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u117 Z1914 117),(R Z5700 u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3105,(R Z6999 u28 28),Z3105,Z3105⟩⟩,⟨⟨Z334,(R Z4376 u100 100),Z334,Z334⟩,⟨(R u7 Z1149 7),Z5222,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2210 u44 44),(R Z6195 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3375,Z7172,Z3375,Z3375⟩⟩,⟨⟨Z551,(R Z4591 u107 107),Z551,Z551⟩,⟨Z1478,(R (R Z5355 u90 90) u100 100),Z1478,Z1478⟩,⟨Z2486,(R Z6754 u28 28),Z2486,Z2486⟩,⟨Z3613,Z7420,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z739 71),Z4813,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1653,Z5565,Z1653,Z1653⟩,⟨(R u62 Z2792 62),Z6860,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3828,(R Z7633 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z163,(R Z4095 u78 78),Z163,Z163⟩,⟨(R Z1049 u53 53),(R Z4983 u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1975 u118 118),Z5737,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 Z3202 126),Z7066,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4431 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z5249 u100 100) u107 107),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2321,Z6507,Z2321,Z2321⟩,⟨Z3433,(R Z7234 u44 44),Z3433,Z3433⟩⟩,⟨⟨Z589,Z4647,Z589,Z589⟩,⟨Z1553,(R (R Z5381 u90 90) u106 106),Z1553,Z1553⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z6785,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3658,(R Z7491 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z780,(R Z4841 u100 100),Z780,Z780⟩,⟨(R u65 Z1698 65),(R Z5599 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 (R u40 Z2881 40) 56),Z6886,(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩,⟨Z3868,(R Z7714 u44 44),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3947,(R Z7753 u28 28),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),(R Z4874 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1791,Z5645,Z1791,Z1791⟩,⟨(R u57 Z2948 57),(R Z6922 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z269,(R Z4262 u90 90),Z269,Z269⟩,⟨(R Z1100 u30 30),(R (R Z5014 u78 78) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u40 Z2035 40),(R Z5794 u107 107),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R Z3259 u125 125),Z7104,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z452,(R Z4484 u100 100),Z452,Z452⟩,⟨(R u121 Z1280 121),Z5291,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2404,Z6720,Z2404,Z2404⟩,⟨Z3510,(R Z7288 u44 44),Z3510,Z3510⟩⟩,⟨⟨Z641,(R (R Z4739 u78 78) u100 100),Z641,Z641⟩,⟨(R Z1600 u91 91),Z5513,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2656,Z6815,Z2656,Z2656⟩,⟨Z3722,(R Z7578 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4012 u106 106),Z7800,(R u1 Z40 1)⟩,⟨Z917,(R Z4929 u78 78),Z917,Z917⟩,⟨Z1871,(R (R Z5672 u100 100) u107 107),Z1871,Z1871⟩,⟨(R u57 Z3032 57),Z6964,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4296 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1127 u118 118),(R Z5050 u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2126 121),Z5959,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3333,(R Z7136 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u27 Z503 27),(R (R Z4555 u106 106) u107 107),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5340 u90 90) u100 100),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2441,Z6740,Z2441,Z2441⟩,⟨Z3569,(R Z7355 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z707 7),Z4782,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1638,Z5541,Z1638,Z1638⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6841 u28 28),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3763,Z7603,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4074 u78 78) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z983 20),(R Z4966 u78 78),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u40 Z1928 40),(R Z5710 u106 106),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3115,(R Z7032 u44 44),Z3115,Z3115⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4383 u106 106),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u71 Z1165 71),Z5234,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),(R Z6279 u44 44),(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3382,Z7185,Z3382,Z3382⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4603 u107 107),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1485,(R (R Z5362 u90 90) u100 100),Z1485,Z1485⟩,⟨(R Z2501 u104 104),Z6761,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3617,(R Z7446 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z746 71),(R Z4817 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1657,Z5579,Z1657,Z1657⟩,⟨(R u56 Z2832 56),Z6866,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3833,(R Z7688 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4114 u78 78),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u117 Z1056 117),(R Z4990 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R Z5753 u106 106) u107 107),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z3211,Z7074,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z392 1),(R Z4436 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u56 Z1197 56),(R Z5256 u100 100),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2330,Z6525,Z2330,Z2330⟩,⟨Z3443,(R Z7248 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z593,Z4666,Z593,Z593⟩,⟨(R u27 Z1558 27),(R (R Z5388 u90 90) u107 107),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2619,Z6791,Z2619,Z2619⟩,⟨Z3670,(R Z7502 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z791,(R Z4848 u100 100),Z791,Z791⟩,⟨Z1714,Z5607,Z1714,Z1714⟩,⟨(R u56 (R u40 Z2888 40) 56),Z6890,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩,⟨Z3876,(R Z7729 u44 44),Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37103 ok37103)
