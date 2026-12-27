import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s31569 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506557) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 774704901304713244) (lf 15235080355) (lf 15235080355)) (node (lf 8412670170696942895236) (lf 8043735291414593568844) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943791) (lf 7305658338692754096160) (lf 16040943791) (lf 16040943791))) (node (node (lf 106507) (lf 1008900880973791243) (lf 106507) (lf 106507)) (node (lf 8633913991695816810634) (lf 1035937872303685672) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1062970472097464460) (lf 909818392046288934) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 3187075) (lf 891803991993270310) (lf 3187075) (lf 3187075))) (node (node (lf 188435) (lf 1117002666804314123) (lf 188435) (lf 188435)) (node (lf 11879694480) (lf 1116992771199516724) (lf 11879694480) (lf 11879694480)) (node (lf 1558297154224275530) (lf 828753600028393480) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309863)) (node (node (lf 88521223397517) (lf 136347495235608) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356211743) (lf 9150639002936354357302) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892455) (lf 8781559983183671934988) (lf 1892455) (lf 1892455)) (lf 3490125))) (node (node (node (lf 1597575) (lf 100064618266648) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 1026906483658850332) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899528773) (lf 9150621008329054142554) (lf 4899528773) (lf 4899528773)) (node (lf 2007267) (lf 7305793446681575456800) (lf 2007267) (lf 2007267))) (node (node (lf 112710479126669) (lf 123151745187851) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739125901) (lf 1117019159478976552) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714439) (lf 108864000139334) (lf 16040714439) (lf 16040714439)) (node (lf 3260681) (lf 1044946175633473578) (lf 3260681) (lf 3260681))) (node (node (lf 5704687641) (lf 1026940568519524363) (lf 5704687641) (lf 5704687641)) (node (lf 34638307581975) (lf 1026930672914726964) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101304989) (lf 101164197330952) (lf 15101304989) (lf 15101304989)) (lf 3506477)) (node (node (lf 4228128799) (lf 136347495333912) (lf 4228128799) (lf 4228128799)) (node (lf 1441187619047604256) (lf 918844280247222336) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1071984270166999206) (lf 7453250300183650320406) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3211615))) (node (node (node (lf 303109) (lf 85765396856843) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 8412724189696705167388) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 1103490769484300296) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147447) (lf 1044931881579446308) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187975) (lf 1116992771199516683) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 900814488306450476) (lf 3288719399) (lf 3288719399)) (node (lf 5704933443) (lf 134706148212846) (lf 5704933443) (lf 5704933443)) (node (lf 3195157) (lf 891817192172601406) (lf 3195157) (lf 3195157))) (node (node (lf 2214797335) (lf 1117018059967332363) (lf 2214797335) (lf 2214797335)) (node (lf 1515702) (lf 1026943867054456884) (lf 1515702) (lf 1515702)) (node (lf 1859683) (lf 7305604284502109274124) (lf 1859683) (lf 1859683)) (lf 3473723)) (node (node (lf 35736342749213) (lf 136347495432216) (lf 35736342749213) (lf 35736342749213)) (node (lf 14161633475) (lf 1053965465221333056) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098570) (lf 7453205266386399789082) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3539303))) (node (node (node (lf 1237127) (lf 4295294987) (lf 1237127) (lf 1237127)) (node (lf 58827831894059) (lf 119852807651368) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058124478159274122) (lf 134705744920602) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007277) (lf 7305703377987562766374) (lf 2007277) (lf 2007277))) (node (node (lf 2214731789) (lf 125351036977163) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 8265096202707324796972) (lf 12819226791) (lf 12819226791)) (node (lf 1728711) (lf 7305604282303086018568) (lf 1728711) (lf 1728711)) (node (lf 3391773) (lf 909831584642318398) (lf 3391773) (lf 3391773))) (node (node (lf 102814874558611) (lf 981870486713761816) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276699) (lf 8265042165009354391606) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876069) (lf 7453250294686092181516) (lf 1876069) (lf 1876069)) (lf 3391811)) (node (node (lf 123156108132508) (lf 1008926169741606936) (lf 123156108132508) (lf 123156108132508)) (node (lf 125907571876035) (lf 9150539933640156676168) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906726117) (lf 882806692369694746) (lf 15906726117) (lf 15906726117)) (lf 3473779)))) (node (node (node (node (lf 548875) (lf 9060024331) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 900805692213329948) (lf 1351717) (lf 1351717)) (node (lf 56629748359235) (lf 8634085144969901506636) (lf 56629748359235) (lf 56629748359235)) (node (lf 909361) (lf 7453250305681208459296) (lf 909361) (lf 909361))) (node (node (lf 1155211) (lf 1116987273641295883) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 1026932871938015272) (lf 26941055131661) (lf 26941055131661)) (node (lf 647243) (lf 1103478677137915946) (lf 647243) (lf 647243)) (node (lf 3260675) (lf 8781559997477323096102) (lf 3260675) (lf 3260675))) (node (node (lf 5570256915) (lf 1053954470104891403) (lf 5570256915) (lf 5570256915)) (node (lf 3959857203) (lf 109955995140148) (lf 3959857203) (lf 3959857203)) (node (lf 120410684874907) (lf 828755799051681800) (lf 120410684874907) (lf 120410684874907)) (lf 3457321)) (node (node (lf 121506572230797) (lf 954857684640038936) (lf 121506572230797) (lf 121506572230797)) (node (lf 11732417495893667069982) (lf 8043681238323460374586) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 13208400242012121219110) (lf 7453178242589612261398) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342673))) (node (node (node (lf 1335443) (lf 116557292929048) (lf 1335443) (lf 1335443)) (node (lf 125355399856260) (lf 8043681221830785957916) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490512069) (lf 9150639026026098540640) (lf 13490512069) (lf 13490512069)) (node (lf 1859763) (lf 1071984265401319456) (lf 1859763) (lf 1859763))) (node (node (lf 112711552835717) (lf 128649974415371) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511117) (lf 954857684640104492) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510207049) (lf 16443572408) (lf 6510207049) (lf 6510207049)) (node (lf 3195149) (lf 101166881685552) (lf 3195149) (lf 3195149))) (node (node (lf 10182981046451145162756) (lf 1026943869403299936) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 101717107957911) (lf 954875276826345524) (lf 101717107957911) (lf 101717107957911)) (node (lf 8265136760400524181660) (lf 891787499318853640) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3260721)) (node (node (lf 6375596059) (lf 1116992771199516696) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 1053952271081603136) (lf 4765294659) (lf 4765294659)) (node (lf 136904835916005) (lf 909828289865531414) (lf 136904835916005) (lf 136904835916005)) (lf 3342687))) (node (node (node (lf 11074084997) (lf 954848888546885643) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981531652230) (lf 9150638988642703196188) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416455883) (lf 1103512759717183496) (lf 120410416455883) (lf 120410416455883)) (node (lf 206716307161204) (lf 127555698196516) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1302667) (lf 981886979388424203) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 1008900880973955116) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 7453115184498247565320) (lf 14295916739) (lf 14295916739)) (node (lf 3211543) (lf 909834889216999492) (lf 3211543) (lf 3211543))) (node (node (lf 1261025489527685128) (lf 1117019159478976523) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 16644513974) (lf 1053967664244621364) (lf 16644513974) (lf 16644513974)) (node (lf 7181492323) (lf 828750301761896460) (lf 7181492323) (lf 7181492323)) (lf 3211583)) (node (node (lf 53330676293661) (lf 1008916274136809496) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734143692867) (lf 7822338331533634011208) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407546245323) (lf 6272640667264605274138) (lf 131407546245323) (lf 131407546245323)) (lf 3457387))) (node (node (node (lf 40133852274697) (lf 116553870016523) (lf 40133852274697) (lf 40133852274697)) (node (lf 90068884532267570048622602) (lf 900822184887795752) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 42336231399437) (lf 909815093511405600) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941693) (lf 855785095410728998) (lf 1941693) (lf 1941693))) (node (node (lf 3288473609) (lf 136348502523968) (lf 3288473609) (lf 3288473609)) (node (lf 26941189365801) (lf 9150566939844758159404) (lf 26941189365801) (lf 26941189365801)) (node (lf 1843413) (lf 6051252706886319079432) (lf 1843413) (lf 1843413)) (node (lf 3178785) (lf 1044943978355015748) (lf 3178785) (lf 3178785))) (node (node (lf 120409073868947) (lf 94560953106456) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844221082) (lf 8265060179407863906358) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1603345245796859940) (lf 7453277316283856453644) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3227973)) (node (node (lf 1335331) (lf 1026943867054456856) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 8634058121173113978952) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676909) (lf 7453340374375221149722) (lf 15906676909) (lf 15906676909)) (lf 3424633)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726475) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 1116978477548339228) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217785703672605851654) (lf 8412697198885266473044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 958515) (lf 1044931881311010848) (lf 958515) (lf 958515))) (node (node (lf 1155085) (lf 109955995041799) (lf 1155085) (lf 1155085)) (node (lf 1351106279510458404) (lf 1026937269984591912) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5302214727) (lf 134702523875376) (lf 5302214727) (lf 5302214727)) (node (lf 3449251) (lf 7453277332776530870314) (lf 3449251) (lf 3449251))) (node (node (lf 12013756563) (lf 981901273039798283) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 123151745286196) (lf 12550856883) (lf 12550856883)) (node (lf 990912328639266970) (lf 828759097586614280) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244331)) (node (node (lf 990879889489084556) (lf 1116987273641295896) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819325103) (lf 9150485882748046737466) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777095) (lf 1044923084546768918) (lf 131407277777095) (lf 131407277777095)) (lf 3473749))) (node (node (node (lf 1089541) (lf 123151744958475) (lf 1089541) (lf 1089541)) (node (lf 30239321546787) (lf 9150485866255372320796) (lf 30239321546787) (lf 30239321546787)) (node (lf 13490512009) (lf 1103458883646619656) (lf 13490512009) (lf 13490512009)) (node (lf 991349) (lf 1044926384021225508) (lf 991349) (lf 991349))) (node (node (lf 7527046280383705464964) (lf 100064618348598) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 1053936877918650412) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 630857) (lf 134705745264708) (lf 630857) (lf 630857)) (node (lf 3326221) (lf 7305793455477668479024) (lf 3326221) (lf 3326221))) (node (node (lf 30238650343447) (lf 1053965467167572064) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841255) (lf 1117004865827602484) (lf 105015642841255) (lf 105015642841255)) (node (lf 12913153249393756454942) (lf 8781559980984648679432) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3424565)) (node (node (lf 10805829787) (lf 1053944574500093976) (lf 10805829787) (lf 10805829787)) (node (lf 97322144410151951708749891) (lf 1117004865827602496) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1117020816129425608) (lf 7453367393773962166294) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424613))) (node (node (node (lf 13221798021) (lf 1035913683047514123) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 1008900880973791272) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314784459) (lf 134702523580428) (lf 129207314784459) (lf 129207314784459)) (node (lf 17249018041) (lf 7453376408669798318116) (lf 17249018041) (lf 17249018041))) (node (node (lf 1433735) (lf 1116994970222805003) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 7527172396562072010796) (lf 7449600047) (lf 7449600047)) (node (lf 1728659) (lf 6493929528659879837704) (lf 1728659) (lf 1728659)) (node (lf 3326231) (lf 108863999950918) (lf 3326231) (lf 3326231))) (node (node (lf 50031738740763) (lf 85764591550488) (lf 50031738740763) (lf 50031738740763)) (node (lf 32439015923739) (lf 9150422830154240180278) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369789635) (lf 7305649320498383061004) (lf 15369789635) (lf 15369789635)) (lf 3350935)) (node (node (lf 87046200935750735069642768) (lf 1117002666804314136) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55530505183301) (lf 8486421118188385828936) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407411962027) (lf 6494019610548032061466) (lf 131407411962027) (lf 131407411962027)) (lf 3375473))) (node (node (node (lf 79791760605864921497911300) (lf 136348502523944) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102815948431523) (lf 119852807749672) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886871749) (lf 1103490771363348516) (lf 130305886871749) (lf 130305886871749)) (node (lf 2097390) (lf 101166210596902) (lf 2097390) (lf 2097390))) (node (node (lf 401425) (lf 954873077803057163) (lf 401425) (lf 401425)) (node (lf 4362477613) (lf 9150611975841031946284) (lf 4362477613) (lf 4362477613)) (node (lf 2040033) (lf 7231844327605877866504) (lf 2040033) (lf 2040033)) (node (lf 3178789) (lf 8781560015069509140550) (lf 3178789) (lf 3178789))) (node (node (lf 8043618171440365453450) (lf 109955994943512) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107373) (lf 8265123229802647207990) (lf 12685107373) (lf 12685107373)) (node (lf 130307766132933) (lf 909828289194442764) (lf 130307766132933) (lf 130307766132933)) (lf 3260743)) (node (node (lf 3422871587) (lf 1117019159478976536) (lf 3422871587) (lf 3422871587)) (node (lf 125907571875973) (lf 8634085142770878251080) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449960551) (lf 7453376403172240179226) (lf 7449960551) (lf 7449960551)) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 9060024344) (lf 1335429) (lf 1335429)) (node (lf 55528894275589) (lf 9150422815860589019164) (lf 55528894275589) (lf 55528894275589)) (node (lf 15503777987) (lf 9150611997831264501844) (lf 15503777987) (lf 15503777987)) (node (lf 811091) (lf 909828290536620064) (lf 811091) (lf 811091))) (node (node (lf 81000834017446539126980612) (lf 116557292929076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351106279510409228) (lf 1026943867054456872) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731143) (lf 1103492971191943216) (lf 7449731143) (lf 7449731143)) (node (lf 3383707) (lf 7453340383171314171946) (lf 3383707) (lf 3383707))) (node (node (lf 3557007379) (lf 1053958868151468043) (lf 3557007379) (lf 3557007379)) (node (lf 12550824083) (lf 918844280247222324) (lf 12550824083) (lf 12550824083)) (node (lf 14832853197) (lf 855785093397463048) (lf 14832853197) (lf 14832853197)) (lf 3375405)) (node (node (lf 990895282853224588) (lf 116553870114840) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 860289795624386718) (lf 8634085135074296856634) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 131407143526567) (lf 828753600967917590) (lf 131407143526567) (lf 131407143526567)) (lf 3473755))) (node (node (node (lf 4630585349) (lf 136348770959384) (lf 4630585349) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 8412670146501176623132) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595131529) (lf 1103475376321282056) (lf 128106595131529) (lf 128106595131529)) (node (lf 2040053) (lf 1044928583044513828) (lf 2040053) (lf 2040053))) (node (node (lf 385035) (lf 954863182198259723) (lf 385035) (lf 385035)) (node (lf 8707709974640019669132) (lf 8412535047308448284716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510157841) (lf 127556905771082) (lf 6510157841) (lf 6510157841)) (node (lf 3260687) (lf 8781541988576371720240) (lf 3260687) (lf 3260687))) (node (node (lf 10671546515) (lf 1117015860944044043) (lf 10671546515) (lf 10671546515)) (node (lf 855785096552530070) (lf 1117009263874179124) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 6510338081) (lf 7305586270103599759372) (lf 6510338081) (lf 6510338081)) (lf 3522871)) (node (node (lf 12819095707) (lf 119852807749656) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 1117009263874179136) (lf 15235326147) (lf 15235326147)) (node (lf 136355080093896) (lf 1044946174291296278) (lf 136355080093896) (lf 136355080093896)) (lf 3359079))) (node (node (node (lf 188423) (lf 94560953106443) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 4295393320) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 1103512759985618956) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2105589) (lf 828755801064947750) (lf 2105589) (lf 2105589))) (node (node (lf 1695919) (lf 112155286831115) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 9150485875051465343020) (lf 16040468655) (lf 16040468655)) (node (lf 1531287650685304900) (lf 7453160220494521352200) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3244315) (lf 15570763870) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897477251082) (lf 837755296490422296) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414162721943142426) (lf 1116992771199598646) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007331) (lf 828753600296828940) (lf 15504007331) (lf 15504007331)) (lf 3473729)) (node (node (lf 123705863954589) (lf 981901273039798296) (lf 123705863954589) (lf 123705863954589)) (node (lf 55530505150469) (lf 8265096218100487585864) (lf 55530505150469) (lf 55530505150469)) (node (lf 1071986469458690218) (lf 1044928582373425178) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3482023))) (node (node (node (lf 900799099506311300) (lf 900814488306286603) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129205167055019) (lf 918844280247222312) (lf 129205167055019) (lf 129205167055019)) (node (lf 130305886822541) (lf 1103478676869480486) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105593) (lf 7453340380972290916390) (lf 2105593) (lf 2105593))) (node (node (lf 10805715081) (lf 1035937872303685643) (lf 10805715081) (lf 10805715081)) (node (lf 97318457409680) (lf 918834384642424884) (lf 97318457409680) (lf 97318457409680)) (node (lf 16711852233) (lf 1044923083607244808) (lf 16711852233) (lf 16711852233)) (lf 3162407)) (node (node (lf 18143888236557) (lf 123151745089560) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 9150593966940080570422) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229092) (lf 7453376395475658784780) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195211)) (node (node (lf 12013838499) (lf 900805692213231644) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 9150611991234194735176) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927727) (lf 7305649331493499338784) (lf 7449927727) (lf 7449927727)) (lf 3391869))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 7822194192156302082076) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 9150539935839179931724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911055) (lf 7453232291282698944544) (lf 16040911055) (lf 16040911055))) (node (node (lf 221195) (lf 1026915279751708683) (lf 221195) (lf 221195)) (node (lf 8633913991695749628042) (lf 1117002666804314152) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8707854107422429315212) (lf 1103492970520854566) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3195139) (lf 1044943976341749798) (lf 3195139) (lf 3195139))) (node (node (lf 221203) (lf 1117002668079775816) (lf 221203) (lf 221203)) (node (lf 11879678096) (lf 900822184887795764) (lf 11879678096) (lf 11879678096)) (node (lf 1558297154224275482) (lf 7305658325498614562824) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326247)) (node (node (lf 103914654638235) (lf 94561490010136) (lf 103914654638235) (lf 103914654638235)) (node (lf 34638576148511) (lf 1116994970222854202) (lf 34638576148511) (lf 34638576148511)) (node (lf 61029808136231) (lf 127552744833036) (lf 61029808136231) (lf 61029808136231)) (lf 3178833))) (node (node (node (lf 1204363) (lf 4295163915) (lf 1204363) (lf 1204363)) (node (lf 94569074278532) (lf 1116978477548437532) (lf 94569074278532) (lf 94569074278532)) (node (lf 40136939708425) (lf 9150639022727563657306) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007251) (lf 7453376406470775062560) (lf 2007251) (lf 2007251))) (node (node (lf 112711552868493) (lf 123154631229492) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511141) (lf 1117021358502264872) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302231113) (lf 134703463465030) (lf 5302231113) (lf 5302231113)) (node (lf 3293449) (lf 882806693846089776) (lf 3293449) (lf 3293449))) (node (node (lf 5704687645) (lf 1035947767908483083) (lf 5704687645) (lf 5704687645)) (node (lf 11437512784544503578646) (lf 1035937872303685684) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832804045) (lf 127555697967112) (lf 14832804045) (lf 14832804045)) (lf 3522861)) (node (node (lf 6375612447) (lf 954863182198259736) (lf 6375612447) (lf 6375612447)) (node (lf 1441187619047604256) (lf 954873077803057216) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1044962122311188646) (lf 7305703369191469744150) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3244383))) (node (node (node (lf 565253) (lf 837755296490422283) (lf 565253) (lf 565253)) (node (lf 819750800901554310) (lf 9150593952646429409308) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979639883) (lf 909801899371872264) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798647) (lf 882806693040783396) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302673) (lf 102263641604154) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 918828887084367916) (lf 4228259887) (lf 4228259887)) (node (lf 6107586627) (lf 5903588682303826657288) (lf 6107586627) (lf 6107586627)) (node (lf 3227925) (lf 909831590682116158) (lf 3227925) (lf 3227925))) (node (node (lf 1677910025) (lf 1053968763756265483) (lf 1677910025) (lf 1677910025)) (node (lf 16644513974) (lf 1035951066443415604) (lf 16644513974) (lf 16644513974)) (node (lf 6913040483) (lf 7453178237092054122508) (lf 6913040483) (lf 6913040483)) (lf 3506491)) (node (node (lf 53330676293663) (lf 918844280247222296) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235375299) (lf 1117015860944044096) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098538) (lf 1044923084815204378) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3359083))) (node (node (node (lf 1368199) (lf 109960223064104) (lf 1368199) (lf 1368199)) (node (lf 58827831861283) (lf 123151745187880) (lf 58827831861283) (lf 58827831861283)) (node (lf 1679437) (lf 101165808132128) (lf 1679437) (lf 1679437)) (node (lf 2007261) (lf 7453277330577507614758) (lf 2007261) (lf 2007261))) (node (node (lf 3288473613) (lf 126452897726528) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 9150539918246993887276) (lf 16040452263) (lf 16040452263)) (node (lf 1728663) (lf 7453178234893030866952) (lf 1728663) (lf 1728663)) (node (lf 3473693) (lf 1044946176975650878) (lf 3473693) (lf 3473693))) (node (node (lf 120407060603027) (lf 1008892084880637976) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911211163) (lf 8633977046484216512566) (lf 105015911211163) (lf 105015911211163)) (node (lf 1603345245797105732) (lf 1044928581433901068) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3457347)) (node (node (lf 1008894837821505680) (lf 1026940568519524376) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111747289283) (lf 8265123239698251857992) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906726093) (lf 891813891624452122) (lf 15906726093) (lf 15906726093)) (lf 3539315)))) (node (node (node (node (lf 286739) (lf 100064618266635) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 981870486713958428) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630151028807) (lf 9150593979034708475980) (lf 56630151028807) (lf 56630151028807)) (node (lf 24696963120) (lf 828759099197227040) (lf 24696963120) (lf 24696963120))) (node (node (lf 1269899) (lf 1116987274916986924) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 1117004865827602472) (lf 24741897609229) (lf 24741897609229)) (node (lf 647239) (lf 909820591069544490) (lf 647239) (lf 647239)) (node (lf 3318163) (lf 1071984265803972646) (lf 3318163) (lf 3318163))) (node (node (lf 10403111059) (lf 1117004865827602439) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 112155286831156) (lf 3959873587) (lf 3959873587)) (node (lf 120960977617098) (lf 7305676339897124077576) (lf 120960977617098) (lf 120960977617098)) (lf 3522857)) (node (node (lf 103914654638221) (lf 1008900880973791256) (lf 103914654638221) (lf 103914654638221)) (node (lf 11732412989545260630046) (lf 8412616119798322495546) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 131407277777123) (lf 828750302432985110) (lf 131407277777123) (lf 131407277777123)) (lf 3375445))) (node (node (node (lf 1597587) (lf 116553869885451) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 8265042150715703230492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147973) (lf 9150621013826612281444) (lf 128106595147973) (lf 128106595147973)) (node (lf 1728691) (lf 828753601907441700) (lf 1728691) (lf 1728691))) (node (node (lf 112711552966797) (lf 136347495333895) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577741) (lf 981879282806980652) (lf 130304007577741) (lf 130304007577741)) (node (lf 647241) (lf 909831586185822270) (lf 647241) (lf 647241)) (node (lf 3244301) (lf 127555698294832) (lf 3244301) (lf 3244301))) (node (node (lf 10182981059645553131524) (lf 1026943867054456843) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 105015777091751) (lf 981896874993221684) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034767) (lf 1044943974328483848) (lf 53332690034767) (lf 53332690034767)) (lf 3309873)) (node (node (lf 4228112407) (lf 900822184887795736) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 1117002666804314176) (lf 5033730115) (lf 5033730115)) (node (lf 128108608659657) (lf 127555698081814) (lf 128108608659657) (lf 128108608659657)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 981870486713761803) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 900814488306286632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509478091) (lf 1103473177566429196) (lf 129206509478091) (lf 129206509478091)) (node (lf 206716307161204) (lf 7453340379872779288612) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1433739) (lf 1008908580172857402) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 1026915279751872556) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 1044912088490803208) (lf 14295916691) (lf 14295916691)) (node (lf 3227927) (lf 107764488323140) (lf 3227927) (lf 3227927))) (node (node (lf 1269787) (lf 1117019160754192486) (lf 1269787) (lf 1269787)) (node (lf 2031801) (lf 1117018059967332404) (lf 2031801) (lf 2031801)) (node (lf 6913024067) (lf 7305631306099873546252) (lf 6913024067) (lf 6913024067)) (lf 3244351)) (node (node (lf 53330676293657) (lf 1026930672914726936) (lf 53330676293657) (lf 53330676293657)) (node (lf 46734412128323) (lf 8043699260418551283784) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407546245291) (lf 828753601236353050) (lf 131407546245291) (lf 131407546245291)) (lf 3506539))) (node (node (node (lf 40134926082057) (lf 123154362794024) (lf 40134926082057) (lf 40134926082057)) (node (lf 90068884532267569981440010) (lf 1116994970222805032) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5167947789) (lf 1103473179177041956) (lf 5167947789) (lf 5167947789)) (node (lf 1810621) (lf 882806693175001126) (lf 1810621) (lf 1810621))) (node (node (lf 139273) (lf 136347495432203) (lf 139273) (lf 139273)) (node (lf 4362477615) (lf 8412724198492798189612) (lf 4362477615) (lf 4362477615)) (node (lf 1745097) (lf 6125039683181291503624) (lf 1745097) (lf 1745097)) (node (lf 3211553) (lf 1044946177378304068) (lf 3211553) (lf 3211553))) (node (node (lf 6862900449933387776138) (lf 3489988632) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855787295844155546) (lf 9150503894947532996662) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 128108474425541) (lf 1044931879968833548) (lf 128108474425541) (lf 128108474425541)) (lf 3162439)) (node (node (lf 2617548835) (lf 1053965465221333016) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342661) (lf 9150566955237920948296) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906480301) (lf 7305793443383040573466) (lf 15906480301) (lf 15906480301)) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 85763786211335) (lf 1106053) (lf 1106053)) (node (lf 55528894308389) (lf 9150404801462079504412) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106405347334) (lf 9150566961834990714964) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 974947) (lf 855785095008075808) (lf 974947) (lf 974947))) (node (node (lf 42334217805837) (lf 109960223064116) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068262641749675245580) (lf 1117009263874179112) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989323) (lf 1103486374122078256) (lf 6375989323) (lf 6375989323)) (node (lf 3482023) (lf 1044931881982099498) (lf 3482023) (lf 3482023))) (node (node (lf 14161240211) (lf 1008922871206674443) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 125351036977204) (lf 12282388643) (lf 12282388643)) (node (lf 120410617757850) (lf 7305703361494888349704) (lf 120410617757850) (lf 120410617757850)) (lf 3260715)) (node (node (lf 990895282853224602) (lf 4295393304) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819325087) (lf 9150503897146556252218) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777063) (lf 828752501456273430) (lf 131407277777063) (lf 131407277777063)) (lf 3490133))) (node (node (node (lf 872488965) (lf 123154631229464) (lf 872488965) (lf 872488965)) (node (lf 56628003282983) (lf 9150503880653881835548) (lf 56628003282983) (lf 56628003282983)) (node (lf 128106595147913) (lf 675614718748180488) (lf 128106595147913) (lf 128106595147913)) (node (lf 958565) (lf 6494019616045590200356) (lf 958565) (lf 958565))) (node (node (lf 139275) (lf 900819985864507399) (lf 139275) (lf 139275)) (node (lf 8707709976289488486564) (lf 1116987273641361452) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 794701) (lf 1103512763743715396) (lf 794701) (lf 794701)) (node (lf 3162383) (lf 7453376415266868084784) (lf 3162383) (lf 3162383))) (node (node (lf 84022336846697872777953286) (lf 1053965465221333003) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841239) (lf 981901273039798324) (lf 105015642841239) (lf 105015642841239)) (node (lf 1576312652513787934) (lf 127552476397576) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3473717)) (node (node (lf 10805829783) (lf 1116994970222805016) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 981901273039798336) (lf 13356277955) (lf 13356277955)) (node (lf 136355080093924) (lf 7453376400973216923670) (lf 136355080093924) (lf 136355080093924)) (lf 3457381))) (node (node (node (lf 882795696314450053) (lf 1116978478555529244) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 26940786647049) (lf 1026915279751708712) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416439491) (lf 1103490769752735756) (lf 120410416439491) (lf 120410416439491)) (node (lf 16712016057) (lf 1044943976207532068) (lf 16712016057) (lf 16712016057))) (node (node (lf 1695879) (lf 1116994971498381370) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 7822320301741961707564) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 828744803935240200) (lf 14698569923) (lf 14698569923)) (node (lf 3490073) (lf 127556637884486) (lf 3490073) (lf 3490073))) (node (node (lf 50031738707987) (lf 774704900767711256) (lf 50031738707987) (lf 50031738707987)) (node (lf 1414164371814629418) (lf 918834384642506806) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789603) (lf 7453223273088327909388) (lf 15369789603) (lf 15369789603)) (lf 3375425)) (node (node (lf 87046201075363972919820304) (lf 981896874993221656) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042054213) (lf 8633995070778330677320) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407411765419) (lf 828755800259641370) (lf 131407411765419) (lf 131407411765419)) (lf 3408241))) (node (node (node (lf 79791760605869320014209030) (lf 136347495235595) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 129204227498147) (lf 123151745286184) (lf 129204227498147) (lf 129204227498147)) (node (lf 112713566560397) (lf 909817292534661156) (lf 112713566560397) (lf 112713566560397)) (node (lf 17181819070) (lf 127555698212902) (lf 17181819070) (lf 17181819070))) (node (node (lf 9731940489) (lf 1008916276754251848) (lf 9731940489) (lf 9731940489)) (node (lf 35737416572945) (lf 9150620983040286703660) (lf 35737416572945) (lf 35737416572945)) (node (lf 2040009) (lf 7305631303900850290696) (lf 2040009) (lf 2040009)) (node (lf 3195173) (lf 127556637147206) (lf 3195173) (lf 3195173))) (node (node (lf 8043618172539877081226) (lf 112155286634520) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107357) (lf 9150566945342316298294) (lf 12685107357) (lf 12685107357)) (node (lf 130307766132901) (lf 127555697999884) (lf 130307766132901) (lf 130307766132901)) (lf 3293511)) (node (node (lf 6644097059) (lf 1117021358502264856) (lf 6644097059) (lf 6644097059)) (node (lf 125908377247941) (lf 9150593976835685220424) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449960527) (lf 1044943975536443418) (lf 7449960527) (lf 7449960527)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 2684551179) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 900805692213428252) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503843527) (lf 9150639019429028773972) (lf 15503843527) (lf 15503843527)) (node (lf 811059) (lf 127555698163744) (lf 811059) (lf 811059))) (node (node (lf 81000834017453136398098442) (lf 116553870114827) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390292645) (lf 1053965465221333032) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 127555160940592) (lf 7449862223) (lf 7449862223)) (node (lf 3178761) (lf 7453367404769078444074) (lf 3178761) (lf 3178761))) (node (node (lf 5704687635) (lf 1117009263874179079) (lf 5704687635) (lf 5704687635)) (node (lf 837769598262853778) (lf 954873077803057204) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14832853149) (lf 882806691161735176) (lf 14832853149) (lf 14832853149)) (lf 3391789)) (node (node (lf 1302559) (lf 119852807651352) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 9150593969139103825978) (lf 35738356162593) (lf 35738356162593)) (node (lf 127008828350631) (lf 7305658333195195957270) (lf 127008828350631) (lf 127008828350631)) (lf 3490139))) (node (node (node (lf 106501) (lf 774704900767711243) (lf 106501) (lf 106501)) (node (lf 88859811120682653817520134) (lf 9150539909450900865052) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012041) (lf 1103478674856214536) (lf 15638012041) (lf 15638012041)) (node (lf 2007269) (lf 828759099465662500) (lf 2007269) (lf 2007269))) (node (node (lf 385055) (lf 1008906381149601846) (lf 385055) (lf 385055)) (node (lf 8707709976289488437388) (lf 8633895976193365557292) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396644405983100600336) (lf 134705745313866) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 3293455) (lf 909823888060923952) (lf 3293455) (lf 3293455))) (node (node (lf 12282159251) (lf 1117015862219309152) (lf 12282159251) (lf 12282159251)) (node (lf 828762948696850582) (lf 1008926169741606964) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101304993) (lf 7453160222693544607756) (lf 15101304993) (lf 15101304993)) (lf 3359035)) (node (node (lf 12819095703) (lf 123151745286168) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 1008926169741606976) (lf 13624729795) (lf 13624729795)) (node (lf 136355080077512) (lf 6272613645666841002010) (lf 136355080077512) (lf 136355080077512)) (lf 3408231))) (node (node (node (lf 319495) (lf 9060122664) (lf 319495) (lf 319495)) (node (lf 32438747504683) (lf 109955995041832) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634004080183119200394) (lf 1103478675795738646) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2105581) (lf 7305676356389798494246) (lf 2105581) (lf 2105581))) (node (node (lf 7600842271574581133446) (lf 116553870213131) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 8265060173910305767468) (lf 11745452199) (lf 11745452199)) (node (lf 121510330785989) (lf 1044917586049024008) (lf 121510330785989) (lf 121510330785989)) (node (lf 3277083) (lf 130857454469230) (lf 3277083) (lf 3277083))) (node (node (lf 87421711769747) (lf 85766202163224) (lf 87421711769747) (lf 87421711769747)) (node (lf 105016045559979) (lf 7527172402059630149686) (lf 105016045559979) (lf 105016045559979)) (node (lf 15772442819) (lf 7305658327697637818380) (lf 15772442819) (lf 15772442819)) (lf 3506497)) (node (node (lf 123705863938193) (lf 1008922871206674456) (lf 123705863938193) (lf 123705863938193)) (node (lf 97926090784102505085681668) (lf 8412670170690432434248) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071986469458493610) (lf 7305703371390492999706) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3539313))) (node (node (node (lf 109960357789828) (lf 918828887084204043) (lf 109960357789828) (lf 109960357789828)) (node (lf 129205167022243) (lf 954873077803057192) (lf 129205167022243) (lf 129205167022243)) (node (lf 1062970472097464516) (lf 134702523793446) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2105569) (lf 7305793449980110340134) (lf 2105569) (lf 2105569))) (node (node (lf 11879456905) (lf 1053952271081603083) (lf 11879456905) (lf 11879456905)) (node (lf 11879694508) (lf 1008906378532012084) (lf 11879694508) (lf 11879694508)) (node (lf 136354475966664) (lf 828752500516749320) (lf 136354475966664) (lf 136354475966664)) (lf 3211559)) (node (node (lf 1946378253) (lf 125351036780568) (lf 1946378253) (lf 1946378253)) (node (lf 35738356244535) (lf 8634103147273783115830) (lf 35738356244535) (lf 35738356244535)) (node (lf 9003056068993060733092) (lf 1044943974596919308) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3244363)) (node (node (lf 15235063971) (lf 954848888546983964) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167502018) (lf 8634112164368642523208) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030076833839) (lf 7453223284083444187168) (lf 61030076833839) (lf 61030076833839)) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 9150359765465805717532) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167501956) (lf 9150566957436944203852) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16040911023) (lf 1044926383752790048) (lf 16040911023) (lf 16040911023))) (node (node (lf 352267) (lf 1035922479140667403) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 954875276826345512) (lf 1417261) (lf 1417261)) (node (lf 1062970472097415308) (lf 134705745018918) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 3227907) (lf 909818390502785062) (lf 3227907) (lf 3227907))) (node (node (lf 417811) (lf 1026932871938015243) (lf 417811) (lf 417811)) (node (lf 1466419) (lf 1008908577555300404) (lf 1466419) (lf 1466419)) (node (lf 1558295504352788506) (lf 7453232278088559411208) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3408169)) (node (node (lf 121506840682651) (lf 94562295316504) (lf 121506840682651) (lf 121506840682651)) (node (lf 96111964126363120197550110) (lf 7527172404258653405242) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 65427854647335) (lf 6272586621870053474326) (lf 65427854647335) (lf 65427854647335)) (lf 3211601))) (node (node (node (lf 1335435) (lf 109960223064088) (lf 1335435) (lf 1335435)) (node (lf 125355869642914) (lf 7527172387765978988572) (lf 125355869642914) (lf 125355869642914)) (node (lf 4899528713) (lf 9150612004428334268512) (lf 4899528713) (lf 4899528713)) (node (lf 2007219) (lf 1044943975939096608) (lf 2007219) (lf 2007219))) (node (node (lf 95118293049477) (lf 125351036878859) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 900814488306352172) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510207053) (lf 111063023394890) (lf 6510207053) (lf 6510207053)) (node (lf 3326217) (lf 891813893100847152) (lf 3326217) (lf 3326217))) (node (node (lf 5704687621) (lf 1053962166686400523) (lf 5704687621) (lf 5704687621)) (node (lf 105015777091763) (lf 1053952271081603124) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832803997) (lf 7453340364479616499720) (lf 14832803997) (lf 14832803997)) (lf 3178801)) (node (node (lf 2080595991) (lf 1008906378532012056) (lf 2080595991) (lf 2080595991)) (node (lf 175926222913568) (lf 1008916274136809536) (lf 175926222913568) (lf 175926222913568)) (node (lf 1071984270166769830) (lf 7453277321781414592534) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3277151))) (node (node (node (lf 4630814725) (lf 85766202163211) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 9150611967044938924060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 1103492968507588616) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2039929) (lf 891813892295540772) (lf 2039929) (lf 2039929))) (node (node (lf 1433745) (lf 102258876825611) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 954857684640202796) (lf 7449485359) (lf 7449485359)) (node (lf 1745107) (lf 828739306377019400) (lf 1745107) (lf 1745107)) (node (lf 3277077) (lf 127556101013566) (lf 3277077) (lf 3277077))) (node (node (lf 18143619768329) (lf 1053968765970890854) (lf 18143619768329) (lf 18143619768329)) (node (lf 16644513974) (lf 1053965465221333044) (lf 16644513974) (lf 16644513974)) (node (lf 7181475939) (lf 1044919785340747788) (lf 7181475939) (lf 7181475939)) (lf 3522875)) (node (node (lf 35736342732825) (lf 954873077803057176) (lf 35736342732825) (lf 35736342732825)) (node (lf 8338874188302428700867) (lf 1117019159478976576) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545428901930) (lf 828752501724708890) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3391851))) (node (node (node (lf 1630343) (lf 112155286634507) (lf 1630343) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 136347495333928) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5167996997) (lf 134702523744288) (lf 5167996997) (lf 5167996997)) (node (lf 2007229) (lf 1044931881713664038) (lf 2007229) (lf 2007229))) (node (node (lf 139277) (lf 126450682822667) (lf 139277) (lf 139277)) (node (lf 16040583343) (lf 8265123224305089069100) (lf 16040583343) (lf 16040583343)) (node (lf 1630359) (lf 693629115714191368) (lf 1630359) (lf 1630359)) (node (lf 3490077) (lf 8781560010671462629438) (lf 3490077) (lf 3490077))) (node (node (lf 120409073885339) (lf 1026906483658555416) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816351084699) (lf 9150485880549023481910) (lf 102816351084699) (lf 102816351084699)) (node (lf 1603345245797105700) (lf 828759097855049740) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3178821)) (node (node (lf 123156108132496) (lf 1053962166686400536) (lf 123156108132496) (lf 123156108132496)) (node (lf 125907840311491) (lf 8412697192288196706376) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906726061) (lf 909828290133966874) (lf 15906726061) (lf 15906726061)) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 112159246352395) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 1008892084880834588) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630151012419) (lf 9150621000632472748108) (lf 56630151012419) (lf 56630151012419)) (node (lf 958563) (lf 7305703374689027883040) (lf 958563) (lf 958563))) (node (node (lf 1400971) (lf 9060220980) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 981901273039798312) (lf 26941055082509) (lf 26941055082509)) (node (lf 778319) (lf 134705745051690) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 828759099868315690) (lf 3350935) (lf 3350935))) (node (node (lf 12013723795) (lf 1117004865827602443) (lf 12013723795) (lf 12013723795)) (node (lf 3691405347) (lf 116553870213172) (lf 3691405347) (lf 3691405347)) (node (lf 120960977617050) (lf 7453250292487068925960) (lf 120960977617050) (lf 120960977617050)) (lf 3162411)) (node (node (lf 121506840682637) (lf 1026915279751708696) (lf 121506840682637) (lf 121506840682637)) (node (lf 105015911309487) (lf 8486403096093294919738) (lf 105015911309487) (lf 105015911309487)) (node (lf 128108608643271) (lf 7305631311597431685142) (lf 128108608643271) (lf 128108608643271)) (lf 3391829))) (node (node (node (lf 1597603) (lf 119852807421963) (lf 1597603) (lf 1597603)) (node (lf 125355869642884) (lf 8412616103305648078876) (lf 125355869642884) (lf 125355869642884)) (node (lf 110514274869385) (lf 9150639028225121796196) (lf 110514274869385) (lf 110514274869385)) (node (lf 134155586912434) (lf 7305658340891777351716) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 6346382602072256233604) (lf 136347495333899) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 1008900880973856812) (lf 103915460010125) (lf 103915460010125)) (node (lf 794703) (lf 1103492972131467326) (lf 794703) (lf 794703)) (node (lf 3260685) (lf 7305766433879904206896) (lf 3260685) (lf 3260685))) (node (node (lf 1237015) (lf 1035951068658057312) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 1008918473160097844) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690034719) (lf 909801897828368392) (lf 53332690034719) (lf 53332690034719)) (lf 3375413)) (node (node (lf 6375596055) (lf 954865381221548056) (lf 6375596055) (lf 6375596055)) (node (lf 5570601027) (lf 1008918473160097856) (lf 5570601027) (lf 5570601027)) (node (lf 136904835915977) (lf 7453340372176197894166) (lf 136904835915977) (lf 136904835915977)) (lf 3375461))) (node (node (node (lf 11074117765) (lf 1008892087498440732) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 954857684640038952) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410282221763) (lf 765688910319009804) (lf 120410282221763) (lf 120410282221763)) (node (lf 25233924212) (lf 7453367401470543560740) (lf 25233924212) (lf 25233924212))) (node (node (lf 1695883) (lf 1026922976333217803) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 1053936877918748716) (lf 4228243495) (lf 4228243495)) (node (lf 1794259) (lf 6051207670890045292552) (lf 1794259) (lf 1794259)) (node (lf 3277079) (lf 127556503666756) (lf 3277079) (lf 3277079))) (node (node (lf 32437673631771) (lf 1117021358502264843) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 1117019159478976564) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 7453205258689818394636) (lf 15504023779) (lf 15504023779)) (lf 3277119)) (node (node (lf 53330676293649) (lf 1035937872303685656) (lf 53330676293649) (lf 53330676293649)) (node (lf 55530505150531) (lf 8265060189303468556360) (lf 55530505150531) (lf 55530505150531)) (node (lf 130307900137643) (lf 7305658335394219212826) (lf 130307900137643) (lf 130307900137643)) (lf 3539307))) (node (node (node (lf 79790579942186610048679940) (lf 126450682626059) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102816082665643) (lf 112155286831144) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495237412451287052) (lf 1103478676735262756) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1153055660864929980) (lf 891813892429758502) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 3288604689) (lf 136348770959424) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605737) (lf 8634085127377715462188) (lf 35737416605737) (lf 35737416605737)) (node (lf 2040021) (lf 6493974564656153624584) (lf 2040021) (lf 2040021)) (node (lf 3244321) (lf 127556502929476) (lf 3244321) (lf 3244321))) (node (node (lf 8043492070650799079562) (lf 102258474024984) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 846779546229620890) (lf 8265096208204882935862) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 128108474425509) (lf 882806691430170636) (lf 128108474425509) (lf 128108474425509)) (lf 3211591)) (node (node (lf 2885984291) (lf 1117015860944044056) (lf 2885984291) (lf 2885984291)) (node (lf 125908377215173) (lf 8412724213885960978504) (lf 125908377215173) (lf 125908377215173)) (node (lf 1067481769849749676) (lf 7453367395972985421850) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3473785)))) (node (node (node (node (lf 1138821) (lf 85770966892568) (lf 1138821) (lf 1138821)) (node (lf 29140078338053) (lf 7379535384781250838556) (lf 29140078338053) (lf 29140078338053)) (node (lf 13490512067) (lf 8412724220483030745172) (lf 13490512067) (lf 13490512067)) (node (lf 974931) (lf 882806692772347936) (lf 974931) (lf 974931))) (node (node (lf 80999653353768227677749252) (lf 109955995041803) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510458380) (lf 1008926169741606952) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731147) (lf 1103489672657010736) (lf 7449731147) (lf 7449731147)) (node (lf 3514795) (lf 909828291207708714) (lf 3514795) (lf 3514795))) (node (node (lf 945853788618670227) (lf 1026937269984591883) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12282388627) (lf 128649974513716) (lf 12282388627) (lf 12282388627)) (node (lf 15101305051) (lf 7453277314084833198088) (lf 15101305051) (lf 15101305051)) (lf 3309867)) (node (node (lf 8117414157133615939724) (lf 109955995041816) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819292335) (lf 9150539925943575281722) (lf 12819292335) (lf 12819292335)) (node (lf 128108608413863) (lf 7305649325995941199894) (lf 128108608413863) (lf 128108608413863)) (lf 3359067))) (node (node (node (lf 73733) (lf 128649974185995) (lf 73733) (lf 73733)) (node (lf 56628540153895) (lf 8043735265026314502172) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638012101) (lf 1103472077786349576) (lf 15638012101) (lf 15638012101)) (node (lf 958549) (lf 828755800930730020) (lf 958549) (lf 958549))) (node (node (lf 253969) (lf 900819990092513334) (lf 253969) (lf 253969)) (node (lf 8707655931444491223180) (lf 7379517379178834346028) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 630801) (lf 134705745281094) (lf 630801) (lf 630801)) (node (lf 3211535) (lf 891809489551409200) (lf 3211535) (lf 3211535))) (node (node (lf 10256524826167014998022) (lf 1117015860944044039) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015642742935) (lf 1008922871206674484) (lf 105015642742935) (lf 105015642742935)) (node (lf 1576312102422429726) (lf 1071984263790706696) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3522869)) (node (node (lf 12819112095) (lf 109955995140120) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 1008922871206674496) (lf 13624713411) (lf 13624713411)) (node (lf 128108541542600) (lf 1044943975268007958) (lf 128108541542600) (lf 128108541542600)) (lf 3506533))) (node (node (node (lf 1105927) (lf 1116978477548142603) (lf 1105927) (lf 1105927)) (node (lf 1333091880732508196) (lf 1035922479140667432) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 129207314800843) (lf 909804098395127820) (lf 129207314800843) (lf 129207314800843)) (node (lf 1153058410180968632) (lf 1044946175230820388) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1433759) (lf 109960223064128) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 8412616112101741101100) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 7231799291609604079624) (lf 14698569875) (lf 14698569875)) (node (lf 3162395) (lf 111063023206474) (lf 3162395) (lf 3162395))) (node (node (lf 85231410240267290920763402) (lf 85765396856856) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629402) (lf 1008906378532094006) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15772475619) (lf 1044925282898968588) (lf 15772475619) (lf 15772475619)) (lf 3408193)) (node (node (lf 87046201075363972919787536) (lf 1008918473160097816) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55531042086981) (lf 9150503904843137646664) (lf 55531042086981) (lf 55531042086981)) (node (lf 129207851638955) (lf 7453250302382673575962) (lf 129207851638955) (lf 129207851638955)) (lf 3441009))) (node (node (node (lf 79174032212100) (lf 94561490010123) (lf 79174032212100) (lf 79174032212100)) (node (lf 129205167038635) (lf 128649974513704) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886871693) (lf 134705745002532) (lf 130305886871693) (lf 130305886871693)) (node (lf 2097342) (lf 1071957877524906022) (lf 2097342) (lf 2097342))) (node (node (lf 10805715085) (lf 1026930672914726923) (lf 10805715085) (lf 10805715085)) (node (lf 4362477609) (lf 9150638997438796218412) (lf 4362477609) (lf 4362477609)) (node (lf 15101239497) (lf 7453205256490795139080) (lf 15101239497) (lf 15101239497)) (lf 3227941)) (node (node (lf 1286173) (lf 116553870016536) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 8412724203990356328502) (lf 12684992669) (lf 12684992669)) (node (lf 128108474179749) (lf 7453340366678639755276) (lf 128108474179749) (lf 128108474179749)) (lf 3342663)) (node (node (lf 11208532131) (lf 85765396955164) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 8486529204579442917448) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449960495) (lf 909811793433018394) (lf 7449960495) (lf 7449960495)) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 94560952975371) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 954848888547180572) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 9150593986731289870426) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 679987) (lf 7305766425083811184672) (lf 679987) (lf 679987))) (node (node (lf 81000834017453136196747268) (lf 119852807651339) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318390292621) (lf 1117015860944044072) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 134705745100848) (lf 13893198023) (lf 13893198023)) (node (lf 3211529) (lf 7453376411968333201450) (lf 3211529) (lf 3211529))) (node (node (lf 3557007385) (lf 1117009263874179083) (lf 3557007385) (lf 3557007385)) (node (lf 1387172460461703204) (lf 981894675969933364) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101305045) (lf 891813890416492552) (lf 15101305045) (lf 15101305045)) (lf 3440941)) (node (node (lf 2214846491) (lf 123151745187864) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028272) (lf 9150620990736868098106) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143297191) (lf 7453232285785140805654) (lf 131407143297191) (lf 131407143297191)) (lf 3539291))) (node (node (node (lf 2483134469) (lf 774704907143184412) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952419553286) (lf 8265123215508996046876) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1044945627757707400) (lf 134702523547656) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2007253) (lf 7305703376888051138596) (lf 2007253) (lf 2007253))) (node (node (lf 81605370723245044590002182) (lf 1035927976698888203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 9150404810258172526636) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1103512764146368586) (lf 1728595) (lf 1728595)) (node (lf 3326223) (lf 1044946176036126768) (lf 3326223) (lf 3326223))) (node (node (lf 12282224791) (lf 1035953265466703883) (lf 12282224791) (lf 12282224791)) (node (lf 855785096552431766) (lf 1035947767908483124) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 17248821409) (lf 6272586616372495335436) (lf 17248821409) (lf 17248821409)) (lf 3391803)) (node (node (lf 855771900802187414) (lf 125351036977176) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14161600707) (lf 1117012562409111616) (lf 14161600707) (lf 14161600707)) (node (lf 1925227) (lf 828750302701420570) (lf 1925227) (lf 1925227)) (lf 3424615))) (node (node (node (lf 581639) (lf 3489988619) (lf 581639) (lf 581639)) (node (lf 58826892337187) (lf 112155286732840) (lf 58826892337187) (lf 58826892337187)) (node (lf 8634058124478226456714) (lf 1103492969447112726) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2105565) (lf 7453250308979743342630) (lf 2105565) (lf 2105565))) (node (node (lf 1187857) (lf 123154362794048) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 9150503889449974857772) (lf 12819226795) (lf 12819226795)) (node (lf 14832804037) (lf 6272586614173472079880) (lf 14832804037) (lf 14832804037)) (node (lf 3293467) (lf 7453367415764194721854) (lf 3293467) (lf 3293467))) (node (node (lf 102815008792731) (lf 900805692213133336) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559963) (lf 7822320307239519846454) (lf 105016045559963) (lf 105016045559963)) (node (lf 15772442787) (lf 7453232280287582666764) (lf 15772442787) (lf 15772442787)) (lf 3522881)) (node (node (lf 88521290514576) (lf 1026937269984591896) (lf 88521290514576) (lf 88521290514576)) (node (lf 97926681079912863791333380) (lf 8486457146985404858440) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1062978719843958954) (lf 7453277323980437848090) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3359091))) (node (node (node (lf 109960827576454) (lf 954857684640038923) (lf 109960827576454) (lf 109960827576454)) (node (lf 6862972516324592599178) (lf 1008916274136809512) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 990904631520952460) (lf 1103489671985922086) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17249018081) (lf 7453367402570055188518) (lf 17249018081) (lf 17249018081))) (node (node (lf 11879587985) (lf 1117002666804314119) (lf 11879587985) (lf 11879587985)) (node (lf 97318457409680) (lf 1026920777309929524) (lf 97318457409680) (lf 97318457409680)) (node (lf 1794139) (lf 7453223270889304653832) (lf 1794139) (lf 1794139)) (lf 3227943)) (node (node (lf 2214830093) (lf 126450682626072) (lf 2214830093) (lf 2214830093)) (node (lf 35738356244527) (lf 9150611981338590085174) (lf 35738356244527) (lf 35738356244527)) (node (lf 9003074083391570215076) (lf 909804096851623948) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375437)) (node (node (lf 11476983971) (lf 1008892084880736284) (lf 11476983971) (lf 11476983971)) (node (lf 7822338331541218279556) (lf 9150620998433449492552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040943847) (lf 1044925284241145888) (lf 16040943847) (lf 16040943847)) (lf 3441021))))) (node (node (node (node (node (lf 548869) (lf 9059893259) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 85766202359836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 43435608825923) (lf 8486511192379956658252) (lf 43435608825923) (lf 43435608825923)) (node (lf 1076488969238724782) (lf 7305676353091263610912) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 614411) (lf 1053936877918584843) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 1008918473160097832) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 1103512761730449446) (lf 1695823) (lf 1695823)) (node (lf 3252619) (lf 1044946175365038118) (lf 3252619) (lf 3252619))) (node (node (lf 1812127763) (lf 1035940071326973963) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 1116994970222805044) (lf 3691421747) (lf 3691421747)) (node (lf 121510733439131) (lf 1044926382142177288) (lf 121510733439131) (lf 121510733439131)) (lf 3424553)) (node (node (lf 103914386186381) (lf 900814488306286616) (lf 103914386186381) (lf 103914386186381)) (node (lf 11732417495893935505438) (lf 7822320309438543102010) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 13208400242012121219142) (lf 7305604289999667413014) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3244369))) (node (node (node (lf 1597579) (lf 109960491499544) (lf 1597579) (lf 1597579)) (node (lf 1026915284114751620) (lf 7822320292945868685340) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899512329) (lf 9150621011627589025888) (lf 4899512329) (lf 4899512329)) (node (lf 1859795) (lf 909815091967901728) (lf 1859795) (lf 1859795))) (node (node (lf 112710479093893) (lf 126450682724363) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577765) (lf 918828887084269612) (lf 130304007577765) (lf 130304007577765)) (node (lf 647245) (lf 134703731900490) (lf 647245) (lf 647245)) (node (lf 3178765) (lf 909828291610361904) (lf 3178765) (lf 3178765))) (node (node (lf 10182836931263069306884) (lf 1117012562409111563) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 101717107957927) (lf 1117002666804314164) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832738461) (lf 1044942874816839688) (lf 14832738461) (lf 14832738461)) (lf 3211569)) (node (node (lf 4228112411) (lf 1026920777309929496) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 1026930672914726976) (lf 1597507) (lf 1597507)) (node (lf 1071983720075411622) (lf 891813891356016662) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 954848891969896476) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 9150620974244193681436) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 134705744773128) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 206716307161204) (lf 909828290805055524) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695889) (lf 954865381221548043) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 981879282807078956) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 7305541231908302716936) (lf 14698586323) (lf 14698586323)) (node (lf 3162391) (lf 891820490707484740) (lf 3162391) (lf 3162391))) (node (node (lf 2214797321) (lf 1117019159478976519) (lf 2214797321) (lf 2214797321)) (node (lf 16644513974) (lf 1117015860944044084) (lf 16644513974) (lf 16644513974)) (node (lf 6778806339) (lf 6272613637970259607564) (lf 6778806339) (lf 6778806339)) (lf 3162431)) (node (node (lf 53328528777241) (lf 981894675969933336) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613893) (lf 1117021358502264896) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 7453223280784909303834) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3441003))) (node (node (node (lf 1122313) (lf 116557292929064) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 1116992771199516712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167996941) (lf 891800695001890848) (lf 5167996941) (lf 5167996941)) (node (lf 1941725) (lf 8781442903887011250214) (lf 1941725) (lf 1941725))) (node (node (lf 2214731785) (lf 128649974513675) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 8412697176895033917484) (lf 1450033) (lf 1450033)) (node (lf 14094483606) (lf 1044919785072312328) (lf 14094483606) (lf 14094483606)) (node (lf 3522845) (lf 891820484667686980) (lf 3522845) (lf 3522845))) (node (node (lf 120407194820755) (lf 1116978477548142616) (lf 120407194820755) (lf 120407194820755)) (node (lf 855787295844221098) (lf 7822338321638029361206) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 13134604253569890156580) (lf 7305703363693911605260) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3195205)) (node (node (lf 123156108116112) (lf 1117012562409111576) (lf 123156108116112) (lf 123156108116112)) (node (lf 125908377182403) (lf 8486484168583169130568) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676941) (lf 127555698114586) (lf 15906676941) (lf 15906676941)) (lf 3408249)))) (node (node (node (node (lf 548899) (lf 123154362793995) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 1026906483658752028) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027628456416746422278) (lf 9150639015030982262860) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 958547) (lf 7453277327278972731424) (lf 958547) (lf 958547))) (node (node (lf 1663115) (lf 4295393291) (lf 1663115) (lf 1663115)) (node (lf 11068262641749675245580) (lf 1008922871206674472) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 909391) (lf 101166881873968) (lf 909391) (lf 909391)) (node (lf 3416479) (lf 7305703380186586021930) (lf 3416479) (lf 3416479))) (node (node (lf 14161207443) (lf 1117004867103031372) (lf 14161207443) (lf 14161207443)) (node (lf 3691405331) (lf 119852807749684) (lf 3691405331) (lf 3691405331)) (node (lf 120960977551514) (lf 1044928581165465608) (lf 120960977551514) (lf 120960977551514)) (lf 3195179)) (node (node (lf 846764701413228684) (lf 1053936877918584856) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819325111) (lf 8633977048683239768122) (lf 12819325111) (lf 12819325111)) (node (lf 128108608643239) (lf 7453205264187376533526) (lf 128108608643239) (lf 128108608643239)) (lf 3424597))) (node (node (node (lf 7158066364012550996100) (lf 123154362794008) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 8486403079600620503068) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 9150639029324633423974) (lf 15638012103) (lf 15638012103)) (node (lf 2007157) (lf 7453232293481722200100) (lf 2007157) (lf 2007157))) (node (node (lf 7526974222789667537028) (lf 136348770959412) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 1026915279751774252) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510190665) (lf 1103490773510832196) (lf 6510190665) (lf 6510190665)) (node (lf 3293453) (lf 7453340386469849055280) (lf 3293453) (lf 3293453))) (node (node (lf 30238247673875) (lf 1035951066443415563) (lf 30238247673875) (lf 30238247673875)) (node (lf 101717107859607) (lf 1053954470104891444) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913153249393756454942) (lf 1044946173351772168) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391797)) (node (node (lf 6375858207) (lf 1008908577555300376) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 1035940071326974016) (lf 5033746499) (lf 5033746499)) (node (lf 136904835899593) (lf 7305793441184017317910) (lf 136904835899593) (lf 136904835899593)) (lf 3391845))) (node (node (node (lf 13221601413) (lf 1008892084880637963) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 981879282806915112) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206375243971) (lf 1103478675124649996) (lf 129206375243971) (lf 129206375243971)) (node (lf 17249018089) (lf 1044942876695887908) (lf 17249018089) (lf 17249018089))) (node (node (lf 1302663) (lf 1035930175722176523) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 1116987273641459756) (lf 7449468967) (lf 7449468967)) (node (lf 1728707) (lf 6124994647185017716744) (lf 1728707) (lf 1728707)) (node (lf 3293463) (lf 909835988728627270) (lf 3293463) (lf 3293463))) (node (node (lf 50031738724379) (lf 1117021359777448042) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 1117021358502264884) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772459235) (lf 828752500785184780) (lf 15772459235) (lf 15772459235)) (lf 3309887)) (node (node (lf 87045020344130017658339344) (lf 1053952271081603096) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 46734412161093) (lf 8412634141893413404744) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407411962059) (lf 7453232287984164061210) (lf 131407411962059) (lf 131407411962059)) (lf 3285391))) (node (node (node (lf 79791760533807327459983364) (lf 126453166161960) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129204361732267) (lf 116553870213160) (lf 129204361732267) (lf 129204361732267)) (node (lf 121509793849541) (lf 134702523777060) (lf 121509793849541) (lf 121509793849541)) (node (lf 17248936127) (lf 909828290939273254) (lf 17248936127) (lf 17248936127))) (node (node (lf 270353) (lf 954873077803057159) (lf 270353) (lf 270353)) (node (lf 3288703017) (lf 9150593961442522431532) (lf 3288703017) (lf 3288703017)) (node (lf 1843401) (lf 828750301493461000) (lf 1843401) (lf 1843401)) (node (lf 3277089) (lf 1044946177512521798) (lf 3277089) (lf 3277089))) (node (node (lf 8043618172539944263818) (lf 4295295000) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 855786745484361882) (lf 9150539923744552026166) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 125909316706469) (lf 891813890684928012) (lf 125909316706469) (lf 125909316706469)) (lf 3227975)) (node (node (lf 2886000675) (lf 1117018059967332376) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853765) (lf 8486511190180933402696) (lf 117111478853765) (lf 117111478853765)) (node (lf 1957999) (lf 1044942876024799258) (lf 1957999) (lf 1957999)) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 85763786211339) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 7822257242551085383708) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503794375) (lf 9150593983432754987092) (lf 15503794375) (lf 15503794375)) (node (lf 974899) (lf 891813892027105312) (lf 974899) (lf 974899))) (node (node (lf 81000833945388945089052676) (lf 112155286732811) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351104630041640972) (lf 1117012562409111592) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 1103490772168654896) (lf 6375989319) (lf 6375989319)) (node (lf 3547567) (lf 127555698245674) (lf 3547567) (lf 3547567))) (node (node (lf 1946361875) (lf 1035944469373550603) (lf 1946361875) (lf 1946361875)) (node (lf 12550824099) (lf 136347495432244) (lf 12550824099) (lf 12550824099)) (node (lf 14832853205) (lf 1044931879700398088) (lf 14832853205) (lf 14832853205)) (lf 3326251)) (node (node (lf 990895282651873420) (lf 112155286732824) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292319) (lf 9150566947541339553850) (lf 12819292319) (lf 12819292319)) (node (lf 131407143526599) (lf 7453223278585886048278) (lf 131407143526599) (lf 131407143526599)) (lf 3440987))) (node (node (node (lf 2483101701) (lf 136348502523928) (lf 2483101701) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 8265096193911231774748) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490495625) (lf 1103473177297993736) (lf 13490495625) (lf 13490495625)) (node (lf 958517) (lf 7453250307880231714852) (lf 958517) (lf 958517))) (node (node (lf 385041) (lf 900819985864507403) (lf 385041) (lf 385041)) (node (lf 8707709976289488486540) (lf 8264961094718503436332) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 794697) (lf 1103512763877933126) (lf 794697) (lf 794697)) (node (lf 3244303) (lf 1044943977012838448) (lf 3244303) (lf 3244303))) (node (node (lf 10256632915856606773254) (lf 1117015861950873696) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855785096552530086) (lf 1026937269984591924) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1843297) (lf 6272568601973985820684) (lf 1843297) (lf 1843297)) (lf 3424567)) (node (node (lf 10671579287) (lf 116553870213144) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 1026937269984591936) (lf 14161584323) (lf 14161584323)) (node (lf 1117020816129425608) (lf 909809594409762838) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539301))) (node (node (node (lf 73735) (lf 1116978478823964700) (lf 73735) (lf 73735)) (node (lf 1333091880732491784) (lf 1116987273641295912) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 129207314768067) (lf 134705744805900) (lf 129207314768067) (lf 129207314768067)) (node (lf 3113076) (lf 1071984265669754916) (lf 3113076) (lf 3113076))) (node (node (lf 1695903) (lf 109955995140107) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 8486403088396713525292) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 7305586267904576503816) (lf 1744981) (lf 1744981)) (node (lf 3195163) (lf 127556906319946) (lf 3195163) (lf 3195163))) (node (node (lf 85232590831888008332066826) (lf 819740897712504856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814563866) (lf 1026920777310011446) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504007363) (lf 6272640659568023879692) (lf 15504007363) (lf 15504007363)) (lf 3440961)) (node (node (lf 87046201075363972785569808) (lf 1117004865827602456) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 46734412128261) (lf 8043735289215570313288) (lf 46734412128261) (lf 46734412128261)) (node (lf 1071986469458690250) (lf 765696605356900378) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3457393))) (node (node (node (lf 900799099506311300) (lf 94562295316491) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816082649251) (lf 136347495432232) (lf 102816082649251) (lf 102816082649251)) (node (lf 121509793800333) (lf 1103512761596231716) (lf 121509793800333) (lf 121509793800333)) (node (lf 1949886) (lf 7305766428382346068006) (lf 1949886) (lf 1949886))) (node (node (lf 11879456909) (lf 1026930675532202056) (lf 11879456909) (lf 11879456909)) (node (lf 91880723694654925561987088) (lf 900819985864507444) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16711950549) (lf 720650713478463496) (lf 16711950549) (lf 16711950549)) (lf 3309861)) (node (node (lf 2214830107) (lf 119852807553048) (lf 2214830107) (lf 2214830107)) (node (lf 103916332482716) (lf 8634085132875273601078) (lf 103916332482716) (lf 103916332482716)) (node (lf 9003074085041039229124) (lf 7453367388276404027404) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162443)) (node (node (lf 11476967587) (lf 85766202261532) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 8634103157169387765832) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449927759) (lf 1044946174559731738) (lf 7449927759) (lf 7449927759)) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 9060122648) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 1008892084880932892) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 9150612001129799385178) (lf 1646665) (lf 1646665)) (node (lf 13651122103079349665842) (lf 7453340377673756033056) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 95118293082253) (lf 123154362794036) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 1117018059967332392) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 1103512762401538096) (lf 16040714443) (lf 16040714443)) (node (lf 3227913) (lf 909820589526040618) (lf 3227913) (lf 3227913))) (node (node (lf 5704491033) (lf 1008926169741606923) (lf 5704491033) (lf 5704491033)) (node (lf 1499191) (lf 1008916274136809524) (lf 1499191) (lf 1499191)) (node (lf 15101305037) (lf 909828288926007304) (lf 15101305037) (lf 15101305037)) (lf 3457325)) (node (node (lf 2214846487) (lf 125351036878872) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028256) (lf 9150639005135377612858) (lf 175926223028256) (lf 175926223028256)) (node (lf 1071984270166999238) (lf 7305676347593705472022) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3162463))) (node (node (node (lf 4630618117) (lf 85770967089180) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 9150566931048665137180) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1103489669972656136) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 7453277329477995986980) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 1116992771199516679) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 9150422824656682041388) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 16443572318) (lf 6107603027) (lf 6107603027)) (node (lf 3178773) (lf 1071984266475061296) (lf 3178773) (lf 3178773))) (node (node (lf 819742003734659206) (lf 1053967664244621323) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855784546461073558) (lf 1117012562409111604) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 140752589652128) (lf 828747003226963980) (lf 140752589652128) (lf 140752589652128)) (lf 3440955)) (node (node (lf 1318945) (lf 128649974513688) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 1026943867054456896) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 7305631313796454940698) (lf 61030076604459) (lf 61030076604459)) (lf 3457383))) (node (node (node (lf 1122439) (lf 9060220968) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 116553870114856) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058123378647646346) (lf 909811794976522266) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2105533) (lf 828759099599880230) (lf 2105533) (lf 2105533))) (node (node (lf 1140957193) (lf 123151745286155) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 8043735273822407524396) (lf 16040452267) (lf 16040452267)) (node (lf 1098999269653364932) (lf 828747002958528520) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3375389) (lf 7453376422963449479230) (lf 3375389) (lf 3375389))) (node (node (lf 120407194837147) (lf 918820090991050776) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276715) (lf 8043681236124437119030) (lf 105015911276715) (lf 105015911276715)) (node (lf 8634112179769926238370) (lf 828755799320117260) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3547567)) (node (node (lf 1008894837821505680) (lf 1117009263874179096) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111478853827) (lf 8634031099575349706824) (lf 117111478853827) (lf 117111478853827)) (node (lf 1071985919098699946) (lf 1044931880908357658) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3391859))) (node (node (node (lf 1138699) (lf 1008900883591462956) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 1026930672914726952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062962225558880396) (lf 1103490771497566246) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3162371) (lf 7453376409769309945894) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 1117002667811340360) (lf 1204243) (lf 1204243)) (node (lf 97318457409680) (lf 1053942375476805684) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232909840411) (lf 1044925282630533128) (lf 52232909840411) (lf 52232909840411)) (lf 3260711)) (node (node (lf 1279039888305635340) (lf 128649974317080) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356244511) (lf 9150620988537844842550) (lf 35738356244511) (lf 35738356244511)) (node (lf 9003074085041038983332) (lf 1044946173620207628) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457357)) (node (node (lf 12013854883) (lf 1116978477548240924) (lf 12013854883) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 9150639012831959007304) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943823) (lf 828753601639006240) (lf 16040943823) (lf 16040943823)) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p31569 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d3e3d3874e8e971bf43f2874aa0cb3a9c1288d1e9e8f01247a350638fe61b52830c08101c60a3401e8094a0bf0ae482ec0f706013c2e1098f0aa0b706cc06d505983ea08a235cc0bd0d721f3c3d2852e9fa73f4c1354f11811a3c4282bc05f009201e282ac0f1091a02f2829c0471e51414635c80bca09f0124794501380b6404a826cf9f0131412e09f80171ecd1b163e786c4a0931dac34d468b80ae021c345902ea08f05d40ee5045820e06947d04fa59f4a02f2821c2c71ee941063b687798fea1de281fc08d05a6036a22ec08f08b911860478460a07b109c25d5039834e020c81c503b86423dfa81cc10706423e8281bc26b0016055281ac033013140ce0638300a0633f2c388502f8912015c1d7842508211ade05e86b71f9601c2816c2a51f3904d602b8145026940ae06a82fca0530dec0e750279f961e1a812c6b301793dde7bb82388fbf1fec3ef861e8e0308dc38087a70d9e04da811c057049e00dc0365021869e0e1280fcf9900e53e467c8869aa03b0514073825105823dfe02b8fad0f4e1c0411b800b000a3dfa7d6c0570d461b3c7d64fa59f4a08f23a6c7cf0e993e1605e8f8503a9406e061901981aa0c0280bc28505f140561528302a027041c0d28085069e0c840aa8ff91f4e1b62808c3a909163e2600880bd1f121a0a807c7a70e2940260d38083201140363f28768a01707dc15b47758ea21dd2804c38502aa1d3c3d386dc9f3f3e7c05e5007809a0a7c802c1f70445400e35a80bc9f170d3c05e8f8b02a9400607b82f89fff3f340e74ffd80ae037c04a806f1ff73f2c3554ff9820e04ca132c34f04c93dc60318f709fef02141324ff585ae0aca7f9c2ed07491a4634887068e7b1fec39e4ff18f9e1c4a7f7c65306953fb63c487510d613fae1338fe9812a3f9e38a87a70d5d3f9606e83009fc703dc15282f89fc3022407b82a51f811d5e3c687568c9319243fcc6570fce1fec3fc4fdf8e661c263ec87089ee702f47b9806e9fbb194c1a34f7185aa3dc27edc5ef0b413d8e7d387108fd30bd41ce473b9ec61cea3c6c7eb0fd11aee35d80bc8e4b1fec3c6470d8e1a1c9417b4fbd83de3ef47ba4699873a1a6439d4fd986120c7235ec0f30d793f1e31b8fc69faf01840dd832d027d3f5607c81dc9f8f0c247e34fd3817a3e243874fd18fe61c3203ac0f300e93d160248f449f9f1f9437e4fcd8dda3f2e3f2869e9f87016c1288fc29f93016409a4fa180b23e827e3c31d1ebe0d527e2c8050e753f0e01a806c8d531fd43544f138c3e195c78987dc9f8301340564fbf810a016c0f78faf1f7b099c7ddc6fb1f731fd43874fa59f4a1bf27dbc05b1f5d3ed60ce8179017a025c7cfc6b30fe61a9a35ec089008e02b2346c047032d1a2e3ba80bd0d1a1af2340c6f90e021a04345869b0ee63e7a7d9c6b701793e7e7cf80709f6302f420886b70edf1f943b74faf83de08e27d6c06d000604ca7d5c09505ee1aa47d4c7f50e4d3e8e7d180bc9f4f1f943654fa58fca1ada7d1c6b91e7a04ca7d0c0bd0d6e1a1e34386cb026d1cae345872a9f3f001c2084f9d809a088a363c7f30d8d3e6e02c803701ce05140368f99817a3dce7b9869a9f2f1f3c36d4f7d9efa1be27cac1a502653e4e170833a9f231a0436381349f1f1fcc37c4f8d8fea1b5a3b5c7f30ed53e2e36b8f898fea1ad27c3c6e903a13e167b986e882df022c0b74f8381860be27c0c0bd0d6e1a1c36581348d9b1b343e786fe9eff04cc03686c71efb1fcc34d46c18fea1b02116c08d04593dee34587009ef3011c03a47c58ff61f127bbc701017a1a2c35d422d85ba0a02112c225003208b20b9c08b02e53dd60f7823682e7042c0b94f738fe61aca7b8c1f504853dbe02f807a9edb018c17081f504891f5e30586938d261f5a7b5c2d71e493da600d802d04451fde3fb86569ecf03e403a4739811605ca34bc6970e713d7e7af873a83ff07fc100862c8ea718fc323472f8ff61cba34cc6990ea53d960e5839e9ec71a643a9839e9ec3187419147318e620e7c348c6910ead3d7e402872c9e6b195c79a87309ebb0e7c7adc7550d1f1a3c3fc86568f1f1fac3c747958f2a201436f46d3822218b234ac6950da51e2e3c58f59900a1e527abc7eb0e613d5629380a103b606527a9c20505be09fa7a8c2dd04f93d3e29185e707e611ea7a6c6790ca93d2e0fc81f706d93d261b4836d011a07dc16e827e9e8f017c07d80749e8b017c21d807a9e430eec7904f43811e12741dd84608e4b1fcc3924f4186e20db23a3c7f30e8d3cfe02f80f900ed3cf63e786cc8b1b10742c6862c9e770334069802e9e7318cc2b48f378cae1ec479ac7eb0ff93cce0fc81fb0c593cc607c8f2f83660772796c51f09013cae07c81b303bd3ca607c879f80be01d20f3c7f30f3d07860f380c303c13c9e02f843900f13c9607e83009e4712ec3b587f30f053c86047849d08b13c7e32b839d0ff21fec3aa4f1d8a4e0dd43364f1b8a4e19b278cc4411e2f140478ac6570f2a3c4e40287f69e230b7c1404f0f83fa09f2786c4410b893c2e31886490aca3c263f387af8ff61eba783c2911e0b195c38f87d90ffd3c0e22085048c9b18c4326464b8c6219043254f018992132c0174eff8c62192c30b831c9dfb0c2c1bd83529df707f416d824a9df30bc41484ef7846a0952323c6310c8d3bd625884b71815) (ReplayFast.packedGroup 6 0x9ac38787f50d6a1c7c70780e7017a3aec24b84e51d65424e041810302ee055238fc061036604fc07f86da870f01dc34383871baa397468681a70e3e41b6704839b20d9422e2ad802ea0db03a40a381771ffe3f0a38fc1b301ea3a540f284f106911b5e399856d8fb21c7a1c3c0770d0e15b436b838719c641b46e041d38a72074a836c39b034203a402d80850586051c7e1869b0d3e1fcc3f286b30dda02f425681d4870f07bc02d80850586069c1a7826b0e1e1fd435a8749070e03a405e906d0736389c24b84e51c4541b60d3906c870f069c161838719e91b5e1618d051b9e380c07481a7069e0e6c0e7c14702ee3fa40e7456d80ee1a1c2b686d6a0d703a47e1456d83de06cc1618061027e00a400b802b01fe1b6c2b68a75835e37d22b6cce3006a094407481ef01ea0214161808900c241a41338285050e02c46e382f11bee29d411385e30ada1772834c1ef00b60214388870f0fca1fd4342869f0dfa1ad400880711f5e02f4204841f0b02121c20e8df08db703d482390208daf01dc3438d051b9e06cc03086d7027d09a601a80e900ae06cc04281dd02ea055436c86db0fca1f3c34f871304d20bb403884e5084a39fa36bc0ff069e069c04282c30dae412c0ba81550db61f3c38982ef04d11b5e01a80ff069e069c0748057010a0b0c825817502aa1b6483486d6a09703d40ee40778d0e01dc6ee8e631d22020c0d3834f059a07bc13587150f4e1b7403a8d6900f63eac707817921153eae03081b3027d01ee04180ff20d501de34382c300ee01ec6ea808320963824076839b00ea35840bc81919f56423a0c7c1910cd6063a7d5c031009238dc126828d1f55423e02d8d611c123754076908280f7016c1618061010a07bc8258075211e350c6e080e305120684133870f0fea1ad439380bd20e609346e38df7009201ec219848b1be14246071828902f2421a847c2c3211b07bc844908b82064082844c17702f63532843c085069e09ac38a87a70d5e40840018094a0e70b0c076839b05ed412e03081b3209541c613387150f4e1abc8238094a06f0a241438d52a04302140d3834f20e6055203bc2c31cba373c04281a7069e01dc70180ed00ea3574144817904d21c543d386af0dba41c27f4c0850dde1bac3e787f50e261b5c81b4075808e018403a4fa99f521c3a03bc08500c206cc09f80290046005c07f80771aba038c144803b02f61da67f4826880ef018407c80771e62107c07c808502ea055436c86db0fca1f3c3b4871304d609a4007800503da0a1471780b108c608ac2b083e907ba39f2343c687204239e47578de91d3236b402d82c1010606940f790391c3e03b482a8d75051205e4133870f0e2a1fd43d386b50d5e02f404a8031007e421676e805f00f610b42458edea073414c6ba903920f7413c72550398582020c0f7828904ce1c543d386af01c600f40bd80949ecf011c7b35021a04237747318e911b4a020c0d3834f020e016c16681ef064240e2810c2c320aa41ec02d90211baa36846b081a7020e0c8407187011c6e01248278e092107020c02f807b086e10c474d8e9d08d600fc2458fb48e03016c0f5824d0e01408681083411b5141c604a800302a940860f78085058606ac190907f2042350c6e082890736099c838870ea0430c840d581ef010a0b0c1a7826b0e1e1fd43a49021073642061a08e18a0ff0c840f7808500b60b0c83a8d430512099c38887e50dfa3dd4126907d9e5201246e35075864206ac0f7808500b60b0c1a79074a0f70b0c72e8dcf1b3a357404281a7069e041c144907984d21c543d386dd20d705ec0aa4ff9834e016c1908ff8a0ab011c079879e8d0f1a1c73c8eaf1bd234946d6814320a9419e25481d0a0ab041c0d28f9181d2016c7c88fc29f7b099c388870f0fca1fd434f86b520ce01ca7ced0550a721acc3f986e905e20752343c68720d6398c72e8d051b9e3674042834f034e041c7ce81551f7a3f060bb8e029f7b05d404282c301ea3ef4042808904d609a40f682851f8238ba7cec34f010a0b0c36d87cf0e2609ac13481e903da0a147ce8e2e8e9f041c0d38057069e0b0c09b86cf0e9e0e2a835c05b059a41ac1908d891b4a368404181a7069e07bc135870f0fea1ad482a8db6870f0e6c1c35077810605d40818154a0d70b348358ce31bba3624074825103561b2a835c2cd00b6020c835834f03de09ac38887e50dfa3dd41a09064a0d7069c1668e911b42343412880e90d97050c7bf4687a0d61a1c3658e631cba34146e78d5d058602141a781a7051209a47dec70f0fea1ad47de8e84a0db0b0c1c34fbd80ae0b0c82a46cb864241b46c44687a0d63ef48358083034e1b2c7318e5d1a0a36746ae82c3069e015c08382890d0e09a2365c1a70106016c16686cb1d2236941a781ef20eb041c81cc26b0d0f1a1c38846cb859a016c0d3808320720d3c0f7826b0e221f9436586fd1eea094466c8107026d40e66d08d0d01d23a7c166848d207141ae73c8eaf1bd23a646928dad1aea016c160808303de094407481a500660a2483582669f7b373c6718ddd1a86375402d82cd04a202041448fbca0e73fc413550718fea1d241c4506f86e20daa7f8cff10db541b60d3808300b60b341908da519b2368469d825101d20d3c0f7803304d641ae388870f20d31f943fa869f0d6a01c4833c4ab0179)) (q (ReplayFast.packedGroup 6 0x37743a481b30db51d260d38e91069e0b240f7826b0e223e9c1348da48d3f41540e780750d3e375468682c104a203a474c81a70106016c18f80351d2a200c3a487fa900703a43a48fb31f9601c420f85811d42194c2dc4749891a3a7a37fc40b0d67139474e469f839e415403a869f0d6634946558de9022e387a359c1ef05820c7c359825119ea338c1cd834f070a09ac7dc87488d6707bc160831f1df61bec37f8fb90e9a09ac1a783899b820e6c0d083888d3f07bc04282c100b60c7c4018d251bd209440748efb0df63dec7e786a3020600d4835868300e2050c6d686b30d3e3eca359c4070d65200e0f782c1063e200c0d9880504a2338c36dc1030db520160f780850582016c77d86fb1ef63f3c7dc86a304d60d3c67180e9006a01c42558a751f65200e0f782c1100609446718cd9069e069c083826b0e223e9c09b480383de0b0477d86fb1ef63ee4135834f19c6362407481ab02863eb238fc1030fd5073e6e78e791cba398c1a782c9034e073c38f474f896201c2134c107026d073e6e78e791cba0b241a78e6300ea0c7c82a8d0501d209a4701839b039d09a66e7874f1b3a06cc8258dcf020603d43a78d9d034e0b241a7817504d24022400c0f11f39073e0ce81ce8dab0afc36a47ff8592421a3fec08120991fee02d8fa48feb03847da458d80ca1632345c4910d151a0602e86808fe7067c7cd47eb85924082132c08504c91f96075903c8a6b126c29a47d981023ff23e7c0fb1ef104d60cf81348f93067c80e47c3810240d23dec2c71f7d01c602b807080db015c036406f80ae01ba039c05700e5159e319856682ab020c0aa423780b608da04cc08101310276040809c84cf021413341578106055a208c05d082102560408094888f021c223440f80ba103a209c05d0825056604181588477016c11d423f80b608fa11cc05b047108f602d823c826f016409b413380b204ca222c0870889025e04080968137020404d431d8c6e0c72135c08504d5136631a84d88ad318cc2b445638c66158a2b2c6330ac91ec63f587bc8e6f1fac39b47078fd61c1a3d5c7eb0f611a263fd86888e371fec38d46e18ff61b82342c7e50d091bd63f286f48d871f9436147778fe6409233fc7f30cfd1d7e3f987768ebb1d7c3ae47458ebe1d1239ac75f0e691c8e3af87228e171d7c38546e78ebe1b9a3cdc7ab0f351e4e3d587928f031eac3c046e58f561b921d8c7d907611efe3ec87c88f731f643df477f8fb21dfa3d9c7d90f651d8640287608f5320143e147a7900a1ee23a8c7510f511e263a887888def1e9c37b47a58f9e1e92377c7cf0ddd1a0e3fa86828ecf1fd43b346f38fea1bca32bc8030cad1f8e40086568fc31ffc32b47dd8ffa195a30fc7e30c3d1d8e3f0861e8ec31f7430f43b18ec60ec2344c7610761004634480108d0b1a1400846838d06004233fc67f00210e161a781a705920e123b4c057033a03a40a38251006a05dc3b44efb80b6410a75dc10700b23e5238ac19d21251c3e31b8fd88e1b06d47ea46f9811a3d4a35ac08d1ea11a1e31c8f4c88b3023c22c40b1811202c22bcc63b0af1090e031824288b7023c22d445f811e117a125c0630495091e0318246848b018c122424980c60922141c08d050509f6046827c84ff023413f4281811a0a0232ac08d1e1d1076032841c827f018409f407d80be01f2057c089015d02b604480ac8aef18ec2bb457f8c7615fa2bdc63b0af515f631d857c89bf18f426f407980be01e21c3c6390ca905b6045816c82d7022c0b54171811605c205ec0631df501de33d866c80eb1a1c03b8e791d5e37a474c805b0582020c0f783871c3e067407680751aea0a240bc82670e1e1c543fa87a70d6a1abc05e8095006200cc01f90851a4901d675783871c3e37a474c8cab00ea045c69246d58e1a099a08bc25101da06740f780830582016c081814702ee00d47e1869b0fe619fc36a86f90022045c84946b389ca3b7a1c3ce9903de37a40418eaf05820e1c6ba80e3051200ec0bd8fea870f37a403d8d251d5e3a641c3869f83523b821c3c03504a203a408181ef01060b0402d84e51dbe0e04770411782ae3ebc7ba854b09860d443218f1280f701847b340778d0e01dc1c381171bba398c7488d690106069c166834f03de09ac38a87a70dba01ec7d590931c1d045e16181170d3e373c6718d431baa37041288081051207bc1338fa920e51a7e0d386b30d3e41b468647699ffe01b234fc05b034e020c161834f03de09ac388870f0e2a1f943fa87a70d3e1ad435786fd01d202f412880e900b6020c3b48033051201c425190348ed335f424b872789ca35e237ec2c319ea424466446b381060b0c72e8d051c0635741a780e902f200cc1448768822f045c74a8fdd1d410e0624b80bd1eee1acc35a87f30fea1a6c34180710812004208bc1b3058601840428ebb1b9e338c6a1803500b607bc07482510512099c388870f0e2a1f943fa87a70d3e1bf439386af20d63dd417b8095022e0e0409f802b20d13aee0d982c300c2069c1a7871f027e0b0c042834f03de09ac38787f50d6a1c443f286fd0d3e1a1402d81a7005603fc8108d1501d2094405e8faf090e16040bd8035002201c4206841f083a35e268ac17b19911c7e0428d5d0512040c83c438780ee1a1c1c38ddd1a2a398c7488083034e0d3c02b82cd03de) (ReplayFast.packedGroup 6 0xde436a80e903e60eb46348d4d051216121d6c1f30daa1b2c03a83ad018a1c9c6394ca5891a35f2393c1b501d20afc402869b194a00d40a180711a7610943934ca58d361a9c07482890e9f00cc3a787c298e706d415f88050d3641aa402c1ef1f1e3f4411b880504d50eb603a81b503e61b5436581ef075a31cc18f8efb1ef61a8c8358d7102860cb469d4c738d9607bc36a8075036a0eb40f983411ae10eb607482bf010a0a240199070870305d404a41f38daa03a436581ef057e02140f983ad00b6040c01a81431b1e13947118e2703520e023e0c1551fe209aa3ddc34d02a90eb60f986d50fbe31a407486cb03de016c15f8085020641ac01a869b0d3a3e3c7e8867f0d8208dc7db826b0a96190c1a88c73029a1ddc1c4c48d1c4d07ce36a86cb00ea0e240f980f5036a03a402d82bf010a0de40818ca5194e0eb4723804d1c1e412c0c681e50a6e14f476a866d0352123415784a30eee02c43dd8ec88f7b3ccc11547bb8f06118c3f2468980e2161e7be8efa83e703d40da80e900b60afc04281e503ba14840c581f305e603d401a814318ba14f46db866d035212342518db11f66109c204cfcb00e107ce0da80f503ca07bc15f84090d363e3c7e8823704d60c7c1a681f2881303a41bc8103006a050c0388427081210941438d9709ca3942204c1ef00b60afc04287bd04ce1c447e78685046e152c20486430c12161c3dd87c10d121a5c7b04f7789423d461d9841c98e7049c7a88128871306d41c487df03de016c15f8085194a412c0ba8f768fbf03a415f82870ed10e2607a81b503de0afc0f281dd0a4205d40c587df071241ac34d8f8f046e0c7c33d866d0c720d123efc1ef00b60afc04287df050e31cc7bbc10320d600d434d869d1f1e3f4433f86c1046e3edc135854b024e04a432183511ea31c3c26087610e591f7e0f782bf04ce1c447e5906a8dab1b2c0f782bf00ea1f7c36a8d4d05123d4236ac6d501c633246b881ef057e413c81b82670e221bd67e786f48dab07bc15f8f7719920a2436a4f7781f207bc15f8379209e1c3481b817504ce403c357879f0062025462a8d5302060eb23efce9f01e21f7a621c39905ca19c23efc0750d960de482a8c4302060eb467e87df1a3d3dd617280db090e1aec0d48d2c8fbf383c07a81b503ca1f7c66c82f3865a0bca3efc1ef00b60afc04281a51a5a123435d8f7b0deb1fec11b46d584ce1c447e78237063e0d0468f43ad83de016c15f8085050e1b5402087bd04ce1c4437a8fcf0d0a087410d82370a960c1c321839f0eaa1ebc3ef83ad0ac53d9e1d484109ea717941594f5184ce1c447e78237063e420215acd4d21120ad27a6c1a5020e3f2268accc91a2a0ad2787c31f046d3abe25080da856b00ec04a42b1856a19a41584e9fa0aa33d274cc22303f61772731c7830975383e02680f5055a062c0564ddd891a34b26d2c5e30cd929d679b85668d9b3bec3668eba937f15d4200498f820e067435586a71f4e418c0998155100b0c7c1a68398900715d411241358d8e04d23ffc3b308011fee18f83408ed307b401b8267206201b23a6c52b1e2d1d262f282b68e0300f40f686ff812a3f9c13346fd865a0d0236ac085050e07b436a46cb9cde3fbc743469f9f4e3f222c2cf5d0da90ede1dc83b70c59128e02682af08f202c21c4c04d055e02c42f1898f05e226fa1c2c1a90eed0bce7eb810d06da07ce1cc82e5039f19ec338412b8dea1c4203ac075063e073c0958eaf1bba3a44164834f034e07bc13587130e9a0e2a0c8c17b0e3d04ae34f81cf025607cc74c8e09073637540c887691a1906466b08e09073637540bc80e301060b040c841f38256073c160869f00ea0c7c0f781f30e261d3417983891bd10bce0e78075063e07bc160869f03e61c447e7823704a2093480786af0e261d3409582f30dfa3492179c2f301c60a241c28e1f1c963b8c0bc8049012a3dbc01f84391db90e16071828921121ffa179cd4d1aea0e6c1c241f384ce1d241448d428257073c179812b049a094471b904f1a1904ae03a81cf05e6375434f8d610d963a6418f87011a1a00cc07181a701060b0402d812b0df63dec35486a30d7601c40bd84a3012d04ae0d382c1063e08dc11e800b03e607c40f5817b0066038c0418c8b0582016c2c290031f661aa43608f8d1f96025c0aa815700e21f747ab878f0e1e04ac359c4bf079e13622c2c03301c6322c37f869b0d3a418c360815502ae1f743fb8f570e1e04ac25f87610b0a1aca37fc6ff00e11c06380904f1c6d1c0607182c1007a07ac14682370df61aa404a81751e611b2e74c81a7063e368408387011a1a094418f80e30582069c08387010d963432380c2c1209e1c0471b42f3839e0b0434f8075063e07bc3fd82f31a860a2413387111f9e08dc12682511b8e413c67142f383de0b043a487110e263f3c3a68237049a0944179907b1a490bce128824d03de0e1417682f31006332468a87fe90073cc4794817500921ffc6a947fb839e07bc160869f00ea0c7c3fd8de91a863624144907f04ce338c38882511f9e3bea3fdc1ef05821d243888fa71f9e08dc12887fb207234923fdc251049a069c3fd826919b11fee82790751b2d1d261358267069e0a246ba469f839e01d434f8eaf1bba3a44164834f03de09ac3898f970e921c547074749863e3a440f78eaf0592))) (q (q (ReplayFast.packedGroup 6 0x3dd40938ed51c5e1a9c34d8095012e01bc1428ed50d7e040c0c8812903d20f3c11180511cf93dd66e78d7d1aba01d40ba81791c063d8607e8f5f83ba3a6e06a8f249afb3d7c03a80f71cba373c6be81031d361faa7afc1751b9e3d7c7e049b18bb626c27afce271a0a01d472e8dcf01d63d7c7b58e789ebf3f8471781ed01060b241a781a704d63ee402b90031e971234742474d80ae1d343bb4f298a4619b2787ced50d3601b400180050fd53b561a782c920c63f4471b800b04d53a7e16b8fe29d3707a40f6902d1c5d38de1a781a702a9389e6e780751002389c7018d5d01c205e407d8e5d1afa0b240938f471c5d389e6ae80fb1cba413c71781ed1b4306446bece7918ab0b5c180480183e601d23b1c1fb0a9e08a2095c1ed04ce04ac10e401183a21bbc008474f8aaa177239bc3a9081d07ce02f87ce80eb01d40f98ea68e03160420e46eb8d521baa0f9c07503e63a5237fc3b708011b2e199862c87630ec43b143818a9e17720f9c0751bca1b2c0f782c103e60a24133900f01c6021402d8075070206740bc8e9f0d76045c018803f1a3e3b242458ecf085a3dba0f9c0751bca01d46b883810d9601d482a8d1f028e07ca37acfcd03a107ce128819d010a0b0402d873710023b5203ac0751c4d049e1458700822f00cc06f86fe80eb07cc03a86cb05821bd408b8dd51a8607bc076817d00761c3208bc74f022e35840a3803302f2322c12880ed06f201b434d869d20c61b0432b874502061c54093898f86120d4a08bc2c103de045c0198e9e822f315408b474f81da0b0402d8d7d1ac234343a781411b423f5c00b90828e9f35f468681bf05821d3c6d08fd7002e423a3a7cd7d1ac234343a78031007e3a6c7b784391d411d3e6be8d611a1a03b43a7824d1c6e3a84024898e9d331c3c7af8352931f05e43cf8f6f018a030c21c898f1d3635fe23580968e9f35f46b08179037e1d3a6bece991afa07bc0ce808301da0b0402d8d7f19920a241338e559f7237748014d7f806203b41608d7f051205e4380803f1ede39547a284371dd5395621d8e549afb07bc0ce808301da0b0402d8e9f1992050469d8fd7002e03fc2728d7d1af2125c7d98685075235dc75ec4371edd35fe7b7843b1afd3a660f7819d010603b4160805b1d3209347878ebd1e520a240bc82670e263ee480786ef20061abc0e884a501353ca60188d7f008635dc21c8f6e9e1f067404180ed1d3e33246bf8d5300923ca469d8fd71ede03fc7874f298092067404181071ede3c3e21c84331aee40446bc4ebd8076332274fc0ed02f21c3274cc1bf21121d3e0c789508e1b0a2437f46f58d960b040f980750dea37546a18dc103de0a2407182670e22403c7e586af0e1a338c128874e8e1b413c3868dc702ea1c0237ac6cb03e601d41c08d611c121bd46868e9902863a7a74cc6f51a1a09440718e991d3f1bf46d04e99806601b434d86c71e991bd607182c1209e1c3471b817503d60a34126803d012a1bd435541f383e6389e7f78ebc9c4700b41144db1863a14ae3978755073914067998228894f15d41d6c6530b7507ce82a807503e6397468680e91baa020c160805b06f2040c01a83ad1c1206740bb814720d61a6c34e86a120c61ddc36086ef0e2a055c093812903a20c241a984bf0a561d0c3cd8500875b375408182af1b4206940a18f90855f03d40da81e503ba062c17942ad855e0ab433641f38d9641540f982511fde34ba0f9c3ad01ea1b2c82a807503e6129c62f8ce303de0afc1bc814720d61a6c7c78fd1046e09ac698c30b06aa1b367e287f6894f0eb407a81f30d96129c3664135826a1a6a68acf8f1e1e0d1a65cc3b307f91f7e01683fe894f051c0ce80dd00b60afc042817712a202844b984a703a21294257901e894f037402d82bf010a1ba4253877683e707cc6e04737833a03b40f7805b1a610eb636581ef00b60afc04290550e6e09446718381033a0eb239bc6cb20aa01d41bc8d151972338c0f782bf028e00d483587df0d361a746e38f8f1fa21b0402682371f6e099c1358643050a3f1c18580ad06aa05d439f81270e6e04041914cb99a2a1b2c3668fef197134c615f80851f7932e665c81169a2b1b2c0f782bf20aa01d41bc81f319c637040da81e503ba05d40c582f3006a36240a181010fbe41ac34d869d1fa21b041358fc7024d33f63bb8f868e4f3d2c11146cd80ea1b2c1c0819d03de0afc39380c5018603cc0bb81030f820d34366814119b231ce19683988d9b030c0628399063e0cb43668cd88e4f06fc0f782bf0e4e31cc133826b050a0a1c1a6905519fa05040268cd9015a02c419681bb0a4e064c32f8c4298e70224076819d00b60afc0428fb9201e400c82a814119b201840dd8f751a5a126c698472783de0afc3938267050e0a140df905519fa013405680b10a4e064c3348c699d3225fa393c0ed033a016c15f80850e263ee47cb86ef200641540bb810303a2055c36ac52b1a590e0636581ef057e01d40f986d50702353414480e304ce403c35782b48703094412681ef057e1c9c133900f0d5e03c468a8f29209e1c3401883811aa51c9e1449037209e332236ac2511d3e09440f7805b057e02140da80f50daa41540ee81e503160bcc66c81a5075b03c4696848d0d76403c1d646d5a0a641922c2c01f04450eb6177826683e71b2c0f7808500ea) (ReplayFast.packedGroup 6 0x1c06253806f0d363f44367c2670c3f0a1417d44a7883e109c2538dec898337046a182c703de05f430f44079bd2350c01982c703de03f4203806f090f1a6c7e884c104cd101e07e8d4300660b1c0f784071b1232ac7974407883e0b1c0f7808500b60c8408081330d921b3c79e86831ef641441d38407047e121c3808df08987350c01982c703de130c036826b0d363e3c77d837b12dd0e0e6f480f7100633241c18c698d3600d40364383858e07bc7c78fd11df60e0c135480381ee37a44018dc119920b1c0f78d5318d21a6c3508f8f1fa21bbc77d902904d531a607b902300da371c0188039054a37b42518c689aa703dc16381751fc2371c2608768900703dc4018cc9849e40546e3480381ee37a4163903b1b1206cc0f283518cf619d20a6c159021201d40a680f701fa0d446ba8e1f02f212b476e81ef058e045c14281271c96200c77144ad8066109c235806f07633fec04b4351858e42320a6c15902120b1c0f78075029a093c1a881a7173212b47258f2f202a05d430f8d7486a30564084814d049e0b1c0f7807506a20ec43fdc7fb1ae932ae0ba861e8ff705ec30fc11709830a1418143b180ea04240ac814d049e0d4416381ef069e09ac3898f97098242241d844c182120b1c0f7834f04d61c447d38ff900ea05640a6824f06a213022a5cdb91fde36a2260c40d0366130479781e50a42065c1518302832306446b844c18322354a206c1911a750d461a890151c950d4616381ef010a016c1a7826b0e221c4c7dc8fcb1f4e3e5c37790031ff20d4420684c11c6e000c037901520ce37ea260c1751fc205dc6fd440d9e5e05d41d8c1031c6d0d4680a8d96829b056408480750ff604b41d881a719560b1c0f7808500b6040c01a806d0d361a747c78fd10cfe1b0477d8fb704d6152c3218351029a04a4260861f0d2e0c8a1d8c10902b20b1c0f7808500b61034261826b069e0d446558d75006601b434d869d1f1e1ddc35486c11df63edc32190630761130e163808500b61c447dc8fcb1f9e400c03680731f6e121c01c8033083e102c2c08d771ea235e2206c075021205643fd840d1992387c65584c28e9b178c2ee44c3858e07bc042805b020600d40bb806d0d361a84831867f0dde055c0e884c30e9933260448061058e021402d81b3006a01b434d8777090e036c16c8ee509363b82206c2c703de021402d834f1e1e09ac0ba87111f723f847e58fcf2006408c03680731f6e121c01c841f081616047268f511ca10ec6081817b0cfe055c04b81290a96103426183cb07611fee16381ef0ff636b41a78f0f04d605d43888fcb204601b46cb803319911fee16384ad1efe0c843fd8ec299933f8469d4159821201d40ac8cc91b02338a6eec5ff0ce1360607d8c5499930b1c0f78c55018603ec07b80fd199233d40bc819d1b021f0666c8d1f094a0d3408187c09b03067416b82c703de021402d81070f820d341cc831f1d763cf46ee90508e2b06ec252834d04d61c4c7cb871519ea35f60f281dd05e70dcc1794c739fae005c3cf48018d8e3e1a12dc25b20051c5e2a785768dab0dd40cb44a583760b5c639425b85f23ee4142826682b3042416381ef010a016c03a815901f603dc07e8ce31a4a33d46648b99069e05e47f487c104d63b540e880031f721a9c80184a5012d056608482c700ea05646f48ce304b61af66e081f31a8605f435e425b858e096c0ba90531a861af60938f471b8d096e8298d4304b63cc46c4425b864206ac16381ef020204cc3648fb904ce0a2c83e415982120b1c0f7808500b601d412d86d517321c5c0ac82c7024e1af47a38e4a8e2f024484446d583de05ec36a81911a491b56163812720f61af60f7819084b7042416381ef010a016c12d871717321af40accd2519ea0d3c7f4826b03a21c4c7dc8f9720061b540ac46bd821207bc40086bc8e2f096c08481ef0e2e26c638f8d248e2f096c08481ef0d7f414c35ec71f1ae9096e08482c703de021402d825b17321af4692834f1caa09aa35ed0552111096e12d817502120b1c0f7808500b61af46928cc9069e069c044826b0e223ee47d390031ff2121c66c806120b51af608482c703de414c6ba834f04d61c447d38ff91e6234ea256c1a7034a36b212dc175021201d416c871704b63494664834f1afa0aa4155836b1361096e16c82c703de016c12d8b9905b205d416381ef010a016c35e828505520aac133836b0bb63ee480186bf09592e660d3819d1c3d12b62478ee5069e12b45cc4d7d82ea1af4640c17719e91c5e06a81dc8d7f14dc16c86bd008e0a141558079015e099c20f84630a3e1c5c23d8789085a12ec247848b1de1096e0428d751b020d3c0d3848f1fa5042603a8c811b9e39747138d051afa357401980df0d7e0b5c7c88f951c0606747a582cb1d120c040638e7d00de1f6434d86a104b6418c377815502b2074408485391e2d39f620f8427084a3a1c73e8e7f0766164420e4f4b80ea373c72e8e271a0a35f46ae86bf1f2a380c0ce8f9101be00cc02b8083024e38bc7a5806f0d361a7435087770d521bbc04b84a503a13d2e06f803300ae107c21384251d0e39f473f80510aea0ecc7a583ff0d4e118c04b4f9580ea3dac35f4f4b81063d2c3bb4f9182ea05e470180fd1ef306d40ee4f7585963eca35fce271a0a35f46ae80df006639746e78e790592)) (q (ReplayFast.packedGroup 6 0x229e37386568f9f020404287cf06e21b8c44288a70ada0a5c107886c99b333640418085114e33263fb83091f8a0d62652cca510a2020c0438cc90a0a1e6c3f18cd98c6e229a664c60f0cae1b9c3fd88e4994b32045cc8083010e33243b48505122e183c31e86750cda0de43668ca49993020c042879d1eb21d143fb86110c5e0d643368373119d32b613a8366995718bc3f14ca5810602141b98357119d32066408ca510a132064728083010e1fec36f86e71eb2320449185050c1e195a652c527100532062598519120d31ce46788a718d30c241ac4c5d83ee09fa5cccb990966241c2f185e7128624f462ac087010a1e925ccc7bf100626c62f3893d0c661f82402c78d0f8d200e25989068ff7020c04087c08f9f020c040837310a21f060e4817e8f4b15142e34769897e141238fc08901ea036a38ac01704451c4e02780ae8e031aa43b646fd88221bae82480708db71b1c35346cf82fa025235fc63b04511af62aa85d68d5f011c057454b899a142a261c1b7021605aa252c5eb0905103604a86eb03a10e2607d838180963c9a179c1ab064204ca135c4cd0a2a142a0f9c0e5007e11ac04c41918bc20e02093c16b02de044c285407580ea049a0a6c69b00e1049e2618e94816f19443364075816e03ac03a41098366079203ac109016e01d40778190821302dc0938ce320a60422093c0b701de02dc03a8191016e053403a80dd2032037462a8126832333d40f98700824f03740f780e503ba05d435f89b0816f02dc093819104d6051c6e0426b8322049c0a6826b016d0ad601b8070855f1574845426b80b607bc15a826b0dfa2e641578769028e0e2215ac1471c310abe0a38e1e84d7050c0a38d8e8323049c0a680b700ea064407e81431bca36240d98f2f03ca14dc6fa826b05e637a2135c48d058e016c04281af20a21e940d78532832301d405b814d0322049a0cdc55f0c59064607e819105ae06d40ee81e50a42101c2a5419183223b0c07e819a832303f40c882d7036a07740f285210a9603f40c881b503ca0b5c0ee867b0a420abc0c5814318ba09aa0c8c0fd058e07bc0c887fb01fa050c2068f2f02ea1c7a0c8c0fd0322005c018804d009e066c7258edd0286093c2138dad00e206cc09f869b063e3e3c77d419181fa0b1c0f7805b0322066c65681431b5a06cc79781e5031a062c29e826b8cda0aac17f419b858e07bc02d834f034e1da413587131f2e050c0cd81b3091a36da0cdd07703b9064607e808501aa0b640ee81e5031a062c29b86db195a3b94247853d0cda3b8415581a901621ddc23184790f061f9476e4127829a0b1c0f780b700ea0644093819b19c5096e292866c833733d40ce8c8102821f044d8412780ea02dc0a682c70d7a3d1c16381ef03364154844812683373d1c07d805f0f9e1e7c84480310e3e129416b8c7305f20a14133900f0d5e0ad404a81411a75049e6b881271c8d064603a814d0336347c03a814d0336379403a814d033603f412d905503220b5c0da86ce84b703f482a8f790321066e163819b19c63d1c8298f611b8e350c0ba8126833703f416381ef00b60214402819b03ba05d44d882d70e2a33640d28d2d091a096a0cdc19b036a34944018d2c900b03f47a3905318aa3d840ba871f094b35d40938e4a829b02dc0a68d05094a051c70143bd877e0ef431644a5829a3414075814d1a0a01d425280b6900712343b444a581fa015c6e78103028639bc6ce81b31e5e07940ba8e85035212343f58e7905e70bcc25247eb810a0b247c54769810a0b241a78fd2829b01d405b8f471c5e07b407d8dcf02060534701814102ee39bc6ce87eb18e639e20a6c0751e8e38bc6e781ed01f6414c6d08d5c816f053405b876901d634323b4c0b7029a01d43b48e0901c207cc6b04769829a02dc82980e51ac102de0a680eb029a01d405b8ce303e604260728d42816f053403a8109016d1c0607780e51a991b3e0f285210a97065c1ba82f882130b5c7f240b7821207bc0a680b701ba01d42a589b10d9e07cc08187eb1aea038470f41919d8607bc0c846cf821207bc03a814d01ba02dc2a589b10d9e414c38081b303ca14840cb837506051b3e05b86cf20a603946ba90131a751c0606e8f5e8a97152c84481f31901152e0ba817b03de3cbc36790531aea152c69d46cf83de349466c854b869e3fe47b1826a829b053474a814d09873fbc75044c183d6408c7be8236870703ec0acc43b00f90536084807503de0b1c0ac814d05ae0e0c2608d430066130c1278dc71bee1c046f244c3806601b434d81ef058e3f44133828505ae3e0c40244c187060b5c260824f1fc6371a260c38301ee0b5c7f18dc705ae0b1c80b876887070b5c260819d07063c9470c4383898206740d28803049e0e0c16b82c703de152c6a690890985152e26081a5033603f42a58d7d09490e0e3678382900713040cd82d7058e201463446cf85ae3f8c6cb82af1bf5130616381ef00b6101c260461f88561072260c4c105ae021435d900f0d9d130662a82d7194a13040bc84c38c3e045a260c0fd0711129e34d8487891a1dda203c2d720b90e0e74f8e46829b056408482c703de01d40a68de90706101c0d08dc101fa121c6a18033204601bc6e38df7094e3792203c159029a01d408483831a8600cc6f482c703de130c1278dc71bee379420384c1018a) (ReplayFast.packedGroup 6 0xcfa81ec06b19dd40e6128824f1c7540de1288818a06b17a42bf503180ca018c2a685a2a05b004c00f8228a0531a843b88425081e001c03746818d0208e2103c6270c56081a812c1eb059e08e2204c4bb08121e1a51cc04714713af60258ebca043128420e501f8aaa177a80ece1104a2381280cc0d7018e07926fac4730dbb0ed422c434f820605ec0ab426583fe090a001c34f051209940aa8003001637d2132c6dd1f2e403c3568265000a025278dc3731e3537d615f8df484d3069413446bb80b206b435d5015899e0f0c3165013858e08fa59bc5190892152a51cc0f300f11d5e3ab864c941f127c2e783c308b527764838ff891331f843df85c0908f1efc3cc472d8f521cb240fc81f108e25940908a38908f047409189dc903f267c507811f166d205640a88290246207a41fc899107e04844234899823e047444c50118fce1ebc2b147958f2a05fa804c4c50c593ffe1e98ffd8a8a158a7fcc5210a7d3fae266850b19b2139a7f4c3d10ac536e60da8db89f8715347e14ca58af215dc0288ca49fcf153c13785d89fcb17c42a485c09fc70dd42f580ab056d3f861f083f1005d1d3e047808d0e9d3f7631b87d69fb318dc7c14fd59a0239ac2118e6c8fab1eac3ea4fd38a9a3f3620b85a29ec318dc7b04fc79d2e35cc1448eaa9f8716ac2bb4f138c8615247894fc186f219ca7dfc28d1abd3ef62a186331e253ed6047808b0a36143a7d7c2c70eed3eb63c984d89f57022404581969f53149c2404fa58c623e763478f9b8fce193230ac6151f2b191c75d87e69f0314547c04f9186f20d427c5c5ef0ce53e1e3d987329f073cd43874f81811e022c2874f7f888217027bcc4410b8d3d8e044808b031d3d8679a831c8b17162c31647d78fae1f827afc7e10f66158a7a8c7bf0b853d2e15b8f31819602fc1804f2f8a9a18b2793c015004a08a2787cd0d0b853b76047808b1db93c262a285648d2f0de433a43238c820c8c32386970fe13bc606580bf05f93b9634987e09dc7313426c4ee18c62192276ec4cd0a253b5616d81fd04893b0e16a8e949523013c0584a8595222a141e88a7a9d7718dc3474ea184be1fdc7e283529d3f080c102862c9d2b07d4122467f80b607ac33f461f8766187a744c45b08c214643174e87810e124c3bb4e8583720d8c0b54e7d81fa39e60da80da88e3147c238866c9cbb0b4c17e4e5583ee09f2728ce171d4a3b040da8de89c9b12fc2814e4b9e12191a723c5450acd38de6dc80db01160db23fcc7f90c9538be1788f1e9c4f182c34987ec9c3f128433846eb891610943758412877f0efc3388597083938260198467012d380e27f84449beb0a246fa4d57857e0b046ab4dfb8d4e02526fac0951fce3fda6f6c1a5020e05526f4c2d70731370607584891b3936e604682dd01b536de2f185d89b5b044439c4da98d061a726d0c755073d367602c8f809b2f0a240f78ff69b1f15d41144d8180a200ba6bec5570c5935e615f81ed050e099a6bbc0d9018e091400c807899b3127466c4d5d86c61ad2181c4e909de0ff2155c2ab01ee02c217dc303018a0bea6a9c5270156066269dc5430ac934b631987e29a4b195c3a283569a0b18d43f04cd9877610723bec7ab0f8d10163be846c87f70fec00d84049957013c2398ca5876a0ff2639c3070e6a0c72626c7930fc5252639287af0ac6186426c4943898e137a49ec081010a23e2497c519015605940cb492387e6137a48bc7f70f521712472c7e10f7e171a467c3f30af922f613a8f40910b153c2eb486d8a32114428548518a3634123bec7a90ef91fbe2a9802e8f9f1e4c3f78646824f049c3e78fc50cf2252431887f69007154c2a8802e8f9f200c3f387ce9007049c33c89490c621a3a3e7c803124621440938679129218c432f86590c9622f43e7862d10da233c1c7867706ce17bc2e889431a1a3132436c083010a0d6430b86468f9f020c042830506221f3a428c1270cf225243188083010e12f478a8504900721444a184cd024e19ec497865d0a1611444014851824e19e44a486310cf624bc472865d0106021c04287e30fee1b943d487fb0b8e214430d8359119e1e760b2862f899a1432093c62f024e1e743a287990f7e15b43cd8c731286315449e886d0bd23294442462f824e1e6c317892f0a3a245c31a87e298e7049c3cc879d0e8a15b43cd886d194a1794442486d81020214655866d18e621b44424c73810602141b88c72994b049c3cc856d01020214436c29505de21b2626c087010a17124d8c3710cd91d5e3ab839e920f076c0ec80da91f30bc414a47418ada1d02093c62f125e329466c8923024e241c317892f096213bc47c41278ce2049c28584510892181c408c2e50ce9049e33a867105ca049c22884490c0d049e317892f0ce217bc25e8c4d122e204403f8087010a143c09389430b8a1f1c3df878f09b20f1c4d8847a824f19d40dc867105ca188c2f185ff0cda036c1ae812703b614fa686c7bf0fc13136263850d0a1618f40418081010a19d4338837903720b9424f86070b9e17242e9862d0cda0d8408888cf02d60d5c0c38745189a195a66cc62f125e020c043876909d2245a652c083010e145428e89230ed2245a640c379073d2e6613a85d88f9f0d64467462f97323204652892311ca336446787cf0cda188c31788a70ff62144682c1650a19)))) (q (q (q (ReplayFast.packedGroup 6 0x42540318e0120d61a6c36382f30d461cac160825101d2030400980ad050a0bdc1cf875d00ca319c32b410580ca01846c68101212a018c700906b0d361b1c1798e1d0d3a1bcc36086a9006a04a426b806300ca380412880e9083e034406080210026007c2138e211c4a26fc1fe84011bf2118c2b081eb012e08746a58285050e11dc0568e0704fa35741b98192801712a401a841f00ca018c03080e7028e04d441f82310176067c0d08da71b36368c21384b720d609446d78db50d361a7435086531f1e1b0437986ef03ae0aa426b81290016041411b8323106d0aa6030806500c6366c0108013137e10046ca856103d60bc410e42318952051c0738035083e01940318061084e12dc0e886ed1f961b0c0368cc7055241ac6cd8e7b04623a0a154c06500c23ac475b8da3046326fc08081c189ae04a209ac17d02ea12a40a380e700ca0304031806100aa004c21382a9026a366c69c8daf015e02b42398285107e36cc6d1840d010e122483582510d361a8c3bb872b03820bda09ac01d02ea033c2548427055205ac0be814700ca030403180130202067c09a8d5b1cf602bc41f84731cc239fc0438489046243941b18cc71c5a39dc16187f2846301940318e7f010e20fc7308e5b057e370209ac10102ea12a421382a902fa051c0328231107e359c09a906a854713741fe4231854612a441f84ab081a030400980af015a17ac067801d02da14640b5834d084e019423990b71dce19b429c848d046219ec40744ab881a033c00e819f02d60d340a380e700ca161425582308b0b02140438e9d1d660d8c128903b1dbd1036032801d05820b341638ead1d0a3a3a118c0c1002602b4142819f0202051c073803500ca01543bb90031f461a6c7dc806d20d6331c11890e51fee3a3a154c17702ea051c07380650182018c0308055002635046e68d871bd602bc0cf84731be220fc04384891bb641ac1608f988547197c335853f05460194154818f1a8212dc42642a98cd6199432f84a921b612dc43582a9198d0a8e254806500c6335c2068d5b096e0a8c84f8d668547018c0328d5b01a2030443582f9049e0a8c6a8440d82fa335c43f84a9028e00d425b819f01ce0344060840d0dea0a1417c8585198d21fe03280611a7212dc43f4cd7819e030400e8013030e3f3c056487f81a20194030801f02fa21341b9837504fa21fc6cf8289051601942c290ad1c790aa606880c10551331e859806520da093c71e458580261612254c06500be34748698cf3095214dc02f806500c2335c0cf810102823f247d386ed0da21d44067801d01de07440ba817719c205b427e8d29091a14ba254c05f00ca018466b8d1d21a633cc0cf810102823f247d386ed01de12dc0e8817502fa331c077805f00ca018466b819f020205047e48f3d00c6340c0608055002602b414284a91a160a7425b84ab1a26203c1609050895303bc02f806500c2335c0cf810102823f247d386ed0d923ee40318d03019e007404282c703de36747fb84a9069a07440b5817719c1438e0be90e2a1cb0304009829f0159438e0708096a1a7416c032805f00c2335c69481ad21a60d2a870c03b02f604a286fc0cf003a060c1ae816aa1630084009851d2161434e02f80651a52123429e853b00c6340c620841f01a2033c06080550042004c00f865309ee434c85483fd0cda118c0ee817503160dcc1ba8cc704fa020401d80e5012e342c86ecfaf0d4d436e009801f055a088a86cc62709bd435e29190d5898a137a678ccf1084233ca869c06500be434669590cf8842349a866ce8519bd3356030805f0842335237ac1450dea01b2865c28d013143262a68576a18f1fb432650c58a5e1d4436850c38eba0e72850c653214143060f58236a17f097c77e50bd80ca018431384e6a1770dcc0b650b98c56139a85bc427195d42d67c385689f6f0b1c7db44c1849e1302859c2e704a241b2858c51f07f93f3e1b8816a88170b040f5828d0ffa026420586ab1f9e08e2857c021002618f431d8400a15b034406082fca15705941888368a153008400984010bce0ff2853c4251c2d38862128e20a14b108468d50a38426227a850c41f0b75427e128886aa13b15342bc5053a0a6341a84dc5bb0b7215342be47f581061fd284cc5430ac526fe0108013137d425e2ba902c9b7f15d415282269a8335046df817b1a9535060be81771a814256032806102863632404c8090eed424e1b0831a924713142918922a12311442eb42a985520be2847c5eb01561212846c3af0889422e3f3872f06394226109870ea10f033c06081e50261203602f8081010e203466284731a3d42164038d9ca1073b1c68e46fd80be348a002c00f000a1bf2840c06100be336a83fc05f19f1413e1b9904ea0fb0f743b3869ca0f7109c6d7506580be346a098c06120c904be098812f1f113b1e21284271d8d41e634d876b081d1c063808096a0ef109469950758bd219b2839c5af096e218a6d8c3071b6141c617a83a4a0db0194031805f1a0638b41298e6090cf3e1c18e485b90b604844335069917624b411a886aa0cb362c832806100be419e0a08cd2a0cb01846c5805f19dd362e0a381431b15416e06780c103c9414e1268d169aa70dd46a9504f8a3605940c9504d8202367241fc0d101820c0240ac83f1029412e28d866ca087018c030838f0622) (ReplayFast.packedGroup 6 0x109411846c38a9a167a357cb2117b61a7e0918a2c8b0b0f541e98a788a771f5430544ab81e61aba113c1f7044d12a6263850c894f18b41db84718ab200ba222c3ab08ca1112206c5912041102e08985090e710d1607c81588647042c7eb43218bc6156c22785d6854709d415941d78752122c0f986ab02631dbc207401d8c7e150c80886468017002c212801c81e3149c0cc401d80be03c40308c330262007484084b70ca63e7449b413782fa1032098c0f103ae018402f9081001604c409b9097199904de03080f100be075c41f8cd100c6333c126881909d2216a098c42519a903c60058425001600740788131069504d60c080ae8263017c32990ce825f12fc26c40f18042004c0788141096e20bc18180f1028212dc077819f020204bc1f98fc91f4e1bb40e88175102904be0788141083e12dc4178021002613a420040f18016109420f801d00be04dc078905b20fe330c329883f09f633b409789230016109400e90a120fd04be02f806319d60b04060802100260ffc05885610aea0a14674804103d6093410e8d150de103c609b800b084a107c857801d00be03c40978fef199611e409a412f883e008400983fd09ee0d2c00e40f18042004c181842500be41fc0788041026103c602f8425198611cc67a83af010e018c675841f20fe194c41f8ced058203c4245810100aa16ec2ba8ce903d609341518683025e1bec11b41378016007409b82a989da0d2a09bc0e500760244212841f215e0404031805f00aa008400983fd08c60aa419083230ca626fc09b8ceb19d220fc67b8ced035a0934205413788c6033c060805f0a7a11c40ee81750306025c1a286ab063e3e9c1348137035a3392191c41f215e109401080910552004c1fe832108c60394040848b01a2033c060806300be015400f907f1a0e14f42389077035a07740ba837506e6025c13e86a71f5e343a190c41f09f6194c82d907e8553107c854802100260ff406780c105523cb429384fb03be194c83f42a98042004c1fe90a909010a8e245810100be33d4043883f19da03c41608d9d035a33da098d09719d101b6111857c808718ac19f401d80be002c030801d084a334a00ec01d0286010c005842120c9010e021805f003a050c61e81310016107c06780c109161bf484381dd216214f469081ad00da118c40682a30cda42a42b884f70b750a8e0ba806300be34040688055003e062c1ba8373198a09f4072809721ba3422036c02100260c0a021c05f003a050c61e8131083e033c060803b008601046628d1b19f60a8c70784a30cda14f40f2401d8016018402f8013003e075c66981010842122c37e8d1b064206b41918d11003a00ec0208cc51b7e33ea00ec4a708c601b402f81d7083e018466981010016122c2108d1b064206b41918d1105521b2436086a9003a1bf40318d0101a2030402a84a9137e33ec0f58683075e347c2398cc501ca405c04c44a980be01846698101019e030426b812902ea13a40ef44a780be075c20f806119a6040400584211a360aa436486c1003a1bf406780c10042004c1fe83ff09ae15d467d8041208e04a2036c2a90d921b040eb805f0016108468d806119a6040420f808100022034662846300d90c8e02f806119a6018c68082c101e24212190c1d700be3482154c1d700be0184669810100d2348200ec1d700be002c245806119a604046778807033e03bc25b869f00be0184669819f00c6340402a801d0dda3ecc0e882cd058e05d40bb8d19219a3422151c021002611dc15141d7884a002a0e0c19f026704047e44069835a3f22005c065095201a4763806500d23b4c030806500d2369c254814300c639b4009801f01d6002c34d90231b1e3912005c069095201840328da70286040420f800b01d60aa476881ad091a07041bc853d0a76328c0df80c100261b1c8318133063e0c847528e51069a075c33690df06e60dc46f180ad1bda05ec6b7432180ca018c736805504a20b0440442a980d212a403080651b4e050c080800b1da206b406780c103c605d47e484a900d2019420f803500c2369c0a180eb0202018c73686c91e7a1b0435081292046135c4df8e44838301840328da700c639b402a833d1d820b34190880b1f4501b60608021002602bc1fe8175038101a620f82a90952002c41f803500ca01841919097198e01b40a180691b46018403280631b36425c6ca81eb0582194c85780cf01820084009834503ba0c7c0ba82370df61aa42068d39026a15c423c83fe881b0a3404a406d895220fc03282a90646425c6638653006a0184075806d0d361b1c20690371b4604041a2831f1d6a06b4099440d80ca0c8c84b8653107e00d403180611b3604040758cc700da1a6c363806100ca018c6cd8345063e04cc0d68e80864720fc1918143100e050c032806300aa3a0c75b8ef3058203ac83581ad094d0c8e03280611b690aa62548065055208c217fc52521a90aa625486530552050c7d2883685e70bc41d242a980ca018483d4231884e3ba20ebc0d10182008400982ff0bd617a41ff4135819e030482d81dd0a7614f4082c18b0cd9002e032800b020a20fc706410580ca01840058d8d0202018c70084a9212a033c00e906b05821a6c7e886c705e638740828175026a352c6a08e8502d6381c1a68d96826b12a40058065020a05d40308d8d0202)) (q (ReplayFast.packedGroup 6 0xb7413f4fc9842e293a7e0c62906cd159e7d185669f5f024c3e04a99841e2a627d6c6171a313e8e1e384de871b0c441c683669f33145c2638f5b80a2137a796c63718e53b9e31c83110c593386670827e9dc70c441b74e4b9c963ff272dc2e71cb53b7e1768db09d6b3ad47fe4ec187a63ffc75acfad0f693ace79b8ffc9d5b0f541e98bd299c3154c6704ea987aa39fa74ec6351e293a4625f8e7e92930f544a44e8f842e376a741c2590f490d76317835d0ce91d8618386430ec11fbe2bf857907ee1fba740c75d1fe51426284862c9cff18d47714e7d96f238f45774e7b824225726dfcdbf0c9539de05081969cc30b9c78f4e5b837e0e92728c1c9038a267271fc6710bde170271ec2171c670c1c18e492b87aa18d43f187dd12561e043d5846d05161bc242cc51b06e62162716c5ef0b3d31ce6398656852f3c1414b4e1d83923d72707c2e70565382e104831c9c0f084c69d4e01871e19d26fcc3bb093a116a6f6c5ef113137ae7a08367037205b26edc5451b9b3cdc2b24dbf860e422a44cc545113136ce0e481c513d1342e17a8d0a9b5f18dc7ce4c6798ce28826d3c02b08c1367e29183f509bd366e31886331695365e33c867491ff002c47f48d5801623526cad09b0afd363e06b813e9b1b0b4c1414d87805200ac14180d908c135fe0a58c6881a700840694d67837e0e7a33ec6390cfa19b2069c0d308c135061c7867691cb15342d3487b893e0b7c6a0460d90f6183430785c7108e141243dc7f711ca3d6443d4d5b9e2a1da26a8c20503ee15e26a5c5ef1f813506141802d08c11fce31f87f31fc934e61f48fc29a5306dc085816c9a3708242be4d19a116193268ac5431ebd343e2d490c89a1b151438e4d0b9c1614e47544d09827e139a681c02f063233de268862c8f1712fc3b4878b09b133d608584e699e7048c676c12112b533ae09d84d1022933a600d822899cb3d6c1d04ce183ee15f266bc3e90af93356028848487d70fac2424cd387ee333e110857c999b18c431a8b38999706c406d4cc787ee1212662c1210246258a449c00b1125330e169830098cf071c4de4c338c6624aa4aac1cb12a926fe088802e925f07dc114492b8a8a2392204c0eb0811000e16180028e1b038c38647eb834e1faa09bc0ed026d247e07590288dd703ac375468b81d61a2a151c5e50545042607e81089227040c8704905807a432a47dc63d201123d60728d7e91cf0b5c73e46cf80761b3a470c373125d12b607284ac8a6b06bc29a47d980661f6242dc51b10b51116244844491b300ec87148a98a4e423a450c5e51fcd1e7628d879c8f87037c3e148858bc2221237cc5d10df1221e33c86728cab0b6c32a47218b9a11d41508721110e02c244ac45d08b6131c1da84de910f006400d827f01b2116a43dc6190a09216e0b2850e90b30594417c50d0c560db23a0c083010a31a2390c0c5018e09fc016845a86b30b7c06d42938526228444a88590106021439088e7118a17942f0830911b21d041ac472190b220bc44384b30e4221ec2f285e110b220bc0438081096611b439084e910b621f4453c8830ada24f2450c82f0c6e199c32d8083010e020445485e11142221c236853f037e13a442d8849114e05fa46cc081010a21dc43f88e091432164450882e91532164417887b114312cc390487b90b221ec41748958cce1e7442c88950e422284454485b87aa216a454c859112a1c8431b8083010e24943f1879b0ed213a448c48a18cce196c04180870102021429f88970b92172c6b081811ba9225e32d8670912b12cc41748878efe220e31b87e090ff085c14b487b896213bc47d485b89de12c447a4721905e199c0438081010a24cc2f285e1110224ac10b82970e321c847ac878108da0f1c1ea891309be020c04384bd098e141448f48598cb6021c042885910b61712432c1f50485216631b8d0c905f18dc0408085105e17a42f3887b10b22176782829490b30bc446c482f905e18dc0408085120a17ac4418f05052a0bc4470482f90b220bc2f285eb121231542a287c70f561c744324859810a020410b8297109b1c8c31b8656905f21ec2f1888718aa15143e387ab0e3a216240cc311066d1c76109856485270a4c38e8819112a17ac258889690332064452882f112e12cc27788a0905f0a4c3048633010e02142f189171151206614985e90e3b21d4177885c8527217441788ad103222a42f285e10bc60a4c43a88a5112e1c7410887ab10fe15a240cc84d0f8e1eac41788ad103221d42f485eb114a225c2a2856310ff0f441ea889509f2226a426cc55114a17a440c88748527020404285e50bc221d44528211052520be32d882f115221343e287d30c16216e2f78670909b021c040808518aa171c45286130bd2191c43a87e70e360a5240cc65b010202144478295103215b43ac8fc1073920be42e8087010a17942f082fb10ea229411282111c66173471f4819810e020404285ef103221d414a87190f52171445485cb0b920bec74848198bd2179445288a918aa1f143e9860a902b084469d480d85aa0922405c029002e08a2404c02906de0d9c0ff8373099a05b2403c1f5048d2016004840e8fe7201432347d58a9e17842bc468181d21a02395c62b06751bf624f82df0ba6181a340c0050d011bd60f790128b7f3b5c76d85bf1d2d1bc61ea8e468463) (ReplayFast.packedGroup 6 0x1f3e10587cf153619e484f8a6d15870d043434a6d8b5e16a457c86370d1e1c145aa84b315862d4c5d78a6d041e0bbc77b4b558d1e1f4c2598b55096e2b425aac2f10c1612dc2f88bd095f312cc25b8bd295c33f842bb4adb860a382a3e8c2f10c151f3e10587d10f3a1f3a4a3c3f10af51f3e31b8679213e1f8c3cd86570e6a251c54d8a9106e62be4183831d04122b843e790fb1d2219241e3814b21ea15ea3e7c7cf15b52b8631b8ae1176a2cae1788b2995923c7a57ccb5515930de46cb47d184162a6c5768b770c6e1f424a3ca9b0cf2427c31b85af0b52251c3478705159223f434787d30c1612c42f88bee95932b6c5b48ac9150e408c6034a9b8cf238023e8c3070cae1cd454d47a78f4e1f42564cadb05de2a1a4a3cc090b5e12c45f848fd91fa2b2417a8a5091fb0bc41778a72916f1334316420b8f3a01b6036820b116e23f459547b98fda1ee42c448fd89662cea45bc20b116e01b459884b3168d22de036820b1522333445b8a91126a12cc3fc88fd15f124d62598b289167153445948b795220dcc59a84bf0fc61e6c872814b211e0f5e3fc8afa841701b41eb8daf041618dc57487dd1eae22dc5b9852d1c6522de31b8ae90fc215b41b99085177a096477c852d841e2a5a1e5c2e30485082e5af8e910242046c0928b61126a23f44c886370fc61e6c25f83c7116e1f747ab837302ea0d344d48f1316c63c0c1e58f190296020c29681550db2082c2d590311f86196c33386710cea064c0cb86030c0a0e4c38f420b928e082a5b1cc0d0a9a16ac85048b7860a0c1c45b90a916d524d61e384bf0c6e2a443ee8f570fc61e6c0ba834d181624e449a8aef1dbe0f2c78c814b035222dc0aa8305063a2d9c36c4b6196be18dc3ee8f5715ea23f483f4b5f9522305c2598c0296bb07b434287111fed2bde0fb90ce956b15342bd48fd86e618ec74883c7216e432a45bc3731e9122ce20b859e8f9f083c54346b3882e38b230ac54d0b563f3223dc1cb07490f5e03683d7152211ec30a86b3166212bc59346b387ae01b4548847b0c2a333435984af0ff22bda359c7f915f118565968b1f15f62d1c59a87cf16750f5e23d806d02ea2d7435983d71e5e18dc32b87350fc61e6c0ba8615097e18dc1a68e91023604941e783cb16ca240447e8ad917fe3c64781852d02aa1b64105c685041638ca30acef517a90f5e31b8b6107ae1a3c3f3864b0c6e2d7c3f183cf0f26185426c43d796c212fc31b834d0d1e3a443f1865720ee1f9c1eb83cf07961e6c39a88b711662d8c55a8f031e32046c29681550db23bfc5b3c20b0d092d8683b84b716b51f3e1e786410f9d1ace35990b296bb2a445b08b5d17c212bc6014b5d96ce41dc2578b5c96cf41dc5b34b618c6e305c3fc8b6c8f9f1f3c09746b38c6e1f8c3c9907716d22d843598b709e9343d47a48fcf0afa00643338ce088f701b4548837308f64212797cc05095e2faa23dce011a82196c16f847a9dbf302c8798c1d1e0630a2670c193032e03d40584649897e3c0a23dcce104fe106e00c802d07f909de31d8f2e81a7195c39a831d0c2e1922036c79d0bce034c1f4806d06e6149c5488cc7090a022413b9085083615f410482fb0e4e0d0c87b814b03020de423d843f1f4a3b7c5328b171a162d1a76fd09b1dbd106e2a990bd21b5034e06990fd164e12dc5a340d38836149c069862f21fa42bc1e390fea15f0dcc31a87dd1eae43d42f390af0af944061f2857c81a7059406983c7083643f487f8e91167d43fe31a87dd1eae39fc748861d152e42b457450fd883618d47ce50fb952a42b4572441b95223e9487d40d382ca179c29380d30835426e31a87dd0fee3d5c7ac87691c662dca20dccc70bce106c2bb857f0aa6088a20dccc702ba0dcc293909f0bce16e484d822321ee0c5c0fa83910cde121447280a1083638da663c5270bce029c66350fb982e12dc5f050f985de0a4287bd00504460c5c1b350f58c52154c7e74edf96de2ee45498edf15c543ce60e84bf182d43c6044808f090120960058824a1df43541b340d381a611ea13bcce101a209dc86d406d805a006c2a8806ca1db12cc25b8b18a1d71174874c49f2051439e2a485f10b85439659d8b2d1e062d12871c37321a60da4870c1b50325437e1b4836b011a435286ec08b011a0daa548c2ff07f20f9c1f983730a4a3d8c262903b21b603040678a9103ca06627b1c0bf019207947b150db86e6435401781611f9d435618b8319005d37060438dc09e8707940ca4d8f9e8611746c784e6a1a7064c0cb80f503c9433e169827e96ab2adc7178b54a19b196c33950cb862235041c786f986ce1be431650b78c5635041c7836705be42da864c7f71eb23c0a85bc62b0cea0d9c32d8ce0a07718ec81d50b3981612c45f950b1897a137a857c2091e920c1418e50ad841e0c72854c14b1e054286705857a95372a6c18e4d398bce34e284fc63b0bce3c6a84bce0b0af942560a58504a11f0c441c78368a1170964842c311071e0d9a840c2171f5b3eb4770507f97022a8c83dc20f1c6541de3208f94a0db1a3c835c755074941963c6864ca0c717bc3055047805e0c5c253503b862e154c3164a9b841e2a6a81bc3b508bd40a633c86709b630bc410b8db0a047083c77b5017842e084c52850138ab218b2808c2171fcf084c52b4fd187ea12127e7c36d06d2))) (q (q (ReplayFast.packedGroup 6 0x2ae61ea8aaf989a04ba3c5c3a307ae21fc03684ef0f3a0dcc557878b18122f52557cae916ee301243fc3a307ae01b460d8c030f3a304c433c4410f9b18cc6f681ce87af01b429083730bda19f21d1c06d039e1e741a885ef06f213bc27883a307ae308c6048bfe87af01b433d81cf0bde0d441bc84ef1c0213c41d1879d10ce12fc1eb8ec115b10f5e25f854500da1f340a58e2d087e39fc1e383d68f9b01b4290837306da096478c81970f8e1f34048878f0e4621fc557486795d22cfc5b98beb042e0c1c1e98866874719ec5718bb91ff20bc40df83a2956f2d7c3fb49a78ef21e12495c1bf20d9211e1b9839302ba0da238ec3d317a91be61ea83d317950f5e33d852108fa06047fc40d3908e3c0a036c92b07ae01b4069871d184a2d0483b8e4d16e9034e06983d700da2d24495871d185a393483b8b7a81a7034c03683d70df20c441828631156e1a3c32b90770eaa1cd45ab8ab9134e3d9418e81cb06f23e541d2861315d92ade3188ab681a724ac7268abb00da24ac31e86f907ae131431685410c621a3c3aa907716ae269c0e58f6501a60e941bc8ab915db0a1c7f34abb9256393437c863107ae01b455bc7f915f91be603683d70e3a24ac27584b717f10f5e1eb86f9156e2bb418883050c66195c39a831d042e2aea576cab70df21c747478af4956f1be41eb871d169e0c447a88afe8df324ac29283d70c5618cc3ee87ab09be0f1c7fe43d7925614941eb86f9156e41fc5764ab79256131485786f90a4a391c7268ab70c823e8c7254e479256131472383d6a15f0f5c37c871d15de3a3e747892aa0ff13142b344718c5a155c23843d7925641fc37c86331c9a0f5a840c3e309bd41fe37c871d168d2aee83b8aba8df342dc37c4effa18e1592726c63d1c993a3e2628e478a4a159a433c8671c8d159e31982170ace1f7237cc92b0a4a1c7431983731d1e131431e86330fba195c3ae8567042e2b3c4c88f6506f21be433b45678f563d5c18e861b0acd3a3e5598b171dfe2682726c373098a432a5e0c09108d92abe5578b2696ef1bc410b8b3e92573e94495871d00da3064036871d16962bee09089ee92572ddc4958afb155a04844c54afb92563934319837317822bec83f8b4495f71514319868f0fce420486d864b15f52f064958bc106f242ba5e0c63317823a3c5884e7d9fda12ea726c92b1c9a1c746148373168e151431987dd1eae39f486dd08504b23f9e3fb87a9182a170a726c92b0e3a18cc1c78b471e6a39f2495d0b712552976314859e92572ddc38e892b156604844c8492b9fce1c745bb90db21ca24ac5a7812113e524ae31987e10ada1f747ab83731256393410b8ef904b24214879852714b9393649582f10c661a3c3aa837316620e9429386330fc61e6c0df8e4c94bb305452e4d2d8f3634b2872c71d162e04844e050db8e3a1e7459f812113cd3f9e38e8633071e436c5598abd0fba3d5c7f38e32a1b71c745bb838f06e61e741bc863321b643945a78bc71b622e02872c63321ca0bc43f1868f0fba24ac3cd87551eae0e840df90f30a4e39360c985391c9943ce5988e3d16d543963198e8f162d436e7178bbc8ebf1d7c3534e4d82963932863c7b3218d2dde5bb90b78c663e7283fc21701a53d4631987f8982b17bc33b4b778c661c745718c1b1d1e2ce24dec793025d1c7654d871d137a01b45ba8b7709da30525bbc71d137a01b457586350fba3d5c5a08a991c651c764de871d17822bb45a28373042e18cc3f08f2d0ada2ddc83f8ef894bb18cc7a888988e3b26f42a2863314ba2ab43f087b30e3914ee17a853b1e1142ce3db87af0eba1f4c1ce8b710c151c7638e8a50a15f18cc7174a5d8c663a3c52e50a98c0616d2850c7ab1a753f261098fc8a137052c0c9492b888224aa83fc25906220d9c811c3791c5d3e1e17a860a9ea310fc17886330cae1c8c14c80910fc21ecc72383c708f93d26178847a9dff0bc477f4f2f8d1e1d541794f198a8a170a5dbc213176d2b16108896a955f0f4c09749bd89e62abc56289bc9dff072c8364bb79c663e1c7844ac589da2b1425b8ad30242261a562c637165526f655784f300da1e7456289bd02422eda566c2171597219c7844ac59dbe13b45668acb15893b7e31b821716271f747ab87ab15630c7430d8564955f13b455747cf8f9e0e72557c79d09e601b45898edf0c6a2cac5588aab154a12fc7608aae9d5b0de43e99063110d0e8e30587cf07452b2e5638ac11d5a2b2a76fc4b716352c4e5848b15161e2c4c5868ead87a612fc75a4e838fc215147a84e818a92190c2f882350b1138b63b488470b81382e25f8ead1cfd2ede2768bb69bb71a3c3aa86791903072c64086749b5f13b458d4c0987a63a424e5cb210242272a5f8c121138d2ebe1ea8e9096cb03e403e478b88820f54097878b0f22052c3df8e8306d92c2e3198dda8de318d479b86f095230f5475a493585c60992105c57700a2088a036c79d0416427c33c806c8f9f1a4c3ac420b95221f3c1058935166a2a9e31a8aad14bb19e4588899785e22eba49ac9350c6a12cc5858aa714ba2d944cb4baf8d1e1d5434b839c96e317bc1bc888696db0bd45604b6785e20bbc5384b6583963a0432b4b6385de182a5b0c4cf0c591f5e17887d696bf3d642814b55896e2f22527c2f5149d2d4e6708af9809e065a536c5ef2051) (ReplayFast.packedGroup 6 0x1426284836c8a8f44dc8968d3e800f0a3400780070df61aa43798905043a151c1e68f5ea277179c2bf51398a4a137a89bc17d1a7d41f601c83ab08d241f489ac0df00e144ce16f82828d333bf41bd8698a2633924755824d1ce544be31a868e9a7f35240bb8d3ea25b05ec6de512b953e299410b8a56a253083c1088b4a8e531bbc394512783fe0912892c0330129448e0838156a17b3a7c13e50a39d3e1ad27c2c2c31f0910461d78491082141a6019806ea0b7005c82d430b86160d5269ec085010634f282dc02b07fd2d7e016802b16bd40c60248229044617a42bb4fc186ea179433e4f738a9a16a42bc42db83fa0b6c1214f0ba1a606cc0c94eff81f20792656c5e119593ae628a850c9d6f0b8c1244eb18aae10642d14e838c4e14322fbc2150e1d15962a287b30f7e17dc2b24e6780a2438a706c68f0eaa36a6564839e9b4718cc74145838b063b4a340c2c10d0109e613c826d00d904160c681049a3717ac17d46b780ae1ada689c1ad02650a0624883af081d0676081819d02ad0816140827d040a175a656c54f0bb1237646e87548953145c2544b9981d201c20a6c24f029924de1be839c92630fb42f48fc2925b155402a492986e60da2479c5d308b5237639e88cb86120d5245dc73d06a9227e26684e690d7050c0a08cf88cff18a419d414d806e19fc0a6480f9b5201c200ec01d10d517de78c820904b20aca00ec5f7113e002c479880f126e23742d589290426007449885451e123c2c3db86410e6a22ec3879043119500762fb85fd003923961b88cac91bb203c49b889f0bee019403185a32062150449482131dfd203e00588f30bee019403185ad217a168a2fbc5f7126e002c27988f28bef24b400e85ef0c7e191c3f686931f0e2372119c05504ea3f0202ac5e5173100760318065003a239449485a5001623cc2d6893720d2428c45d401d91ba0bd406080d10602203c4968eb7003a40a449b85b90c7e191c3f6869300a9007600e9029126d007649680c101a20c0403188dd05ea399c2f8893111ba24b431f86470fda1a4c384800b11e60304068830105ea3adc407801d1252153c2f0805504aa10d468d405580160bd475b806500c2017c02a82332246344c6d18eb920b610d42fb8e0d1d6203ac0cf814500723dca891c5830c153ade03280631d7e3adc2c18e64803b1914032805f0ac200742d983c7087941a646e82f50182034418085610c8a018c18f91231262449483485b31cc9449603280630aaa169a891c6410a8a3c2c44f50a380ca018c03090a30b4e18a419f83790c9a1fc43ae87e911b9428e2fe89310a8a428c77f512187da3f0a09bc03b026d247e245891e838305040e044a581561292669c5eb19a521ee2e9887a919f179c46742a386e20a8a482c0e312091b3e07086ce902319e440851098a2a18ba57fc51b15fd41162f491089b3718dc6cd48098106411223fc317101111f623f866708f9447e213803900dd4476319868ea23719ec28a853e9023204433851198c0a19ca88bc2f51e3d445617883a0a227012c7b74f43811602247a151118112023c241510f82760cea886ce8f19ed000e071800299a3051c0a08cd0a21718a419c507fa1aa41fa265c4c709961ce283fc52520fe00ba884c553043e15e2883c1b10e71441618a8738a0cf00bc0b090de9993097c664429184be0a426c5cd8b20ce33ba396c25f1f2a1cb42e1510387ce132426f50ff898a367a87ec259131d3efe045808d06d93a3632f81989c6b3a347df8e349e8702fc0648f42a1c7023c87150fb86960cda87bce8f116d2bfe0b18afea1eb0b4c16c85d89d83153c2bc8ec100a215da47ac03f11e9082e31481f9041543ce0db810b027d43960dc87388e2b00a438a50e3876a00ba86dc2dd05053d467a88ab287830f0422c47318e620c721e2c62b0c520f12666c6371999432e58b8a77041e2b3a85ac2e10489056e0ad819303660452857d0a719dd3cee26a851b1692143422d81631e75057e0af850ca0ff0584871507780162dec43150399d1e18b27f3c03500dd2dee5bd8cfb207238aa750c3091d413e8e10782549f2b083c3874f51960e097c5a74ec18a9e177480285789d1f0c4c7474eaf89c618b2725c4cd16912dee7258b7a9d1f0c540174e4d85c60912725c253049a3402723cd231d5638b61288e729bdb3f84626c4d1062a18b2612c0ab1f5130863158336981318dc6644b7b9cbe40e46884b5f86360eda33ec5210cf9129629384a49693146c28541bd827a06f257fc4d50a1920be09e84e680430dd413a802102ca146c41740218c76153c2f282750bb2177424f8b5f08b20f04010808f06ea2bfc316809f056e03f40cc865d1692063a5bbc4b318392dd658b82f514c92d7e2a785e504ea177404785d906ea02ac2938cd31fc6113c15c82d9043e0c0406080fd005e05840ca4b578a4201da5a4c3610ce92bfe30080db072605741b54afd87a63aca576d0b5063921fe12c887e957730342208c2090ff10fc2e344c1828613021d1c06d09d20e8a1e2c3c521a91c762a285c0874742dc1d145ed871e0d421ebc3d50e390e8e1d183d70c4a01b4290837310fe17b403b487f80da0c4418c862b06e6073c1a8839107260d847aa85211f5604fc27784e711fe3aba3c5c5ef039d0f5e278806c874718cc1d183d70f3a21fc3c58c0f1846)) (q (ReplayFast.packedGroup 6 0x18a419b4e93891a06bc3bb4e7985ca39e271cce391d260a2c7204e39851a0a2471c4e8d8cba3a32243c0ef090d469602790e29cbb03dc14e8e5c881b10bc206503f89e60d2a7bec29b05f53dc601c842722fd20fe41f903e8def0b6c7b882b88d4710948bf421d849e07ac01b917f043a1bdc351423b847600dc7be4e3f80961e7a6bbc0791aee38fa7b3c48b08423d9a8d1c54f0af9468609f83291d5d10ae1d9842aa33f179415d4e8783463a1a8cec5370975466e2e99132a3330de433b51978b3218b22e8c5d10c59465624f85cf1d11464e1288b98a32312ec2318f21231f13f429745338a7214ca8c6c4210e6d462e74f8282a31303ac35b518789120eac2234f7d9efa01c28c2c59b0c59460e21985951aee10728c0c08505923eca6c0c3b71b0145fe0758070a2fb1264209435b86b60dd435a442b885610328b9c375013e06624ddc4c513752aa6270862c94070dc48b94a019772288c0918b1693133a3c19c495392a6262450181211401262608e811f1551254e4c489530246260a0afc51b02bd311661f896b1889416631d90589c7f006c20e4c518c720d2c628496b809e18ec31e83b51c7d25464b58975024625420a6c3af029945ee1a58338a2f318e41a18ca88fff013c3ff5177801a103a8bace491ce6093c69151739e8206e41b3501da03a33e24fbc9f722e527f6316835f0bb927de4fe81cb038e27da4feca73038a27f28b9c97912de07244a85171822205aa8b7c81514f545b60258078a2d703ec03e5169803200b42004e6186f2398214ac56d0529459e1788698a223179c29183f322214596044808d0e91226631988989e3b17ac78e501f811e023480f516384be1a628b0c1c920d9457e355915d8ede0a028adc5e721e145661888fbe90cb219484e4ee3811a022c1c78ee2a0df0234045906e9f0715547c14403880610f23f7c5e70fdd455e016802b063545562f38576934b15344d250d98a460fcc86c88ce9fa3028c1b885eb057209c47e8802e82d30dc40b4827121dd05a6017816921bd454e2a7802b04ea0c6402a81911e82127c0b48458a2a302340478190999f17a41fc8ccea29f09d41b882a3015f0ae407b80aea297154c10f88cea2930f547fe5017a02e311a8a3c9ed0966275a711ce23167144362128427221a32d280bc4251969388e1ea8b3083e307ac0f8831c847707ac127823a955b298c5a0821115592bae0288e2308012a6680b8a9915d544fe10989fea23f4124140510d996201443ff42cf859e0b0464f4fa383d63a6616082388ecb1dac3b24e3f88e6100a380c0e50502119c3804e0f81fa0aea566c0eb223d27ae5218123182d1ffe31d863d0ffd27a64d0821713dd275651d8121142126ee27384eb204116862d085a7082e16ea419cfdf1f451fb62aa85fd0bb1155e1bd8efd073a0964707452b8a560d042ab456585ce1592359c63d06ea096a295c6b313d225e43f6899d12f2155c41989eb0bfa26ec1a582f5110e0de42958e3e90671acc4f485570a8a3c243d687b70f521cd438789af071e20cc84282590b8617bc443834a9067155c1b8898b13760d2c17890b28aaf155c35989e9106627b431c867912f2267410989d50cda2b344f58f090f6e1cd44f48979133a084c38789af06e2262c11282fb13760bc471d4e3f871e4522566c83313da19e431c855713aa19b435989e912f2267410985550bfa1764443825906f20d6c4d783091d31275641989ed13aa39944f549d58d6627a441989ed0d0e25e44ce82130b5a272478487b50f2627544ed83d32295275641989ed0d0e16b44e48523137f12c44ea49a585b6169a419c99d0d6627a44df8fac8aaf1acc4f485570bd6262c2f189eb133a2b3432d8309060e26bc70089a48aaf27548868e3f0cc2196c20b855713d615542fe91470ce5155e71f86b313d2275441989db07aa199c330865b1ffa1eb43d486710cea139c89f81bb0056155c5b0914d866604fa8a3c417228318b42d3824383fe090a89fc5bd13aa1acc4f485ef0c061c7422d84410a16278271fc6b313d2275441989db07aa196c26689e1227e27ac2a284411ffa1eb43d48e3ea27f196c7edc5fd0ce13e0e2fe859e937f084c4bc47df80321f7a419c9d509d64432121c2e10662090a3f6c21313391c261098fac8d6725e4359913f0a9a179c2bb83f313b618d484e820907ee0f9400e88330c761c24177898b208a26746818f83135d1c2638489ed205217bc305801d10661acc89f854d0bce15dc1f989db213a0fdc1f283c70c761f4c392812f13c21464266862f0c5a3ccc4df47098d6644fc2a685e7213a082432687ed0e121a4c8a082550c1608bc7ed46b3a29e27b48a69147227e1534318868f0fa61acc305514f89e6453688689d4a28f451c4dd514b825e278428d8cc4a2931c3c4d7514785ea25e28a2c5e90af1450e07c81dea27f44fc2d485ab098a13ea89fc5a913da25e42a6864d0fe21d743f3872f0c7618b4182913f13aa45044dd899d1a32450c10488cf13b5450e85683a5131606fc6a98cc4a2830bd44dd513f8b56443625889c8a0a744340174e658bfa40a2718c5fd0b4133fe718905319fd38c67188251049e3902718ce3104a63992328c651069503a602b80e9057e414289ec02d004a007c00c837321dd44de31e85170cd944b628a852102d934fe333866b056d) (q (ReplayFast.packedGroup 6 0x1cfe3198eb28c23004432f8fa5142e2cfc5a3867506f20dd45088b17039236841b88b0706ea28440a7873d06aa184434743a19f4a004450b83710cbe1f044ac873f168e2c5c59f8b070392053c33a837916ea33941d0861111761d5239fcfa506ea256439f8a011f4a256439f8011178636be27584b717551cfe3e0811d142e3e944ac89e706e226cc0a7801113da18dc39f4c81823a13b44db49598f8225640088123023a13b44ed84ed12b21f0408e812309e612dc4e24ae19636258e08f899492b31f042798959132a047c6d7495986ea004425b84ed1311214e4ac81e11b7a194c6e1473b86f61cec18547c19f4a00441ba896306e20dd47d28c811bda2b842798a1910ae214c3e08a45227e3f62570c3750cbe3e945708ded0c6e1a3c40984b712b932061ba80111f4a258c6408ded942233b627984b7141132061ba80111f4a258c6408967024228ec27584b71461320632f837500223e944b184f3068232041c34963941a290c4b184ed024228da640c5a9190212dc4fc4c8186ea473425b8a2c95c3288c503895b024228762768a1c93370ecc70f841c933317f435e495982e2044c015895893132cd471c899c92b3479c0b78d2901ae20bc0dc91f3083923762d5909c8f8316ac3e048138eaa32023e0c6650cd241147e1854d1bd91d5e2a691b283db03940f6439f91ba0e7a39fd1611fb2195c60482e704121b9c12c82b101221f02394d04515c10bde0658e8f0e7d03b607682f70e52075239fcf9313111c9650589d90246266a29fc4951f4107b623384890ff9004667684e909e2285c1b8865f002207b40918f91023a27644ef89ad029e232c832873e83db07b459c89990cea07141e4c3790ead07b67d2811f1341004667684f106ea19ac32f8011142219d432683790fe21d741cf81bf0a7d0046278837509de33b42748a1706e2197c008811b9f4a28ea008c0111f4a28fa008c95913aa0c2429b81250242046c33a8817102625741bc864d0fce1fc439787250eba0c74097839f073a0f24076873d06aa0d4c0a881ed002133b6274837523da28746768a06a3db13a48f691f5824604744db51ed89d22c344c9c11f1325372627889d59b92275408f811d167137264ef8967024626826c8c37b1eb90c2e1bd830a988719ac32f862f0cea47b46214d8590d63642565c30904262b2a66ec6350c6e297a50bc37506e247b450b47c99ba236ec6e48d850f9233728f9c665230a0cfa8f6c4cd0cd6199432f86710c5e19d48f683950a16127c26185cf23ea139a50bc3710cd6197c8f9862e92b347dc50b812112b147de091811d135947d62cb8606a3e719d4621c1b9188547c616682c91cb147be50d81cb145547b6266862f0cea18b40dc9170a3d73fac8f4c4c30c5d0cc619886728a23161428851e7822205c232ac5550ca92c968e78b24a32b0f0c8ca40e9810a03a279dc0291e750e8e2b083a28007069c001508d892242328c6c465230d44ee245918ca103148c8404e318aaa38c2834c0df20d144d60199134833b05dc0ce50678cf644ea38bc5e10e2d34f60408d3c82e706dc0b941d78842075a23fc37320cd07f60fe847e9e77005c79d470d857e1c328f2c31320254316862813286b3175c2ee84a106b1478e07a87128c6318c431b8b3e826b03d409a5125851244928f0c04f076a11cc1ff51df85be174c62e42e18a62079c374424985c209225a7c6310fb9086e10d8fa5169d477631f8ee0a0eb0bac2fc860a968b18cc3f08e7f0f6618642b14b25a0ea01b210dc4f304362d1425b8b24a0eb17ac78d4f378ac216ca713c2451d86154c2bc4b498a3e01da55bc14f156d2cbe7138646843719ec10d49b18bd626c258ac63b20e9086e10d851f165e12c42778b248437086c29f835106f206fc3ab8b148de70d4473c81ce843713c45a7405b8c66150c79b8fe8800f09340f5805b051a00f404086fb000e1aa4379868320c2046410d4455969211540af80da8127024c78282988cab17f435e85df0bca19528edc6330c6a2f6a8ecc5550ab20a0a8ebc0fd03c9475619c833b05c2449a0a2cdff1b320514680424b85c2092a069c44101a617028e9c5432371418e3499062a3a307fc72651cf8bc63c6a8d1c5e1234547361098ab096270bd4525486d899a21b2558c63716251ebe10b87af0e5e2ac2265c5250332063c1b984ca833f067c0e851cb823a048450e4aed86122bb28e4c5931d6d44ee301867095130fa489d45858a1605c21e7c585079e2a22542c091051238d253fcb2116320f5458d43cf950a16141e78a7e8b0b161454251c7890a1464230847c9887310c33a4e038926380a8e2c6a3091641e28e1c04d032d078e05f80c903c5470612f90e69bd70dc413a9153004237aa6fac5dd0572127c6fa50918bc642428dfc0491edd46f62f2827506e20ae28ddc6371e3d3a2e7458e57049e34d28dcc3d50ac5251e2a685ab128d1f3e3e7860aa17742ec1b34e39823e04845064a0b941628d408e8b329417047c0908a0a9ac72bbc2598adc9aab38e46b58d55050e358a8a1c1b1228544161889104999318dc66451b78aaa153c2d851b58ab62d8214bc093052d46ce2f4857ca36317bc6564f359e6a41ea861c2f5218546be2f282750bb946b6228874ca35700bc78083e3227146a62f185eb00d9096e1b9863d04b530962f58c24a34f) (ReplayFast.packedGroup 6 0x17944cc88c311ff2f548ee8bd0918717944cc88c311d32f945eb8be70df2398a461c5e5133216c41fd88b10bca26641adc35b116b2f848ee8bdc86b70f541ad48b1916a2fe2102c25906f208144588639214617944cc88c317962e146d08b189187476c4618be511d22f5a461d1db118623a45c38da1163523a61ea87f71cc63f145c6898f1645230e5c58da1164122c610282dd06f209648ed88c3116209f4101894311fe23a24a1d0130cc2266247fc2dd04fa157410185b111fe175c330862c91ff17446308cbb09fe32fa458d1db06f2230c00888b091d32f945eb8be711c70f5473148c397962e140a78d24916317941fd88b10c42175c2fe85b11976119465848b18bca476c03b866d0cde175c35e91b711862f945eb88b117cd230e1fd835b07ae230c46ac4b317b1230e1ea88b5a3ba2fd2102c2dd040a19842f290bc91631be468a435b9dda3bac27f8dee840b0b741fd835b04fa081410185fd0ba218e445a435b86f209648ed8273116218e433c866d06b6285450486cd131d22c61fd88b10c42175c2fe88b58b6232ec6308cbf196213fc5f286f917ad22c61bc8259112619bc35e91db11621fdc7e2898f171642dc5c848b1964e47745914893802219b2446c3711d0d21c61fc84de90c743d480043d797c20f5c5fc485f8c5a0abe00582ae90b317f449648518fa244743e9483784b246c2412c5e50cd90f6e005885910a209c426943538cea19c41bc85ef06a6186c2e14223a20e0662068c32b05b503061b1816e80c703f4661406187520f6a02fc24d186d007e2f285d8803b18f428e8076801700747f7800a8027145c4a1400b803e004c030800b00c6017c06080d105f2088c67f40cf9bfa33e41278e0480c3018c02f800b01a203041808825003a217c03082f5106e0d2c0678cd12039033e06780c103ca0f240ee48378016018c02f80d101820c048168cfe904b007481f882490530dcc85548219f1e1a6c8c947f98916103a3f8c4fd08b119f62f486b28017002c431867d09e621c233ec01d0c8a0d2a325c375015617ac15d43c986ea17a433e40b5816a01ba032c67b0ce500761e4801d0c9620a200ec3c9003a20dc31a80650ff22082395c1a303a10f261e484ef210d192e27583c880cb019403180610e56139a1e4c8b1003a23fc42f81bf00160f2432588b48793018c03083c90679192e449864b0fe21d746df83a504120b9c44648b180c2017c6c58824911b018c02f9076803b13cc343801d0b520344060830100c6017c009801f045241da00ec68709e616d406880c10602217c06784f1003a0794685907290bf2354474888d1fda238c7c980d10182018c02f885f06021d4c5bd87e704121cbc38788c32062410c45850319c6622327f6cfed1f260344060806300be217c1808e469fdb03440608013003e16ac42f830104523e4c031805f16f51ee62a187b891d313cc4744fdf8aaa3ec62fe85a69f2740fc46a4f2984f60db2743c5e504ea22f41b586250c5219b4740c66f00a9398e3198d1494bb18b41b290bc926b18a431585a3126a297271cc5d70bba0b7c85e4231846243425b8cb71073937b63298e3a8f4f3a043d3860a9b8718ec81d8d029b5f154c0fa8578955b119c3e1477d9ffa1df438e40f181e2149c334848495332a645564da1829e3022665c08b1995353e1438d4e8d871b0c8df4d438102021c6a1436fa20a0dbc39c4a1d8a7228726bbc37106cd33b6244846709763fb404c4c819e02137a24cc3a9093113565b090528933017424c8fb089a71354269802e8d8701243cf80c51d2a10dc0fa86c30b26166481846c38d8610cc64046c380921e7c0628e9503ea1b0c1144c8180921e7c0628e95086e07d42cd9030961b295c1788a7688ef11dc3894ae1a35e127c02a4a45809a08a251bc1ef058e099a51ac5e50aba09cc2ec4a1f86e209d43a4436fa1760dba361c5ab0d8523ce24f88f2886710cc8c18595005a35dc0628244870b020c1c24a1d891203bc7438e62942f06e41b091708d03109434049db8c7a3ca20b3c1670c5d26b610b8fd8934706ec09f4993810a0afc7d94959a11a4104140473b9fbe095a398c21315d91a5e24f86dc8c230f1c8584563872a44621cfc14b073d0e86104873080230dd433580111f4a0e84308873b0d2e256451d8a430ac629142758a31124612bc51945638c6e1f743d58a470a86131426f83c70ac5256639d8fa506ea135c4ea4853878e3a421f4c7d507d216e234bc0111f4a1cec3088697023a27b234bcfa50e7618441b88697023a26ca34bc73b1f4a285c3088697023a279a34bc61112b2053c0e4865f0d2e0e7a39dc9590c22004450b837506e213b44c989db143a047409181c909e626b439d814f10a6268a39dc1c902461cec4d64a1d86ea18442768993096e287409084f3144d2876279895c93b7285c1ba84ed0c22276c51a812112c1276e2768611142e276c08e89d893b7048c308499380220dd430884ed1326331451b4993824604744ed49598c223e94008837512b2287c5e184ed02462ed24accfa512b2264c6d78bb893270dd47d28959132632043084993943a288a4acc61106ea33ca45dcb0d1326281a308c3750c2213b4008895911751cee0a7873a92b3262427984b715c122ee1ba8011141a33b4308417182e205bc69481130056035c3e0c41d09cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c40147b580163f423c8c00b1a051e3e00590ee88ff002c23f43c580160f123bec00b20fd1c7e00590e28e13002c87b46f980163a3a357c00b21a91a7e00590de8cab002c823464780161fba253c00b094d18760058fe08c27002c6dc45df801638da2e6c00b11cd12d6005871e8787002c48340db8016036a017c00b005d0d6e0058f0082a30d6c0a889b502422c220a8c151096a0f0c8ed89cb0bbe17340e48e0c8b9b2c7c8e68a7c89b3048c4b14153838a0e920a8c3c30c72054433c84b5164a13641b991db02a61f7432b8f570e4617343ce83d50c263a445f84613a1da2c7a2e6cb1915a2085c71e8ef921162d6a0a9c3c30c72054433c84b5164a13643ce8153163204844e1415382a2238c3098153024217320a9cb1d02a6086a309c859139a048459145cd939e054c4e344d98c72054433c8b2517da12cc5e744b589e20f0a1ebc7dd1eae38cc1a9c2090c96354c173892a80ab0abc02a42439362473c1d1415182a20d6a102c59709cd05461a981511436048c5844151840a476c1eb835302a2090c28c82050cf218e42f58c430cd90d4e1028679048612d40a891db06a6136431c8f1d158226b458444d9a3b6081412186790c723c741ebcac91c5e2c4c78f43538cf218e478e8ad50fee3f143d4886d17ee097c1a94243840a13c412188d51791090e10284f104862e842598ba48487054425a82050486476c2788d9706f238bc1eb8ad102a213348ed84b5040a0f5c5e68d9706f240a42f786790c72004426c851b1c3a289226cc50b0cda10fc2f2889917a50f5e3fb8fc51b2e0de41ea8e7f097a18741aa814b0a1a146c7ae84b302ee28aa121c205179e13c42e64205896a05448ed8243040a0f5c5d5861317e6136456c8519099a21b42858bff087e097c61944d997c21fdc3d48fc50fba1e3c28c84cd10da18bc2858bff029610fc2a285c10bde19dc1bc83550c3a13641e3837911523874518461397561a3c3aa835106f2359c88d43d7a16e090a102c3d7040a15965ea84b317e50f5e12191db1f3a19ec8ed83d71cc61f745fe87ab1fb63ff45ff42dd850644cc16e8672879f0dd405584a5032e10fc84a415186b60f3c0a891db096a1594309864715823b7c58446478cae1cd45958aa52112292a309cba716562b522b2c6390cf23c742b28b1d024628a22b2c6390cf23c742b2846323b6184c0a784bf0fc21fdc55b86931eb23f143b490291b2e17bc1bc860b11960d5c15f8b09112228747ae46138c723c742efca09239a27e22b2c69f164112d65c58b03239a29a21ecd1cd15050f3e1e18bdb17c22c6c3848a7a87870814593812113a1098e2f580ab0571098634985650c15090e7d28bf8840b476c7ce4151840a05445e98bcf14f22c2c1098b1882a308148ed824302a22f5c37c83c282a3090c0a8826102a6110444c85ef039e2352130c243040a382c5ef4243840a054412191db17b62fdc5f28441097e1fdc86487a9029e3f9451683cf17e9090e5c78b8b170e2e240a9c3d5088229b43be415182a22f5485b8bce82a308148ed824317ae2e1c4788bdf11de2f6c22087f71d6630cc44c8fc5079a0f6413182610bde17cc25a8151219218748cc835482a305440a98f8887873acc5f44243a3b6081412183c30bbe1f843ee87b30f1a0f547fe91b917fe184c32345df97ee2f9425f90c9029e28b41e7c3cf0b9b12cc5f643cf801623dc33d81cf20ce0d4417289dc87872e3c5c58b89097e2a42121c24307aa398c7598bfa84872f945fb8bf917ea11043f94205840a090c73281732052365c2ff90e50056044c3e042438b9a23fc45a88b107aa398c7488be6840b0f3c73283c306b6081425e89cb07aa090c26c87910f66426454087311645090e5c58243170d0f3e1e785cd8b76169a2e5c9491f35169e7c18e311e4219521e7c8ff116a081425e8ea91161081610283c3979e29e48e68b18840b08141adcbdb14f6473458d4205840a0d6c27884b317c50d6e5d789ca84870f541ad8b88840b0814331865d0cce090c2aa85fd133219cc7909140848723fc10288b50b620fec45883d51bde0f0c1ea83cf029e398c12143c39cc62f9a121ca2f0a4212cc5f74205a3b6081479085cb0cf243a422c83c3048617342d38ad116562e822d3cbcf179218e42f285df0cda29fc1ba81231449090e31c862d0bfa169c12188868b9b43a422c83c30cf2476c2e686af11262b4c3da85c9110e0de47178ba28f6b2b4c8ed85d90bde1f5c5d146af8d5e0f5433c89430bbf18e42f2866d06ea177a357c67923b61abc56a8a15174d1abe31c85e50cda0dd435745cda1d2116401686790c72174c2e688870cda004435a45cb840a3c842e58bd51dc218fc3da8bd08b97081479085cb0f6b16ec7c145cb91d222d45d788b0879f0f541adcb8d213226f43da4205a3b608142e5835b0cf2224c55c8bcb17922b445e88aaf179e476c3f087b3102a0f3a55cc5cb0cf2224c47485cb23b62b5c55c8ad317ba1f843d9916e95af272c5ed4a1589662fb4461c68f0fa61e2c3e848938c72179444945df9cc62c8c0918a2e86b708142e588ff0b960fec1ad88e88b9715542fe85de86b716c41ad88b0840b081446186390cf2221c74f86010b96224c13e48c3840a2b5c47f82051186285456bc5fd219a266250ac8b1116a0f544a1ce631e722b5c10b8b229187) (ReplayFast.packedGroup 6 0x29e2111c525002e088a238c3e70df2402220cc471005e18ac20c84e69cb714547f54e5187e20f8423f4e3d86e62d5a309c6af0a4a184c0174e3786ea18ec5ab4e2787da2ad62d58ab49c4b03ec15d4b5f86e209d45af40ed85860e6c0764e219442013c8de4e1d8a9e3ec470bc5911e4222124bec97f12d225f48e0896c9c2b06b48624e0b995a221413e80d90db936e6118843d02a134be1398b5e961b36e45864c21984234bc19f4e05a2a236fa1cac397072937f682a8f47056d28de77d8fbb146d37d64f3844113ad37be66c90210bb5081631382050ced36e617a8db88f5b1eb47844dcd940605b20cdcf330335370e8e18ce09b7f18042ff80da945b28b47254db985de2b3a6d9c9f71c35363e21f8190977f084468140d38a92053c069450f88a2146428743e987d2468a005cbbf0015363660b83d518152256111889516a5361e2f88f0e837b036c1cb81bc9b0b42843ee4d819022181a6b3c0bf00f129d63198a749a93189c2ad83ff09bd350e2ee85d70c02395255bcab70bb928b66fc8a2c8fbf0dec55f43b78fbe0edc2af422d9e2208b43394bf597ea2702697c4d11fae19d25fac9b306f626a24dfc9bf17e91a8e01b86a282c73b740b14895809e2252692c51709d647aa685cd0b1a4a072c5214d259382342c5114cf199e2109c7104bff97fe2f542208bea8aaf1a3c32b87550e8a155a68ac3c7213134261b381b906d933ce66c8f770bad33be71789c097fb34244b3486b97fa21aa5edd0f30951225644a8222884733bc2118e14912b02c406187388acb306c5ed8b94815f02bc15945119dea1592229c4c90a2e33cc28884531129342e0e381c5178534264f681c91381108e2118e169a0718cc6e64cf38056145c22b85108e9b113c3a64cd18c56332e21784e69987113c0c842af8bc643c41574cbf9b1e00ac22f4c8197be2a8a633c4ff1a5d31862128e24988711cc15b85d51b0d2ff60a38d848b472aa42d1447199ee11c40174bfb8aaa23ea5fcc02b08012fde25b84b1150d21ae4358cda97eb270c25989c8937f12dc4df4bed97da34025f7c05107fd2fb62128e6c97d3037c0738d4897cf38ac6ac828b1cb12bde14d8af697cb40ac0ef4be381ce07525eccbd92105276e2f389da97c3348c2128ed297bf2a2c2208a9697b7097c5714bd99d8e429257ec63315f92f4e16c860697a342d419d4bcf8e0a095a58ac51b162929e63e08a788017436488883f30a46179c8818485009a002c8a580ad018e11847a7444d8c96098c169918a82c7152c317844d02c600ba5e6c08d01123d2a5e5c63b0bd22d5a5aec51b02ca3a0a1e7d0d907e6452c110800a825f0f3c09747a5811a022415c471d947234021e5c5ab07950b2e62a871d0f4a0b2c5ae4bc986f61fa21c4ca3907120aea5dfc3f300252ebe0e59070974f153447d4b8f8c96018c1314a098572363415d49b799e6472c4db48e791521c7c61244d989b2239c50449559ca225524b2c9651b66319c5df43bf9c3e0efa5c6cf810c090f6e7da83da8487149c1214b8b81be4492299c48d0a652ae620f910c83a703bc0e946479572191a459c5ab116503060dc80c0971300ac79d4b878cf6292a55cc55115712e160418d42899313248404b5f9bea17625adc6330fb91ed605f87b4901f015c4074455899a1152590c2d51c4d2a1621291c494830b9c54244878346121a299c1a30a6508ee127823a944317948a747618c6e1d820e9c1a303a521fe2f08ec082d341bc0b4478fa1ba1e3a252c26310fe12924b2ca2112ca072c520495592aa2832589cecd08423b4a56bc62b15ae3ae22efc3930722177a1e7c3c7079d0f2e7e983cb11651816833867b039e18144584a6f949a0bc45374b038cba19d2576c161005d06ee0dd8674926b189449a4a2d945a133457f8d088c270dd40b0847f032e3d040c9809f0a7a40643094ad7942e0d421ecc63d07b12b5626285170a152b4e31d85e716912b461ba8b1495730f948aa4ab78bfe116253fced514fd1b5605586d4955f00bc3e08b60954b145c7f5435b87ce0d6a548c3f322a9134e269850a8e5317a43944a818ade135253fc24505aa0aca1adc54d07f20d6a53ec63b0a9e3132450c2451c9a228253cc6f911f5082e314820a94d346fc889857e8417082c2bc4a4b872e19d2517c4c509cd28b6266815e94573f24530435b8c7a0d6c3f74395872a036a514c011057128961598a45056d166e313859b09cd28561c78828848309042d146038c0a180c06d44cf8df21352119c371046511c62678470832b0dd4055852703290f3e29383ce93f318cc7af49dd877a16324e5c01113b51e563ca85048f5b1eb43d48f1887b31314238415182a213b41ec49bd8bfa19da4d8ced31ae6075c76649ad841e0844590496389fe25624a4c94908ce11946b649499d9211ac6b842238446065a4a1d0e50ce923fe719820911fd24ae10b8aec920f2d7c1ff48ff9aa6396c325426386ea098a47bd05f056523be8798f0a91d306e487048e789b239ea1eccfa517f20f64593400b8016320246ac00b1995134e00584d289ab002c26a48b58016370a17bc00b05ed0d6600583588e53002c39446f380161bca22ac00b08a922c600589dc88e3002c238489380164692448c00b1b0120560058e669007002c73c47f3801646aa0b4c00b02d11fbe00590388f83)) (q (ReplayFast.packedGroup 6 0x39aa592c3b511e6116c1ff8e590b7a15d46bc8e2a826f012c56984671cde0ed409b4ad3920a3d14715413795a604dc2ba8e2a9637477c72c4af389ca0512569c3ff1577118c46c4aa19a022fb4213861f1cd5289e6ff81471a0127ee31c8679164927c60cb82591afd0e7e1bd839e8a1f143c036494b9f3641142d7841a86bb197c1ae8ec0911b089417d8e4089b313644e28a27023a2c6a414ce8b208633fa3afc9fb14be04744ba46d38a92361a19bc6f9066d191e70286068b8f354c3af83750a4e02ac0cb864722a218ec2a785c702261b4a3c7cfa5178e2e041bd8b9e8c8f17a471b852722b64064612875f08c21e3c57f86468f1f22a42ba8b8e8ebf00b4015801b11cd171e67c8b8e86432d3419089f086a7146c0b2888c86432d34615875f184e414c2e38353173a1d7c190806d1c062f144a58b4d0d1e195c56987550e6a23fc5bf45c7978a0d4c5ce875f064201b455082f5169a08243c782591c0630bc8dd868f0cae1fdc1bc87550e6a1ea41d28e33063a06fc5bf861b1052354c55d85c68f1f0d4c5ce875f064201b47018b4d0f1e098c1048e8718e62dfa3c7c75f20dd0c863af8c2720a60c846568353173a0dcc84f874d0cde331c3c74a4784123c1a190cb4d0c6e0d4c5ce827b178a0084579854f0c76252c5238c0d0fae17bc1908cc70f21291e82f875f969a3e445e291bb05ea2a821a9ca470ebe2d3431b8bc520e60d4c7ec5073978a1d7c1ba8b4d0c6e3f6432b82090e8a41cc7ae91bb131e06fc17382591dc2199c159507386f20d448374e0f8cba196c1ba809f1c1e45ca1cfc52701560dd46a98197037e0e7a837cc0d20bf12cc6135053896630323afcaf30ebe2d32701c63716991d7e3af8fd8948f2d344f8ca47023a27c2615cc2b239a2a826c7c2591b1e14123dcc20f21f11d7e1078aa08ea7284c0918b6e88d30eac2348e030ebe025a31fc63f0f721d4a7bac0851ee917ee2fd8446a08f05e46b9501195562aca710c22518ea2a7e54f912a88ff331c23f4af185de3c1a54fca9f225240445594a9f953e44a45784ad386e62b4c1c7908f210a0584663847f04f609c40364aaf8c762aba23fc5e70f82440423f4d77860a35da5afc5e90a9e008413a91a316be46b47105043a0022f4a33ec6790cf920ce1778235106641ea148c2ed052141066748eb28daf0bbc148c20f05221b5c7ca4d67802a359a81dcbd90652139a67cc221043e00ba630cc6119f11c26384813e81cf18b47998111102901ce0738072926b0b8c89391970b260c9c49a5039858209348604f3788d6348621086ab201a1dbc1d48f6707ba160479b400783d6093400382c1046d347e279807d1ede030c00b813e961716a48a2473f9a3e348427f8cde894b18cc39f8b0b0fc20f1c10487bf094936de7728db71e0d40ce45e8629235d40c61f691a284c317c41304cd78bce335a45ac4c507ce0fe445a42118422299a4d3d013134e1112791c46b1e463d9a816c0c501860e62815c0e3132540761048fd895073e945415013891211943f2447d81e611f26d6c3611b594026363876b092e45dc03442ad855a370a4c2c2ef05ea2612137c26f05710a9e15382fa880f282420382b2a00303648194f5f83323d7c0cb4e9b9d36475a5fcc01717f13fb680a84589fd74154712807c9fc30b5c4434fd784923adc4434fd3a3de071c0e28ba49fa316c470d4fc99462274408e8b269a3b015c02e8d1c9dff197c32e8e8d032e06c477f49e993d226427ddce6d092e39c24a7c8af129e222c750c6371d4138a62d483869c2338a43048e1092d325a4178896e9f3b0fc41f08f9d0c39018e15c8063057536066c090289f6b42d472688869f6318ec31385511cf5191e822802f0442191a73dc6f91cf600ba7cec13b1a060bdc1224d958bd208841fc8d949f3717a42a9821f0af93e4e79988e49ebf06c48eb44718c7615ac2384f4f8c7219e478e4ceb862a33aa7a5c7150c39114626684509e83152478744518c76153c2284f3b8a9e4242772cee516c53c6631a863716350d6624e83589e2315dc2bc805109a9132e265913887ef0f941fb86f888e30fe42384f0b97060a445e34f0986e2423a780c2091dd933961738ce495572b8c0918a04945728ac7e482111555260e4b983d512e9120e24189828d97138c365498392d2084c4c14e39829e2cfa465c14f1195340e18a910e88bf405422f4ac5842e340a228c4511c71239674f80ae8ecb0c441c788e48907085c56240618eca0182227c5230e9a0f8c227829f090520661c788189df718ac26a4ef58096100266ac527014e33521f5c527014e0faa776cb8f1aa5143e0b2850e9b4f369c39c4ce9805a33a2775cdbf04653b8684d88ca9dbf43cc09f831912510f161e2836c9a1318cc10b8f068bbf178c1b88275237a02a4051874d01121abc3c78d090bbe36fc22585da9dbb09643f64ec78a861d82136c26d01b524b62f7892c9b6f17bc12c8db6970f19ec5c34ec180220dda5c3cb871b7e19c2340c2510d011d362ad874c8f6b148c3da468189161a02392c1750e493ae617081d29b9b17f40e74a2184ea288471080170036004c75986291b9a22f2759d1af15c21162754c5ef04653a3e8ab9014962b0dd458a4e8786e64212269c71f09a539ee09d91d499db03946764e5b8a2a47a472d4e798c4e44e2733c3f907ce) (ReplayFast.packedGroup 6 0x1aa489a82ef0129067e738848d0136030c29c81a303a639a40cf8d990a5e1e8c7d381c085c311ac73e88f483a739c429c81451ab20b840e9839b1cbe03ec2988d0085c339c40d18539091a0b820a2ce71091a026c06180f701ea397c6ff8539034605140cf8e6907363ae20cfc10d2299051673880f51bfe14e407b8e5f01e6340409b80dd018e36640a2819f0dda1ba47e59009159a0e9c73686091cd6187c2c88e74890f026c314862b018a31ec142828914ba39621d3cd01026e41a40398d5901ee391a161cebd1a010afe15f84ba82f305e435542bf8f0e05e63b7913a8137031c63d809b014639b473980c1885e13844ee40a39ce212cc0518e6f0186031406385391bfe12d46ac80fd1cbe0304142828d051238ac72c91df1739030606180c5018e14e46ff84b51ab203e468080fd1cbe123409b87c30d561dbc7e58c0d0d4644ec2098e6b0b0215d421a85b4814714e46ff80fd1cbe030c06280c7096a356407c8d01091a04dc1d780a322be2ab2051c467026e0314142828d051238ac72c8c5d0b7a111c3bd8fcb05de44d204dce71091a04dc0608e6d0146356404d8dff01f203f46808e5f006604c47378467100233b41748408826303e4680803301fa397c1d3848d026e037409884bb08121e145bd86a90f860a141448b1a826303f472f80f901020174246813701ba031c06180bf18f6118c23586b9141e39ac72c83b50dba0afc22d85bd02621c447dc900f1f96400c35d86a3035236640288dcb02161c22098c289057e01741338d7903d2003c7158815026240ac0d481ad1b96042c6cc409b874e020402e848d026e037406381a30136121c7d990030f06089c7dc84bb1a02118c233846b01f639bc7358e5f009639cc21c8b2481370e9c24681370a62340407d8e5f05860afc7348e590bf61e1c3c2876f0d52026c1408e6e8137037406285d30d72241471581f718ba466c142836302f2026a35cc46308d623cc1da8e6a8bf704dc06e8c7b0976118c23388d91cdd14c60d1848d026e037406382270f0e1e8c25d846308ce11ac7378e6b231e1b72113c1371f96089a1d3c05d091a04dc06e8e750c12397c07e8dff074e39bc1d78467097628743c387850d721de42fd43a79cea182472f80fb01fa01741d386091cbe03f46ff81a3091a04dc06e80c70bf23c8c73586b90f0e1e8c25d853108c61eb627e86dc8d7304dc3b7917c874f34046ff8081026e121c34d8227828e41a2051c0c11cda39c407b8e5f01462e7473783af01ea37fc07b8e5f01e6340402e8e71026e17bc1d382271cd50e9e24680392026119420487870f0a2874129900d0ef20afc1ee87ad2319089e73783af01ea37fc0d180f71cbe0174246813701ba089c72c81311325089e0278e6f01ee03cc06283a70d460a7c62e82270aea21fa351cd0116f61a8c71543a7875e123409b9078814703d46ff81a301ee397c02e848d026e0374051869b0d4a3f2c3b5878913261ae425d86091cb20e9c23188f31ce9028e07a8dff034603dc72f805d091a04dc06e8c7b014612ec30484631ce639d446c8e59057e264c402876f0d71236680a88f2900b03dc72f805d01ba031c00483a9200639ac7dc804f086a2c9235cc137091a103a051c0f51bfe017424681370f0e1e0c3b780a3100a121a051c0f71cbe031c63d82c5057e39d472c85d30146405422d40a381ee397c15f8e59058a39d407980a31a010306738848d15a6030473783bb11b2356407980f71a02397c16282bf0d7239d472c878711e63f2c051c0a308e6477c7358b7b1ee123667388ad3018239bc2468aa10d561ac47e587890d72397c07e80fb11b23402550ce7115a6030473783bb1542340407d80f91cbe37fc16282bf1cea396455d88f295430304737848d15e6397c07e8aa095e70eec09b82c5057e1ae473a8e590f0e23cc7e58463226a0ba43e14aa1818239bc05d848d026e037446c869b0d4a079c3c4919082f305e46e548d980ce04dc46c40c1891a04dc55087870f0a3f2c80687790d52030472f80f701fa03ec6ac8d0111b32bcc83440c1826e0b0c16282bf1cd239d472c8b8f1ab2119c0608e6b0856303468080f9088b23646ff40c1888a23d427e84ff02ea03046e54c0d9c5a44d25c7c0f31a0239cc73a8137085639ac01c84651ee20eac8c683dd04a61eb2550c13701ba12ec23384651ab239ac07b8e5f058a2a82569ce71091a01646ac80f301ee03d46808e5f15a6182435c8e751ce639bc21590131cd52b4e6808dff026e03745798ad28d7304dc06e84bb08c61ae2569c0570f0e1e0c7e58487000201ba35ccf2118f6182473a8a0f116d0166738848d026e037404084e51b3201640d686b8954339d42158e729003340401980571cbe0204246813701ba03142338ced0976102414282890f062dec72c83851d2639546e583631cd11ae63bb86b90f0613f425d846308ce200209bc1371ce520067908e6e826f2d3420f80c7026e10ac2c88aa119b239c407d80f301f2252472f8d591bfe2b4c35381e70a6504de5a6841f01ba39d47388b8f1cd613946cc8059035a04dc5ce8e5f01ee03f46ac8dff028a14e40be880103812f1606180c5017e1abc37c8398973b182473a4137891e037407d80f301f2397c6ac8dff058a02047cf8136971f109c68080fb16ff182472f4b4d883e2fb473684212226))) (q (q (ReplayFast.packedGroup 6 0x39a41688e9283173dac5bf4145800a247c09bcf3d026301a4738410980b245b207ccebd17d9028e20f80591ce203e48b680a281f3127407c8f2109fa001402c848d09ca366470a84b90a7212bc0848dff1ab2060438940f9883e127402c846308e63564072848d021236648b680f8821302040028059020206b46ce8133057a1b2446a86a90889028e680841f006a00146e5810908c611cc07c8d5901ca36640bd80a3012d042666c83b51e424424254862f07fa0fec33380511ee6040e7d2851081fb344c6cc40ed886201f2073cacd204e404a05dc0df000a41a43508e710dde1caa058d06901be0ec2051c6db1e9901861808e5e807f44ec01f846b00c101ce17f84fa800b00140518dff00b207740399055014637fc0d980e6800b028c6ff805901da34040a18d990366079403980a31bfe03b468080eb0302372c0c5818d017639b4245805d00b231ec29e8e710cda06a40028e6b009e128c23c82ab01621a8c72f82a11f96264c72c400580e6028c6ff81811b9603b46808e71035214f429b81431b3206cc01a80bb17da040c0418e6d000a03f473784ff134d03f60518dff00e6063463d818b0cda03b468080eb0302372c0818175017639b4245805d08ea1c841568e5916f61fac7b58e68800b0ea4075848b0d6e102440782bd08ca001425a8e6f093e17e473a40eda0aa01ca05dc07320aa34040a180ba81cf04dc6cc409588ce258a039c0ed1cd601cc6cc8ebd026d01ce2728d59014637fc0d980fd007643cc6e5817b012a04fc073801701ca0164736805d00e639bc380841f00f22fb2039c0a31bfe06cc01d90f31b9605ec09f80ff005201640848e69034e1fac72c82d300e63b7c0ee4109836604fc01181090b9903f67398d5901da39ac04a80fd02ea00ec0728081014637fc02c83811a02015c2728e6d17da39c47dd87011cde023c1da81311ed639a419b81af23e201443bb8be71bf504c60518dff0366016441f8109893e073c08440fd814637fc0d9805903b9025602c80ed1cd638fc0a28d99012a03e62728bec812b03f40ba8d5900b203b47358e3f1a0200cc72f80951c562dec8308ffb22fd025607e81751ab201640768e6b1c7e34040198e5f01ca014407c8e6f076a067c606869d0d522e2c0988094833f014421a8575044a0ffc4978fe281f3028c6ff81451b3206cc07e81751ab201640768e6b1c7e340472f80e508ce122470480f90d561824723876f1cea10d42ba842b0b6a39b42c0902e828b01640768e6b1c7e04de0a18d0082633964142900481fb01640768e6b1c7e340472f86091cea39cc2158bed01fa050c6cc40fd886a028c6ff80590366077c27484d881f300cc8bf869d0d52039404b840902ea14dc0ef40ed9ab203a407680a31bfe039c680846b01f20a140f986b10f121f9429b8e9a81f3028c6ff8f6b1cd2340402b80e50102016407c817511ea03f435340f9814637fc7b58e6901ce340402b846b01ca020402c80f90f0603f617e82bd1d2639c207cc7e50a6e2f92076c0e91a02397c6ac80ed08d61aac3bd87c3120a182414282891c5639d472c81f723be0b7c13f8e6f0b7a461a076cd010ede050c6cc913b09ca39b2074ce7300b20562073c48d1ce1028e05181411b31028e0a38d01013739cc02c83811cd6139421d8f45070639b451c8e2b1cbe356414681d6813341546ac4073810209f48cd82851cea02541688f9e80b302646ff80a31ab203cc6808147014635640798d0100ae03dc72f8e71013237fc0d1853900b2123404d813701ba030c0748e5901ce0a1414f8b7b00e603b434d86a11cd21bbc6d681d51b960bac1c240e980ae068c29c848d01d2264c3778fcb03aa0bd403940e7814635640798d0100ae03dc72f8e71013237fc0d18539091a026c314862b01ba031463d820304fa29741af8dcb1cd2020c1cd8f84814739c404c8dff0a72123409b80dd007605f41708e6b014639f404b40a380b2031c23184670dba39ba04cce710136031c06180c5096a03f46ac8e5f01461b6404c82850512121c72c8dcb0352080c13e817b02061eea04cc0a30d56030c06280c7096a356407c8d010066016406e81f3155a02647358e6f08c61b72051c0c3018a031c25a8d5901f2340473881370ede3f2c83481431b32139473680a3050204c2033cffb03e5016627e805900ce372c073817b1ab1039e27e80671b96016407a81771bfd019e02c81751ce2123404d80c30222285c0b58e6906ca06bc72c80671ab203cc07b80f51a02397c6ff80e90a720e6c3778a2717c5019e04d805902ea285c7348111018605ac1b28e591ce206bc24680dd00ce397c07e80fb1bfe340402b82272301019e04d805902ea0444061816b06ca39640428a171cd247c473881af05ce0a240338d0101f205f46ff40679ce2123404d86290c5604dc06e8c7b00ce015c019918903da1ff45bd8e6f08d6039c73540599ce2123409b80dd028a35640cf8dff01f203f46808e5f00b2028c73681c109ca3664174912303a6372a174c03300ae020436c8f971f961ab4828913505d202520e9c0fd1cbe03e46808137090e050c3ec41c1814639b473881ad017713946cc4059833e37fc07e80f9028a356473881c1017601644008e6d026304c473741c181ba04dc738848d028a35640cf8dff01f2340407e8e5f0a5e00cc3d187a11f96) (ReplayFast.packedGroup 6 0x13f429a8ed880af13cc5448fa500ae2a2c27784b31539015e2798fa500b218ec02b88b3156a251c2a6861505c60f8403484cd00ae185446e89470c7615342798a891f4a016445982e3156a0f8403487d500ba19a43338e2709de13444ea806d112901a63f7826480af017400680570c7601a426682fb00c333fc8e8806080d317bc338865b0cee15e417d8553216a33fa02bc05d05f613cc7d280690bde01740068cff00ae19cc124832b161a3aaa02bc4f31f4a016432d857f1b5e0d2c02b406989e63e9402c87d5001a01a467f80611d6e0b8c7268607003200a40168daf018e035c2778a790cb6199c3348e01128607940c989d480d3017417d40619d7e34d41298e5680bb13cc5448fa500b21f540069045002240d48a285e9078e0fc41f6861d0a8215341908a7f00c2024403480af171201745518a8b17be17c420285c080d3024412c829d19fe2a8c54590e70f961e04236843f17be12cc1358a9c80c317a48228011228a153453f8fa50a821f5415c825900ba2a4c31a8aa31b0e0c8202ec34b22e90166046808900b217a45144059811202347788d551115003681f800c80af3e74123400d801a015c21b857b0afe2ad42a9865b1c9a42d43394057a0aa00345448fa50faa13cc30a80571c7e40d427582fb22622604549812114c9015e19080c5018e03ec303913100ae2a2c2168df91291003600686c30c2a01243cf80bf018a031c3e084370e2e15dc3038896801b10dc006405781d200ee2c18eda801b1b0c81f8d030e2e00ac30a804909e641543cf80c70e2a17a48e3845b20aa3e9419080e912922a2c11a8b6a800b39c40068e6b01d2340401d800501f23cf43508acc801b03a4680805700760034737800500b239cc2158e75092a03ac2728e711b3203e408081ad0d923e9c6e08f750d520af41628e591cbe0be4142829d155a356201dcb4d00ba01846ff81750162356401d806f01d601a2037c00d1cde39b414087750d4a01740308dff02ea02c46ac803b000a3f9c034c07b1a01017601d8e6d00c237fc0068e6f000a01747958d0117da00d407580fc80bb00ec29b809b001a39bc73684911a022fb40308dff001a39bc002803501d6039c0378e6b0d4a1e2425d846308ce478c6ac403b813201a46cc8101001a39bc73683af092201740308dff010e028c14080ad0d921de4354908d088e13f42de8e7109fe372c05d81750302356401d809701c602743418e5f050a07a412e90cf1cb102ee0308dff0362107c0b680171e7d02d61b190da815b366408080050261028e0808005026e1dc204ccd991cda003473780051a0200d45f68099050101a60348d9881331dc43ba8f3d0d4a02d4099406988c6003473780611bfe119c2328d591cd6013c8f1813502ea372c0d28101001a39bc03486c91f1a055c27f8e7080d30694002813280c302ec6ac809900c2015c38e40619ce214e4077800d1cde124c0d18087000a01847d9900319fa3ee40ba81771b9604240518e6b01de00347378e710926068c0438005076601a48268d9880d3016405d8d59014639ac02780ad050a02240858d29098600bc0b4834d06c607a47fb8e5880c301846cc806909ca042604c80bb1ab239b40848a3917d90426006915d1cdd01a605d8d59014639ac02780891ce214e407781a3001a001402c86ed03a207540ba817705d602b423b8dcb1cbe0a74152810b1a52134c103850a80c30af402c8061020239c429c80ef0346001417581d50dda3e9c03440a3813202ec6ac8e710a720034737800501ce1c7204cce710a7200347378005013239b40518e6b01ce10c468040a3813210a47364099883e02640518e6a8133003473783af1ce214e4077849308ca12ec3c3876f0ff1003604c8dff001a356405dc17d0161003604c8dff1ce2003473680f90da21d44299400d817600347358421091602646ff80ef08c639c429c82be817702646ff80ef001a39ac0028e71034614e408481d102ea12ac6808acd01761a6a084c0bb0dd103b627e846081330034735800501761a6c56680991a0102ee0068e6b0ed61b1c89d81291cd9026604c800d1cd602ec0768e6d01620394235913b091610840ba817b0ede372c3c3919d228503b605d805901d902ee040800500b2340406f80b102f6372c05d849d0776139446a8e711b320af408081ad1b3a126c73a840d1ce502ee680800d1cd600147368fd51fce1a6c3b58fbb0e6d003605d800d1ab103f688f806e8163039401d80050212340407e8e6f08ce382405886ab17da3e9c094c0f91ce103f600680fc82133af407ece6b000a12b4680810901fa39b2084c17911e903f6072803b000a10c42728e711b3203e408086c90d521b0447a8097025239ac23184d7009632e207cc00509ca03f205dc473009e0ed40028303014626fa006c00d014710d4739400d800a003405184e51ce236640d681331e7a1a8483482c2801b00340848d00801b039407c8e6d091600ec002891f00de1b147cb869b0d3a1dac354840f001a39c405d8dff028a372c0d4817b12260d3c04b87d902aa135c27e8463050a0d3481b841b07f61a5c70540bb82fa14e405d41459cda03e40728005007601bc245869b0ed6103c00681451b3206dc738805d0102023c02c818b093e036c40182bd1d2639a20c5ce6d000a00ec072806f0d3601740408e750316)) (q (ReplayFast.packedGroup 6 0x26d405186370fad09f6536825c80c305440308249136a0bd412e85a9139a17c430587d31d76028a030c249136a0bd412e86390b7a09f44e685490be2182c3e9872f0f8a170c12c80a30f9e05441bc85e914d20184104870f063a35dc4d540618bd2451441486271642018213ec15104ba209c2f490451a1e028c1e3827d068219e41ad89c502463a444ae8b15138d09f6343825c84d7084c124425d9f4a274208fc75f023e04844fa424984ba09244bd827d09da25d44c18e9112ee0034135427d84ba09f4278897884fb18e4051824912f619e413e82431e9e25b401d8fd884fb14dc4fb896f049225ec3198e0c84df151425242658a422b42124c25d09e2097412485af04fa25e2124c26512ea09ac2f3826f0b8e09fc4bf8717078e3a444bb824908a109fe135826f0b8e25e413289750c6a16f403687e10f7e25f469c827d896e075a137c26512ea18d412e896f13ee3832135c25d09e6075c4b984af12f10996276825d9f4a2602031c65b00c63a32124c8e10a1d00fe210803e848f044484942418bca09ba11ec5eb089d079e26381e6846f1564120422b8a9a2c2a0bcd11102f1089e0dc8dac842317ac62142078bca34ba101c439071107e62a78d4883db387471841e78056114a0b1c51902c5077e442803283bb17ac2f3803283af25c45418a5b024213b453d41d386e63efc5768fce83a300dc410903883832eac1788ad883670dcc1b341b1862e28920d7c5491efd054e0e88b4303a619e40a981b11682298c0e981dd0436075c5968b1105ea42cc0d7415383ba086c0eb8b1102a606cc5a041539622074c0e88b4314c60bd433c86390382228c2f48f731a1e087c1e3835b014601a40ef875502a628341ba904b1d222cea0efc8a3038217a40e88b4303a63dcc10f8d0f06b644bc03441dd83a607447328b4283af07042f58b1103ba2d1c33c8a6305ea272c0eb41dd8c9a1e340ee8b5b168107760e88b430382171c2f58fa5168e343c1f9898883a307445888a6305ea13b40ebc0690c6a44bc7568f1e83ab08246c241d39f4a2d1a0e8d1dd168d07067d28b4709da01a47d28aa7168d06de6df8cac836b3be441b87d083672cb42a281b3113211944fc41b3965a17bc0d981af110e1edc1bc90c314c506ce5968b470a8a06cc27585cb00d106ce58f90c71fd106c61a08e28835f15842a291491fd201a427c8150835318dc1eb41a5909a085c17882990c6e05f479741a38c7a26ec0cfd1572369063666885b880e701cc0f0418b930a25a20c0c9df1d22279a0bdc73b0e1d05a60b48069135e048458241798a460f3a0b4c4ed02d105de68886531a2d05a67d28b9a82af16a4561400d89d23e946e48b8d0019051655e87df159d0036006911a81eb17c457a400d9f0219ec07a8e01028a00342778e5a82ab0d2c5e84145839e127c135413793222acc0908ae281eb03d41a841339f4a275207ac133026e051406280c701ea40b427881cf0c0e287c0194145836a3e040e7880305ca127c1cc885b03b904de7c0835120021732099c26b039e18ec7c0849f02660f0c3038ad70a9e22da099c49f1f0203143794131983e084c54b40559b7e0152065c0cb157904be08e8a428253084c4c0410986962062080c6870cf23f5c07ec32b0ce902b633c8ee7071e0c4461040a38146268427880ac8147191405140fba1ea417207cc63b0a9e2d7c669821f04ea330c3c840ef9bea27ca074cde7208e386a073c7531601038e335836706d60c6489640df8aa215f201dc4830075032e1088b7c819321b45b940bf95220fcc73c40bb8d5e22da058c235000902be3198f16815b028c4ce84f3096e2652051cfa51341027625f812e8137149c1ba80ab13e2098a012c025011a0054047822b0bca1772034cb35151e18dc5da911700d22ed433c83790ce617bc547809985ea3f7203dc6371e6901be31b820f1dca20dc78340699f4a305a02ec5f105ea1e9a02cc21305ea44745e7403b931a267c107897a80673e945868225153e0bec1a58e3a801f2a745e18c2915de2e6c1488b46801b0f0c0e782e506a1000e0198003000a0c7c006841f1a4601740078d7300d23a5a019c00300ae0164681863b009a1f043948f690df23abc19d400f80ba003469180030c2a015c02c8005063e158420f81f7200e3e746b987171d9a00cc89a8af720fa1a6c34e8eab1dae3e3c3b382c1047a08dc00783dd08c637e437e803a80bb017402b863b00de07ec0fc8eae80df01640018d030c2a015c03782211f621ca2037c003001a0bec723405d8006003472380591a0619fc39482fa80b3000c002831f001a022c046807f0112023c6b98d231d2e3b5c6f380df058e016402e8dab1db60694083853e80d3161c89a4059801a000c30a8059000a0174272803a80bb033406580c9017e000c30a864680b3023c8a880cd011a21bc4a28e4717a616fa001c057001a107c0fa80030b02105c1e5831f1a3a0164045808d0112023c6b98d231d2e3b5c7698de701be104424887710ede3cf41348dab066a3b140d3918080b318ec001854d00ae07d41e5800d189a105c30e843c8007015c4038e95019607d47ce8e4d1eda000c86685768007015c403800d1d2a032c06a81f51c9a3db476a8ec322163ec409d804d044213ac6b98d231d8a3aac74b8edb1f8e254c0ba8b8b00061a9c6f381e706de) (q (ReplayFast.packedGroup 6 0x13b4262863d11f635f425383ff027602ac09e805311f6166c111413d8b2e166410040b5898a00443d281fb01d2014c0f384ed004a18f451482d311f635f4336918b016a0e3c1028d41027604f450787b50c0502d6169918b23ca02d4111918506963af40a342238b4a139411140b58b2e166405a882f0c063c242a58e0f02d902d609d8ceb016a0cfa074c1e709da16dc0f380e902a108061a59175055903a607484c9004a079c02988fb0abe080427682a909ca08f2154c0e90bd600442628d9f00f213b41a58be081d3079c0a881e700a6009400884c50c7a23ec1db913909be0aa433383bd01d10aa602988fb03ce009400884c50c7a44e426f82310cce01e400d80e884830ef40ff91850abd08f61a5867e8447194433f42119f4a0c0470d41fb83ce13b42dd41e7855213ac008863d00a6131413b88fb0aa615442f484ed1b2a2f3473d41718cf219b2074c55f03360064472405389da13ac02984e90205014e86b84ed00a60c4c18a80e9011200bc73383df076628e41a585bb028f2f840a840e989d20c4c0298311004a004427584ed01d2051c49184c91e4e1be20a3c4eb028d03a650485eb0205014e27490ff07de051a012c0e9062a0c4c18885e5098a009400d8d9f02b6014c56a80131f32224c51484a91d0a23cc33b405380a617940748629098a00946cf8f210bae1284188801b09d610342d3841c80a703a40128629199e014c028804909d605445ec83ad0461014e0748025098a367c276831102b63e9402984ab009e13ac81d8fc882d72adc2ec4053804a179400882bb02d61374275916b00a505ae01280e90622056c27481e1004a131426f804b09d203a4188815b1f4a13b42758fc9060242e419490ae82b700542f280110d6602941118f991c1e090422a402581d20c4c18a80110bca00943d2802f09d613240aac4e9028f13b408140799472389403c402581d218a401284eb028d00968a88024828f03a43148313062a051c0ad83110bca1314017823d03ce055426f865d09da05ac0b8857683db2f646c5806082e316e40f685fd066105ae189822882ab03a4189831502a9056e2f28011098a149489c81970e3e0a7c2ee41559cce08a20a3c0e9062a0c4c1888629098a18f4045802f028e04f4417841909d60ecc009913902e1051e0748313062a022c017831102d61494881822881d31d940aa84ed09d613a447d854f17f6056c29185250a2e13740f081710ec60134024834b0b6e03a47668d231c36051c4b2806107a2257a0adc15509d623ec2ae8bfb0bca131426f805103f221b40ad817119d60aba0adc4c509be13a400880ab1ec6354c3f9815b23ae0844240415589da2fec2f28011098a18f43d281fb02aa217a0fdc4ed09d613a447d8bfb0bca004426282f7227201cc7f58fa51f920c042f2855b03f637bc67841fb8a9e07ea17bc5e509da13ac274854f009e012c8de8a290baa07ec0088e4b044507ee0f085b703f5071e0a980a312aa071c50341fb86963b548ba8db2804713ac276801700463dbc27481e10c7a05541a581fb1f4a0c042118150804704ec18a802b002e008c01480110c7a0c0c67584cf09da0d2c0aa82f706720d8c8ec43038052416c2f58a2482ab04ec18a802902aa45ea180cd0b17f907ee2688315230a340a0c6c63b07ee2a0202bd0e51c9605aa001c4f300063b8c02b837922a23e9447688af11a6253c00885e904f9015e00180571606456a02bc4f300063e9449d84b3121d000e02b8003031a07ec2be865b0ce907ee02b8003156a13cc1a5818d0aa6469c7268676831b015c00191a309e60de41c7818d0bd23e6c86d81fa831b0d2c7d2818c83f70044203418d85f62c346478b0d06063c7c86540038006063431d81fb0d9606340fa831309e60d2c19d418d80ae000c180835b0e2e17847e184f303190d6e31d854f0d9506360c681548603000c1c7863b09e613ac1808c4d06f20d6c55784cf0c560ccc20a84e686b7333410482211f4a0c0a001c4eb000613cc180cccd0a9e0824180835b0146054c34787550fce193458b8f4915650d6e1ad806d1f5a27521adcfad007f00fc7ec812113650c062a6855304420d2c7d8400380ae000c180434f8cba197c8e1403f96723f645ca400384420bec27984eb009a0d2c001842f0ae63e9458689d51d463a946b283eb228e11ac01f812116610cde7578338860318ec279830116c20c1410484eb199a3e9434786570eaa1cd418e80a3162e29945d78152860318ec62686f9005e07d487d405789e60c0421a805686072c343f08f1f0ada3c2c56743018aea0d2c00142fd80da275217cc543177d0ba679b81f285c707d452242e185b6203415942df821a33da162cce3084a37c2161c2d91fc10afe0eb82ef16d90ab60f082ad03ad0af611a8b68855b27dc63042a587aa3ce20e5c2ed00d6072c12b86911fe50a362a18ac4850309ac14084f102d10a0613584b705010a261ba8824850313cc030426b936641945a789b284bb09ac051406180c2097213fc20f1fb101864da827f130e0bc40518061139e0544037824884ff028c03089cf0bca054433c827f0502270c25989c90792007426c428182a2171c4ed895d0246271213fc37512ba09244da82f5014618dc8b08123139213dc4e2427d8c6e46ec7ec865705ce08243a290fd0565018613e8061130e) (ReplayFast.packedGroup 6 0x371a00fc94b02c6153c2f4863900fe06440b5801f202a43a430081bd22ad058e33c8083010e021487582dd1ba905560a3809f014a02ac1ba807f0106021c042815b02c643ac6ea8c5f053e055411581270da62424259893282ab01fc0a3816306ea029404f815b0106021c04281551242183449f4163814a0f6a0aac07f06ea029404f815b0cf202ac0418087010a43ac6ea82a10d6605520adc8bd04ea0c641b5839300a905563198083010e02143fb8c331eb224643b48924828f19e40a3414982e63c8431c90b909ce3fb406b840a828f06241ba8639027b0a4c336412f8102021446b887903ae23c417682951a0904b604080851e0a23e208ac56d11f10446274891c81d33a743b440b5824622b2054c741115901e683d887280e7164c726404b8526412a016c561006500962758023002218f4274804b0bca00b40cf80250a4a01cc03c90f31ebe056c055829d03f21fb4552816a80f30044012804b004600b429284e900f101ce008802509d214940258023005a01cc03cc8ef21a623a44de81a30ced01ce01284c5227201cc008802509d214940258f430c7a008c016819f09d6056c0fc890711f6044418d8cf904e63d4a039c0250c7a131432585c71b3e1402012c63d0046012c016819f09da1794275801100e601e48b280250bfa2fec35e8a35005e044425480a91e42435c025802517f601cc01184eb09da18f4016819f002201e48b285550bfa28d401782df022212a405485e50d7a3c844de8bc509d207841a4830508e60aec2a3820920ae362c0518d1912cd02a62f287ed0bfa3e0c4d285ba804b00b46928011009601e48b28073004618f40cf84ed0bca13a4275834903c202a447d8025005e04347b780b519e642e205ac4c509be19740f68ddd0839009631e8023009600b40cf8011098a009407490d680f3008c016804b0c7a13b427484eb0022131405a80791a4a03a405488fb0636012c2f284eb11f633cc08690b881d33ccc2ae820680f30b9c039863d0046012c016819f09da179427484eb002217f43f6901f17f6155451a825905360a7401782df02220d240f080791b16151c140895b0d32255a05ac073004600b4025863d033e13b42f284e909d6004405488fb016a17f43f6901f146a0a6c14e802f00f20b7c088834903c2362c2a38fa512cd02d601184eb09d2012c276802d0c7a067c05488fb00e6179400884c51a4a0d240f090d709be3e4c0b5865d06360a6c6ee810d00f210740f640a9a36e0d240f0821080e713146cf84eb02a900b6025827510b2179427484eb00460044262863d005a148c43685df0e9a3ccc7ad8def21e21df40548a2e805b012c13a85e5002201cc359802d117a0dac3148e80805b012c039879d005a13ac27484ed10b200842d88023069200442928f43050a057405a8629048e3acc8d78eeb076a3c8404f89b0816b01cc0b0804b002213a42928f430bca1acc262863d10be02947ad806280e7012c13a885909da17942758023098a18f4510834900e602d4074862d236a280c6f591b71bde05b40a8905b162503a631e84c51e66012c3148319142e46bc40a8b0309bd02d60088023009613ac42c8073015240cc7908a2e815309d469488bd06d60c641c9813e80e72f6c552404b89da002e7d28023098a18f4005804b145a1e746cf844d1e66058a025c00b09d213ac02590190a2217ac0558fa911520f8c230404b801613a42758d530a21002e27484eb0a22008c1a4800b0096022c27584c50c7a148c2f584c900e602a401785851246435c7998e9f23c228a2054c4c90a4643cc274830103c2131431e80290222248c316855f01522cdc0b3889f0b1a165c1028de91c2102a60b781b9040901ce264808b09d2078418084c50c7a1abc316807300523f24491855f096e054c097852a80e718f4262862d07b21f047e8404b89d213ac28885230bd60fd405484848017002c27484eb098a367c288400b89d2008c1a484eb0096002c03986af09921442039c4e900460d24025800b09520c040f08dbd09d601cc51c80b5022a04745fa80e91381045671c8b0681d3318c7ae40b58692259c5098a231432362c1bd810d1346384a039cc630a8e284c5118d911431012e0f080890a8e215a005c4c5095213a418081e100460d2427580730096002c7e8404b860207841a48cbf009638645ff8f6f207a3202039c3d909d62e9c0a884e900460d240f0830118c61f8c34a84e9098a045409684e5096e429c0a4852a80a7402c15d404b869207847d280ef06023862016c02d004b17942ae827302d5008e275863d098a009402981e70046012c674819a8097008c0f384ed00a60094262863d11f6012c05a803109d201447cc8049009a367c89c845f0696078433f8d290a8e16ec0398ecc816b131431e81e70a02008a025c4c500a618f46be802303ce012c2918bef098a00940f3802300a618f447d858f04821b0c6dc40739a4635cc76c8ed71bce2fa4234404b8c7a008c2628f3303ce3d6c114402389d607ec07481e709da014c27484c50c7a008c33385eb1afa137c1ff804b0696348c4df81431b5613940a3402383f613b427484c5004644e40398fa506020d2c70d402389ba00443d280e900a6079c262863d016a0aec0278d7d094e0ffc3258022816b00443d2863d016a19b407481e7009e28e40fd805309d2))))) (q (q (q (ReplayFast.packedGroup 6 0x28c31b8f3b0bde1f5a026c00d228d00260518561009a275c03c89df07aa27540048129007d002628d80a3001228541b9816506a60d244f48dc316a6390a03cc04d13ae158400689ed09d612bc0a8404d8146146402684c70ace00944c8404d809a21b44f9404d8ac2028c31b85bd0cae1d7439a874513aa012c140803f0412026c4f4404b801a028c50a806d11fe26a2023c20f130100be051863706023cba00fc2ef1b6d00264eb89ef13e6007c00489de803f27bc4f989d70a8a00944f48a7507a213ac4e8400982521bc2000cfa5000200bc023800910ea00240008047023a2072004c0010012007c0e2881a803f0bc4000906b01060204370817e801300040418081001205fc372875b1fe50026004820f00020714051400985da00040408085051e00240e288a7014500262b687591fe5000602380011076211400488490c6a04b2004c0010012007c42585170cf20a4c1ae9136803f00044228047003e20ea023c00909da013402380010106021c040804b113a223c4208153113612fc0e487948097012c091811d105501362788008808f011c0048001001a210444780a702a5011e023800900fe19e402688c506e201e409188da809b01fc0268009014f1fec0e486e50eb636a2026c04d00ff011c0048001108619e41b8804b00f30a4c89b404b800221240908816808f0004023804b10821d0439e800d109e002433c8813102d012e025804d801a054c08e88308097011c0048083010a1fec36f8fc515920d5a023c001108a00be447811d1045002600488eb0002215401787e30dca1fec0068938805f18dc456401f8102021402588f88013000442a88eb124e00243fd89390222000405a8854801323ac04180870102021437186df0ada3d6447c8769005e2222000c0010012249c475801f1112011c025c7191eb2020c043812d0c1e1412004c00d0011011e000801f111224f4475401f80120034000804b121a011c00480870102249c00f87990efe1efc026894d0042250423683d107aa240427a891c809b0004008800918aa2f2c4a0404b808e0004008800911d602ac2e389410096249c00f87970f321eac3df869318aa25348de820910e634ec7c3892d024d012e055807f02ca3d540ca8b851a7a0764224826c808f000400488d101521d0c3cd801f001a249a00fc001008d002600088ad0012249c31b801f11123c54023c083010e1da4017c025123900260008009118200bc50a88d0805f000445686370d9a1d0200fc001115a000445388ea801300044568001127200244448001010e021400f894d186625042e384b31219007e000801f11a20c1c01083531282249c42c81270c863ef473184bd097e0f1c89c891c803f0004475863701060dec6984009800223ac040808500f20454399400189e20354025867900022274149825b12220484416400181aa19e40008083010e0a4c12d801f0c6e00246ad88b8803f020c04380e91135002606a8679003e0a4c12d800910fa01ec43440098c6e020c0438d5a8003007c06a806d01ee00041b180090ba6221a004c0f701aa00041b1829301e6007c1b98639010e02040048d711aea00bc6a68185016d00be0438081025d002606a800105260dcc31c818902e1000607b80d506220c7c05980b90106021c4948001170a3794195832d200e41546e78d891b8e1304671400181aa0c4402583730c7200040cb818f0a4e40647f64001827a18e406a8311202a13b4025801f00da03dc13d807f005e011c053804f009a3c848d18113001200040418cdf1b8a378c5ec84f3150a26b443c413d81aa0584675412f87360bec6b441139e42194c2798231025d03de74380d4809703541b9804a81e7007c43b8085111e218431b820f15e1035600f863900fe020c042867901aa43a40898d97205220448ca80f71bae03cc8168e8f100636ec7448d3d010602142e488631ba214e446f82f1110103ce1cb80f281ef174c11640f380fe036c18f8083010a34f46e984b501e603dc196832b0f91044e06a8679003e044c11685d32051044e06a813d003e0a4c87486790c7202040428d97205220440dc85ef0732102c6af8323064a34dc31685410b9e369c82581831a8e050440e8281106a028c396824881ab19e400f863901aa044c04380831bca020c04386531bed04f633c86390227061c0c4813c81ab365c0408087010a35845c286b5037200a402b401f8c72021c0408085003e05540b180d51ac22e146cb90291022439411380290226174414140d5a1d2058c0aa801f02ce40a41ba8d3d01aa05247f1901b02d505260a48d3c82d71ce40158f251aa6116206ac0d505b21d246d3416782c6055443d902882c727ec0aa801f0c72058c87490eb1fda09d40b383611a79059e8de80210466283c8204163803e020404380851ac22e141b18d9682ab0dd4025c6390cf2012a0a3c0531029007e1ba86390cf2012c0aa8679028e02ac1ba86390106021c042801f02c614943598825054243ac6ea4163810602140b181671192302444e41678106021c696876882c7020c04288c71812226a00fc1550cf2020c043801f119a2484452874105261d0c359879b0ed2245200fc1550cf2051c04f80ab06ea0a1431c8083010e19f42f4894b020a058c732854f1142007c14f91a30faa16bc1018cab19e6338c1628dcf043a) (ReplayFast.packedGroup 6 0x2e847a7811d143503ce2f88ba881df01e40eb80ef01e61d5407b8f4f00c241c43f4837906a23f4a07bc07903ae0bd417d8b2900f2323c3298c9a81e701e434784ed1e3103be03c81d705ea2ca431b8f19163212cc2748152812b43b40a940799f4a2c9c0a880f3146201e42f483750c7603bc5ea84b316ae2fca03cc1c115b202540798a31175618dc32b8fd91c5e3c1c39a8b9106f2096403c831c81df03cc5188bab0c6e240c0778b910cae1d7439181510b8e2b640e08e2f05e60de40df83730a4e06640c9809102c223e414c8259041244f423f40ef81e628c40a885c701de2b6205fc5b9017d03ce08e800881df09fc5414081835a0202074cded1119035618b8f2880ab0dcc044809f014a056c0b0815d00a903162908faa817745445c380c5017503264588ff9093e04147d440bb8cf645446ee88b08173148414440b781922e0205acbf703ad012e71a804b1a9e3592059cb01046a2992054c0a909e62e8c27884b700d102a67d28bb8814f01a4090815281470f9c06f4095841e2a0a049c0a71672024c59c8ccd0cae1cd404a87e10ada3a1c12c80a2812b025459c40a79772029c0348a3b199a0132053c35106f22ee46668e2e81471ee45494095972a3e54549409396de01ec549400180021262043c0011f110216000900281070004342408180023e82014c4eb021a04e408584f309de00a48ca8cf70cca198c86981328053043c20f810d09ca04ec13b810b0056005c0148de71da63b5c76c809509fe35cc4ac905508c6100a014c001083e043c08680ff002e00a421d91c90b1600146518c3d194e1afc63780eb0299016e7e28f59029e363c634402f900e0b82009c4ed0ac2004c0178b328027004c040803f09da016c57e812113ca12dc4f087251f822582040c0130102004c01f84b702a60f4c8598fff2132086c6e68b3c80b7020c02d803f07a642cc515856881072ccc0418ade802729c42768b0f0ac2004c09089b881070bc43d788510eaa2dc2040c2f514c101664f18121182100fe7d2807f17d600fc040805909d62a5c8e68c1f010608246098fd9172e00840918a3e81072a5c0419031239a307a041ca971826048c51f80111dda30140418c1f04260a92041c5e50c76020a02cc07f17d600fc0408c23010a307c0438bbd152e0bd429d8bb71a1a17c43db875d0e161cd483887e903420162043c07f01022fac09880858bd218ec04385c7010a3012043ca3f024613ac609408586ea020e5ab8b76807f020403f863101063e945748beb177a0214049803f010e408c032403f95d20bc43188cad04b2028c2d58cad06423b54084803e8147291c3ea409395d22ef42f780930c621a3a049c7d30fa1021e5748c1d00da013451f408580fe00ca041c07f01023e945748b970a5a3f62040c07f1f4a2cfa03fc4f3163a13b45f88bd680b72d9c5278ac680b3095438781f1059a0e2c3a5823e809b0724797404b9c6a29041458e3a808f086c1098c2c807f2dcc54b883315d100be54680139822084c0098fad1825004e2798c1117ae2ecc02c806b13b100264e08009002627ba004c0470012171c0bc89d48013011c2f4802f13e6002405186371072275c07787f70cae1ea43ae8fe5064209243f484b106f2274446e91211f86082410f803f1ca22752023c02f13e6028c4c8804705021b5c4c0404793220bc40518637008e195c6778f070eba1c8c39a837904b20bcc14c831d02fa01fa023c047014500be00480a30c6e00bc4eb804d04d61f7432b8f570e46012c040805b0faa082418e83051bd626441788cef1df2024c1bc82590366259a02dc32113ae028c31b87dd0f5627bc02d91d301062742040c04b064200bc4eb80a30c6e1f743d5808113de16c48e9808389d6277a040c981014618dc34787d30cae1d74026826b05ea1fa4037860b06f23aa44c8404b805e275c00989ef010216ac0254081801200bc026826b014618dc4eb86570e46004c4f780810fba3d5c41c87d50e2e082418e8e3309620c144d489d11bd608dc7a540818aaa385c79087d5032246bc10482591df2264203fc96700f30c140d9404d814601344f781291fb1013600489e700f2277c026820910a6468a03cc02f014640744eb9031009712c4030402f814600bc1408fd90096259c051807913da048c4ef84eb096e018203cc02f0096259c051867b00f2048c1bb89e913b6277a03cc04b12ce028c091802513bd012e0258f01005e0a04026cfd90145012e01782810146012c4f48fd8809700bc14080090146012c7ec820923460f1c0c0404b8a9e028c80e88ce805f028c41c801313de03e44c88249161a01ba009c0a3239a2602004c00910da002400989df009a09ac05186370cae1d7439a804b0246259a009c04d04d600343ce8025005e2642004c04d04d600244f780a30c6e20e432b86e700f201fc45a801280ff2d744b3851713ae00344f68e83029600947d7899080f30134135807900fe2d744ea4079814618dc00680790cae1cd4026826b001227bc3158305063a275410482fd209e2c540af8e0f03c901e6026826b00f21e744ea407f801227bc31d88b680f30134135800913de153c31d88390a2e131c43880bb0a2e440a026c00913de013400689ed00260fb41f98061095e275a026c00913de028c4ea804d0b8e264403c89f30522260203cc5c71322)) (q (ReplayFast.packedGroup 6 0x16601f8ae7004a016201fc091007e02ec25b8a9481230bc401f828500ce083c04880bb01a200fc25b89e081a3083c1788285039601ac12b817b0e0a1c2c0b4871b0fb606d403640bb89e200e2048c2fb0072089407440399f4a00e2042c6a9010900e601c8c05096200fa01cc0f309d20004033809101e619ec78e8ae9167e304c5cb803f01d6307c5de80d100722dca048c03f012219ec05d40f3807e02ee25b8c1c807302ec01c40eb87a624aa068c2f106f6458c34c8db1073a308c12c8c1f0eb2418c65640918002019c121909f183d01c6258806080cf01c47d2806709e2002203cc3d300c101c650584e900cf017c51e8153023a278202fc4b7007d00e661186d7152d00de38b846f10fd00a62a78e790aa2154c1fc81d2800300043308665005218ec11280490d7e07dc6fe402981fa3e9400080290cca198421d9055057603da018c069198a054a000c001005218ec31c80390b0200c401b805f1876322463c80eb1f6e3e3c34d8071083e16ec64e405f806e00c401c800100f2017c07580910c72198401486650c76089451281e90b0201c434d8f8f1d32019a048c63b0c72107c2dd8ab880e300d4038405f8062198401486650c7601e41128a2503d20adc31c8037007216040008c370c123a646238c490e0616ec2c88775083e03ca01bc03100720004014863b0cca18e4330805f044a0adc01b8091186e30f461c8c470b76107c2c08639068e0c7c37a87030eea1824624859101e5024631c825100cf0d2c0024037806200a431d8001007218e46448c79192232742dd8037086a325201bc581005218e420b8c971ece1dcc7bd8347063e1bd2018c0290c7618e401b822503ee401c14286bf006201440338c3b189e32540f9846b084e32746908061085e325a033c067006e07dc35f8051006218ec1128285200e000431c809104a2312c63e8c8503e611ac2dd8d21085e31fa048c037200e07dc35f8051006218ec1128285007218e40684067806e401c0fb86bf00a200c431d8225050a00e4000863900ce0244068cc31187e18240f9846b188e31246908591188102462c08609012232c463e8cb30d02164465740918b023dc434d869d0ed61aa47b381f318ae31642c88c5280cf00a461d8c4f192a019c7b84037805201e464e802900f231b40008c7903d630ec01b80eb0c72017c01c85810c7616ec20f82b50d363e3c11c82cf0b221bac64b40798c72000402f80390b0200a431d86650cc202440688c370c123e8c6238c490e0616ec03c85910eea107c15d80f3988210447b38c4481a300e431c800100be02442c080290c76199433080eb01a218246428c870b7601e42c8841f057631fc15a869b0ed640bc7b38c8312d631f2068c0390c72000402f8091006e160431d8fa31f1e1a6c8c9841f01a216ec0828f710ffe32c2048c581000230d463586810c1231c463a859118ed017e048805f186a0944635405f84a6017a048c029187631b41278c7880f300e42c0863b0c7216ec20f8001005201e461d8c6d18f203ac11d82b5153e190434d8b2f1f1e409203cc5810c1203fc61a8c6b18ee1a042c88c7080730004014863b0c7216cc6238c9d190a09443048cc100f2107c01c86fd1976024463a81d1063e45e2048c63b044a401c1428c57226a3fec55640398c7218ec2d98029193a09440758c8d22f20c7c01a8688800300a431d86650c72198411780010b663b546238c9d0072024463a82b304a62a7c52a8a530c1218fa048c0290c76199433081f501e500e631d8285044a00a464e8c75050e3232000c00100720242068c63b0c72107c2dd9016812318e431d8032800300042ca859d0c12330201cc0010072311c2c98609189100e60008039196a164c3048cb6807300042c080290cca198401c8593202e018421e810f057631d44b580370216024465d4039850a00042c0863b0c4218e42cf85bb083e03440888cb300723d9c3b687750d521a940f9810b18b20b8c63b41118c120002068c0290cca198408782bb12d6182463b8cbd006e042c048d049205d00062c080290cca198464e8c3b0b2a164c0758c97193e10940898091189e045415982db192203441978c9318b60b440d580010d16044464a4115805232742ca8c97022631b407fc63b0c7203fa048c029193a044c636863b0cca18e43308091057603fa089c0290c7618e4087905905c6089464a8031189e0a14174411192d63262087c05120b1042e1298b98820b00a431d86650c72198415d803281e7289411240ef9e5a299a014c10b01de04143308665203618e41a180f30c76188431182d720ba1bdc2d080fd1f9a332c014813e8217196433a41058c720d0c31d822518de03fe7d28a9e81df189431c80ef05ae0b5487d40ef9e4a03cc31d86390066417414280ef0b0218e420f8417069631446328ca30916104c3b686a90d9d03f631c80ef8c7616ec07740f38c7618e42d980f281ef18ec31c8e2081e718e4077c34b195101e66238061202e3ddc2138cb080c30184276807880c3054407780f316462f74090806081e701e4079854d0b5218e433c868701ee03f42d140f78b521a1c1928d9681e703bc03c80f31646018409084ed17b903ce03c815702a103be0a881d701de2c2431b80f7057e2b0403780f31dc903de077807901ee13c45d240f781de01e40308b090966) (ReplayFast.packedGroup 6 0x26214ac5e917990a4e11384b3040d033606b80c7019a0d62129c0710421086e0358cfa809b34cc6338ce6807b07e401181ab1c5e3e4401181ab033e054c0e4868f0eaa00f2011c19f050a002c0fb81f90fba1a3c3d88755004601342de87f71f8a19ec0af8fdb029e091c18583510ce20de42f787e906aa0d5c51b861b0c2e1622011c19f03f2094c108821b0526002c0fb87f71f8a3d640a7830b0c92008a149c19f03f21a3c3aa815f009b01340a9425384a6067c347875502a607e4026c1c900990a46040801284a717ac28f825280c31084030428f884a0182145c42700c101ae0358060851313f4294423f89fa1172119c4fd0e71004e286801283ab144c00941b988ae004a0b9c507002505960b2801282e3146c009412d8a2e004a071c51500250206266801280bb125c04040578372015a006c6331b09002e1b8800d025a054c01281f903e6002c0cf81c9225e1d54026d0710335002e3ce800b0266002c0f9800d009a004c02385c702d602ac29385eb097e12141e38eb4801b003400ec27702a50036108804d008e00340098441003a1f340b5401d803a17bc13b81cf02a500762f4821100ba1ea40b98371003a33343fb405d80ba091c0cd85e904220134023837104ee054c0068077003a419c009845d0bda07e41198ccd08823c341a1911704b23a9c1bc901b01c50176108819b009a011c0b881f500ba07e20b8c38f0cea19ec0b9400b801601361b885e5009a08440b88ccd003a05ce259815282e301343b281f510b2091c2f283710fba1c1c07c8b5f0412066c1198ef681f30844123816b1cc612cc11f801d02a501361188859048e03e42ef816b1b360752011c1f3004607d201ecff30335007e0b8803d003e366c0268ccc803f054c01f8247007a05cc0b5854f19ae082400f819a82e70be40cd4171850a05c469c803282e300fc0a9404d8a9e05c201ec289008e17d42f98285048607dc0a98463045e07e41788283199a195c783885d0eba00f4717804d05e60dfc0e681728513054c0fc8283050f33343eb428389d600fa13bc4b3042109ce2d5810284db09440a9426b841e07aa12dc09303cd04b62f5812c84af3c7c10341b186e206c212ac22302420842129c01100ed09467d289ea82d73e940b540ef9f4a03ba05bcfa5016d02ce7d280b281273e9404940f59f4a03d2073cfa501cd00267d2800881973e9406541459f4a051209bcfa5026d003e7d2800e849f3e9480842479f4a0c82121cfa51ea109067d28aaa847f3e94711423d9f4a363211dcfa50ac908e67d28b0c846f3e946b142359f4a2802119cfa516e908c67d288ae845f3e94455422b9f4a22fa114cfa51705089e7d28bc284473e94601421d9f4a2daa109cfa515b908467d28b30840f3e945d842059f4a302a101cfa5121508067d289fe83ff3e9451941fd9f4a290a0fdcfa5140907e67d28b1683ef3e9458341f59f4a2c020f9cfa5167107c67d28b5883db3e945b741eb9f4a2a720f3cfa515c507967d28aee83b33e9456741d79f4a2de20e9cfa5172507467d28abe83973e945a841c59f4a2e520e0cfa5157906f67d28a22836b3e9450c41b39f4a29aa0d6cfa5151506ae7d28ab283473e9452b419f9f4a28420cdcfa514c9065e7d28a7683133e9453341879f4a284a0c2cfa51235060e3ee87f71eae3f1404d41819f4a0e8c84f816a808f3e945e38fa5008e060c61440479f4a086c0238a4903023e940c38fa5008e292410d86370099060e2748fa50306086a0c0c1231835011e7d28bc7043606245cf830903023d843c78185008d06260cb867b033609940c4419b9f4a2f1c57a819b06f2086c31b8e2e83370d440cbcfa500da086c012818283133e940b58fa5043647345514185830a3e940cb85c7181e06242598c28832f3e945cf821b15ea09fc55141899f4a086c31b867b04ca230c57a418780162bd20c2cfa5071e086c1a8806d0046060e60d8121001106067d28b9f0c6e38bc7ae816715ea06fc7e2837504fa199c770417f8bce0f9406f417d811a184c141417b95fe004a0bcc311012105ce042809682e313ac2dc8a90820b024457091af07820dc48d78275020902fe27580be82df21b400940fb8bca0acc07d82b882db0bac49b4047808e2a8a0b5c0331696009457d8c1882cf18dc3fb416380aa46f2029c0ab002217ac02982bb19aa202c47341619d963b2427f8de0823f047c4a8409b8e1e082404d415f801a004a000c0010b45032600080c88173000405c415b800238f20abc001066d0556000893481830004060415180021b2a0a6c001224d05260008f1082830004412413d8002405209dc0011b4904e60008eae826300045ab412f8002090a096c001169104a600084d4824f00048c2411d8002468208ac0011121044e0008aa8822300044fe410f80021fba03bc00100ed042e0008790820b000428440ff80023c7207ec0010dfd03de0008c4c81e7000432a40eb80023c6a074c00103f9034600081fe817700043364091800218b203fc2c11011019e00086271df5017e8a88f2680b300047ad87bc80732f640304013802600e402f84f1177500fe25b8060802700e402c8013017612dc0a940138072004c05d803e80b313cc030403f80b200fc01c807f00ce12dc57240678072019c2e3867d012212cc4e9812118010246034812113c1))) (q (q (ReplayFast.packedGroup 6 0x16432b8735019603360da81230389032e2a7810515b62d7a062c0650a3a333432e867506f238bc02c82408143048c0f340658a3a333402c803c80b714746668059007a147466680590cd6199c02d81bd00ca230c0fd406584fa0de403285ef0132080202dc0e30a3a3334335814f0fee30247ec805b04b2082405780a0817b19740b98675142e0242059c1fd096607fa057c54f01f5021e03484b30445016632e85250cea0de466685270cae1d7402c8009010e3d9405440878012048413b40598a4a33342908667005219ac113816902a638bc13e81e480ab3b1c12340458cb600842f18180805700840d181d900560bd40d58f91237500be2f080288057008401491a9046d00a606280bf00aa33341b98131005600bc32b873500520164010806d087e18a42ee80bd011a18ac0888317060a091c1a1820b000a16e40598e51212d00be0108373026201b4015843f00aa028402c8ccd00521f8434787f70d261d54017836906f201142f7866f01d6036404380d50fae021a022c247110a175c0b58541019a01d406b800d01963b1c02281aa80eb076414681f8805f0dcc098802100da01d413d88471f7e00ac21f8d5d0cee36fc01780ae81b307943eb8226815f0dcc0108055199a04c403a806d04f6357433b85ef0fc21a4c05781d901ab2d8c0cb40af80420dcc0988055199a1f5c11b4075805610fc010805501420164123837302623334014806d032217742ed836706da05ac2a0866f06f2052c066812f0d1e1f8c3fb87550f3603e406c8502805700ac0108055014201641b98131199a00a403685bd1e2e1a3c32b87e30fee1d5439a879b0a0a052c06a836b06da0de412583050c5201d42ec85ff0cde03ac3f8801d048e02bc0b58543019a036676380d703e102be1da90968057008402a80a106e604c4666806d0fc61e6c282814b015e00ac00d80bf01b23da40bf810281b309ec046861d0e4e468a05fc021006502be02a8ccd004202841b981310fc61e6c282814b011a01b4057835f0d5e19d41a7865d15f2468c01940af80aa333401080a106e604c478b87e30f3614140a580af0d1e1d543fb8059048e00a4036836906f202fc075866f110a175c0b58541019a035c0f8876103f1035e0b58247001a035c06587610355035e29c9114819b07941468152817f0dcc09880550042028466687e30f3614140a58369015e01b405f865d0ce217bc11b8287052502fe05d866f03bd02be02c802106e604c40368279011a1bf42ea86770ce20e4c1af865d027a02bc3f880cd19c2470c3468af9234616cc6dc40af889639dc06d40a1897e096a02cc021006600841b9813100da1fb413d82790bfa266401489a500b209cc4328e3080b30eec03685550e9e331c085405580420dcc098806d00aa1fb44cc802100da15541b98f630a4a23ec26282ff06320d9457c83b501e501561b9813100421494014824700aa01640e083070c8602840b58e630c223ef2050c1e5017e021e259821280b301541b98131005201640b58087017e0284259821c81430dcc0988055005201640b58087004201b47968209206200fa043c24703ae20cc0f540598ac2085c2928021098a13ac1a480590b62392202ac37302620a0c0a94045848e190c178822f02d6366c7de8e63001a02bc83687d7061e0c341d58045092a07340e185f9010d00a602a8311004223ec2a0802905fe05ac1e389f880ab0dcc098802100da350402a80a10006040a050c373026200841c78d4100da01544de816b004233343f087b30012095405083d504b50286123909902d501561b991590622211c6df8e870ba600be0508fa880430084743825901be17bc6a0402180aa00bc010826f02d503160b2817105210156012800b0042035c33d815b02be01541c9839102d600bc2de8373018a19c42f7806300120d2406c81db0786180c2508247021206bc3e387ab1a2a0dcc4a480a5026a0a841e241098242088a06cc0d70cf63fe206bc05506f200bc010802502d618cc06b86330fba1eac259823d1ff9015633b802102d600bc2a2805504b217bc06c40df804205ac6d1802e81b318cc787405580420dcc1b380550cea196c0d84055821241747928e8d0ce900be010828506e605d402385e510b2058c3b2827500aa00bc2d98a1f0686001474b8d73058e07bc08b8f471a45035e0948256816347340f5409f888218dc3ee87e30fee3d5c3cd87a90b823c3430c861b04b23c0c18e814b04120dac7fa88f680c7127c11f402186e6002c01082950162018c1888e011d0e35044238259013e091c7078602813f17bc31b8f41008d018e0588373052a17a40058021008e018c06c80c701ae400415982bb04b209c405280df013e091a094c20705ea06b206fc5c70bd21d5c30188dd134a19c41d9817d1971027e31b86d280c702c41b985e9013e018c15d409f8bd202c409485c706e60a5409880a5013e036c0ae83930d3e037c1f0810280c70dcc2f480b1025223dc2e3813100160b9c72e821f06f2018a10fc63704ae46ec259822680c7018c33a412986e604c413c83910566042616c867681630dcc2f481310b8e002c0588279071a0422058c221043e0dcc14a85e90262002c2e380b10a9a042418881288213082479680ef843a12cc0eb40b1843e082401080470016091c1228109068603bc05881f10be2) (ReplayFast.packedGroup 6 0x1d54011804100aa01940e0825f01063be202ac0030b8e018c0b54041897e002c31b87e10ada1fdc7e2800308c601640ba80410456015412c8c09131e052c0d3837d00b601bc0e082f1042a21743eb80e5012e123c042406f8c6e195c39a87f71f8a026c001405b9df21b540e0405580063f6410482630141010600180470bc618dc3fb8fc50d1e1d541bd8f2d17923bf40b68e2f0082096409587ed00a9008e0058637003a1fdc7e28003004602dc1bd8d311e5a3bf478f8f5d033a3fc46bc402382be007400586370fee3f1434787550006016c123802302d6171c69c8065007e075a032cbc9217e068a011c00b003a18dc02c806300460bc412f8d0880c7002c8e68003073e062202dc6370fee1ea43f0800300b2470401183750bd6171c130816a804707040a280751a6100760058229039600740e8807b036500760d48002801700740fb801d00520114005401d83f207d41bd8ccd0fee34c47e2814b1dfa096400e8003032a3f8c0df8ce4803b07e40fa8ccd06f638bc0d5400f841e06ca006c4732345000e012800b199a003429b801d0046081c00786570eba06b48e68bc902d6000c10e40238966003200ec2770019003e006853702050036007800d008e00740af802302d6219c0058211159606b2011c67b04ca008c108802500c9008e33d82650016011c031824700de008c2f4901d00b501be31b8ccd1262094a031c15f0882002c2f88fe50f7e220c3f0819f0c1e034a00ec15300163f64113800f001a011c0588209040a05ac2f481eb00e2026446e8076801f0034005834d001e00740128136803b00740af867b008e002c12f863711063aec6048ea10cae15b43df875506f21cd47c58f0d0b8a080c103844306fa23e417985f70fe900760fc815f008e0844220800b069a090c0d5867b045a007464580630ce1007648b8d4b1c5d00360378153003a003400e806f0016089c0a985e50cbe09f41bc81eb182a0262037c67b003a02e4043867b003a00361428025002200340a0401d80160d3400e8153005a05ac03784ef1b9a16e200ec01d03ca09ac7ec800a80df17842a7815f0cf61f5438b8d431bba1eb200ec00b003a01bc049c27f032d01be00e8637118500760ec878b0132068a005c00b0026002c0e981f703a206cc00e8247041e0bbc31b8ab102d601bc0518ee4803b07dc0e881b3041e0bbc31b801d0bfa00cc65682591e0d00760fb81d1036618dc32b8735215a186c17787e1041e15b414c87bf008e119c25985c10f1605a2005c0b3008e002c0e9809303ee18dc0af84410fee1ea47f282470cf607dc0d991cd02d601c42f4826522420332005c0250042002c00e80650042057c062401d803a008400580650042031203bc5f1048d0076010800b008e00742f4816b10ce019200ec5ed06e2011c03b801d00160dc40e785ef013d007600e821c81670a142f280b300160dc401280c90a6e003403b40c98bca00a40058859048e18dc3f086570f661cd4065816b1c0e06b4062c4b304d902ce01281c5016607da05fd1cd0365024e259816880eb052c148406d99f6050c6c9403d807e2a62017c73f051e3b446f184ff1d9d00ae1478d22802700f4017806d0052199c00980bf0bce009401585ed042207e403a81f4802702040b280128057009401e802b0012048404940bd8a9e45440a4403d807a02f42f680250066000c01f8250817b00f405e802504820094049812300f6080205ec02501cd02ce0908008803b147c00e403d804a333401e40af807e0792012c4ed015e009401940af89da13ac27489230205028e2f8804681430704041c20f0311007e0d5834d003e19ec11885e701063334338867505ca032401e408383560d34274801e80eb011c2208231199a1fdc32b87a90eba3f94123807500421814036402f805e02fa03ac1f71792066a00ecccd00b200f40718075003a05aa03ac05900ea020c09181fe810701d429b8ccd1e5a1f8410b87b3001a4524023407581c614dc66680590cd6199c08d80a9030a088c3fb81a518e61f843d4800d049e082410c877f0232011c2ab854508823de41658259079a2f0415c401d9e5a082402c8ccd0fee1ea4333801d008e020c11184411fca01d2041c307024612fc0ff8f1300eb091c02dc8dd00e1003602d801d1b3605ac02c800d00cb07fc0918222801b0164120806500ea00341234075841a086410480590fc21a4c3d985bd0cba0194123909911c641d41e6823d02360614071811901061c441338da1038a19d473082a280cb19747ed405b840e01640de801d1b3605ac333805b03b2085c03a82971dba091a02dc059037a00948fa401d80b60a4c02d80650039021e01180251999019602d80590cba021c05080a300ca06d47008186814705a470081d680cb072403286370cae1d7411c83a48143016c0508f2d041240c408140a180b2016c03280b30cba19c433a85ef06f21f3c17880a0810f407402d81671f8a153c8a880590cce468c0598123010e04b405183f909b6232c087837b01dd019602d80590cd6019480e80af04b230240598123010e053c096406580b6153c8a88059004a0a24032915316be46bc0dc8cf880cb016402d80250512153c335865d036a05a405e81c901020244338867503aa0c141bc85d3074202ba02dc51d00b6016411a405b80ca016c28e80c5199a)) (q (ReplayFast.packedGroup 6 0x3fbc02c831f0b7a1c5c042805f0a9e178453e899b01260474043800d03d241146a8841b1a8605bc01481b708c600dc65580dd02763b040ba800b001e00d40088ddf1a8a1c346ec4011820e09a436486a9012e35ac6ab8d7b00ba360a007c0051fde026c6838d2b19ce122c03f400d800a021400e8fef0a9e1c5c53e801b023a01644cd85e1217202f2005c00b19b500260028003003a00947f782fb1e6202847be82a704424114033800d001e002438b854f0bba0634652400f9d6215340874009a00201e2001c0051fde1f5400182fb0142417400885e9208a02645044003800a3fbc3ea8059000600442f490450566026416e400380ca00147f7801d004a0de4195800319fe00245b2800f14d1000e011802519ba000c53988fd1e3d006e02c8a4a8033008c0f0881f10d6097479c4015800a008c02c838f06560cb467f82fb1d3600cc067886b038e02b44b2400fa0aa199c3348198801300244a9400d800a0534052800c800733741248015001e000c054401599ba09240018a58801f0484124400d800a0cac0aa805a801302c408f82ed005a0272003c0051fde003a002c01d000a3af40028059001201d44cd800d000e018c02080d1002a11c4011856b0626055c1cb8e01010200a420d8ed50ae215d4017847314520bec0258020800f00140048063001a00542388023000e00340028063002a00242b583f702720cea004c0650012001401283fb1a36016400680b70ac6417417d801922d2006c0158819004e018c19980c11fbe0b745144009801a00140129169003600ac40c80b7004e007c00c806300b22dec032833301fa03040278fdf05ba0ac40258a5300122932015c063001a01cc19a805a804f003400d8005004a2fe48b48015022a0ccc032401f80360014012800d1dea01941dc815080370164012800515d60fec01180311d7a03fc01d803d00d9006603190a900d100560028015004e0064012840080330064044808d01160014031802322b615d479885271a7e012c0f18547107900660138015000a00941fe4005804a001401c800500b200341df84e1007e05e407b80650776015c0ea816105161cfa002c02300c601640068d67000a387c21984e5007e0cf41dd839508fa001e01589be800b018c7a283831472001c0028f6f003201cc03440078036018465080068037008c00d8e431d4605d4126801e800f003418f8ea51c8a001c6b7403f80c6028c2c8806880770bec01d402b814e43b4090802a80430074012803f014e262a00fc2c1003a28e4006831f21821bec35490611ade01846b6401b803a0094018400d8036011c012801d09ca0034031804500722fe400f400d8036139400e8047001a00e4022856b004204e2024c04d051e3bbc77984ff1be5011e041801b803a008c023801b00aa092200dc023008e006c05980530092016403a40539d7a415403e8b65018603c426580a7137d012601180b300920bec74d8d531d36362c4df40498046011c059804900a626fc0358d1100e202ba02ac025014d0126112803b1532086a023c01b007e0154031401b803a008c00d804700ee001200dc0230166006c01f804900c602dc03d807705f623f45bd8d110aea0a2c751404982a618dc03d809e808f01c405a803f057a301a00dd0551d7a02cc01180b900360124023843b068a05642da80f10186031c8d18095137e116c090894909962d540534047804641540598eff008d02e600e8f6e81670094059403b844a00ec0c58e3a816f16d403140b3803a008c01840b1936e22ea057ca8705ea2eb204fc02314a2027c539402d8c6a00b2018c03f006102b639882808157297c5378fdc812301941928090814b0c9c09340a3a04201a2001cddb000502861618002813f2cac001409d9652000a04dc1770005026654d8002812704040014087815a000a042ce650005020e68f800280f73d3c00140799b02000a03bcfd7000501d6714800280df43a40014069a052000a032cd970005018e343800280b7221c00140598cf2000a02ac5ad0005011e1c38002808b193c00140419f6a000a019c37501fe066405d80a5055500b600184f1000613cc01f8068805712cc5aa40298466134467a402389e2000a010c10d003f06ec09f401d89e6000a009c03d1c9e0184729400f801e349c0308d2a801f0a2c1478ee8801b00ac769400b851e36d2001c025000604ca004c0791689000e001801300160c7c0ba800903ee08a400685c7017e05aa006c1c5199a074417881f708c61a3c717875505e6003c0d087e10ada3c1c14c81250592038404b838b0e8e1a9a004c1dd199a00340fc81f30d1e1fdc3f187551eb21e4c00e8375015604c40a9800908f60274173817b184a22a40a3864a803b00b400f816a801b3f646668183003a003432f8ccd132e33343478755001a197c0c181a304721fa41bc8f8b1fb90036666868f0eaa060c10480590262008400680af0066237411c824707d203d47ee400d8412085c179816b037e064c0cc814b1812332412c8047001a0642010cccd0306007604981d880270114014400b80160084009400b800600740058023015207b41bd839f03ce0bc48b38db104b208ec0b58cad0bde1f3a011c00b0006007431b87f70cae3f1439a80230082026c0ec404180460074049800a8047002c31b801d0fc215b43fb8fc50d1e) (q (ReplayFast.packedGroup 3 0x2457583fb1d7a0f1c7f78059097a138c02180690bde000c07f8527002a39fc0554003800a009400080091d7a0f1c7f780188003001400580590002189c33a832d09cd00060328005001a00740058007237e000c7b7801700fa031c8b58b6520aa006c7f78023071e0c9419582330002063c7608013233e01e2005c005003a01641df800f02250026001856f001203dc00d8ee306220e3c04380e90229002600280030ade03dc00d800d04660024028800b003a46fc7f7801109c20122008c005000615bc048400f864a0192006c00501020242005c08f00de0ed40768081021d00260028009003a000c8df801b004a) (ReplayFast.packedGroup 1 0x141a080050006000419580648007001419680648003000400584e6800300140008025003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31569 : (runProg 6 (evenMask 217) (s31569,get4 s31569 0) p31569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h10 h28 h30 h40 h46 h52 h54 h56 h61 h64 h76 h84 h90 h96 h107 h108 h111 h120 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u104 := (R u40 Z2030 40)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31569 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R Z4921 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1762,Z5709,Z1762,Z1762⟩,⟨(R u127 Z2866 127),Z7416,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4227,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1073,(R Z5133 u84 84),Z1073,Z1073⟩,⟨(R Z1974 u104 104),Z6425,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3318,(R Z7615 u111 111),Z3318,Z3318⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z4507,(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5325 u90 90),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6808 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3505⟩,⟨⟨Z680,(R (R Z4766 u76 76) u84 84),Z680,Z680⟩,⟨Z1559,Z5504,Z1559,Z1559⟩,⟨Z2613,Z7026,Z2613,Z2613⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3990 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,(R Z4985 u96 96),Z909,Z909⟩,⟨(R u40 Z1819 40),Z5830,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u121 Z2951 121),Z7461,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z288,(R Z4287 u90 90),Z288,Z288⟩,⟨Z1112,(R Z5185 u84 84),Z1112,Z1112⟩,⟨(R u71 Z2022 71),(R Z6541 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3355,(R Z7676 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u10 Z456 10),Z4627,(R u10 Z456 10),(R u10 Z456 10)⟩,⟨Z1358,(R Z5357 u90 90),Z1358,Z1358⟩,⟨(R u126 Z2390 126),(R (R Z6845 u28 28) u111 111),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3533⟩,⟨⟨(R u7 Z713 7),(R (R Z4797 u76 76) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5587 u96 96),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2661 u123 123),Z7232,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3752⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z4059 u90 90),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z958,Z5036,Z958,Z958⟩,⟨Z1879,Z6002,Z1879,Z1879⟩,⟨(R u57 Z3022 57),(R Z7520 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4363,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R Z5235 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2091 57),(R Z6710 u52 52),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3413,(R Z7734 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u10 Z547 10),Z4687,(R u10 Z547 10),(R u10 Z547 10)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R Z5397 u90 90),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2507,Z6925,Z2507,Z2507⟩,Z3594⟩,⟨⟨Z761,(R (R Z4836 u76 76) u96 96),Z761,Z761⟩,⟨(R u65 Z1703 65),(R Z5634 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7301,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3792⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4139 u84 84) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1038,(R (R Z5080 u84 84) u90 90),Z1038,Z1038⟩,⟨Z1923,(R Z6286 u52 52),Z1923,Z1923⟩,⟨(R u126 Z3204 126),Z7581,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4447 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),Z5270,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6772,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3452,(R Z7784 u111 111),Z3452,Z3452⟩⟩,⟨⟨Z631,(R Z4743 u76 76),Z631,Z631⟩,⟨Z1485,Z5447,Z1485,Z1485⟩,⟨Z2560,Z6976,Z2560,Z2560⟩,Z3623⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4876 u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1741,Z5670,Z1741,Z1741⟩,⟨(R u126 Z2803 126),(R Z7354 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3903 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R Z4940 u90 90),Z864,Z864⟩,⟨Z1768,Z5734,Z1768,Z1768⟩,⟨(R u56 (R u40 Z2888 40) 56),Z7428,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4247,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R Z5142 u84 84),Z1079,Z1079⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6450,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3323,Z7622,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z405 1),Z4539,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1242 57),(R (R Z5340 u90 90) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2339,(R Z6819 u28 28),Z2339,Z2339⟩,Z3512⟩,⟨⟨Z687,(R Z4774 u76 76),Z687,Z687⟩,⟨(R Z1578 u63 63),Z5524,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2635 u52 52),Z7182,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4010 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4994,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u108 Z1846 108),Z5848,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2962 121),(R Z7488 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z292,(R Z4299 u90 90),Z292,Z292⟩,⟨Z1116,(R Z5198 u90 90),Z1116,Z1116⟩,⟨(R u40 Z2035 40),(R (R Z6562 u28 28) u52 52),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z3373,(R (R Z7694 u28 28) u111 111),Z3373,Z3373⟩⟩,⟨⟨(R u10 Z462 10),Z4650,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1370,(R Z5363 u90 90),Z1370,Z1370⟩,⟨Z2396,(R Z6866 u111 111),Z2396,Z2396⟩,Z3548⟩,⟨⟨(R u7 Z720 7),(R Z4811 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R Z5594 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2694,(R Z7251 u28 28),Z2694,Z2694⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4083,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z968 u84 84),Z5052,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1899,Z6026,Z1899,Z1899⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7529 u28 28) u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4391,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R Z5240 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z6725,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3424,(R Z7742 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4703,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5404 u90 90),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u57 Z2518 57),(R Z6936 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3608⟩,⟨⟨Z774,(R Z4842 u76 76),Z774,Z774⟩,⟨Z1714,Z5653,Z1714,Z1714⟩,⟨Z2748,Z7320,Z2748,Z2748⟩,Z3806⟩⟩,⟨⟨⟨Z159,(R Z4151 u84 84),Z159,Z159⟩,⟨Z1047,(R Z5103 u84 84),Z1047,Z1047⟩,⟨Z1931,Z6325,Z1931,Z1931⟩,⟨(R u126 Z3208 126),(R Z7588 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4462 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1183,Z5290,Z1183,Z1183⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6779,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3469,(R Z7801 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z644,(R (R Z4751 u76 76) u84 84),Z644,Z644⟩,⟨(R Z1496 u125 125),Z5457,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6986,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3635⟩,⟨⟨Z811,(R Z4883 u76 76),Z811,Z811⟩,⟨Z1750,Z5683,Z1750,Z1750⟩,⟨(R u126 Z2816 126),Z7364,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3955,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z877,(R Z4950 u90 90),Z877,Z877⟩,⟨Z1788,Z5762,Z1788,Z1788⟩,⟨(R u57 Z2937 57),(R Z7442 u52 52),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z247,(R Z4265 u90 90),Z247,Z247⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5151 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z6494 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3333,Z7637,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z430 65),Z4559,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),(R (R Z5345 u90 90) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2346 u125 125),(R Z6829 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3521⟩,⟨⟨(R Z700 u74 74),(R Z4782 u76 76),(R Z700 u74 74),(R Z700 u74 74)⟩,⟨(R u127 Z1594 127),Z5530,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2645,(R Z7200 u52 52),Z2645,Z2645⟩,Z3712⟩⟩,⟨⟨⟨Z35,(R Z4023 u76 76),Z35,Z35⟩,⟨Z919,Z5000,Z919,Z919⟩,⟨(R u108 Z1853 108),Z5954,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7499 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z296,(R Z4318 u96 96),Z296,Z296⟩,⟨Z1123,(R Z5204 u90 90),Z1123,Z1123⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z6622 u52 52),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3380,Z7705,Z3380,Z3380⟩⟩,⟨⟨Z499,Z4658,Z499,Z499⟩,⟨Z1378,(R Z5371 u90 90),Z1378,Z1378⟩,⟨(R Z2425 u63 63),Z6873,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3566⟩,⟨⟨(R u71 Z733 71),(R Z4822 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1680,(R Z5606 u96 96),Z1680,Z1680⟩,⟨(R Z2713 u120 120),Z7266,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4103,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z976,(R Z5066 u84 84),Z976,Z976⟩,⟨Z1905,(R Z6062 u28 28),Z1905,Z1905⟩,⟨(R u108 Z3116 108),Z7546,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z328 71),Z4415,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),Z5247,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6753,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3430,(R (R Z7751 u28 28) u111 111),Z3430,Z3430⟩⟩,⟨⟨Z615,(R (R Z4733 u76 76) u84 84),Z615,Z615⟩,⟨Z1464,Z5429,Z1464,Z1464⟩,⟨(R u121 Z2541 121),Z6952,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3613⟩,⟨⟨Z780,(R Z4847 u76 76),Z780,Z780⟩,⟨Z1724,Z5658,Z1724,Z1724⟩,⟨Z2758,Z7332,Z2758,Z2758⟩,Z3826⟩⟩,⟨⟨⟨Z164,(R Z4182 u84 84),Z164,Z164⟩,⟨Z1054,(R (R Z5119 u84 84) u96 96),Z1054,Z1054⟩,⟨Z1956,Z6374,Z1956,Z1956⟩,⟨(R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127),(R (R Z7594 u28 28) u111 111),(R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127),(R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4475,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u56 Z1197 56),Z5301,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6785,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3488,Z7822,Z3488,Z3488⟩⟩,⟨⟨Z650,(R (R Z4756 u76 76) u84 84),Z650,Z650⟩,⟨(R u126 Z1535 126),Z5481,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2598,(R Z6995 u28 28),Z2598,Z2598⟩,Z3647⟩,⟨⟨(R u1 Z825 1),(R Z4896 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1754,Z5689,Z1754,Z1754⟩,⟨(R u56 Z2826 56),Z7377,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3978 u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z4977,Z884,Z884⟩,⟨(R u107 Z1805 107),Z5777,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z2945 57),(R Z7447 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z270,(R Z4274 u90 90),Z270,Z270⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5172 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z6510,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3341,Z7654,Z3341,Z3341⟩⟩,⟨⟨(R u10 Z446 10),Z4575,(R u10 Z446 10),(R u10 Z446 10)⟩,⟨(R u121 Z1280 121),(R Z5352 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2382 126),(R Z6839 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3527⟩,⟨⟨(R Z704 u74 74),(R (R Z4789 u76 76) u90 90),(R Z704 u74 74),(R Z704 u74 74)⟩,⟨(R Z1600 u96 96),Z5568,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2652,(R Z7217 u28 28),Z2652,Z2652⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4044 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z940,Z5015,Z940,Z940⟩,⟨Z1860,Z5982,Z1860,Z1860⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7510 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4331,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1127,Z5216,Z1127,Z1127⟩,⟨(R u40 Z2048 40),(R Z6665 u52 52),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z3386,Z7717,Z3386,Z3386⟩⟩,⟨⟨(R u107 Z532 107),Z4667,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1390 u123 123),(R Z5380 u90 90),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u40 Z2463 40),Z6910,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3579⟩,⟨⟨(R u71 Z745 71),(R (R Z4830 u76 76) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),(R Z5615 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7281 u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4123 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R (R (R Z5075 u84 84) u90 90) u96 96),Z1023,Z1023⟩,⟨Z1919,Z6098,Z1919,Z1919⟩,⟨(R u126 Z3200 126),(R Z7568 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4427 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z5256,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6758,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3445,(R (R (R Z7766 u28 28) u52 52) u111 111),Z3445,Z3445⟩⟩,⟨⟨Z623,(R Z4737 u76 76),Z623,Z623⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5441 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R Z6961 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3617⟩,⟨⟨Z788,(R Z4860 u76 76),Z788,Z788⟩,⟨Z1731,Z5665,Z1731,Z1731⟩,⟨(R Z2767 u125 125),(R Z7341 u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3830⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4207,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1064,(R Z5127 u84 84),Z1064,Z1064⟩,⟨Z1969,Z6406,Z1969,Z1969⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7599,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4495,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5316 u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u108 Z2282 108),(R Z6791 u52 52),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3498⟩,⟨⟨Z654,(R (R Z4761 u76 76) u84 84),Z654,Z654⟩,⟨Z1553,Z5492,Z1553,Z1553⟩,⟨Z2608,Z7016,Z2608,Z2608⟩,Z3663⟩,⟨⟨(R u65 Z845 65),(R Z4909 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,Z5696,Z1758,Z1758⟩,⟨(R u56 Z2832 56),Z7404,(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z4927,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,Z5715,Z1763,Z1763⟩,⟨(R u127 Z2868 127),Z7417,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4231,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1075,(R Z5136 u84 84),Z1075,Z1075⟩,⟨Z1975,Z6426,Z1975,Z1975⟩,⟨Z3319,(R Z7616 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u10 (R u1 Z392 1) 10),Z4508,(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5328 u90 90),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6811,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3506⟩,⟨⟨Z681,(R (R Z4768 u76 76) u90 90),Z681,Z681⟩,⟨Z1565,(R Z5519 u96 96),Z1565,Z1565⟩,⟨Z2632,(R (R Z7034 u52 52) u111 111),Z2632,Z2632⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3999 u76 76) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4989 u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1822,Z5833,Z1822,Z1822⟩,⟨(R u121 Z2952 121),Z7468,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z289,(R Z4288 u90 90),Z289,Z289⟩,⟨Z1113,(R Z5188 u84 84),Z1113,Z1113⟩,⟨(R u40 Z2031 40),(R Z6542 u28 28),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z3357,(R Z7689 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u10 Z459 10),Z4631,(R u10 Z459 10),(R u10 Z459 10)⟩,⟨(R Z1364 u28 28),(R Z5358 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2391 126),(R (R Z6846 u28 28) u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3534⟩,⟨⟨(R u7 Z714 7),(R Z4803 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5588 u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2663 u123 123),Z7241,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3753⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4067,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z964 u84 84),Z5040,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1885,Z6005,Z1885,Z1885⟩,⟨(R u57 Z3033 57),(R Z7523 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4370 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R Z5236 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2100 57),Z6716,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3415,(R Z7735 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u10 Z548 10),Z4695,(R u10 Z548 10),(R u10 Z548 10)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5398 u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2509 57),Z6926,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3595⟩,⟨⟨Z768,(R Z4838 u76 76),Z768,Z768⟩,⟨(R u65 Z1704 65),(R Z5636 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7305 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4142 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,(R (R Z5081 u84 84) u90 90),Z1041,Z1041⟩,⟨Z1924,(R Z6309 u28 28),Z1924,Z1924⟩,⟨(R u126 Z3205 126),Z7582,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4450 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),Z5275,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6773,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3455,(R Z7785 u52 52),Z3455,Z3455⟩⟩,⟨⟨Z632,(R Z4744 u76 76),Z632,Z632⟩,⟨Z1487,Z5450,Z1487,Z1487⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6980 u52 52),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3627⟩,⟨⟨(R Z808 u96 96),(R Z4877 u76 76),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1743,Z5680,Z1743,Z1743⟩,⟨(R u126 Z2806 126),(R Z7355 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3915,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z869,(R Z4944 u90 90),Z869,Z869⟩,⟨Z1771,Z5736,Z1771,Z1771⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7434 u28 28),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4248,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R Z5146 u84 84),Z1082,Z1082⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6469,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z3326,(R Z7632 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z424 65),Z4545,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R (R Z5341 u90 90) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2342 u111 111) u125 125),Z6822,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3515⟩,⟨⟨Z692,(R Z4777 u76 76),Z692,Z692⟩,⟨(R Z1579 u63 63),Z5526,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2640,(R Z7192 u28 28),Z2640,Z2640⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4011 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z915 u90 90),Z4995,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1847,Z5855,Z1847,Z1847⟩,⟨(R u121 Z2963 121),(R Z7491 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z293,(R Z4305 u90 90),Z293,Z293⟩,⟨Z1118,(R Z5200 u90 90),Z1118,Z1118⟩,⟨(R u56 (R u40 Z2036 40) 56),Z6577,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨Z3375,(R (R Z7695 u28 28) u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u10 Z465 10),Z4651,(R u10 Z465 10),(R u10 Z465 10)⟩,⟨Z1372,(R Z5365 u90 90),Z1372,Z1372⟩,⟨Z2403,(R Z6867 u52 52),Z2403,Z2403⟩,Z3550⟩,⟨⟨(R u7 Z722 7),(R Z4814 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R Z5596 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2695,(R (R Z7255 u28 28) u52 52),Z2695,Z2695⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4091,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,(R Z5061 u84 84),Z969,Z969⟩,⟨Z1900,Z6050,Z1900,Z1900⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7533,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4394,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R Z5241 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),(R Z6729 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3425,(R (R Z7745 u28 28) u111 111),Z3425,Z3425⟩⟩,⟨⟨Z599,Z4704,Z599,Z599⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R Z5406 u90 90),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2521 57),Z6939,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3609⟩,⟨⟨Z777,(R Z4843 u76 76),Z777,Z777⟩,⟨Z1717,Z5655,Z1717,Z1717⟩,⟨Z2749,(R Z7322 u28 28),Z2749,Z2749⟩,Z3808⟩⟩,⟨⟨⟨Z161,(R Z4162 u84 84),Z161,Z161⟩,⟨Z1049,(R Z5113 u84 84),Z1049,Z1049⟩,⟨(R u40 Z1937 40),Z6350,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 Z3209 126),(R Z7589 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4463 u96 96),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u56 Z1191 56),Z5292,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6780,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3470,(R Z7806 u52 52),Z3470,Z3470⟩⟩,⟨⟨Z646,(R (R (R Z4752 u76 76) u84 84) u90 90),Z646,Z646⟩,⟨(R Z1497 u125 125),Z5462,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2589,(R Z6990 u52 52),Z2589,Z2589⟩,Z3642⟩,⟨⟨(R u1 Z814 1),(R Z4885 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1751,Z5685,Z1751,Z1751⟩,⟨(R u126 Z2818 126),Z7370,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3973 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z879,Z4964,Z879,Z879⟩,⟨(R Z1790 u43 43),Z5766,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2939 57),(R Z7444 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z267,(R Z4266 u90 90),Z267,Z267⟩,⟨(R Z1099 u54 54),(R Z5155 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1992 7),Z6498,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3335,(R Z7641 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z431 65),Z4563,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R (R Z5346 u90 90) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6832,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3522⟩,⟨⟨(R Z701 u74 74),(R (R (R Z4786 u76 76) u90 90) u96 96),(R Z701 u74 74),(R Z701 u74 74)⟩,⟨(R u127 Z1595 127),Z5540,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2646,(R Z7205 u28 28),Z2646,Z2646⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4024 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,Z5010,Z924,Z924⟩,⟨Z1854,Z5961,Z1854,Z1854⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7501,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z302 7),Z4321,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1124,(R Z5206 u90 90),Z1124,Z1124⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6626,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3382,Z7712,Z3382,Z3382⟩⟩,⟨⟨Z514,Z4659,Z514,Z514⟩,⟨Z1379,(R Z5374 u90 90),Z1379,Z1379⟩,⟨(R (R Z2426 u43 43) u63 63),(R (R Z6881 u52 52) u111 111),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3568⟩,⟨⟨(R u71 Z736 71),(R Z4824 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),(R Z5609 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7272,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3780⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4114,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z982,(R Z5067 u84 84),Z982,Z982⟩,⟨Z1908,Z6074,Z1908,Z1908⟩,⟨(R u108 Z3117 108),(R Z7550 u52 52),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u71 Z329 71),Z4416,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),Z5248,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),(R Z6754 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3437,(R (R Z7752 u28 28) u52 52),Z3437,Z3437⟩⟩,⟨⟨Z618,(R Z4734 u76 76),Z618,Z618⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5432 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z6953,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3614⟩,⟨⟨Z782,(R Z4851 u76 76),Z782,Z782⟩,⟨Z1726,Z5659,Z1726,Z1726⟩,⟨Z2761,(R Z7333 u28 28),Z2761,Z2761⟩,Z3827⟩⟩,⟨⟨⟨Z166,(R Z4183 u84 84),Z166,Z166⟩,⟨Z1056,(R (R Z5120 u84 84) u96 96),Z1056,Z1056⟩,⟨Z1957,Z6377,Z1957,Z1957⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R (R Z7595 u28 28) u52 52),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4486,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1199,Z5305,Z1199,Z1199⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6786,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3489,(R (R Z7830 u52 52) u111 111),Z3489,Z3489⟩⟩,⟨⟨Z651,(R (R Z4757 u76 76) u84 84),Z651,Z651⟩,⟨(R u126 Z1536 126),Z5486,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2599,(R (R Z6999 u28 28) u52 52),Z2599,Z2599⟩,Z3649⟩,⟨⟨(R u1 Z827 1),(R Z4899 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1755,Z5691,Z1755,Z1755⟩,⟨(R u56 Z2828 56),(R Z7381 u52 52),(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3979 u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z885,(R Z4979 u96 96),Z885,Z885⟩,⟨(R u107 Z1808 107),Z5784,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u57 Z2946 57),(R (R Z7451 u28 28) u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z271,(R Z4275 u90 90),Z271,Z271⟩,⟨Z1103,(R Z5174 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1997 7),(R Z6525 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3351,Z7661,Z3351,Z3351⟩⟩,⟨⟨(R u10 Z450 10),Z4581,(R u10 Z450 10),(R u10 Z450 10)⟩,⟨(R Z1282 u90 90),(R Z5353 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u126 Z2384 126),(R Z6840 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3528⟩,⟨⟨Z705,(R (R Z4791 u76 76) u90 90),Z705,Z705⟩,⟨Z1614,Z5570,Z1614,Z1614⟩,⟨Z2655,Z7220,Z2655,Z2655⟩,Z3739⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4055,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z941,Z5019,Z941,Z941⟩,⟨(R u108 Z1864 108),Z5986,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7512 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4342,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1128,Z5218,Z1128,Z1128⟩,⟨(R u40 Z2052 40),(R Z6666 u52 52),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3388,(R Z7720 u111 111),Z3388,Z3388⟩⟩,⟨⟨(R u107 Z535 107),Z4668,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1391 u123 123),(R Z5390 u90 90),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u108 Z2493 108),Z6911,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3589⟩,⟨⟨(R u71 Z748 71),(R (R Z4831 u76 76) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R Z5625 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7295,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4126 u84 84) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1025,(R (R Z5076 u84 84) u90 90),Z1025,Z1025⟩,⟨Z1920,Z6190,Z1920,Z1920⟩,⟨(R u126 Z3201 126),Z7571,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4431 u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),Z5261,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2167,(R Z6762 u52 52),Z2167,Z2167⟩,⟨Z3446,(R (R Z7768 u28 28) u52 52),Z3446,Z3446⟩⟩,⟨⟨Z626,(R (R Z4738 u76 76) u96 96),Z626,Z626⟩,⟨Z1475,Z5443,Z1475,Z1475⟩,⟨(R u121 Z2550 121),Z6964,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3618⟩,⟨⟨Z799,(R Z4861 u76 76),Z799,Z799⟩,⟨Z1734,Z5666,Z1734,Z1734⟩,⟨(R Z2769 u125 125),Z7346,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4211,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1067,(R Z5128 u84 84),Z1067,Z1067⟩,⟨(R Z1971 u104 104),(R Z6410 u28 28),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7605,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4499,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5320 u90 90),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z6796 u28 28),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3500⟩,⟨⟨(R u10 Z657 10),(R (R Z4762 u76 76) u84 84),(R u10 Z657 10),(R u10 Z657 10)⟩,⟨Z1554,Z5495,Z1554,Z1554⟩,⟨Z2610,(R Z7020 u52 52),Z2610,Z2610⟩,Z3665⟩,⟨⟨(R u65 Z847 65),(R Z4911 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1759,Z5698,Z1759,Z1759⟩,⟨Z2838,Z7405,Z2838,Z2838⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z4935,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1764,Z5730,Z1764,Z1764⟩,⟨(R u127 Z2869 127),(R Z7421 u52 52),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4235,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R Z5138 u84 84),Z1076,Z1076⟩,⟨(R Z1976 u104 104),(R Z6442 u52 52),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3321,(R Z7620 u111 111),Z3321,Z3321⟩⟩,⟨⟨(R u10 (R u1 Z395 1) 10),Z4531,(R u10 (R u1 Z395 1) 10),(R u10 (R u1 Z395 1) 10)⟩,⟨Z1235,(R Z5333 u90 90),Z1235,Z1235⟩,⟨(R (R Z2320 u46 46) u61 61),Z6812,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3509⟩,⟨⟨Z682,(R (R Z4771 u76 76) u96 96),Z682,Z682⟩,⟨Z1574,Z5521,Z1574,Z1574⟩,⟨Z2633,Z7176,Z2633,Z2633⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4002 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4991,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u40 Z1825 40),Z5841,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u121 Z2953 121),(R Z7472 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z290,(R Z4291 u90 90),Z290,Z290⟩,⟨Z1114,(R Z5196 u90 90),Z1114,Z1114⟩,⟨(R u40 Z2032 40),(R Z6545 u28 28),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z3359,(R Z7690 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u10 Z460 10),Z4635,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1368,(R Z5359 u90 90),Z1368,Z1368⟩,⟨(R u126 Z2393 126),Z6850,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3545⟩,⟨⟨(R u7 Z716 7),(R Z4806 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5591 u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2664 u123 123),Z7242,(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4071 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),Z5045,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1893,Z6006,Z1893,Z1893⟩,⟨Z3071,(R Z7524 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z321 71),(R Z4371 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R Z5237 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6721 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3417,(R (R Z7739 u28 28) u52 52),Z3417,Z3417⟩⟩,⟨⟨Z551,Z4696,Z551,Z551⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5399 u90 90),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u57 Z2512 57),(R Z6930 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3596⟩,⟨⟨Z770,(R Z4839 u76 76),Z770,Z770⟩,⟨Z1706,(R Z5645 u96 96),Z1706,Z1706⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7310 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4147 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,(R (R Z5086 u84 84) u90 90),Z1044,Z1044⟩,⟨(R u40 Z1925 40),(R Z6310 u28 28),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 Z3206 126),(R Z7586 u52 52),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4451 u96 96),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u71 Z1175 71),Z5285,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6776 u111 111),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3456,Z7786,Z3456,Z3456⟩⟩,⟨⟨Z635,(R Z4745 u76 76),Z635,Z635⟩,⟨Z1490,Z5452,Z1490,Z1490⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6982 u28 28),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3632⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z4879 u76 76),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1744,Z5681,Z1744,Z1744⟩,⟨(R u126 Z2807 126),(R Z7356 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3931,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,(R Z4945 u90 90),Z873,Z873⟩,⟨Z1777,Z5745,Z1777,Z1777⟩,⟨(R u57 Z2935 57),Z7437,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4262 u90 90) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R Z5149 u84 84),Z1088,Z1088⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z6486 u52 52),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z3328,(R Z7633 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z427 65),Z4547,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1250 57),(R (R Z5342 u90 90) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2344 u111 111) u125 125),Z6823,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3517⟩,⟨⟨Z693,(R Z4778 u76 76),Z693,Z693⟩,⟨Z1590,Z5527,Z1590,Z1590⟩,⟨Z2642,Z7195,Z2642,Z2642⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4019 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4996,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1848,Z5858,Z1848,Z1848⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7494,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z294,(R Z4307 u90 90),Z294,Z294⟩,⟨Z1119,(R Z5201 u90 90),Z1119,Z1119⟩,⟨(R u56 (R u40 Z2038 40) 56),Z6578,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨Z3376,Z7698,Z3376,Z3376⟩⟩,⟨⟨Z493,Z4654,Z493,Z493⟩,⟨Z1373,(R Z5366 u90 90),Z1373,Z1373⟩,⟨Z2405,(R Z6871 u111 111),Z2405,Z2405⟩,Z3563⟩,⟨⟨(R u7 Z723 7),(R Z4816 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1668 1),(R Z5601 u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2700,Z7259,Z2700,Z2700⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4094,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,(R Z5063 u84 84),Z971,Z971⟩,⟨Z1902,Z6053,Z1902,Z1902⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7540,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4399,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z5243 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6750,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3427,(R (R Z7746 u28 28) u52 52),Z3427,Z3427⟩⟩,⟨⟨Z602,Z4715,Z602,Z602⟩,⟨Z1447,(R Z5410 u90 90),Z1447,Z1447⟩,⟨(R u121 Z2535 121),Z6940,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3610⟩,⟨⟨Z778,(R Z4844 u76 76),Z778,Z778⟩,⟨Z1718,Z5656,Z1718,Z1718⟩,⟨Z2755,Z7325,Z2755,Z2755⟩,Z3809⟩⟩,⟨⟨⟨Z162,(R Z4171 u84 84),Z162,Z162⟩,⟨Z1051,(R (R Z5116 u84 84) u96 96),Z1051,Z1051⟩,⟨(R (R Z1949 u46 46) u54 54),Z6358,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7590 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4464 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1193,Z5294,Z1193,Z1193⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6782,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3471,(R (R Z7815 u52 52) u111 111),Z3471,Z3471⟩⟩,⟨⟨Z647,(R (R Z4754 u76 76) u84 84),Z647,Z647⟩,⟨(R Z1498 u125 125),Z5466,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2590,(R Z6993 u28 28),Z2590,Z2590⟩,Z3644⟩,⟨⟨(R u1 Z817 1),(R Z4887 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1752,Z5687,Z1752,Z1752⟩,⟨(R Z2821 u120 120),Z7371,(R Z2821 u120 120),(R Z2821 u120 120)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3974 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z881,Z4967,Z881,Z881⟩,⟨(R u107 Z1793 107),Z5768,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u57 Z2940 57),(R Z7445 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z268,(R Z4267 u90 90),Z268,Z268⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5165 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z6502,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3337,(R Z7646 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z436 u74 74),Z4567,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u121 Z1277 121),(R (R Z5348 u90 90) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2377 126),Z6833,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3524⟩,⟨⟨Z702,(R (R Z4787 u76 76) u90 90),Z702,Z702⟩,⟨(R u127 Z1597 127),Z5549,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2649,Z7208,Z2649,Z2649⟩,Z3733⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z4035 u76 76),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z926,Z5013,Z926,Z926⟩,⟨(R u108 Z1858 108),Z5974,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7502 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4322,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1125,Z5210,Z1125,Z1125⟩,⟨(R u56 (R u40 Z2046 40) 56),(R Z6646 u52 52),(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨Z3384,(R Z7715 u111 111),Z3384,Z3384⟩⟩,⟨⟨(R Z515 u43 43),Z4665,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1384,(R Z5375 u90 90),Z1384,Z1384⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6883 u52 52),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3570⟩,⟨⟨(R u71 Z739 71),(R (R Z4826 u76 76) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),(R Z5610 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7276 u52 52),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3782⟩⟩,⟨⟨⟨Z88,Z4115,Z88,Z88⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5068 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1911,Z6077,Z1911,Z1911⟩,⟨(R Z3119 u123 123),(R Z7555 u52 52),(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4422 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z5252,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z6756,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3441,(R (R Z7756 u28 28) u111 111),Z3441,Z3441⟩⟩,⟨⟨Z620,(R (R Z4735 u76 76) u90 90),Z620,Z620⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5436 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2544 121),(R Z6957 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3615⟩,⟨⟨Z783,(R Z4852 u76 76),Z783,Z783⟩,⟨Z1729,Z5661,Z1729,Z1729⟩,⟨Z2764,Z7337,Z2764,Z2764⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4191 u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1058,(R (R Z5123 u84 84) u96 96),Z1058,Z1058⟩,⟨Z1960,(R Z6394 u52 52),Z1960,Z1960⟩,⟨(R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127),(R Z7596 u28 28),(R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127),(R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4491,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 Z1200 56),Z5308,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u108 Z2279 108),Z6787,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3491⟩,⟨⟨Z652,(R (R Z4758 u76 76) u84 84),Z652,Z652⟩,⟨(R u126 Z1546 126),Z5488,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2602,Z7003,Z2602,Z2602⟩,Z3651⟩,⟨⟨(R u65 Z840 65),(R (R Z4905 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,Z5693,Z1756,Z1756⟩,⟨(R u56 Z2829 56),(R Z7385 u111 111),(R u56 Z2829 56),(R u56 Z2829 56)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3983 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z887,(R Z4981 u96 96),Z887,Z887⟩,⟨Z1814,Z5821,Z1814,Z1814⟩,⟨(R u57 Z2947 57),Z7454,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z272,(R Z4283 u90 90),Z272,Z272⟩,⟨Z1105,(R Z5176 u84 84),Z1105,Z1105⟩,⟨(R u71 Z2016 71),(R Z6526 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3352,Z7667,Z3352,Z3352⟩⟩,⟨⟨(R u10 Z452 10),Z4583,(R u10 Z452 10),(R u10 Z452 10)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5355 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2386 126),(R Z6841 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3530⟩,⟨⟨(R u7 Z707 7),(R (R Z4792 u76 76) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5579,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2658,Z7221,Z2658,Z2658⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4056,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z942,Z5029,Z942,Z942⟩,⟨(R Z1867 u104 104),(R Z5990 u28 28),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7515,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4351,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,Z5220,Z1129,Z1129⟩,⟨Z2083,Z6670,Z2083,Z2083⟩,⟨Z3390,(R Z7721 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u107 Z538 107),Z4675,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1392 u123 123),(R Z5392 u90 90),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u108 Z2499 108),Z6920,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3591⟩,⟨⟨(R Z754 u111 111),(R (R Z4832 u76 76) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1700 65),(R Z5630 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2719,(R Z7297 u28 28),Z2719,Z2719⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4127 u84 84) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1030,(R (R Z5077 u84 84) u90 90),Z1030,Z1030⟩,⟨Z1921,Z6210,Z1921,Z1921⟩,⟨(R u126 Z3202 126),Z7572,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z334,(R Z4442 u96 96),Z334,Z334⟩,⟨(R u71 Z1169 71),Z5266,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2173 108),Z6767,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3447,Z7770,Z3447,Z3447⟩⟩,⟨⟨Z628,(R Z4739 u76 76),Z628,Z628⟩,⟨Z1476,Z5444,Z1476,Z1476⟩,⟨(R u121 Z2551 121),Z6965,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3619⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4862 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1735,Z5667,Z1735,Z1735⟩,⟨(R Z2770 u125 125),Z7347,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3833⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4215,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1070,(R Z5131 u84 84),Z1070,Z1070⟩,⟨(R Z1972 u104 104),Z6418,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z3302 126),Z7606,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4505,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5321 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2295,Z6800,Z2295,Z2295⟩,Z3501⟩,⟨⟨(R u10 Z663 10),(R (R Z4763 u76 76) u84 84),(R u10 Z663 10),(R u10 Z663 10)⟩,⟨Z1555,Z5497,Z1555,Z1555⟩,⟨Z2611,(R Z7024 u111 111),Z2611,Z2611⟩,Z3671⟩,⟨⟨(R u65 Z849 65),(R Z4914 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1760,Z5700,Z1760,Z1760⟩,⟨(R u127 Z2862 127),(R Z7409 u52 52),(R u127 Z2862 127),(R u127 Z2862 127)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3895 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,(R (R Z4939 u90 90) u96 96),Z859,Z859⟩,⟨Z1766,Z5733,Z1766,Z1766⟩,⟨(R Z2874 u120 120),Z7427,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4239,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z5141 u84 84),Z1077,Z1077⟩,⟨Z1977,Z6446,Z1977,Z1977⟩,⟨Z3322,(R Z7621 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z398 1),Z4535,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R Z5338 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2328,(R Z6816 u52 52),Z2328,Z2328⟩,Z3510⟩,⟨⟨Z686,(R Z4772 u76 76),Z686,Z686⟩,⟨(R Z1577 u63 63),Z5522,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2634 u52 52),Z7181,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4004 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z913 u84 84),Z4992,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u40 Z1831 40),Z5845,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u121 Z2961 121),(R Z7476 u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z291,(R Z4295 u90 90),Z291,Z291⟩,⟨Z1115,(R Z5197 u90 90),Z1115,Z1115⟩,⟨(R u56 (R u40 Z2033 40) 56),(R Z6546 u28 28),(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨Z3372,(R Z7691 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u10 Z461 10),Z4643,(R u10 Z461 10),(R u10 Z461 10)⟩,⟨Z1369,(R Z5361 u90 90),Z1369,Z1369⟩,⟨(R u126 Z2394 126),(R Z6861 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3546⟩,⟨⟨(R u7 Z719 7),(R Z4807 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,(R Z5592 u96 96),Z1659,Z1659⟩,⟨(R Z2665 u123 123),(R Z7250 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4082,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),Z5049,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1894,(R Z6022 u52 52),Z1894,Z1894⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7525 u28 28),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4383,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R Z5239 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),Z6724,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3422,(R Z7741 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u10 Z557 10),Z4701,(R u10 Z557 10),(R u10 Z557 10)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5401 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2515 57),Z6934,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3606⟩,⟨⟨Z771,(R Z4841 u76 76),Z771,Z771⟩,⟨Z1712,(R Z5648 u96 96),Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),Z7314,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3805⟩⟩,⟨⟨⟨Z141,(R Z4150 u84 84),Z141,Z141⟩,⟨Z1046,(R Z5100 u84 84),Z1046,Z1046⟩,⟨(R u40 Z1928 40),Z6321,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 Z3207 126),Z7587,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4455 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,Z5286,Z1182,Z1182⟩,⟨(R (R (R u107 Z2241 107) u111 111) u123 123),(R Z6777 u52 52),(R (R (R u107 Z2241 107) u111 111) u123 123),(R (R (R u107 Z2241 107) u111 111) u123 123)⟩,⟨Z3458,(R Z7800 u111 111),Z3458,Z3458⟩⟩,⟨⟨Z638,(R Z4749 u76 76),Z638,Z638⟩,⟨(R Z1495 u125 125),Z5454,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2585 u54 54),Z6985,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3633⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4881 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1746,Z5682,Z1746,Z1746⟩,⟨(R u126 Z2815 126),(R (R Z7360 u28 28) u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3947,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,(R Z4946 u90 90),Z875,Z875⟩,⟨(R Z1787 u43 43),Z5748,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2936 57),Z7438,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4263 u90 90) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1097 u30 30),(R Z5150 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z6493 u28 28),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z3331,Z7636,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z428 65),Z4548,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1251 57),(R (R Z5344 u90 90) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z6827 u52 52),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3519⟩,⟨⟨(R Z699 u74 74),(R Z4780 u76 76),(R Z699 u74 74),(R Z699 u74 74)⟩,⟨(R u127 Z1592 127),Z5528,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2643,Z7196,Z2643,Z2643⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4022 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,Z4997,Z917,Z917⟩,⟨(R u108 Z1852 108),Z5864,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2965,Z7495,Z2965,Z2965⟩⟩,⟨⟨Z295,(R Z4308 u90 90),Z295,Z295⟩,⟨Z1121,(R Z5202 u90 90),Z1121,Z1121⟩,⟨(R u40 Z2041 40),Z6602,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3378,Z7699,Z3378,Z3378⟩⟩,⟨⟨Z496,Z4655,Z496,Z496⟩,⟨Z1375,(R Z5369 u90 90),Z1375,Z1375⟩,⟨(R Z2423 u43 43),(R Z6872 u52 52),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3564⟩,⟨⟨(R u7 Z725 7),(R Z4819 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R Z5603 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2706,Z7265,Z2706,Z2706⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4095,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z973,(R Z5065 u84 84),Z973,Z973⟩,⟨Z1903,Z6058,Z1903,Z1903⟩,⟨(R u108 Z3114 108),(R Z7544 u52 52),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u71 Z327 71),Z4403,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z5245 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6751,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3428,(R Z7748 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z609,Z4716,Z609,Z609⟩,⟨Z1461,(R Z5413 u90 90),Z1461,Z1461⟩,⟨(R u121 Z2538 121),(R Z6949 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3611⟩,⟨⟨Z779,(R Z4845 u76 76),Z779,Z779⟩,⟨Z1723,Z5657,Z1723,Z1723⟩,⟨Z2757,Z7326,Z2757,Z2757⟩,Z3823⟩⟩,⟨⟨⟨Z163,(R Z4172 u84 84),Z163,Z163⟩,⟨Z1053,(R (R Z5117 u84 84) u96 96),Z1053,Z1053⟩,⟨Z1955,(R Z6362 u28 28),Z1955,Z1955⟩,⟨(R u127 Z3246 127),(R Z7591 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4473,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u56 Z1195 56),Z5296,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6783 u28 28),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3472,(R Z7821 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z649,(R (R (R Z4755 u76 76) u84 84) u96 96),Z649,Z649⟩,⟨(R Z1499 u125 125),Z5471,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2596,(R Z6994 u28 28),Z2596,Z2596⟩,Z3645⟩,⟨⟨(R u1 Z823 1),(R Z4892 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1753,Z5688,Z1753,Z1753⟩,⟨Z2825,(R Z7375 u52 52),Z2825,Z2825⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3975 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z4969,Z882,Z882⟩,⟨(R u107 Z1799 107),Z5772,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u57 Z2941 57),(R Z7446 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z269,(R Z4271 u90 90),Z269,Z269⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5170 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z6506,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3339,(R (R Z7650 u28 28) u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u10 Z441 10),Z4571,(R u10 Z441 10),(R u10 Z441 10)⟩,⟨(R u121 Z1279 121),(R (R Z5350 u90 90) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2380 126),(R Z6837 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3525⟩,⟨⟨(R Z703 u74 74),(R (R Z4788 u76 76) u90 90),(R Z703 u74 74),(R Z703 u74 74)⟩,⟨(R u127 Z1598 127),Z5564,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2651,Z7209,Z2651,Z2651⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4042 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z938,Z5014,Z938,Z938⟩,⟨(R u108 Z1859 108),Z5978,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7506,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4323,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1126,Z5215,Z1126,Z1126⟩,⟨(R u56 (R u40 Z2047 40) 56),Z6650,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3385,(R Z7716 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R Z519 u43 43),Z4666,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1389 u123 123),(R Z5376 u90 90),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2454,Z6905,Z2454,Z2454⟩,Z3575⟩,⟨⟨(R u71 Z742 71),(R (R Z4828 u76 76) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),(R Z5611 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2716 u84 84),(R Z7280 u111 111),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4116,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5071 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1914,(R Z6094 u52 52),Z1914,Z1914⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7566 u52 52),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4423 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),Z5253,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,Z6757,Z2136,Z2136⟩,⟨Z3443,(R (R Z7757 u28 28) u52 52),Z3443,Z3443⟩⟩,⟨⟨Z621,(R Z4736 u76 76),Z621,Z621⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5437 u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),Z6959,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3616⟩,⟨⟨Z784,(R Z4857 u76 76),Z784,Z784⟩,⟨Z1730,Z5664,Z1730,Z1730⟩,⟨(R Z2766 u125 125),(R Z7340 u111 111),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3829⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4203 u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1060,(R (R Z5125 u84 84) u96 96),Z1060,Z1060⟩,⟨Z1968,Z6398,Z1968,Z1968⟩,⟨(R u127 (R (R (R Z3263 u111 111) u123 123) u125 125) 127),Z7598,(R u127 (R (R (R Z3263 u111 111) u123 123) u125 125) 127),(R u127 (R (R (R Z3263 u111 111) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4492,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1203,(R Z5315 u90 90),Z1203,Z1203⟩,⟨(R u108 Z2280 108),(R Z6790 u111 111),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3495⟩,⟨⟨(R u10 Z653 10),(R (R Z4760 u76 76) u84 84),(R u10 Z653 10),(R u10 Z653 10)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5490,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2607,Z7010,Z2607,Z2607⟩,Z3661⟩,⟨⟨(R u65 Z843 65),(R (R Z4908 u84 84) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,Z5694,Z1757,Z1757⟩,⟨(R u56 Z2831 56),(R Z7386 u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3986 u76 76) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,(R Z4984 u96 96),Z897,Z897⟩,⟨Z1818,Z5826,Z1818,Z1818⟩,⟨(R (R u57 Z2948 57) u61 61),Z7455,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z287,(R Z4286 u90 90),Z287,Z287⟩,⟨Z1108,(R Z5181 u84 84),Z1108,Z1108⟩,⟨(R u71 Z2019 71),Z6530,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3353,(R Z7675 u111 111),Z3353,Z3353⟩⟩,⟨⟨(R u10 Z453 10),Z4623,(R u10 Z453 10),(R u10 Z453 10)⟩,⟨Z1341,(R Z5356 u90 90),Z1341,Z1341⟩,⟨(R u126 Z2388 126),(R Z6842 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3531⟩,⟨⟨(R u7 Z710 7),(R (R Z4793 u76 76) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5582,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2660 u123 123),Z7231,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4058 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,Z5034,Z943,Z943⟩,⟨Z1871,Z5998,Z1871,Z1871⟩,⟨(R u57 Z3020 57),Z7516,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4361,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),Z5233,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R (R Z6702 u52 52) u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3412,(R Z7732 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R Z540 u76 76),Z4679,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1393 u123 123),(R Z5395 u90 90),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2504 u104 104) u111 111),(R Z6922 u28 28),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,Z3593⟩,⟨⟨Z758,(R (R Z4834 u76 76) u96 96),Z758,Z758⟩,⟨(R u65 Z1701 65),(R Z5632 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,Z7300,Z2735,Z2735⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4138 u84 84) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R (R Z5078 u84 84) u90 90),Z1032,Z1032⟩,⟨Z1922,Z6269,Z1922,Z1922⟩,⟨(R u126 Z3203 126),(R Z7578 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4443 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),Z5269,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2187 u74 74),(R Z6769 u28 28),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3451,Z7776,Z3451,Z3451⟩⟩,⟨⟨Z629,(R Z4740 u76 76),Z629,Z629⟩,⟨Z1484,Z5446,Z1484,Z1484⟩,⟨Z2556,(R Z6972 u28 28),Z2556,Z2556⟩,Z3620⟩,⟨⟨(R Z806 u76 76),(R Z4866 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1740,Z5668,Z1740,Z1740⟩,⟨(R Z2771 u125 125),(R Z7351 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3835⟩⟩,⟨⟨⟨Z194,Z4226,Z194,Z194⟩,⟨Z1072,(R Z5132 u84 84),Z1072,Z1072⟩,⟨(R Z1973 u104 104),Z6422,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3317,Z7612,Z3317,Z3317⟩⟩,⟨⟨Z387,Z4506,Z387,Z387⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5323 u90 90),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2310,(R Z6804 u52 52),Z2310,Z2310⟩,Z3503⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4764 u76 76) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1556,Z5501,Z1556,Z1556⟩,⟨Z2612,(R Z7025 u52 52),Z2612,Z2612⟩,Z3675⟩,⟨⟨(R u65 Z851 65),(R Z4919 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1761,Z5703,Z1761,Z1761⟩,⟨(R u127 Z2865 127),(R Z7413 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩,Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31569 ok31569)
