import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s28032 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9060401224) (lf 155653) (lf 155653)) (node (lf 15100813469) (lf 9150620988537844842550) (lf 15100813469) (lf 15100813469)) (node (lf 5033730115) (lf 7231916385199915925512) (lf 5033730115) (lf 5033730115)) (node (lf 110620845065368920025317422) (lf 111063962566726) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1663115) (lf 1117024657037197323) (lf 1663115) (lf 1663115)) (node (lf 101166882275492) (lf 1008922871206674504) (lf 101166882275492) (lf 101166882275492)) (node (lf 13960298636) (lf 8191246158425383026700) (lf 13960298636) (lf 13960298636)) (lf 2039929)) (node (node (lf 14161191059) (lf 819749695953223724) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446959) (lf 1053967664244621398) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098995421161226388) (lf 6272631660065350516762) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3244331)) (node (node (lf 102815008792731) (lf 981883680853770292) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526455) (lf 16443015204) (lf 12953526455) (lf 12953526455)) (node (lf 123710025179297) (lf 7969885243834116915238) (lf 123710025179297) (lf 123710025179297)) (lf 954857688331354156))) (node (node (node (lf 1597579) (lf 1008922874092453972) (lf 1597579) (lf 1597579)) (node (lf 12013838499) (lf 8265096210403906191418) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182403) (lf 111059801817096) (lf 125908377182403) (lf 125908377182403)) (lf 8855513644349823500462)) (node (node (lf 647185) (lf 819740898920677404) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 1053962166686400584) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966989007) (lf 6272613642368306118676) (lf 14966989007) (lf 14966989007)) (lf 3195139)) (node (node (lf 12147925139) (lf 8265096202707324796972) (lf 12147925139) (lf 12147925139)) (node (lf 132503030833297) (lf 9150666044325327929434) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882121) (lf 7305793443383040573466) (lf 66526426882121) (lf 66526426882121)) (lf 3342673)) (node (node (lf 15944730714125) (lf 9150611980239078457396) (lf 15944730714125) (lf 15944730714125)) (node (lf 3959767066) (lf 1103503967784779846) (lf 3959767066) (lf 3959767066)) (node (lf 15369789603) (lf 7969876238833885413418) (lf 15369789603) (lf 15369789603)) (lf 98965375336500))) (node (node (node (lf 13221568645) (lf 126452897726550) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436579) (lf 9150611983537613340730) (lf 125906229436579) (lf 125906229436579)) (node (lf 126457663250566) (lf 6272586616372495335436) (lf 126457663250566) (lf 126457663250566)) (lf 811091)) (node (node (lf 1433735) (lf 1008892084880998428) (lf 1433735) (lf 1433735)) (node (lf 24741830492172) (lf 981901273039814740) (lf 24741830492172) (lf 24741830492172)) (node (lf 132506252353743) (lf 108861583835156) (lf 132506252353743) (lf 132506252353743)) (lf 3211535)) (node (node (lf 1237015) (lf 819754093060210740) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 16442785800) (lf 12550856883) (lf 12550856883)) (node (lf 122610245066955) (lf 909828290536620064) (lf 122610245066955) (lf 122610245066955)) (lf 774704907143184412)) (node (node (lf 846763051944411276) (lf 981884780365283382) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559213) (lf 5682263782215928414216) (lf 12953559213) (lf 12953559213)) (node (lf 1099004218327990436) (lf 7969885249331675054128) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 100064886964278))) (node (node (node (lf 1630343) (lf 1035951066443415563) (lf 1630343) (lf 1630343)) (node (lf 15503515811) (lf 981890277923536960) (lf 15503515811) (lf 15503515811)) (node (lf 12175328513094792527882) (lf 90169349013516) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2007269)) (node (node (lf 9731940489) (lf 8412724189696705167388) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 8855464092651374805076) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 12349259798) (lf 14698569875) (lf 14698569875)) (lf 3244315)) (node (node (lf 14563844233) (lf 9150449850652492824628) (lf 14563844233) (lf 14563844233)) (node (lf 9002839869819446395028) (lf 1103490770423824406) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123710025195679) (lf 96768029491236) (lf 123710025195679) (lf 123710025195679)) (lf 1008892087498440732)) (node (node (lf 1826975) (lf 1035927976699150390) (lf 1826975) (lf 1826975)) (node (lf 1581121) (lf 7674539163777948139528) (lf 1581121) (lf 1581121)) (node (lf 60480320979018) (lf 13960151120) (lf 60480320979018) (lf 60480320979018)) (lf 1026922978950807610)))) (node (node (node (node (lf 286739) (lf 125353654517832) (lf 286739) (lf 286739)) (node (lf 12953329809) (lf 8633941019886220738618) (lf 12953329809) (lf 12953329809)) (node (lf 14161584323) (lf 7969786148149640167432) (lf 14161584323) (lf 14161584323)) (node (lf 132507192090831) (lf 118760544075846) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 80999653353768227677749252) (lf 8412490002516081475612) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101166882259080) (lf 1080980466318344264) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436465227) (lf 8781587004781436207116) (lf 5436465227) (lf 5436465227)) (lf 991320)) (node (node (lf 12013756563) (lf 837764093523214380) (lf 12013756563) (lf 12013756563)) (node (lf 11216124826914795126800) (lf 1080990361923141718) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48934106488855) (lf 90170288537626) (lf 48934106488855) (lf 48934106488855)) (lf 3211569)) (node (node (lf 120409073885339) (lf 1053941275965440052) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622839) (lf 16443064362) (lf 16711622839) (lf 16711622839)) (node (lf 123709958062240) (lf 7674755353052736733222) (lf 123709958062240) (lf 123709958062240)) (lf 1026915282369413164))) (node (node (node (lf 7158066364012550996100) (lf 1035944471856726100) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 1026922976333447226) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276495052932) (lf 122054918258696) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7584202800)) (node (node (lf 385055) (lf 8486322014807327686684) (lf 385055) (lf 385055)) (node (lf 6862972516324592599178) (lf 1035951066443415624) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 7674566191972782178324) (lf 16040714443) (lf 16040714443)) (lf 3326211)) (node (node (lf 117110136283283) (lf 1008900880974135340) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607889) (lf 8634112177562782056544) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769417) (lf 8191246166121964421146) (lf 66526963769417) (lf 66526963769417)) (lf 3342687)) (node (node (lf 15944663597068) (lf 9150666023434607001652) (lf 15944663597068) (lf 15944663597068)) (node (lf 12685107355) (lf 16443441240) (lf 12685107355) (lf 12685107355)) (node (lf 15772442819) (lf 108863060230186) (lf 15772442819) (lf 15772442819)) (lf 1026919680147488820))) (node (node (node (lf 11074183301) (lf 131950455947350) (lf 11074183301) (lf 11074183301)) (node (lf 12148056197) (lf 954868679756546112) (lf 12148056197) (lf 12148056197)) (node (lf 40136939708425) (lf 7453178237092054122508) (lf 40136939708425) (lf 40136939708425)) (lf 2023669)) (node (node (lf 1695919) (lf 1080949679992668188) (lf 1695919) (lf 1695919)) (node (lf 103915460059301) (lf 1053958868151484500) (lf 103915460059301) (lf 103915460059301)) (node (lf 132506252353681) (lf 118757188632596) (lf 132506252353681) (lf 132506252353681)) (lf 3326223)) (node (node (lf 12282224791) (lf 8412535051706494795828) (lf 12282224791) (lf 12282224791)) (node (lf 12550824083) (lf 1103475376589717516) (lf 12550824083) (lf 12550824083)) (node (lf 122060489244874) (lf 7674728328156437577760) (lf 122060489244874) (lf 122060489244874)) (lf 819740903416971292)) (node (node (lf 2214846487) (lf 1053942375476953142) (lf 2214846487) (lf 2214846487)) (node (lf 12684992669) (lf 81372987424776) (lf 12684992669) (lf 12684992669)) (node (lf 61029808136231) (lf 118759067680816) (lf 61029808136231) (lf 61029808136231)) (lf 1008906381418037302))) (node (node (node (lf 1188989884648439812) (lf 1117015862219309152) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8486322024707295297670) (lf 8265123235300205346880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698504387) (lf 7453250294686092181516) (lf 14698504387) (lf 14698504387)) (lf 8121147495)) (node (node (lf 14026940553) (lf 8634103132980131954716) (lf 14026940553) (lf 14026940553)) (node (lf 7449468967) (lf 9150639019429028773972) (lf 7449468967) (lf 7449468967)) (node (lf 46734814781461) (lf 7674737329858134196246) (lf 46734814781461) (lf 46734814781461)) (lf 3244321)) (node (node (lf 14564139169) (lf 1008905279020531764) (lf 14564139169) (lf 14564139169)) (node (lf 30239992635415) (lf 134702523695130) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967070879) (lf 108862657576996) (lf 14967070879) (lf 14967070879)) (lf 1026906486276390940)) (node (node (lf 53328528777233) (lf 8265123229802647207990) (lf 53328528777233) (lf 53328528777233)) (node (lf 12953559225) (lf 7305631303900850290696) (lf 12953559225) (lf 12953559225)) (node (lf 131407411962059) (lf 7453376426261984362564) (lf 131407411962059) (lf 131407411962059)) (lf 1116994971498381370)))) (node (node (node (node (lf 1204357) (lf 136348770959432) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624773776) (lf 981886979388538938) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235342531) (lf 107761266884616) (lf 15235342531) (lf 15235342531)) (node (lf 16175194319) (lf 118760812511306) (lf 16175194319) (lf 16175194319))) (node (node (lf 95118293082253) (lf 6715425576528734748700) (lf 95118293082253) (lf 95118293082253)) (node (lf 90067113590792198824411146) (lf 125351037157448) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 7305586274501646270484) (lf 5302214727) (lf 5302214727)) (lf 2007229)) (node (node (lf 46732801122323) (lf 94563771940908) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953460911) (lf 1117024657037197398) (lf 12953460911) (lf 12953460911)) (node (lf 4353854988144777773126) (lf 828755800259641370) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3162439)) (node (node (lf 6862900449933387776138) (lf 8634058110177997701172) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622837) (lf 16443113520) (lf 16711622837) (lf 16711622837)) (node (lf 6913040483) (lf 118758396592166) (lf 6913040483) (lf 6913040483)) (lf 1116987274916986924))) (node (node (node (lf 4630585349) (lf 1117009265149542484) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275619) (lf 1116994970223034426) (lf 55528894275619) (lf 55528894275619)) (node (lf 47834058006599) (lf 7305577262904345001996) (lf 47834058006599) (lf 47834058006599)) (lf 16175186128)) (node (node (lf 1187975) (lf 8633913981795782049820) (lf 1187975) (lf 1187975)) (node (lf 8633913991695749628042) (lf 1053967664244621384) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1712209) (lf 91269397528596) (lf 1712209) (lf 1712209)) (lf 3227913)) (node (node (lf 12147925125) (lf 9150566939844758159404) (lf 12147925125) (lf 12147925125)) (node (lf 3959857203) (lf 8634112179761805312100) (lf 3959857203) (lf 3959857203)) (node (lf 16711950553) (lf 118757591285786) (lf 16711950553) (lf 16711950553)) (lf 3252619)) (node (node (lf 86322065875085) (lf 9150422830154240180278) (lf 86322065875085) (lf 86322065875085)) (node (lf 12550824091) (lf 5682227753418909384712) (lf 12550824091) (lf 12550824091)) (node (lf 55531981545509) (lf 882806693846089776) (lf 55531981545509) (lf 55531981545509)) (lf 1116991672963498036))) (node (node (node (lf 1105927) (lf 136348770959446) (lf 1105927) (lf 1105927)) (node (lf 125906229436549) (lf 1026926274868215872) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852101) (lf 828750301761896460) (lf 48933703852101) (lf 48933703852101)) (lf 2023651)) (node (node (lf 3288473613) (lf 9150539909450900865052) (lf 3288473613) (lf 3288473613)) (node (lf 103915728511117) (lf 8855419056655101018196) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107603027) (lf 828747003898052630) (lf 6107603027) (lf 6107603027)) (lf 3277077)) (node (node (lf 14563860629) (lf 837768491569725492) (lf 14563860629) (lf 14563860629)) (node (lf 3557179412) (lf 16442818572) (lf 3557179412) (lf 3557179412)) (node (lf 1826911) (lf 8191246169420499304480) (lf 1826911) (lf 1826911)) (lf 85771235688476)) (node (node (lf 10805829787) (lf 8265096208204882935862) (lf 10805829787) (lf 10805829787)) (node (lf 1581231) (lf 7969669054559328321544) (lf 1581231) (lf 1581231)) (node (lf 1108016365720846534) (lf 13154844740) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1080963975456096310))) (node (node (node (lf 1138699) (lf 1117018061242564708) (lf 1138699) (lf 1138699)) (node (lf 12416589991) (lf 9150593972437638709312) (lf 12416589991) (lf 12416589991)) (node (lf 129207314768067) (lf 891813890684928012) (lf 129207314768067) (lf 129207314768067)) (lf 7986798647)) (node (node (lf 7674638256168252833928) (lf 9150638988642703196188) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 1035947767908483158) (lf 16040468655) (lf 16040468655)) (node (lf 46734747664404) (lf 114359276273686) (lf 46734747664404) (lf 46734747664404)) (lf 3309861)) (node (node (lf 972878685320429716) (lf 1080962874132201524) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12416639143) (lf 1103472079396962336) (lf 12416639143) (lf 12416639143)) (node (lf 53332690018337) (lf 891813892429758502) (lf 53332690018337) (lf 53332690018337)) (lf 1080949681804935196)) (node (node (lf 10625756950164884652048) (lf 8412724203990356328502) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12953526433) (lf 6494001586253917896712) (lf 12953526433) (lf 12953526433)) (node (lf 130857656139946) (lf 8191291225207982391364) (lf 130857656139946) (lf 130857656139946)) (lf 105562176667712)))) (node (node (node (node (lf 1335431) (lf 981901276059746388) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 1053944574500208698) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 8191246156226359771144) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040943823) (lf 130856380121176) (lf 16040943823) (lf 16040943823))) (node (node (lf 11610988677) (lf 8486313007608072929308) (lf 11610988677) (lf 11610988677)) (node (lf 129204361732267) (lf 136347495612488) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 7231817312605183361044) (lf 7449731143) (lf 7449731143)) (lf 2023647)) (node (node (lf 46732801122309) (lf 1035922479140896812) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879686289) (lf 8855464095949909688410) (lf 11879686289) (lf 11879686289)) (node (lf 48934106603593) (lf 93468823470106) (lf 48934106603593) (lf 48934106603593)) (lf 3293511)) (node (node (lf 8043618172539877081226) (lf 8486511179185817124916) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2039993) (lf 1103500669115629636) (lf 2039993) (lf 2039993)) (node (lf 6913024035) (lf 891813892698193962) (lf 6913024035) (lf 6913024035)) (lf 98965106786356))) (node (node (node (lf 2483200005) (lf 123154631229526) (lf 2483200005) (lf 2483200005)) (node (lf 11611185315) (lf 8634085135074296856634) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768159698950) (lf 7305586270103599759372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16174940336)) (node (node (lf 1302667) (lf 9150449837458353291292) (lf 1302667) (lf 1302667)) (node (lf 24741897609229) (lf 1080990361923141704) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502259728) (lf 972878684514615316) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3178765)) (node (node (lf 117108525670533) (lf 9150620983040286703660) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282405043) (lf 9150639029324633423974) (lf 12282405043) (lf 12282405043)) (node (lf 51683154083914) (lf 93469226123296) (lf 51683154083914) (lf 51683154083914)) (lf 9060401163)) (node (node (lf 103914654638221) (lf 8412580088802280210486) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107381) (lf 7231754255613330292744) (lf 12685107381) (lf 12685107381)) (node (lf 6778552356) (lf 7305793455477668479024) (lf 6778552356) (lf 6778552356)) (lf 100064618414134))) (node (node (node (lf 581639) (lf 1117012562409111563) (lf 581639) (lf 581639)) (node (lf 56628540137507) (lf 8265096213702441074752) (lf 56628540137507) (lf 56628540137507)) (node (lf 396360752573235268) (lf 8191075021639542636556) (lf 396360752573235268) (lf 396360752573235268)) (lf 1859763)) (node (node (lf 5435957257) (lf 1116978477548617756) (lf 5435957257) (lf 5435957257)) (node (lf 846773498580123788) (lf 8855446078252865290324) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698586323) (lf 7305658333195195957270) (lf 14698586323) (lf 14698586323)) (lf 3277079)) (node (node (lf 14564139159) (lf 8265006135112823734324) (lf 14564139159) (lf 14564139159)) (node (lf 103916265447573) (lf 1103478675661520916) (lf 103916265447573) (lf 103916265447573)) (node (lf 12913153249393756520478) (lf 118757993938976) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 85770967367708)) (node (node (lf 1302683) (lf 9150539923744552026166) (lf 1302683) (lf 1302683)) (node (lf 1532063) (lf 6493947543058389352456) (lf 1532063) (lf 1532063)) (node (lf 1108016365720617126) (lf 999907981276201030) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1116992772475125814))) (node (node (node (lf 614411) (lf 1117019160754192486) (lf 614411) (lf 614411)) (node (lf 11879620745) (lf 9150639008433912496192) (lf 11879620745) (lf 11879620745)) (node (lf 13624713357) (lf 12349177868) (lf 13624713357) (lf 13624713357)) (lf 16712130743)) (node (node (lf 5570224147) (lf 8486313016404165951532) (lf 5570224147) (lf 5570224147)) (node (lf 1433767) (lf 1053965465221333078) (lf 1433767) (lf 1433767)) (node (lf 117112149942421) (lf 7231844337501482516506) (lf 117112149942421) (lf 117112149942421)) (lf 3309863)) (node (node (lf 1269787) (lf 8412670159695316156468) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 1103475378200330276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332622901280) (lf 7969876236634862157862) (lf 53332622901280) (lf 53332622901280)) (lf 1116978478823964700)) (node (node (lf 15100813471) (lf 8486529194683838267446) (lf 15100813471) (lf 15100813471)) (node (lf 106115288670369) (lf 7969741112153366380552) (lf 106115288670369) (lf 106115288670369)) (node (lf 1957999) (lf 8781623064364780814404) (lf 1957999) (lf 1957999)) (lf 1116998268757737479))))) (node (node (node (node (node (lf 286725) (lf 119856096297032) (lf 286725) (lf 286725)) (node (lf 106113677893777) (lf 9150639002936354357302) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033746499) (lf 7305703361494888349704) (lf 5033746499) (lf 5033746499)) (node (lf 13503521126143398363182) (lf 7969930297422576746566) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1155085) (lf 1117024658312331376) (lf 1155085) (lf 1155085)) (node (lf 96768164659336) (lf 1026937269984591944) (lf 96768164659336) (lf 96768164659336)) (node (lf 13557596300) (lf 108861046964236) (lf 13557596300) (lf 13557596300)) (lf 8121139288)) (node (node (lf 10403111059) (lf 8412535047308448284716) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446957) (lf 1080989262411497558) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098997070629994644) (lf 6493992588950267789338) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3260715)) (node (node (lf 120407194837147) (lf 1008905279020646452) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526455) (lf 16443031590) (lf 12953526455) (lf 12953526455)) (node (lf 123710025113761) (lf 8191246172719034187814) (lf 123710025113761) (lf 123710025113761)) (lf 94567328825388))) (node (node (node (lf 1335443) (lf 1026937272333533268) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 8634031091878768312378) (lf 15235063971) (lf 15235063971)) (node (lf 15369674949) (lf 114358336749576) (lf 15369674949) (lf 15369674949)) (lf 1974385)) (node (node (lf 253963) (lf 7822239228152575868956) (lf 253963) (lf 253963)) (node (lf 129204361715875) (lf 1080983764853276744) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040730831) (lf 828750302298767380) (lf 16040730831) (lf 16040730831)) (lf 3227907)) (node (node (lf 14295408787) (lf 8634031084182186917932) (lf 14295408787) (lf 14295408787)) (node (lf 12953460881) (lf 8486529217773582450784) (lf 12953460881) (lf 12953460881)) (node (lf 53332287332425) (lf 7969876230037792391194) (lf 53332287332425) (lf 53332287332425)) (lf 3277145)) (node (node (lf 18143888187405) (lf 8634112153373526245428) (lf 18143888187405) (lf 18143888187405)) (node (lf 32438948806682) (lf 16443293766) (lf 32438948806682) (lf 32438948806682)) (node (lf 15772475619) (lf 107763548586026) (lf 15772475619) (lf 15772475619)) (lf 981883680853491723))) (node (node (node (lf 10000375941) (lf 126450683002891) (lf 10000375941) (lf 10000375941)) (node (lf 12148121765) (lf 9150620990736868098106) (lf 12148121765) (lf 12148121765)) (node (lf 1035941177349128326) (lf 828747003226963980) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 811059)) (node (node (lf 1695879) (lf 1026906483658915868) (lf 1695879) (lf 1695879)) (node (lf 26391299260428) (lf 1008922871206690900) (lf 26391299260428) (lf 26391299260428)) (node (lf 16175079633) (lf 111060607123476) (lf 16175079633) (lf 16175079633)) (lf 3244303)) (node (node (lf 10256632915856606773254) (lf 7822239241346715402292) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 1103466580496564236) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066907) (lf 972878685319921696) (lf 122610245066907) (lf 122610245066907)) (lf 810733698323546123)) (node (node (lf 846764701413179532) (lf 1008906378532159542) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953559197) (lf 5903624711100845686792) (lf 12953559197) (lf 12953559197)) (node (lf 134155788124324) (lf 8191246178216592326704) (lf 134155788124324) (lf 134155788124324)) (lf 981884783653765174))) (node (node (node (lf 1122313) (lf 1080987063388209163) (lf 1122313) (lf 1122313)) (node (lf 12282355879) (lf 1008911876090413120) (lf 12282355879) (lf 12282355879)) (node (lf 13893198019) (lf 7674593209172499939340) (lf 13893198019) (lf 13893198019)) (lf 2007253)) (node (node (lf 10805715085) (lf 8634085118581622439964) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 9150611997831264501844) (lf 7449485359) (lf 7449485359)) (node (lf 981901281160872082) (lf 7305793441184017317910) (lf 981901281160872082) (lf 981901281160872082)) (lf 3277083)) (node (node (lf 14564139157) (lf 954862082686779444) (lf 14564139157) (lf 14564139157)) (node (lf 9002857884217955877012) (lf 16442900502) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101321423) (lf 12349374500) (lf 15101321423) (lf 15101321423)) (lf 1008892087766876188)) (node (node (lf 1318945) (lf 1053942375477067830) (lf 1318945) (lf 1318945)) (node (lf 532528) (lf 6125039683181291503624) (lf 532528) (lf 532528)) (node (lf 60480320978986) (lf 999917876880851032) (lf 60480320978986) (lf 60480320978986)) (lf 1035930175722176523)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128651921014856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 9150449853951027707962) (lf 15100813457) (lf 15100813457)) (node (lf 15235326147) (lf 891813890416492552) (lf 15235326147) (lf 15235326147)) (node (lf 132507192090799) (lf 122059079008326) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9887580933094851559428) (lf 8486276978811053899804) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1400875) (lf 1117009263874179144) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 118756651761676) (lf 5436465223) (lf 5436465223)) (lf 136905708437720)) (node (node (lf 14161240211) (lf 9150422824656682041388) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 1117019159478976598) (lf 11879702701) (lf 11879702701)) (node (lf 47834326425623) (lf 6272640667264605274138) (lf 47834326425623) (lf 47834326425623)) (lf 3244337)) (node (node (lf 120407194820755) (lf 1080962874132316212) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953526453) (lf 1103490772168654896) (lf 12953526453) (lf 12953526453)) (node (lf 123709957996704) (lf 111061815083046) (lf 123709957996704) (lf 123709957996704)) (lf 1080958477897957420))) (node (node (node (lf 872488965) (lf 1053958870097805396) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 1035930175722405946) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 130851011411976) (lf 1630279) (lf 1630279)) (lf 62129789599792)) (node (node (lf 647215) (lf 8633895967397272535068) (lf 647215) (lf 647215)) (node (lf 8633859947400709554314) (lf 1053965465221333064) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972615) (lf 7969714097152671875092) (lf 14966972615) (lf 14966972615)) (lf 3350935)) (node (node (lf 10537312389) (lf 1026915279752052780) (lf 10537312389) (lf 10537312389)) (node (lf 8855301943827497320592) (lf 9150621011627589025888) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12691792317210438565960) (lf 108861986488346) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3285391)) (node (node (lf 88521223397525) (lf 837769591081353270) (lf 88521223397525) (lf 88521223397525)) (node (lf 103916399648939) (lf 16443490398) (lf 103916399648939) (lf 103916399648939)) (node (lf 15772442787) (lf 8781541985277836836906) (lf 15772442787) (lf 15772442787)) (lf 1035926877187244043))) (node (node (node (lf 13221666949) (lf 131950724382806) (lf 13221666949) (lf 13221666949)) (node (lf 15369412773) (lf 105558888218688) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852103) (lf 7969687071156861091852) (lf 48933703852103) (lf 48933703852103)) (lf 2007267)) (node (node (lf 7600842271574581133446) (lf 1116978477548503068) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 95119232770189) (lf 1080980466318360660) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898670224) (lf 122055723565076) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3178773)) (node (node (lf 819742003734659206) (lf 8486322028001467220020) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 6863008549520194945170) (lf 1103478675124649996) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122060489244826) (lf 7969876233336327274528) (lf 122060489244826) (lf 122060489244826)) (lf 837755296490422283)) (node (node (lf 6375612447) (lf 1116992771199664182) (lf 6375612447) (lf 6375612447)) (node (lf 7084401006900703232156) (lf 6493929528659879837704) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 531485236082262086) (lf 891820490707484740) (lf 531485236082262086) (lf 531485236082262086)) (lf 1026920777309929483))) (node (node (node (lf 1188989885118226438) (lf 1080989264223535204) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 11879637157) (lf 8634058116775067467840) (lf 11879637157) (lf 11879637157)) (node (lf 15772246211) (lf 93467883945996) (lf 15772246211) (lf 15772246211)) (lf 8121147479)) (node (node (lf 11879587985) (lf 8855464061865049227292) (lf 11879587985) (lf 11879587985)) (node (lf 11879702699) (lf 9150666041026793046100) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 7969885235038023893014) (lf 48933972254741) (lf 48933972254741)) (lf 3277089)) (node (node (lf 14564139145) (lf 1026919677798449204) (lf 14564139145) (lf 14564139145)) (node (lf 65424633159703) (lf 1103490770692259866) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008928926708908190) (lf 114360215797796) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 1035913683047514123)) (node (node (lf 53330676293661) (lf 8412697182392592056374) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953559217) (lf 7674566185375712411656) (lf 12953559217) (lf 12953559217)) (node (lf 131407411962027) (lf 8191246189211708604484) (lf 131407411962027) (lf 131407411962027)) (lf 105562176553024)))) (node (node (node (node (lf 1335429) (lf 116557292945492) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 1008908577555415098) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 7453376393276635529224) (lf 14161633475) (lf 14161633475)) (node (lf 16175194287) (lf 118761215164496) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537279629) (lf 810733699665920028) (lf 10537279629) (lf 10537279629)) (node (lf 90068884478223274941366282) (lf 126450683002952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 82473304375316) (lf 6375989323) (lf 6375989323)) (lf 1999036)) (node (node (lf 29139004465157) (lf 981879282807144492) (lf 29139004465157) (lf 29139004465157)) (node (lf 16174686383) (lf 8855446081551400173658) (lf 16174686383) (lf 16174686383)) (node (lf 4353854988144777773078) (lf 7305676349792728727578) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3211591)) (node (node (lf 8043492070650799079562) (lf 8855419039062914973748) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622837) (lf 2007224) (lf 16711622837) (lf 16711622837)) (node (lf 7181475939) (lf 122056931524646) (lf 7181475939) (lf 7181475939)) (lf 819754091852234763))) (node (node (node (lf 1409392645) (lf 119855827861590) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 8634058113476532584506) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 7969660049559096819724) (lf 56630687899719) (lf 56630687899719)) (lf 16175186096)) (node (node (lf 1302673) (lf 9150422815860589019164) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 1080989262411497544) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 93468420816916) (lf 53331750412361) (lf 53331750412361)) (lf 3260681)) (node (node (lf 14295408773) (lf 8412724198492798189612) (lf 14295408773) (lf 14295408773)) (node (lf 3959873587) (lf 9150621013826612281444) (lf 3959873587) (lf 3959873587)) (node (lf 136354476007636) (lf 90170691190816) (lf 136354476007636) (lf 136354476007636)) (lf 3187075)) (node (node (lf 103914386186389) (lf 7822284278442500816950) (lf 103914386186389) (lf 103914386186389)) (node (lf 12550758555) (lf 5903588682303826657288) (lf 12550758555) (lf 12550758555)) (node (lf 6778798148) (lf 891813893100847152) (lf 6778798148) (lf 6778798148)) (lf 837769590141796363))) (node (node (node (lf 73735) (lf 1008926172627337306) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 1035933474257174592) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 7231844329804901122060) (lf 44535120437257) (lf 44535120437257)) (lf 2023635)) (node (node (lf 5435957261) (lf 981870486714236956) (lf 5435957261) (lf 5435957261)) (node (lf 103915460010125) (lf 9150566961834990714964) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 7305604289999667413014) (lf 6107619411) (lf 6107619411)) (lf 3162391)) (node (node (lf 12416458903) (lf 8412553066105004310580) (lf 12416458903) (lf 12416458903)) (node (lf 29140413874196) (lf 1103469879568367636) (lf 29140413874196) (lf 29140413874196)) (node (lf 53332690034775) (lf 108862389141536) (lf 53332690034775) (lf 53332690034775)) (lf 954848891969896476)) (node (node (lf 1319071) (lf 8412670160794827784246) (lf 1319071) (lf 1319071)) (node (lf 1581215) (lf 82472499068936) (lf 1581215) (lf 1581215)) (node (lf 1108016365720846502) (lf 909835988728627270) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1116992771199516679))) (node (node (node (lf 106507) (lf 1053968763756265483) (lf 106507) (lf 106507)) (node (lf 11879637129) (lf 8486529200181396406336) (lf 11879637129) (lf 11879637129)) (node (lf 8634058124478159274122) (lf 909828289194442764) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7986667575)) (node (node (lf 1543675923) (lf 9150666010240467468316) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 1080983764853276758) (lf 11745452199) (lf 11745452199)) (node (lf 48384216432660) (lf 118757322850326) (lf 48384216432660) (lf 48384216432660)) (lf 3162407)) (node (node (lf 972878684649324680) (lf 1116991671688036404) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12416639127) (lf 1103490771094913056) (lf 12416639127) (lf 12416639127)) (node (lf 53332689952801) (lf 12349390886) (lf 53332689952801) (lf 53332689952801)) (lf 1116978477548142599)) (node (node (lf 10625756967207516225552) (lf 8486511180285328752694) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953460897) (lf 7231871349203642138632) (lf 12953460897) (lf 12953460897)) (node (lf 130857655943338) (lf 114362363281476) (lf 130857655943338) (lf 130857655943338)) (lf 105558888153099)))) (node (node (node (node (lf 1597575) (lf 981901273039798283) (lf 1597575) (lf 1597575)) (node (lf 6644097059) (lf 1080966172667084858) (lf 6644097059) (lf 6644097059)) (node (lf 55530236715013) (lf 108860778528776) (lf 55530236715013) (lf 55530236715013)) (node (lf 16040943791) (lf 130856782774366) (lf 16040943791) (lf 16040943791))) (node (node (lf 11611119757) (lf 8633886960198017777692) (lf 11611119757) (lf 11611119757)) (node (lf 102815948431523) (lf 1008926169741606984) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 7305604288900155785236) (lf 7449862223) (lf 7449862223)) (lf 1958111)) (node (node (lf 10182836931262867980292) (lf 1053936877918814252) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16174686381) (lf 9150612001129799385178) (lf 16174686381) (lf 16174686381)) (node (lf 66526426882133) (lf 891813891624452122) (lf 66526426882133) (lf 66526426882133)) (lf 3162443)) (node (node (lf 1286173) (lf 8634085131775761973300) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 16443277380) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 972878685991010346) (lf 15504023779) (lf 15504023779)) (lf 98965375221812))) (node (node (node (lf 4630683653) (lf 125353386082390) (lf 4630683653) (lf 4630683653)) (node (lf 12148056227) (lf 9150593969139103825978) (lf 12148056227) (lf 12148056227)) (node (lf 113263053914246) (lf 82472767504396) (lf 113263053914246) (lf 113263053914246)) (lf 974947)) (node (node (lf 1433739) (lf 954848888547246108) (lf 1433739) (lf 1433739)) (node (lf 26941055082509) (lf 1117019159478976584) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078771728) (lf 12349243412) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3195149)) (node (node (lf 117110136348821) (lf 9150638997438796218412) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550840499) (lf 9150666050922397696102) (lf 12550840499) (lf 12550840499)) (node (lf 51683154083866) (lf 96767761055776) (lf 51683154083866) (lf 51683154083866)) (lf 123154362793995)) (node (node (lf 720662262378037388) (lf 9150449851752004452406) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12685107373) (lf 7305541231908302716936) (lf 12685107373) (lf 12685107373)) (node (lf 125909316706469) (lf 7969876242132420296752) (lf 125909316706469) (lf 125909316706469)) (lf 954863185621057590))) (node (node (node (lf 1122439) (lf 1117012563684425818) (lf 1122439) (lf 1122439)) (node (lf 10846928735012479320070) (lf 8412670166292385923136) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 87970325725196) (lf 1663051) (lf 1663051)) (lf 1728691)) (node (node (lf 3288604689) (lf 8634058096983858167836) (lf 3288604689) (lf 3288604689)) (node (lf 846771849111306380) (lf 9150593983432754987092) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916739) (lf 7305676347593705472022) (lf 14295916739) (lf 14295916739)) (lf 3293463)) (node (node (lf 12416458901) (lf 8412580087702768582708) (lf 12416458901) (lf 12416458901)) (node (lf 103915996881045) (lf 1103489670777962516) (lf 103915996881045) (lf 103915996881045)) (node (lf 12913153249393756454942) (lf 130852622024736) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 85771235803164)) (node (node (lf 14966579355) (lf 981884780365398070) (lf 14966579355) (lf 14966579355)) (node (lf 1499311) (lf 828747002958528520) (lf 1499311) (lf 1499311)) (node (lf 9076870067985174806694) (lf 13289062470) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 864793387331960843))) (node (node (node (lf 1155211) (lf 1080992562758418538) (lf 1155211) (lf 1155211)) (node (lf 12416491657) (lf 9150666030031676768320) (lf 12416491657) (lf 12416491657)) (node (lf 14027366541) (lf 107761535320076) (lf 14027366541) (lf 14027366541)) (lf 2023655)) (node (node (lf 10134659219) (lf 9150395803058917769260) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 1080987063388209238) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 7305631313796454940698) (lf 119311307415701) (lf 119311307415701)) (lf 3326247)) (node (node (lf 50031738724379) (lf 8486457135990288580660) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288719541) (lf 1103478676735262756) (lf 106115288719541) (lf 106115288719541)) (node (lf 436900846807679008) (lf 107763280150566) (lf 436900846807679008) (lf 436900846807679008)) (lf 819749693805658123)) (node (node (lf 123708011454623) (lf 8634103147273783115830) (lf 123708011454623) (lf 123708011454623)) (node (lf 869298094524989600) (lf 91268592222216) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 62129856929895) (lf 122058944790596) (lf 62129856929895) (lf 62129856929895)) (lf 1116998268757737483))))) (node (node (node (node (node (lf 155659) (lf 123154362794056) (lf 155659) (lf 155659)) (node (lf 123705863938193) (lf 9150666024534118629430) (lf 123705863938193) (lf 123705863938193)) (node (lf 13356277955) (lf 7453277314084833198088) (lf 13356277955) (lf 13356277955)) (node (lf 132507192090855) (lf 114362497499206) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 24740957921293) (lf 6715389547731715719196) (lf 24740957921293) (lf 24740957921293)) (node (lf 101166211170440) (lf 1035944469373550664) (lf 101166211170440) (lf 101166211170440)) (node (lf 13960249484) (lf 8191291194421656813580) (lf 13960249484) (lf 13960249484)) (lf 991350)) (node (node (lf 12013723795) (lf 8633895976193365557292) (lf 12013723795) (lf 12013723795)) (node (lf 62125695672337) (lf 1117018059967332438) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232775721031) (lf 828752501724708890) (lf 52232775721031) (lf 52232775721031)) (lf 3309867)) (node (node (lf 102814874558611) (lf 1026919677798563892) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515703) (lf 1103478677137915946) (lf 1515703) (lf 1515703)) (node (lf 123709622460577) (lf 108862791794726) (lf 123709622460577) (lf 123709622460577)) (lf 1008900883591462956))) (node (node (node (lf 1597587) (lf 1026937272601968724) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 9150539925943575281722) (lf 11476983971) (lf 11476983971)) (node (lf 14295801989) (lf 118756383326216) (lf 14295801989) (lf 14295801989)) (lf 62129856716849)) (node (node (lf 385035) (lf 8043600157037493141532) (lf 385035) (lf 385035)) (node (lf 129205167055019) (lf 1117012562409111624) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893198023) (lf 7231844334202947633172) (lf 13893198023) (lf 13893198023)) (lf 3293443)) (node (node (lf 99516339626131) (lf 9150539918246993887276) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174817457) (lf 8634103170363527299168) (lf 16174817457) (lf 16174817457)) (node (lf 66526963769429) (lf 7453376403172240179226) (lf 66526963769429) (lf 66526963769429)) (lf 3211615)) (node (node (lf 17594132414484) (lf 9150620987438333214772) (lf 17594132414484) (lf 17594132414484)) (node (lf 12685107379) (lf 16443326538) (lf 12685107379) (lf 12685107379)) (node (lf 15504007363) (lf 7453376411968333201450) (lf 15504007363) (lf 15504007363)) (lf 1008905281637974068))) (node (node (node (lf 11074117765) (lf 126453166162006) (lf 11074117765) (lf 11074117765)) (node (lf 11611185285) (lf 9150639005135377612858) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453701) (lf 7231817308207136849932) (lf 44535120453701) (lf 44535120453701)) (lf 679987)) (node (node (lf 1433759) (lf 1035913683047874588) (lf 1433759) (lf 1433759)) (node (lf 103915728511147) (lf 1026937269984608340) (lf 103915728511147) (lf 103915728511147)) (node (lf 15101206673) (lf 8191291198819703324692) (lf 15101206673) (lf 15101206673)) (lf 3260687)) (node (node (lf 10256777031044682629126) (lf 819754093999734836) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388627) (lf 1103469879031496716) (lf 12282388627) (lf 12282388627)) (node (lf 122610245001371) (lf 999900283084193824) (lf 122610245001371) (lf 122610245001371)) (lf 810733704162213916)) (node (node (lf 1302559) (lf 1026920777310076982) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 828743704423596040) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 108863462883376) (lf 1892455) (lf 1892455)) (lf 1008906381149601846))) (node (node (node (lf 1188959098322862084) (lf 1117015861950873696) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15503646887) (lf 1026926274868330560) (lf 15503646887) (lf 15503646887)) (node (lf 14698537163) (lf 91268860657676) (lf 14698537163) (lf 14698537163)) (lf 2007221)) (node (node (lf 11879456909) (lf 9150593952646429409308) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 8634112170965712289876) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 7969876227838769135638) (lf 1744981) (lf 1744981)) (lf 3178785)) (node (node (lf 12416458889) (lf 98961818452020) (lf 12416458889) (lf 12416458889)) (node (lf 9002857885867424645268) (lf 1103469879971020826) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101321375) (lf 7674737337554715590692) (lf 15101321375) (lf 15101321375)) (lf 1026906486007955484)) (node (node (lf 53328528793629) (lf 1080963973643943990) (lf 53328528793629) (lf 53328528793629)) (node (lf 532512) (lf 6493974564656153624584) (lf 532512) (lf 532512)) (node (lf 60480320782378) (lf 14497022040) (lf 60480320782378) (lf 60480320782378)) (lf 1080966174479351866)))) (node (node (node (node (lf 1106053) (lf 128652189450312) (lf 1106053) (lf 1106053)) (node (lf 15101075617) (lf 954865381221662778) (lf 15101075617) (lf 15101075617)) (node (lf 13624729795) (lf 909828288926007304) (lf 13624729795) (lf 13624729795)) (node (lf 16175194343) (lf 130855172161606) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887652990688889487364) (lf 8633850931400998748188) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 58827831877675) (lf 119852807929928) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 122055186694156) (lf 6376005711) (lf 6376005711)) (lf 136905708437688)) (node (node (lf 7748434236364146507923) (lf 9150449846254446313516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 1080992560946430038) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641372183) (lf 7305658335394219212826) (lf 52232641372183) (lf 52232641372183)) (lf 3309873)) (node (node (lf 120409073901723) (lf 1116991671688151092) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526453) (lf 1103496269726875696) (lf 12953526453) (lf 12953526453)) (node (lf 123709555343520) (lf 8191291208715307974694) (lf 123709555343520) (lf 123709555343520)) (lf 1116987273641295879))) (node (node (node (lf 1409359877) (lf 1053958870366240852) (lf 1409359877) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 1053944574500323386) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47833655337027) (lf 6272559594774731063308) (lf 47833655337027) (lf 47833655337027)) (lf 7583957040)) (node (node (lf 81605370723245044590002182) (lf 9150404801462079504412) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633913991695816810634) (lf 1117015860944044104) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040714439) (lf 8191075026037589147668) (lf 16040714439) (lf 16040714439)) (lf 3178761)) (node (node (lf 12147990677) (lf 1080958476085805100) (lf 12147990677) (lf 12147990677)) (node (lf 1466419) (lf 9150639026026098540640) (lf 1466419) (lf 1466419)) (node (lf 15101272277) (lf 111061009776666) (lf 15101272277) (lf 15101272277)) (lf 3309935)) (node (node (lf 88521223397517) (lf 7822257256844736544822) (lf 88521223397517) (lf 88521223397517)) (node (lf 103916399583387) (lf 16443621486) (lf 103916399583387) (lf 103916399583387)) (node (lf 8634112179769926238370) (lf 114360618450986) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1053941277911760948))) (node (node (node (lf 13221798021) (lf 136348502523990) (lf 13221798021) (lf 13221798021)) (node (lf 15369281669) (lf 981890277923422272) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453641) (lf 6272613637970259607564) (lf 44535120453641) (lf 44535120453641)) (lf 2007251)) (node (node (lf 1140957193) (lf 8412670146501176623132) (lf 1140957193) (lf 1140957193)) (node (lf 103915460059277) (lf 1117009263874195540) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728595) (lf 130851816718356) (lf 1728595) (lf 1728595)) (lf 3195157)) (node (node (lf 10805764245) (lf 8633895980591412068404) (lf 10805764245) (lf 10805764245)) (node (lf 1482805) (lf 1103490769752735756) (lf 1482805) (lf 1482805)) (node (lf 122060489179290) (lf 8191237162221244547104) (lf 122060489179290) (lf 122060489179290)) (lf 864776894657298443)) (node (node (lf 2080595991) (lf 954863182332723254) (lf 2080595991) (lf 2080595991)) (node (lf 1581243) (lf 828744803935240200) (lf 1581243) (lf 1581243)) (node (lf 531485236082262054) (lf 936856486981271620) (lf 531485236082262054) (lf 531485236082262054)) (lf 1053942377691824182))) (node (node (node (lf 1122437) (lf 1117018060974129252) (lf 1122437) (lf 1122437)) (node (lf 12416508069) (lf 9150566950839874437184) (lf 12416508069) (lf 12416508069)) (node (lf 15772377291) (lf 96766418878476) (lf 15772377291) (lf 15772377291)) (lf 8121147447)) (node (node (lf 14027071633) (lf 9150611967044938924060) (lf 14027071633) (lf 14027071633)) (node (lf 11879702695) (lf 1008926169741606998) (lf 11879702695) (lf 11879702695)) (node (lf 48384216547396) (lf 8191246163922941165590) (lf 48384216547396) (lf 48384216547396)) (lf 3326241)) (node (node (lf 828750302433935496) (lf 1035926877187407924) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 64874877435942) (lf 1103500666297057306) (lf 64874877435942) (lf 64874877435942)) (node (lf 1843297) (lf 118758262374436) (lf 1843297) (lf 1843297)) (lf 1053928083772227612)) (node (node (lf 53330676293649) (lf 8855419040162426601526) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953559201) (lf 87970057289736) (lf 12953559201) (lf 12953559201)) (node (lf 131407411765419) (lf 108864805060676) (lf 131407411765419) (lf 131407411765419)) (lf 105562444988480)))) (node (node (node (node (lf 1597573) (lf 116554004594699) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 1026922976333332538) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 7674737322161552801800) (lf 15235375299) (lf 15235375299)) (node (lf 16040943847) (lf 122059750096976) (lf 16040943847) (lf 16040943847))) (node (node (lf 11611021453) (lf 8264952078723155656732) (lf 11611021453) (lf 11611021453)) (node (lf 90068884532267569981440010) (lf 128649974693960) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 6272586620770541846548) (lf 7449731147) (lf 7449731147)) (lf 16577847519)) (node (node (lf 46731190509573) (lf 1008900880974020652) (lf 46731190509573) (lf 46731190509573)) (node (lf 132504104607919) (lf 9150593986731289870426) (lf 132504104607919) (lf 132504104607919)) (node (lf 1777753) (lf 7674611231267590848538) (lf 1777753) (lf 1777753)) (lf 3227975)) (node (node (lf 8043618172539944263818) (lf 9150566944242804670516) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1581241) (lf 1103490773510832196) (lf 1581241) (lf 1581241)) (node (lf 7181492323) (lf 7305703380186586021930) (lf 7181492323) (lf 7181492323)) (lf 837768490630152203))) (node (node (node (lf 2483134469) (lf 119856096297046) (lf 2483134469) (lf 2483134469)) (node (lf 55528894275589) (lf 8855419042361449857082) (lf 55528894275589) (lf 55528894275589)) (node (lf 98530627489893313900199942) (lf 81373255860236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 132507124760752)) (node (node (lf 1433745) (lf 864776895194464284) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 1117018059967332424) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 96766955749396) (lf 62128917192777) (lf 62128917192777)) (lf 3293449)) (node (node (lf 14295670933) (lf 9150593961442522431532) (lf 14295670933) (lf 14295670933)) (node (lf 3959840803) (lf 9150639028225121796196) (lf 3959840803) (lf 3959840803)) (node (lf 1794139) (lf 91270202834976) (lf 1794139) (lf 1794139)) (lf 3219847)) (node (node (lf 103914386186381) (lf 864791189785149494) (lf 103914386186381) (lf 103914386186381)) (node (lf 846779546229620890) (lf 6493884492663606050824) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6778798116) (lf 972878686393663536) (lf 6778798116) (lf 6778798116)) (lf 837769595577647158))) (node (node (node (lf 188423) (lf 1026940571136852058) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 1116998268757803072) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 7305631306099873546252) (lf 48933166948361) (lf 48933166948361)) (lf 2023603)) (node (node (lf 2214731785) (lf 1035913683047989276) (lf 2214731785) (lf 2214731785)) (node (lf 846773498580123812) (lf 8412724220483030745172) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5839151171) (lf 87970996813846) (lf 5839151171) (lf 5839151171)) (lf 3211543)) (node (node (lf 12416376969) (lf 8633913994989921583156) (lf 12416376969) (lf 12416376969)) (node (lf 3557064724) (lf 1103472078591655956) (lf 3557064724) (lf 3557064724)) (node (lf 53332690001999) (lf 7674755349754201849888) (lf 53332690001999) (lf 53332690001999)) (lf 954848888546885643)) (node (node (lf 14966595743) (lf 8486457137089800208438) (lf 14966595743) (lf 14966595743)) (node (lf 1532087) (lf 5903651732698609958920) (lf 1532087) (lf 1532087)) (node (lf 1071983720075411622) (lf 936857586492899398) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1116992772206690358))) (node (node (node (lf 221195) (lf 1080990363466727526) (lf 221195) (lf 221195)) (node (lf 12416508041) (lf 9150611986836148224064) (lf 12416508041) (lf 12416508041)) (node (lf 14027415749) (lf 972878683977744396) (lf 14027415749) (lf 14027415749)) (lf 2040055)) (node (node (lf 1812111379) (lf 6715425585324827770924) (lf 1812111379) (lf 1812111379)) (node (lf 1433771) (lf 1117012562409111638) (lf 1433771) (lf 1433771)) (node (lf 119311307530437) (lf 6272613645666841002010) (lf 119311307530437) (lf 119311307530437)) (lf 3211559)) (node (node (lf 972878685320429704) (lf 954862082821095476) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12282388631) (lf 1103492970118201376) (lf 12282388631) (lf 12282388631)) (node (lf 53332287299617) (lf 7305793449980110340134) (lf 53332287299617) (lf 53332287299617)) (lf 1116978478555529244)) (node (node (lf 10805829789) (lf 8634085132875273601078) (lf 10805829789) (lf 10805829789)) (node (lf 106115557171377) (lf 7305658325498614562824) (lf 106115557171377) (lf 106115557171377)) (node (lf 129207784521898) (lf 8191327254005001420868) (lf 129207784521898) (lf 129207784521898)) (lf 1008911876090232843)))) (node (node (node (node (lf 1204363) (lf 981901276328181844) (lf 1204363) (lf 1204363)) (node (lf 11208532131) (lf 1116994970222919738) (lf 11208532131) (lf 11208532131)) (node (lf 14295802051) (lf 8781541966586139164680) (lf 14295802051) (lf 14295802051)) (lf 16040911055)) (node (node (lf 6346382602072256233604) (lf 9150395794262824747036) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129204227498147) (lf 1026940568519524424) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448523) (lf 7969687075554907602964) (lf 14027448523) (lf 14027448523)) (lf 16510730462)) (node (node (lf 10182981046450943836164) (lf 1116987273641525292) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106114751766673) (lf 9150621008329054142554) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348809) (lf 972878684917268506) (lf 53332287348809) (lf 53332287348809)) (lf 3195211)) (node (node (lf 18143888236565) (lf 9150593965840568942644) (lf 18143888236565) (lf 18143888236565)) (node (lf 3959832618) (lf 1103496271203270726) (lf 3959832618) (lf 3959832618)) (node (lf 15772459235) (lf 12349423658) (lf 15772459235) (lf 15772459235)) (lf 954862086109429812))) (node (node (node (lf 9463472261) (lf 125351037157387) (lf 9463472261) (lf 9463472261)) (node (lf 15369281699) (lf 8486529196882861523002) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177349128326) (lf 5903651734897633214476) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974931)) (node (node (lf 1695883) (lf 85767678918684) (lf 1695883) (lf 1695883)) (node (lf 26391299309604) (lf 1117021358502264904) (lf 26391299309604) (lf 26391299309604)) (node (lf 15101206735) (lf 107762072190996) (lf 15101206735) (lf 15101206735)) (lf 3244301)) (node (node (lf 117110136283269) (lf 9150666019036560490540) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170915) (lf 9150666053121420951658) (lf 12148170915) (lf 12148170915)) (node (lf 50033282596890) (lf 882806692772347936) (lf 50033282596890) (lf 50033282596890)) (lf 126452897726475)) (node (node (lf 846764701413228692) (lf 954863182198407222) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12685107357) (lf 7674476113383164837896) (lf 12685107357) (lf 12685107357)) (node (lf 134155788370116) (lf 107763951239216) (lf 134155788370116) (lf 134155788370116)) (lf 954863185889493046))) (node (node (node (lf 1237127) (lf 1026943867054456843) (lf 1237127) (lf 1237127)) (node (lf 10847144907794593103878) (lf 8634031095177303195712) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979607107) (lf 8781370831999322030092) (lf 58829979607107) (lf 58829979607107)) (lf 1108019663920054450)) (node (node (lf 5436088337) (lf 8855419025868775440412) (lf 5436088337) (lf 5436088337)) (node (lf 846773498580074636) (lf 8486529211176512684116) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916691) (lf 7305703369191469744150) (lf 14295916691) (lf 14295916691)) (lf 3326231)) (node (node (lf 14563942549) (lf 8486367063997741006900) (lf 14563942549) (lf 14563942549)) (node (lf 9002857885867424759972) (lf 1103500665894404116) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123710025195727) (lf 7305658340891777351716) (lf 123710025195727) (lf 123710025195727)) (lf 981870486713761803)) (node (node (lf 1302679) (lf 1008906378532274230) (lf 1302679) (lf 1302679)) (node (lf 1499295) (lf 7305604282303086018568) (lf 1499295) (lf 1499295)) (node (lf 1925227) (lf 13557497930) (lf 1925227) (lf 1925227)) (lf 102263910219834))) (node (node (node (lf 1269899) (lf 1117021358502264843) (lf 1269899) (lf 1269899)) (node (lf 12416589961) (lf 116554004594760) (lf 12416589961) (lf 12416589961)) (node (lf 13960298692) (lf 7674737324360576057356) (lf 13960298692) (lf 13960298692)) (lf 2023607)) (node (node (lf 10403094675) (lf 819749695013699628) (lf 10403094675) (lf 10403094675)) (node (lf 1958063) (lf 1117015860944044118) (lf 1958063) (lf 1958063)) (node (lf 1098997070630109380) (lf 7969714100451206758426) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3162411)) (node (node (lf 85231410240267290920763402) (lf 8634031088580233429044) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416639157) (lf 1103489671851704356) (lf 12416639157) (lf 12416639157)) (node (lf 53332220182560) (lf 7453376409769309945894) (lf 53332220182560) (lf 53332220182560)) (lf 819749699509993516)) (node (node (lf 10805813393) (lf 8855464076158700388406) (lf 10805813393) (lf 10805813393)) (node (lf 1597507) (lf 6494019600652427411464) (lf 1597507) (lf 1597507)) (node (lf 62129856929871) (lf 130855037943876) (lf 62129856929871) (lf 62129856929871)) (lf 1116998270033264704))))) (node (node (node (node (node (lf 286731) (lf 123154631229512) (lf 286731) (lf 286731)) (node (lf 123708011454621) (lf 864793387868880954) (lf 123708011454621) (lf 123708011454621)) (node (lf 13624713411) (lf 7674638242969750470664) (lf 13624713411) (lf 13624713411)) (node (lf 16175194347) (lf 8191327255104513048646) (lf 16175194347) (lf 16175194347))) (node (node (lf 24740957888517) (lf 774704902646890524) (lf 24740957888517) (lf 24740957888517)) (node (lf 101166882275464) (lf 1053958868151468104) (lf 101166882275464) (lf 101166882275464)) (node (lf 1695823) (lf 114358605185036) (lf 1695823) (lf 1695823)) (lf 8121139288)) (node (node (lf 14161207443) (lf 9150404810258172526636) (lf 14161207443) (lf 14161207443)) (node (lf 11215908654132681342992) (lf 1053968763756265558) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775720983) (lf 7305649328194964455450) (lf 52232775720983) (lf 52232775720983)) (lf 3178801)) (node (node (lf 120407060603027) (lf 1035926877187522612) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622839) (lf 1103500667370799146) (lf 16711622839) (lf 16711622839)) (node (lf 123709958062288) (lf 8781541983078813581350) (lf 123709958062288) (lf 123709958062288)) (lf 1008900880973791243))) (node (node (node (lf 1597603) (lf 1035944469373550603) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 1008908577555529786) (lf 15235080355) (lf 15235080355)) (node (lf 15369543813) (lf 8781623031379431981064) (lf 15369543813) (lf 15369543813)) (lf 7584202832)) (node (node (lf 647179) (lf 8412535038512355262492) (lf 647179) (lf 647179)) (node (lf 129205167022243) (lf 1026943867054456904) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972619) (lf 7305631310497920057364) (lf 14966972619) (lf 14966972619)) (lf 3318163)) (node (node (lf 117108525670547) (lf 981879282807259180) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174686353) (lf 9150612004428334268512) (lf 16174686353) (lf 16174686353)) (node (lf 66526426865737) (lf 7674737332057157451802) (lf 66526426865737) (lf 66526426865737)) (lf 3318163)) (node (node (lf 17594132414476) (lf 9150639001836842729524) (lf 17594132414476) (lf 17594132414476)) (node (lf 12685107371) (lf 16443375696) (lf 12685107371) (lf 12685107371)) (node (lf 15504007331) (lf 7674737340853250474026) (lf 15504007331) (lf 15504007331)) (lf 1008905281906409524))) (node (node (node (lf 13221601413) (lf 128652189450326) (lf 13221601413) (lf 13221601413)) (node (lf 15369347237) (lf 9150666026733141884986) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964805) (lf 7305604284502109274124) (lf 48933166964805) (lf 48933166964805)) (lf 64877763379250)) (node (node (lf 1695903) (lf 1053928081825792028) (lf 1695903) (lf 1695903)) (node (lf 97318390292621) (lf 1035944469373567060) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174948497) (lf 114359142055956) (lf 16174948497) (lf 16174948497)) (lf 3293455)) (node (node (lf 12282159251) (lf 8043600170231632674868) (lf 12282159251) (lf 12282159251)) (node (lf 12550824099) (lf 1103472078054785036) (lf 12550824099) (lf 12550824099)) (node (lf 120410684874907) (lf 1071957877122252832) (lf 120410684874907) (lf 120410684874907)) (lf 819740897712504843)) (node (node (lf 2214846491) (lf 1035927976699035702) (lf 2214846491) (lf 2214846491)) (node (lf 12685058205) (lf 7305577260705321746440) (lf 12685058205) (lf 12685058205)) (node (lf 65428391780423) (lf 114361021104176) (lf 65428391780423) (lf 65428391780423)) (lf 1008906378532012043))) (node (node (node (lf 9740205138888510980100) (lf 1117015860944044043) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127005875298467) (lf 1116998268757917760) (lf 127005875298467) (lf 127005875298467)) (node (lf 15772278987) (lf 828755799320117260) (lf 15772278987) (lf 15772278987)) (lf 2023543)) (node (node (lf 14026940557) (lf 8486529180390187106332) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 9150621005030519259220) (lf 7449468971) (lf 7449468971)) (node (lf 48933972369429) (lf 107762206408726) (lf 48933972369429) (lf 48933972369429)) (lf 3211553)) (node (node (lf 14563942537) (lf 981883680853655604) (lf 14563942537) (lf 14563942537)) (node (lf 1499191) (lf 1103475377529241626) (lf 1499191) (lf 1499191)) (node (lf 14967070927) (lf 8191246171619522560036) (lf 14967070927) (lf 14967070927)) (lf 1026906483658555403)) (node (node (lf 53330676293663) (lf 1116992771199778870) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362469408) (lf 828750301493461000) (lf 4362469408) (lf 4362469408)) (node (lf 58830449360938) (lf 15973417070) (lf 58830449360938) (lf 58830449360938)) (lf 1116994970222805003)))) (node (node (node (node (lf 1138821) (lf 136348502523976) (lf 1138821) (lf 1138821)) (node (lf 123708011454609) (lf 102260353335354) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161600707) (lf 12349145096) (lf 14161600707) (lf 14161600707)) (node (lf 132507192058031) (lf 114362765934666) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9731940485) (lf 9150359765465805717532) (lf 9731940485) (lf 9731940485)) (node (lf 58827831894059) (lf 123151745466440) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449747535) (lf 130851279847436) (lf 7449747535) (lf 7449747535)) (lf 1121531563521802424)) (node (node (lf 1220629) (lf 954857684640268332) (lf 1220629) (lf 1220629)) (node (lf 132503030849709) (lf 1117021358502264918) (lf 132503030849709) (lf 132503030849709)) (node (lf 65426780905495) (lf 6494019610548032061466) (lf 65426780905495) (lf 65426780905495)) (lf 3350935)) (node (node (lf 120409073868947) (lf 8412697181293080428596) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515701) (lf 1103500667773452336) (lf 1515701) (lf 1515701)) (node (lf 1859683) (lf 114360350015526) (lf 1859683) (lf 1859683)) (lf 1116987273641295883))) (node (node (node (lf 2483101701) (lf 1117009263874179083) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 1080966172667199546) (lf 1351717) (lf 1351717)) (node (lf 56629748359235) (lf 828743704692031500) (lf 56629748359235) (lf 56629748359235)) (lf 132507191877809)) (node (node (lf 1187979) (lf 837755297430192156) (lf 1187979) (lf 1187979)) (node (lf 8633913990596238000266) (lf 1035953265466703944) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040845519) (lf 87970862596116) (lf 16040845519) (lf 16040845519)) (lf 3211529)) (node (node (lf 14295474325) (lf 1116987273641639980) (lf 14295474325) (lf 14295474325)) (node (lf 3691421747) (lf 9150666047623862812768) (lf 3691421747) (lf 3691421747)) (node (lf 16711885013) (lf 114359544709146) (lf 16711885013) (lf 16711885013)) (lf 3342703)) (node (node (lf 103914654638235) (lf 837769592020877366) (lf 103914654638235) (lf 103914654638235)) (node (lf 12550824107) (lf 5460866824533992112136) (lf 12550824107) (lf 12550824107)) (node (lf 1876069) (lf 118758665027626) (lf 1876069) (lf 1876069)) (lf 1116991671687872523))) (node (node (node (lf 7231862348606289805445) (lf 136347495612427) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125905692565637) (lf 1008911876090298432) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964745) (lf 6493974566855176880140) (lf 48933166964745) (lf 48933166964745)) (lf 2007219)) (node (node (lf 2214731789) (lf 8634031075386093895708) (lf 2214731789) (lf 2214731789)) (node (lf 97318390243469) (lf 8634058127770183745620) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 6272586621870053474326) (lf 5839167571) (lf 5839167571)) (lf 3227925)) (node (node (lf 10134659209) (lf 9150404814656219037748) (lf 10134659209) (lf 10134659209)) (node (lf 3557179428) (lf 1103492968776024076) (lf 3557179428) (lf 3557179428)) (node (lf 120410617757850) (lf 107762877497376) (lf 120410617757850) (lf 120410617757850)) (lf 85770967253020)) (node (node (lf 6375596055) (lf 8043735279319965663286) (lf 6375596055) (lf 6375596055)) (node (lf 1581239) (lf 7305586267904576503816) (lf 1581239) (lf 1581239)) (node (lf 131407143297191) (lf 972885284000301124) (lf 131407143297191) (lf 131407143297191)) (lf 1080963973643681803))) (node (node (node (lf 1187977) (lf 1117018059967332363) (lf 1187977) (lf 1187977)) (node (lf 11208532105) (lf 8412724209487914467392) (lf 11208532105) (lf 11208532105)) (node (lf 129207314800843) (lf 882806691430170636) (lf 129207314800843) (lf 129207314800843)) (lf 7986798679)) (node (node (lf 14027202705) (lf 9150620974244193681436) (lf 14027202705) (lf 14027202705)) (node (lf 1450159) (lf 1026940568519524438) (lf 1450159) (lf 1450159)) (node (lf 48384216547348) (lf 108861718052886) (lf 48384216547348) (lf 48384216547348)) (lf 3227941)) (node (node (lf 972865490509791368) (lf 1053941275965325364) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 64874877435926) (lf 16442933274) (lf 64874877435926) (lf 64874877435926)) (node (lf 53332690018385) (lf 7305676356389798494246) (lf 53332690018385) (lf 53332690018385)) (lf 1053928081825431563)) (node (node (lf 10625612834976808796176) (lf 9150566945342316298294) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953526449) (lf 90169080578056) (lf 12953526449) (lf 12953526449)) (node (lf 130857656139978) (lf 111063828348996) (lf 130857656139978) (lf 130857656139978)) (lf 954868679756480523)))) (node (node (node (node (lf 1204359) (lf 116557561380948) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 1035930175722291258) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 7969885227341442498568) (lf 1613893) (lf 1613893)) (node (lf 131407411994799) (lf 122060286967896) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10537246853) (lf 8412526031313100505116) (lf 10537246853) (lf 10537246853)) (node (lf 102816082665643) (lf 131948912230472) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 828747003763834900) (lf 6375989319) (lf 6375989319)) (lf 2023663)) (node (node (lf 46732801187861) (lf 1026915279751938092) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460909) (lf 8486529214475047567450) (lf 12953460909) (lf 12953460909)) (node (lf 53332287348821) (lf 8191120065332397817882) (lf 53332287348821) (lf 53332287348821)) (lf 3260743)) (node (node (lf 8043618171440365453450) (lf 8412724202890844700724) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711688377) (lf 1103496271069052996) (lf 16711688377) (lf 16711688377)) (node (lf 6913024067) (lf 96768432144426) (lf 6913024067) (lf 6913024067)) (lf 864790088797028363))) (node (node (node (lf 4630618117) (lf 123154362794070) (lf 4630618117) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 9150566947541339553850) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217785703672605851654) (lf 5903633720499123699724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 132507124760752)) (node (node (lf 1695889) (lf 8486367050803601473564) (lf 1695889) (lf 1695889)) (node (lf 26941055131661) (lf 1053968763756265544) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750363153) (lf 891813891221798932) (lf 53331750363153) (lf 53331750363153)) (lf 3326217)) (node (node (lf 99516339626117) (lf 9150611975841031946284) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959840787) (lf 9150666049822886068324) (lf 3959840787) (lf 3959840787)) (node (lf 52232909840411) (lf 828755800662294560) (lf 52232909840411) (lf 52232909840411)) (lf 100064886702087)) (node (node (lf 88521223348365) (lf 8043645207327418089526) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559227) (lf 828739306377019400) (lf 12953559227) (lf 12953559227)) (node (lf 55531914428452) (lf 12349472816) (lf 55531914428452) (lf 55531914428452)) (lf 864791188308672523))) (node (node (node (lf 319495) (lf 1035947767908483083) (lf 319495) (lf 319495)) (node (lf 30239724199971) (lf 954868679890862144) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933703852041) (lf 7969714092754625363980) (lf 48933703852041) (lf 48933703852041)) (lf 1859795)) (node (node (lf 3288473609) (lf 1080949679992782876) (lf 3288473609) (lf 3288473609)) (node (lf 792728653582860428) (lf 8634085149367948017748) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839151123) (lf 7305649325995941199894) (lf 5839151123) (lf 5839151123)) (lf 3227927)) (node (node (lf 14563860617) (lf 9150422829054728552500) (lf 14563860617) (lf 14563860617)) (node (lf 103915996995733) (lf 1103475377126588436) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332690001951) (lf 114359947362336) (lf 53332690001951) (lf 53332690001951)) (lf 954848892238331932)) (node (node (lf 10671579287) (lf 8634031089679745056822) (lf 10671579287) (lf 10671579287)) (node (lf 1532079) (lf 6272586614173472079880) (lf 1532079) (lf 1532079)) (node (lf 1108012517094375590) (lf 972886383511928902) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1116992771199516683))) (node (node (node (lf 352267) (lf 1117019159478976523) (lf 352267) (lf 352267)) (node (lf 12416589989) (lf 9150620994035402981440) (lf 12416589989) (lf 12416589989)) (node (lf 14027415693) (lf 999900281742016524) (lf 14027415693) (lf 14027415693)) (lf 16712130791)) (node (node (lf 1812127763) (lf 810742495758942252) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 1026943867054456918) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530389) (lf 828750302701420570) (lf 119311307530389) (lf 119311307530389)) (lf 3227943)) (node (node (lf 972878685320413320) (lf 8265096207105371308084) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 16577388695) (lf 16442982432) (lf 16577388695) (lf 16577388695)) (node (lf 53332622901328) (lf 7674728331454972461094) (lf 53332622901328) (lf 53332622901328)) (lf 1116978477548142603)) (node (node (lf 123705863954589) (lf 9150593966940080570422) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557105825) (lf 7674593206973476683784) (lf 106115557105825) (lf 106115557105825)) (node (lf 1071985919098699946) (lf 118760409858116) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1035933474257109003)))) (node (node (node (node (lf 1335435) (lf 1008922873824018516) (lf 1335435) (lf 1335435)) (node (lf 11476967587) (lf 954865381355978810) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 7674755336560062316552) (lf 15369543875) (lf 15369543875)) (lf 16040911023)) (node (node (lf 139275) (lf 6863008536317934354460) (lf 139275) (lf 139275)) (node (lf 129205167038635) (lf 1035947767908483144) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448519) (lf 84672327663636) (lf 14027448519) (lf 14027448519)) (lf 3162371)) (node (node (lf 10537312403) (lf 954857684774584364) (lf 10537312403) (lf 10537312403)) (node (lf 132504104607917) (lf 9150639022727563657306) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769431) (lf 999900282681540634) (lf 66526963769431) (lf 66526963769431)) (lf 3293515)) (node (node (lf 18143888236557) (lf 8486529193584326639668) (lf 18143888236557) (lf 18143888236557)) (node (lf 3959832602) (lf 1103500669249847366) (lf 3959832602) (lf 3959832602)) (node (lf 15369789635) (lf 7305793452179133595690) (lf 15369789635) (lf 15369789635)) (lf 954862082686615563))) (node (node (node (lf 11074084997) (lf 125353654517846) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565667) (lf 8855464078357723643962) (lf 125905692565667) (lf 125905692565667)) (node (lf 126457193447558) (lf 6051225687487578062860) (lf 126457193447558) (lf 126457193447558)) (lf 974899)) (node (node (lf 1302663) (lf 981870486714122268) (lf 1302663) (lf 1302663)) (node (lf 26391299309580) (lf 1117024657037197384) (lf 26391299309580) (lf 26391299309580)) (node (lf 16174948559) (lf 7969885233938512265236) (lf 16174948559) (lf 16174948559)) (lf 3162383)) (node (node (lf 7822230220957683957892) (lf 6863008549512073887796) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 1103490769484300296) (lf 12148170899) (lf 12148170899)) (node (lf 423388398255423514) (lf 891813892027105312) (lf 423388398255423514) (lf 423388398255423514)) (lf 774704900767711243)) (node (node (lf 846764701413228684) (lf 100061330079798) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953559221) (lf 76974940848136) (lf 12953559221) (lf 12953559221)) (node (lf 134155788370084) (lf 7674737344151785357360) (lf 134155788370084) (lf 134155788370084)) (lf 100061329932299))) (node (node (node (lf 1368199) (lf 1035951068658057312) (lf 1368199) (lf 1368199)) (node (lf 12282290339) (lf 9150539929242110165056) (lf 12282290339) (lf 12282290339)) (node (lf 12175256455500754599946) (lf 7674584201973245181964) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2040053)) (node (node (lf 5436219409) (lf 9150566931048665137180) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 8634103163766457532500) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 891813891356016662) (lf 14698569923) (lf 14698569923)) (lf 3162395)) (node (node (lf 12416360585) (lf 8633941016587685855284) (lf 12416360585) (lf 12416360585)) (node (lf 9002857885867424759956) (lf 16442884116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101321435) (lf 93469494558756) (lf 15101321435) (lf 15101321435)) (lf 981870490002604060)) (node (node (lf 14966579351) (lf 1026920777310191670) (lf 14966579351) (lf 14966579351)) (node (lf 864793395251757214) (lf 7453178234893030866952) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 61030076604459) (lf 972891881070067792) (lf 61030076604459) (lf 61030076604459)) (lf 1008908580172857402))) (node (node (node (lf 1400971) (lf 1117021359777448042) (lf 1400971) (lf 1400971)) (node (lf 828759099600830600) (lf 981901273039798344) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114362766885004) (lf 7969885229540465754124) (lf 114362766885004) (lf 114362766885004)) (lf 16577781943)) (node (node (lf 12013707411) (lf 7822239236948668891180) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 1035953265466703958) (lf 1450033) (lf 1450033)) (node (lf 1098997070630109332) (lf 87971265249306) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3195179)) (node (node (lf 85232590831888008332066826) (lf 9150539922645040398388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416639157) (lf 1103500666968145956) (lf 12416639157) (lf 12416639157)) (node (lf 123710025179345) (lf 7674737338654227218470) (lf 123710025179345) (lf 123710025179345)) (lf 94567328710700)) (node (node (lf 12953329821) (lf 9150611981338590085174) (lf 12953329821) (lf 12953329821)) (node (lf 4765294659) (lf 828759097586614280) (lf 4765294659) (lf 4765294659)) (node (lf 62129856929839) (lf 7969903275824812474438) (lf 62129856929839) (lf 62129856929839)) (lf 116557292929096))))))
set_option maxRecDepth 524288 in
private def p28032 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xddc1ba865c9c970bf47254f0b89561102784c59d0be93c1e36786bc9d773aec0f84f05895610ea781c49f1df53c061b383de9dff00ac76f4efd86620e7277dc40508753be6199839e9def07842b54ef59dde0f7a14ac5f50b3a16ac129425b84b60a541b38ef387360f7a111c22304a53bc6256843c9ddf0bf434e46ff85be1bfc1494edb808a038c1698ed383720272768c36707360f841ef4eb38d7a3abe3588ede9d53071c0ce802d00c93a8620284289d373a8476f4e558816102432e4701865e0d3a377c6ef0e011c6638c80589c3b01cc757473580ae3a6a399c1c91d511cc65318e1c8e5f0724777472d83923b4a004c1c900111cae0398eda8e530b94759443788ae3952034c05300d1019e029806682fb01d40be425b80ae096a046c07301190a4e03b829282ff01d40bf405980b210da044c0730111118603c8460886b016421a443980b210e20a2c0550289050e02a814288bf01e422f408b80e6022a14ac07705291a8e39886a28ddf1cc437746cf8e621b3a35fc7330d7d1a7e399869e8e371ccc38d470f8e1e1cba393c70f0e511c8638787208e471c9c39646f18e4e1bc2375c72b0e451aa639586ea8d431cd4350400b8d52002a352c6a500151a8e351800a8d431a84005469f8d3e002a032c0d500a60192739c3b91ce539a603f8e68859301fc164425180c2094271fc0e91c7d39160768e448b7f19842df43618cca0d821b1c66506c509a602f8268856301fc15842a980fe0aa2155c07f05550ab603f82ac9c6b01fc71a42af80fe0aba27fc66309fd052e02e814a813b01ec04e45bd8cc216f22e1c6610b85170633085c08a07198c28144fd8cc613f2280c6630a010d7e332835e86cb19941b2435d8cca0d72347c65f0d1d38c603e8e30832701f40c9419180fa06420cbc07d032d10fe030843e888301842204e538cca394a727c40d1c9d388e02f8e229d9319c432340659da20192384c5a900511c0e06b87088887018422146e38e061b8a36fc7330dbd1be60058ec90df13bbe07981429ddb03f40144eeb8662191a774c1470219097602b825c9dcf03bc772c4a101953b8e18880ca9dc30c4c06546d18e561b42000c0011dbf014c032471d8e6a1c72386c07f05d6032a190c321019502b6056870d028911ce04084729dbb19cc3234edb8056023276cc6b10e013b5e07286389dab039c16e46c98d9202b2769c05302891afe35f80ac9d373a6c12e4ea380a63a8a758c6b10e1501ae029806a9d4700bc032400981aa0b84001c0531d621c9c37c825b0012000c7514eb180a61ad436d8eb09d4f002c0568ea70d411c1639387048d831b040564ed19d7607ba767c6b10d793b3626985530a750a4603b82908e071cac3814eb980f603941678eb89d9708342c646ab8d561c82764c7270d491b1e36380ac9d8f0cc41a84ec5898618d20dbc0e3036d3b0e198839e9d83128c065403d81c200f275fc331069d1bf639986fc9d7b078406546f78e621bda75dc6e90d631cc4358470980ae3aea37fc6ff0e120c2275dc02d00c91aee39a86ba9d73011404e4eb380ee015c10c8eb305261bd439a86fe9d6f081c1fd4eb580ae3aca01ec07b007a0272445c88b113208cc47346ab815a1aac36446c38d8602b238ac7310e291c6637c87270e313ace10c825c9d63019400081429d5f02241838ead8d761c2639a87089d57020474ac49d01951b1636280ac8daf1cc436b470d8dae1cc436146c58d8a1b640a146a78d4e1c320dbc07b036e3a52369c7330da53aa602a802f01aa3a5e03280ad1d2e1ab2379c7330de51c4639987109d4f1cd43604ea58de61ccc372419580fa0652751c14300ca3a8636987330d591b3639a86cc9d3301fc74c4741833e1d02726c0811c993a7e35386f89d3b164c2f04e9b8df202b435386c69d330bd4156419980fa040c0cc4707860e02b43838e978e661afa74ac04301393a4e03e81989cd70f0c735468d8cea197c1cb868c9d2301bc0ba4e8f81261212746c0931d17105c2424e898cd21a0a743c17b034939f63328e7c9d0b0bfc1f14e838a3e1a1a740c4cf09dd39fe33784330a2139f619c835e9cf7197c3464e79844600a273ac3b91ce939de0f583e49ceb0e3c739c663067604d41af4e71898e18d2345c65f0d150c561948315019539be01180250b5939b60498205037d39ae1018093037d39a617a82a89ccf108c23e4e6588da11f2731c5191cc3133c2764e5f876a01fc10f82f505550b2610f82c90551397604084a5081a11ca72dc3bb0769396605980b70ad5395e1e086929cab112c60d443b80c210ea36cc72b0db1394e1dc833b06b9394605e80c30051088e11082230cb9393e03084a50875393625384729c9712bc0654e498202138a723c65f0cea1a3a722c5831c87128426543f787ee03ac1954e418cca092c2e1443d80c2101421e4e3f893e132a128c49f087509061288241005138f63268e3b87921a4a71cc64d1c6f0f0c3494e35844a0aa2719c64d0d2538c6085819295b338c456c8afb8a362bea718c51f0a4a2b2a717c66d0d0d38b626d84dd005138ae3438e298c7e0d3a713c3030c593896199839c9c47089417982689c43154c269853894c7298c28f8521149d298e525852914c5387e70f89bf0a52277270fc51f0a42270a70eca6714e2147452a42bd86060af222cc43308b1) (ReplayFast.packedGroup 6 0xf0c03d807d203307fc0df4ca3994640643de8d030f8605ec80dcecd0f81406665190191c5e147c40b50198666340c1cf817b1c5e147c41a4ca38a4a38bc29286870cd61f0264bc24b0b7d30be6518c97033e30ba3c1c77d0cda1a1c3c185210efd405e2148482a02b198c34950138cda1a12808c3c100f601fc18f82d8a01f0cbc1a85009878601ec03e9008a01b08cc75f500b810201ec26184809fff164c2da4ca1810201f42af854c985b01fc7ff8c2d033e06846504c2d9ffe01ec03f8c2d033a3132804c207037d401e29288609a07020403e90069a03043c1a84c3f80f601fc03e8c3f1a020adc681500789b2153a802c4b10c4d400e14683a2a003105c2d94fff80f601fc03e8c4119ea068c64a4ffd86663fca7fdc08100fe1b1a7fcc66d06dd3fde03d807d19ee310c0d18c969feb19947bc4ff382f60e7a7f8c4cb09013fbe1998350803b007405c814a9fdb14947174fa587823e927f5c4d109dd347603d807d1a3a31d40cf8d429fd3181c31a4c578342315a7f3c58f0c8d3f96146839c845308a4115865c8d3f015c10a869e8873125420185c9087103de07b80ac9fc701e424986be9fc3034406d8bb29beb04c41b24d4d9bea15bc2ba8d4c9beb37d42b98d4a9fbf07641d981909fbb03ac7edc1d301953f660758fd783aa032a7eac4ad08813f4e10f82a89fa3074c7e14fcf83a60bbc1f983de9f9b134429d4fcb8b2616da7e4cfbf019601f41da4fc786060f8a148c2b505211bfe31285df0dfd3f16015808a9d5b173c134417d839a03dc0be4035806a3ab27e1c2ef07bd3f06066802b1e2e066c0454fbf80fe0bd40654fbd8d421aba056c05501593b6676c82909f7708641484fb9809a00a27dbc5a50cfe19727c8c09505b10a4e16f8217056a0a4a756c2bb011a3ab4184410383ae040c0a544a5894a3e427dac339078e0d7a7d9c1d907660bd41ef4fb1876639a27d7c09b03853eb67d683fa9c8f14c47234fad9dce16327d5c4cf0a2e13ba7d4c5910c8d3e9e2c885b49f4b0c5c1fd4fa3872e391a7d0c12d06bd3e7e121835c9f3b04d41c6835e9f3703f40c84f99882e13b27cbc6570b793e5620b84f29f27136427e4f91881a110a7c7c4cf0a3213ba7c6c23305813e2e32c85c09f13136427f4f8786760ed27c2c4d90a013e0e039807710853e0621185009eff092c1b04f7d864a18ca7bdc5250d0d3de61df86929eef0ce41b04f75884617027b9c29f1cb53dc628a85869edf146c2774f6d8b3a17ba7b5c46d0a913da60c4854a9ecf16840144f5b864a0fea430c4ef10af18f434348278c7616ca3f1c1390a011eae2d0859f00511dae25885768a7f078c258857c864313642a4430f861e0c821d0c3bb0d25069e3f187ab10c214fc0d386530d3a1844309873d00e2130c2c581d30416032a0d3c07500f23d6c4138f3f10ae069c3b587ab10c214fc03a80770a9606241d04f658c2618440658f5f0992162a0d3c7e30f56218426181a69ec7184c06541a78f56218429f807500e6069a7b0c66b0d0d3d7e10281f701953d6e3f187ab10c214fc7aac4c31e9314b42c34f458a2a1a1a43bc12f09fd210e18182be8a7f01d403c85510abe215c42184d30a7d1f8e43b87e310ad2db608b81a8834f162c0f181a696cf0ea434948738a361a1a3f1c7ab10c2157c5b385490a9621cc34e86490fc521ce3d588610abe2d9c2a4846d10e601e403b8b698bf217925b3c7ab10c2157c329869d05fa2d9c23684650c412d9e3d588610abe194c34e85f90e7a01c403c80770a9a2d9c2f2887296cf194c0ec869d05fa193430c869301960ea42628f2f040a162a3f1c46d10e601e403b85e70c861a4c7a283a90fc521de03a80790a7a134c42147f7853e17c23d5c73d00ea01cc03b8f5b10ae3d543fb87ab0fc63d24349864d0cc6197c41388770a4a3d2c3b581891686152c5b38b6916da15a42b382f51e76058c0de4f5d8b3a16fa3d5cf5d0d2601d403b83a31e960cc43b583c70f553d5603a8077079a1f8c7ae8693077e3d527aec07500ee19947aa4f5b9eb61dac03a80791eba1a4c3318f3f104d3d7603a80790a7a01d403b864507463d2c3f183b70fed3d6e03a80791e7e209c331869300ea01dc1de83a187421f8a7acc6070c613d5e18f86349eab1eac7a9c33107453d4603c80771e853d3e1c583649e9b199c3434f4b80ea01cc7a34f4980ea01cc1de876b1e8f07ac0d34f4580ea01dc1d14f438b26179a7a0c4a90c413cfe268853c800f1b0c003825c9e7b01e424a86be9e7701ec07180ca9cd739ac1e180cb00f606fa79cc473080e121278bc0ed1e2d3b960ea80ed1dc902260d180889e6f168c2f74dbb8892113c6dd4f3589461882799c10906760642798c0fd03a206ac0c84f2f8322065408585488dff0ad410b86fe9e5b00bc03347098b561c22795c5350ad53ca6177832a9e4f19f434e44118822103c32e4f25878e0d720dcc1b90d253c8e24f84429e43184434e4f1f86720d7278ec05d03ba032a78dc3f50d253c6630c869c8e0b16742de46f787920702363c6070be5096e172821900ee015c36186c70dee1c1412d4eff819a3bfa78bc58304213c560f083de9e270f2416d4ee785de07847734e4b83c2392a377c21705261bbc11b4f118b4617d2787c60901953c3607d814a8dcf07c404586bb0dcd0dde72a842886eb)) (q (ReplayFast.packedGroup 6 0x346d982e106120acc04e84791ba601e435f81cd02da06b468d4bc380b60184605802d021e02fc02e801901161cac0cd81a303420acc69f8d1b1f621c8c6cc82b71b652ece02d8061181600b476f46039092018402e8bc30c0632445d98cec8c0721245e180610c063302368c02b1d66022a301d035096e21243018c130a6613940b48453017e018400b802d01e62ecc6a88deb09ea306464086d10336067469484790a92064a368c05f00c2360c016811d0da21acc75187031ace09dc6e14c1983463c1a5d9c603206a21245e18c130a66198c0b484570962030c05f856b0d26136428080b1001a306460e8479013a0eec5d94c1d80c212042a28c1d188f311c67d81a118a9311e0d1819d188d3076344877498330ef45d9854508f206ea609c45717eb01847044bc38c06115c424806102c6382259fc58f0b651c3e23685ee8c0740d430186c98a5214744264603896a212402d806118322cfc02f8bf500ba2f3c25984b7206a030c05f8051182e058c0b48bc717d203cc0e490510a6615ac29a84d90a022f0c36286c30d821b2438e870f0d36307430182591cfe1354351845f0066304c23c8bba9787017c030805b17862fd2828c05b00c201745e781c901e6017c5fa80ad17870ba434d8c1c967f016c0308b3f00f201d46098bdd0a8a2f0a758c09b090921d626c856a909312d48288eb100be0184424843310ea19ec34d85d8a0a740d429950519d6212c481dc69b0c612f5633d903a978702fc00b81931fee3a4a5e0c4d109d92ece05f80170a9e12040da8190975f2ec45e18baf033e2f025d8cbb1176606845ea4bb1834606745d84f0781163c1c08e504f80b6303a826c05b1791412e1c38086a093017402d8bd2a08f016c5f65045865e1cda820c3bd2081410e1e0831f07f5372e22684531b953ac6030805b1c1611346144c2780c2016c61385c9182d386e75883089b27364c70585c91c353ebe1e48faea08306240de503f85fe0a0a81ec32f099e3b7281dc06100be18342ec503987721a4a81bc3c70d2540d633a9033873239ea818c59b0bad40be2678e7ea05b0b8439a502b87fe111c21a5029842a409e174825ca04b12b422150238b4617da391c0eb07e608442c081728e3f03d40d0817e8a87150c749460188c21804391871ea04302747fbc3bd0d251ca607181ad01391bee20a865c820f041c0a543058b9201e42ef82190e6a097439486fb060a1c3c3004b0983663e6a579c20f098a162a425c3c9037e070c07e8e928f0719a4335866d0cce2794584878315e6157c34e83d50bf218545178b0d0c7e18ec1cf85e102f2116c2a647838cd219ac584866d13ca18fc31e83db07ba0f545178ff70aa2158c34d87830b460e7429c828b08b617da3c1c84b1092032c3c18a2e9fef212c42486670d3a187430a8ff70195407e262901b9ebe162a7fbc63f0f07131458685350f06400c496809511af3ce42404783898a14d40bd88d701263ce43c14f7980ba016c106816e9e2305ec29d4d378cea1a2a68ec3b70d2534263068d058cf61a7261fc64306a5214e20c882d8b2616ca40ec63d09dd1f461bf8fb48f9b16d431d868489d3190427485b68f9311b424147c38b3616f23e0c5910b651ef62ca85e08f6b0f2404d82d88f07131404984808efb14b47c44751810201fc7884749803a01ec03f831704860b5a3a2c24306c9007600e868d0fd2404c3da468f8a521a1a2ffc60d1ef900761ca85ff1c8e0072042c3951c8d00762ff8085003a1a3c650885a8d1f1e448048779066605ec347900310fd1a3e3c88081001e01fc00f807d1e12405c43886630d260efc3d88253046634222ffc0850666007434685ff1a06216c3c880bd015e020403d800f00fe007c347887f1e1217cc4388481202a132c1e183bf0c5e1de43d8825302f608cc61f468f9fca1e422ffc01d0d1a1e440428333106217fc3478fe510fd1cde33885950c8d1a3e040807f0bea163c2d186470ce221e22ffc08100fa1334268854f10b51176040807d0a990cde33b8e7a810f19d473d4085872a020403e80850f92021c3e18d030f7a1f0419b85510a990cde03d807d0a2e133c2bc81e309de043c0dd8749033a3fda043c07b00fa021c8104335821e3eaa043c17b20361f22042c01d0fb20e5404290090e9205ec32f881d0ef902161ca808100fa1f0c2a786530a621a3a00ec395003a1e0c3a8901d0e8a1d243e4882d010a32843e140858f7a05ec2688f3f0a76124c0bd873700f601c403f807d20161f4480b87cd051a11746208ccf0746021404381cf0c860cdc19a85e30d4217fc360482d8cc6340c3e1817b103b020403d800f00fe01f46888c43051a0ae43e68d051ef20a523abc20d02e11d163c1901d0eae1d141998ff30f061d443ab901d0e8a340c429820d1a060e542968d1d106a148440147458cc61a4c1df8745066619b475f8351201a1a1c117810f0ed2145427f86570b7d203610683fa8eaf1e0c3a88395203a1d5c406882d10420a34199881d074520b6146833300f601fc1d1882d18ce067c1068d36905b19b44398838901b203480b882c903b05ec650881c901b405c33686870a4e203280bc08100fe3c2403d8021001e405a3abc7570cda21cc3ad4ca38666400a3a8c07b00fa407c65190230cda1a1c2948750a04701ec03e90218e92407e1e19018a03b) (ReplayFast.packedGroup 6 0x14161cc8532800b217c20b802b0a2a03dc03086d90e6a11d40028cb70a0a1c8c349450580c2374c2a88d1b0a9a14dc2798818800b1b6439a847500b6217c07b855100ba00145e28bcd181a1434349872317b61534282400581ee125c36c847b08ea00ac06180b100be01740288ddd19c235cc63c8079039e1434066873b099600140008db6800b017c6b9805d19c211d46ee80510c5e379c174800508711cee28a85310e731a244264735805613ec65d46d99bc21b64226904e8db301846ed45058a6e20ca1b5c1eb0af9056e06a86d880570c1402e85050056113c67980f70e6a1414015844f06d6056c6e4436b80be3642015c06100be3614030805d19de1cd40308dc505c2141406b80f7039e1cd439d802b0aa2000c1b587390a0e0e64342884c8e73018440f8cbe82b7125c02881cf0a1a1ce4000c0d705c21afc05686ad000100ae0ad805f00ba014442084371b923644679847508f6035c17081cf1c2200ac645484182b6018402f805d00a237046758d810bb2035c0e782e108ea11ec6ff8c7f00573f8c01586ad1dbd056e030844f108220dc2b88cc102b6354a420c51d0a420e64432473b983a141602d8c0f209a03dc420825b02b61414030805d00b61cea420c0f70aa2413440fc15b0b111cd602d873517921cd438b844f19911cd607b830500c21cd46098551018602c4030805f00ba09dc0ad8589099618bc2ea881f089e36446798e190a1a1724420481f80c2176423a806100be01747068d691b0a33bc6a98e0109360ba464847358aa2030c058806100ba016c827815b0b12132c3178735182e1cee5e78be90a0e15c441b473580be01842ea805d00b614145e88bf9184e1434420450580b6141441b857117d91b2602d8bf1109117666f684551c1110de224844f1bed0fd65ce845317290c16030805b060a10dc1fa8bd918290fd62278c22860b096c5f28bd884b7016c61240f78d92176439d881f01ee096c226844f060a384c224844f173201843498c031826030405f80b100be01741fa82771ada35646c88cf3005e03540e48edf0d5a1acc37986a903e21cd4195862f1c321724814473587760b445848c8b033e34c2182c0f704b6113c22685d90e76207c1828ddf02b61632182c5d90e76207c07b825b17ea113c22480c1017e017c02e8c030b120c146a58dcf19ca35e46dd80d503920024170836707d20f7c34d83a9074e37e46918da10932172403a82190e690c162ec873b103e03dc12d844f17ea300c2c480c1017e018402f805d182635646c88cf31b92072400482e106ce0fa41ef869b074e11d470c8daf1c2212641824c038b06056c6f14bfd84660d525fac449089e1a4c5ccc85f17312fc62278be5889a384a12dc81f01ee0184665881f00c2382440f80f700c2304c07b84550e762f942c1806100ba354c6778ded174603540e483850d26096c23a8e0084b7017c0308d85018202fc1f483df0d360e9c7068da9092a177c12d4be580c2382a5ecc061199503de40f806100b603dc60d805b1093309402d844b184503de39d881f1092017402d858301ee05d25e5c3bb03212ed602f8cfa86b30d6460d40f7903e016c61280f700c2016c60d805b06b3111c60840f78bb2005c006801910be1a4c1ac839501ee2ed409f842304a60eec5e54bb5877a2f2a07bc73b103e212423a847b10be0e5434984c30b062ed407b8bcb818202fc5e1c38507bd03de06080b107760cac07b4bb580be016c81f40f780c2017c02e805b18062fc46048be5179630145da81c90a1201e424880cf07520e9c5ec8bfd05ca03da42fc01b001a198c33084289093016c614481f8bb2217c39d85d9103e1124229841700c221242bf8e0a909301840b18848903f1cec2ec881f0afe058c6f0806110eb11346ed481f903e058c0ae8d44903f018440f81631bb1207e2268e15103e13ec6fd481f9bf6035400d800d0852198423d869302c61c8c68f86d918ed1cee2ec873b103e217e02d8163181d207e81a806102c62f0a39dc81f0d921cec22688751902217a39dc05b0e76309243ac433106d207e364903510ca018443a881f0a4e414c70448759ace176443a8bf500c2058c5d94d678bb221d4030805b02c6302a43acbf5018602fc030873b1c0e21d427e4bf58d9240d44328d67103e149c2998bf49acf176403084fb0e7638226a8c63f06a11cee36490350e762192665ce0508ae38222ecc5d90e2d1cee29088368e2f018466045d98d92030c058805f00ba41342268449089e33246638cbd197632c46498ccb0afe1cec265847508f6330c61a849117aa00ac066885f0b92176466646d9833e1b42002c7170e2a1b64361800502891b262b690350d92180c2bb4d298b3616fa67dc05b050533b63329036992301e43994c81818602c42278e1317aa132a2ecc62f196a0b842ec8169195d176602881c91d2d17562ec86510ba931560158e96983b0184609cde5089e376a5e1c53309f62ece6e884491bb521266ea84491b991c8e05f8017001a06cc58483b9027d180e81a806100b621243018c0b08ae372c6eb8723196e13ec29947238c060184424805b1816115c6eb8dcb1bb2017466f84b3096e12d481a80bf021e00b40798bb30d5a1abc35a86bb0d9a1a9c5e18c71182605b4391819b023a13942994c1380ba018466f805b021e017c6b880b100a2))) (q (q (ReplayFast.packedGroup 6 0x31e211bc6f1046d0fd6000802d1dbe000c2268001005a0304030805f00ba014400c86ad0d5e1c6c35d8bb31ae633846f080f308ea11ec6ee8c790922100c230808d1032177415982ab1b390b4e0e7850d0289000e0308ddb00061c4c03082d31b8a122421c800300021c4c246806107e9123640f80d7017e018402f80511996320c23a8d851c020b8438186ad0d5e1aec1f88fc11c16073c7f1448982d2000a21cc0030e2601840b485d887f30c0c1f342d385a60fe2200cded08a638121fcc3f900c2030405f80b102d2332c34984010422130c1fb83bb178510061fc80c1017e1a4c1de8bc287eb332c23d85d885a701845d14003800601846a9400385a60c1438980030002035401687a5103d0c162b6860285a7000c2008713000201846ea805d00c233a40e480f301aa00b41828edf01ee1abc2b686cd023a1394282400388021c4c00080d5017e02c4030805f002e00340cd81a3033a000c6bf8c7d1a4e02740c882b307360b4c75c82c71aca369c751821505ca3b62169c017017e06441cd806100be35fc6df87610e061ab437e8fdf1f76369a001c06100ba33bc030805f1b0a00040cd82d30346018464180bf002e064c00184010e260004058800d013a0fd475c82c708a60184244843908f21d4c6b48da900f21f7a21cc45308711226030848d09121d4c23c85451bd51d4e0308e0087eb005c05f819100c21d841fa87c50ea6122470043f580c211e41fa86928f8b01dc03c83b31b491d86030801705c20b947ef8d948ea7072406a802d00a23a5a169c19d00c234aa001c4010e26000403080b100be017400687530006066c0ce87c508a61d846238d0d1a42027423c82cd05a634946898d0700f2122466987df85ca1cca3e2c06118fa1e1469347a5839203da001c7130002000c3a9856d01aa00b4030805d0ec23b7c35986a903e207240e38cd28ec301843c28c828ea71004001858b0aa21634000810f017e005c04181a30ea60ef40dd8e930a8a12023a9c5150a5a14c43a987590eea133c335851080071004389800101aa00b406080bf00c2212400187a50106068c3b088410c06349c1ca83851dbe1ab436f8ef302f91e96200884900061c4c00080d5005a030405f806100ba014476f86ad0d661b4c36f86a916d61e946748d270e5e06740be8ed11d511e9638980010c060e3c1c283990f4a1f14432832f1ff2035401680b1001a072407b819b033a02741dd8ec30fbd2dae20080030e26000406a80610ec2311c63e81c90c0607c2001c0610f0a000c6414b09818202fc1d483de90930004087872380ba016c0b640038002068c3c287610e2600b405f80171082180c391805f00c235fc0e480d5018202fc00c83bd07920f0c1548da705ca3c0400148418392035407b47618002018402e8cdf19d230e430187608f0b02fc0588017001a06d45e5809c8ec30304030805d0032068c3b083bd07920aa43c28cdb056e0ae466e827719ad100620081c9103f01740308cee88031c4c00080d5005a2104200881f0d26043c030805d0cc2217c5b08b95169a070c07981a3183210643b2481f80c211ec34986630cbe2e5422a8533173d1256759873488031004389800101aa00b40308edf0d5e1aec39a8c8288031a4406180b11082132c389800101aa00b403080c100be0174028800d003211ec23b84011dbe1ab435786d30de61b3424a82d320420aa45d985d904ee145440f8ce31aea36e46f48d9f01e61cb41708fe31d6a40bc08e481f805a018402f805d00a236146778e011b5203cc40f44958d22035403080c1016201440068019176a0c6c3179021055212544248e0d1e7a3802424c2e905ca36aa24ac06100be017466c8d7d1ade35746c3807905ce125439948418e26000406a802d10823abc37448418ada1c4c00080d5017e018400b81f1033621046238191075200043898841034601845a68692908306740cd8061017e005c23d8477080221040c98849172a1a4a424c47700c21154349864d173e15fc2a4484180c22dac34944018162066c006809d033a035401680bf00c2017c02e8051002e0b3416983bb032234946838d131a42343466984011d4603cc40c86ae8c0715cc301481f8802206239ac1a30e69206603b82190d411cee0198735819e022a370c03303420472367c6cf0dc11c8e1d481908e3b40ec2c546e783461b9a38bc05b00ba05ba38ac0cf18311c4e02d806118351b6632b85008d87108c7cb8500892f1a0c432415ba06a2192015c06100b6306c608844518450006000805b181e0004015805b02c62f2207bcebb1dbd000607b80010db21c5a000c00102b510e60308dec82b701845d940f7800201845d9802b000211240b18cbc800b01746734001800a00ac0b180f70e46125c002885f0056154406080bf0162017c028873508721b0c0e7850d209a331c658847508f6130c2c28cc3186a32bc349807902b6000464f8cb507523c6c1958faf1e5d1b0e02e8c9288731c8c07b805d0872143464944398e6a03dc391904d092e030c058805f00ba01446638cb1192611d423d84cb039e330c61a807908061b0c21c8ccd0c5e000465a46c3819a01e402f8cb10182014400c87130e2a1c7435d86c308c21cac17285dd05660aac65947358e46016c2268bc88d571aac25d472380c2330400286d982c600aa29bc28d1c49) (ReplayFast.packedGroup 6 0x8741344051853e0b5201dc2c70057011c04e40078cd21a12002c32f0c8d000e2e49026800301740018007000241242278cf28003001c001805d00b600042248bd280030fd40038003000200140039048800b01742268cf100ba05a40028cd500ba11ec01680d5092a30ea006c4cd09d9002e37a825c800f001c02f805b17f60fd40ad800702d2411c015815b0116000400183f5000e00ec00684b1090214c42b6885f0a2a016c39c84330a1e142c00580a100a201e403a8bdf0f0a1a4a028c0dd0392122c07980510d8a0da4816821b0c8d0286000800307ea056c003802b0076003406e81c901e60144050807901ee0f8c0f940a180b63082005c003000203cc0ad851507ea001c015803b001a022c298852d0e7210b406e81c90ada014405282e105d2028436e86ed0e5e07c412b800b022a044c1c7879c8143000c06e856d09161c8431484ba81170fd40ad800702d2411c000800307ea056c003802b0076003418288370a1e000c00083f502b6001c015803b001a14541829035092d0036006805b184500360b4808b0152003400d842909ca03cc02f805b0066028438a8be28143014405090468117022c0b4805b00a202ac0508bec8157017c02d8bfa814300cc03980f30392033c05087348117022c054c05b08f62efa045c16900b62fac5de808b180e217c06080bf0d263c6c21c408b8392016c60f849100f2017c5fb885f01e6014406d82e101ee1b141b3808b0ada07c40f9819d07c21a4c5848be0811740d421185328077056c0158475000e0fd40b4800101e6000c02f805b00a211e4168803b01162fdc5f581c90346033c39d80a18d7a1aec36b80a9028a02ac216814281170004019800702b60fd40b480d3208e072418286e68077001c08d402b800e056c1fa8169000203cc001805f00b60144045802b05a610bc82381c908ee00ec5f98c0117720b8406d81a30e761aec054403b88ee0724079805b00a20ffc01d845f0156028405486bb0e6a2efa22fc47700b62efc02f805b00a2050c5fd42c9874e0b22217c3f5018202fc21783e9090610e65e18691016200341dd9020815b072406d80ac885f001c02d8b410d250b4e168807900b611dc61042d180e6046e02d8bbe81531b5405486c08057001c01540f78dd21b9436b86bf015310c40a2408b800e056c1fa8003000200ac02d8b41011618bc615805f00c2175402d80f300be014413b8bfb18222fbc2e483ff0076085439e86f92051022e0b480c30162132c2bf80c1017e02c402d80171e361a4c19583c905a20eec0c88bb10eb21434614400782b60fd40b48003089203dc003808b08f6353a045c00702b60fd40b4805f1a6a001c0018001005a056c1fa80f3011605a40288c5b019a02a413b8d328117001c07b815b07ea05a400180010116033406b8c4e811705a407980c3016234ec38186ad0da60b4c045811b18b2188c2bf84ca81171c0c35786bb005a022c046411b8e060b8435a86a70612316c045c2b30e061abc35d802d0032022c15b81a119fe3ec469c400781ee000c224800102b60fd406180c10162014400c811b000e10bc2658623087211ec23b845f0c5e2e6c6f78dfd0d26124420185c905d2180416885dd0bbe0aac6d1445f88f636f221cc4490872035463d81a30da110e606a802d1d36030c23a885f00a203cc05f82d30e5e1cb481a8367085a10c4299814309ea32342b5854f08721a4a217c1c901aa00b4079856d0afe117c373842f05a6323222fc0d508f63a6c1698dfa823703dc00184490002046c0ad442f81aa3a6a08dc0d5005a1454079805f023610bc23a8c651b161cd460c849108061ae438d8bc108bd10be02f8d7a8237017c23d8d7a81ef000c000802d02b60fd40b480f7085e035408d848d1dbe1134224805f1aee03cc06180bf0d5a1b4c38d82d30e5a3634216843108f215ac6c4853508bd123624680d5089a112401680f300a237cc6b58edf042a1ab435786d308f21cb4707842d00f21a82246c051000e113413b8dc6800f072406a80f30e060b8435686b10da61bcc39684330862001a08dc44d091a321c226805f1b1e08bc06a802d0235123606a844d005a03cc02f8051091a363c0548d6a891b0354226805f18c6317c75186ad0da61bcc169872d190a10cc814869b1911046e76f81a3005a03cc02886ad0d5e1b4c366872f02360da41a740a980e602a2217c44d1aad02a610a80a91d4610b47de40a9842a01cc0668ea30d5a1b4c379869f028a10bc054825c81ef15b4224844d02d212346e38df3089a02c402f800d1b1e355c07b819b0346321c23c809d04ee383c1638d6b00f212443ef8dac81ef072406a802d01ed12361ca80d70ada1134016816900be363c6ab8ba70392002407b869306ce06745848d2e8913138c32e415b80061b24000805b021e01740ad816e84b7068c0ce8c4a82b7056c2c1800304b6113c1fa84890d121232244c003089e385a0adc00307ea12240ad848d8a1a12320adc0030912056c12d844f00021134087805d00b605bc0f1857a8913000c12d844f0d11096e000825b000614241fa810f0912078c2828f7907ca1fc2282c8370a5212361cc884c8913043c38b443987d22c221fac05b07ea303a0a1c03300e603cc0e48735019e1af435c86d70d461afc12b814287eb000c030844d07ea03345d98de108f6)) (q (ReplayFast.packedGroup 6 0xbcc44b850e945b043c763450f952e0f2428748db91b6269a44bc2f30182225a511c51b0a4a2bda4c8c32f06a5225e1e488970a1d030e258862c8037006c061498f83c60f924aac51f158923ae28b8b0491b73d0c4d04897852e026c1e48081095211cc00d84071d620ecc0df80ed0fbf07d4065470d83fa06fa2f2c5270d0d030e06184728adf1054239450f8d260e4e324869c85e7030417988970a1e1f7c54b82251cba0a2c22d856f1e86236c1c985e50bce17ec2c787a50e1a05ec47348db95c223ac5cc8a3e8fbf2a5c1128e5d0516116c2b78f43163217942f385fb0b1e1e9458b450f81820bcc28788db12aa0a2c3ef495595f60a2c4aa8a23148a134408b84ef0a3628b246dc0c105e6236c287495582f63d4a46dca3311b62b3c4a9c1171d8d225e54b82f50562009c23980c7097e3d5c05443938726179a287c0c105e615bc28747a58cf6176a2b7c56f0562032423986d1882a1b42350c2eb0d4115be11587a48a1f0a2c22d856f12aa3d0c2878953131e05ec44b495592aa264444d8b9982f63cfa57dc6750d3a2a5e17a84a90562009c23942f38e6a0bca535c521159525e628d852715292336292851b15f122c628d8527152d229e2928afa8ea71464587474f89da1cee20b85bc8e6b0eec381c6610d251bce2a985788da3101c2de42f392f203041dd82f30d2619241ec869d095211cc5cc8407098a025424245838a4a1a222bdcd510d090ebe8078a0285e70a2c22d83cd05e60ebc2bd88b10e063d0c73b88cc8af70ebc17983d50516116c368874e875f229c179c3cd0ea60f3422d828b07aa15ec1ec83bb0de612a434b84731732009400a8413082a101c04a813f075e160c24280ed0e76134417988f11fda22aa179c73505e629e239dca6b05e6236a379cd050d3a199c39d86f2973f1644002473b9ef61cea5ccc47300363efa2bdc9a70af615bc7f6894c92f303044bc4b6b89a21cba5b4c4d116a71644584c32f1d912976134828492f3197c33a869d095211cc209841512f128f628f852914f928e633a8f20941312a425f899b863618da4bcc675075f0ebc32e48a788b60a2c453495f83d615e2467c991133638844c448b1916229723acc4cf0eb122c67a18a5a914f3d0c41bc98f132e38844c248198cbe1a4a162c6490d25030606082c48f3b0bd480f8fbe8f33133c7b7470d9e86179451f85fb14790306040846908ca026c3cc8819079207040df854b09c2030416e821f00921e72060c0c101d607d438648198f32119423481870306026c1e48819106e0b7240cc081103120de06083190e19030600c80c10561206610f82450f391e660c48e3d0a951ae602482dc858b1ae4162854b0cae13843cc8819106e288c432c28b1df92066234881890bf19ac74148498a3a39fa40cc28b0102116c40c856e908310cc2e542c58d720b1441bc45b0a96194c1458b690d39207e20c8e62858b1ae43cc82c50a95206639687a50f3b0ac406080288a1b145c39742c58a1a195c329864d08ca11a43ce8e330d3a0b143e2815b044a10ec2eb47d1822e401a3cece5705161e743ef8e770fa11fc608b8433197d1f7e77e88b08fa33bf451c479d9dfa2822286c64d099a11943ce8e33059a1eb4145850d07ba3efc2628587090a14547cc47c5898618e23cece5712be262444d899b03d61e723d2c21f0b7d1e7628b8693059a15f42588e8b09d91e662a587858c9a0e823b0c51b1ec11d6608b8f6e8ea72b5c4678e7714b91d3e7a1874f0e06149439a8e2f114d1d3e4ff88ed0e7b045c807473b94f21ce673b88f08e6b1494397c11709dd1cb6213824f0b811cae32084ec802f119404080168e2f23cc08b8aea8e2b08342c54713845e0d52381cf430bce2b5447086f98c861bd22c1cb25165a1f3411785828deb045c1a846f3964a2ca44fa8af90b221a9a378c58f0bcd1ba608b83548dcf00043cc46e5848e170a370c5230a4a2ad236ec4191f951b5612385be8da319042f346cd872a0a1a364c0010e9d1b1600087fe8d8307ac25a857c834b07ac0d246bd896a18b235cc46501020ecc00bc69f002d1ad6294857c8d4f133c00246a185ee18ca179c11703d62d4a112c22505e60ac234fc0b501660ac401181908c07148c29285171531180608b84f28bb30c6c31c458386320b722bdc9971e86266a2bac297031a032a00bc2f51fbe076400b80ca8adf25e47a1897c8a8719141a845058a2a14142b785751a9a13ac65645058a0a37c42b88d488a1f179c32185930746254a286c9551c4a2532285c5230a4a25ca284c4cf0e6d14162758cc50ae232a20efc1df029512ee0688e1c822b12c408a449781ea1b8202bc057103110de21b85d8892b0bbc7ee408980660222246c3c71f4100ee072803a891700cc39a445f81ae3f8221cc3bf1f3910be17d8eac885b075478b4401819a1caa085c1db02150b2617a82c887ff04b43e843f585e638d21c9c6410a790da60c4854c860b06242a5865b07690ba603a80771ea50b4e25782f701950b46097850084b708342c44257840e162a10ec18901ed086e0718ed283e7196c1bc415b89520bdc2f686208287012409f411b84b6315c67e4115889a1002089c96b1506045c461410b8216150a07bc4d90a9503760ed8f9a81a7197472a80ab8b4e00a2054cf2707bd02961c98e7a814316a423585ee8117) (ReplayFast.packedGroup 6 0x1e744ad40d388b6034c3ce8f55132d034e26c854b02f22f24331808108b6069408784ff0a0214542128e2f01a61e7674e87358bf230aa069c7a912923a241a080d3133d1ae624e8f488cf3143c00d45e5a01e179471740d38cfe034a2f2c10f0a2a13fa1d7c4d9060b0134024850080370c14368801b0bca25f41828adf075e197c7fb86b9124608cc5e884730826105433c43af8036179468483d5075d19e6614865f068219e432e45e5860a1b4400d83051a12116c39485f90bc91ca65e88734874b0bfc60240c189a62b3200dc3050da20c1400d865f0cea28e42398413082a19741d2881880370c14060879d060a34241ea801b0e5222ac4738b3914062da458f48e78036342447388e98cd219ac58348e7919a1a1a46dcb2917ea27d2455cd09166a2c945f08b308e53269c4d18bf51299006e182801b09860304394489589a214162678af48037006c18286d080370f54684845b0036197c33a8ff70d3a17e42828e9d11ce045c2f0900f0b2a27e2282c6750d3a17e43408d0908b62f6200dc505060a2f441ea8d090036116c23984070e6a17e430988ab1d3a225447348ab877a3fdc32783d91f92131c7474895822e27c45f7473588e6101c00d808107ae0f6406584c70c6a03942424505879a0c14455845b17a21cd41828473080e005401280c107aa342400d808108b61a741eb83d90c92032c7fb84c711b604fc4a588950a0a23d2455c45b106d226e100858a911b1064276479d89861ca62c58bcf03ef006c04084731e720054071821b20421ca404e864f076a07dc3ce4861809a10a2415c5250f7708cc71540c18d72030418d87b48da31b445e884728f5b08cc7ff476d81c60272320c6490c9617421d7cae513ae2fd4574430588d211945e48c2b0c260c141d783d90c820f543b680810d8a257461c476d81021eec5f6464187b20c14615861308ca0204320882b17d9190661585f91a12116c2f2ce9d0f7a2b721d7c305185617e4684845b12fa1ef44bd43059856184c5f283d5179211942348081060a179432083af0eda22ac4638c0110c223c21d7c3d5111a045c5f883ae8c8334244b789890f5a268c28c864110c3021c61c83d90196131c44d46419d12269a2f2c8610cc21a4c61585f917ca0f54684845b0c82179404383a90a96195c2df85bd08ea226e13b86388bcb179444d87bd11dd226e33685e10b2a231446a85190d0d179645688a9114219a42f24641985617e41ea8d0908b6223408b900f0bc219042ca84ef13c2146c500488d822e19843498d37075214542a586571f2a16f2430cd09185617e422d85e10b1e16544c3896d0e76398a182cbe507aa0c144308903113622344748beb1155240e61585f917ca116c6848e9d11cf1ef44734861860a256422d83cd10c20f544818117120926e628a8d369207045c1ea89fa90c330ac2fc83d51a12218440c83a90a9613344818e9d14e641144dc490387aa045c74e8c0d1205218674e886098571a74329864916cf2d9c2a54861822e21845f7d00f13fd2566232808112b21eb41eb83d917db032c2638bec92b3342422d89590d0219d434e85f917b12fb6193863897b33a745f64959879a0f54684845b11b6130c2c3851507aa342422d88f49297125431a48f597b22fbc4d048db92b2236c47a48f98cd2252a46dc8f9133a26844d288db03d63e9c15a83e691f31a1434486690a4a266247ac8fb11f22fd447a42c387ce30ac1614c398b8616fc2138f669857068c1aa4c298e02275a613c95515a930860f583e6983f2fa43804c1d9cc6236260cc67f06f1305e11785be982b146c2938a8e801b105c00640ad81e602b25f2c3bd03122f925f7c59317de1782386c0930e192416374900f12091ba611986e89827130c2c54c0d822e0d541a886430bce302615a83e2980f3eac5824861822e27c443084c31ee127c608b88610a4a403c4f84c0583c60f9a601c4c30b0d30062938e2e97f70c9c7704bf98cea1a725fbc233069d2fd6338868497e7139c1a84bf1822e25e44304bef8bf218c2481d00f12052fb64cf89a10b2a19d434e85f90bc12fae11987008df7104c37d4be9845e34a25f2ce330a952f8e08788608d431a84155495d865e2f324acc96112b225745f0c5251d112f7e80789f697b338bc744894a97a7045c2a14bd1893a2f3e2548630979b08bc1a74bcb893a12a431a4bc989c2063c2a549fba01e27ea504c4b10c7123ae11785b88a87150c278483b91d62c9a411c11710c10c161dd80c1060a1ae61ec86b88e6b17e474e46b98776030435c83b50c9e0e8235cc6b90326009450484728d731cd435c4759861e1d6411f82d48ecb020c7a34759861e00a404c82d88d730eec40c84650182020422d83d907ae0e84324869d0bf22f2435c8e9d0f52208c3b2886d0eb220ea5e4c30f1f22032a5e2c07500e62db25e1c475093a13f426d84d908e52efe2908682977b12742654bb9816e11ca5d9c38505012ec60938028973311cc24e8484962f020427e84ff080e3bb22bac4070ae91f8e21287e295f714bc27f4af98a5a13f2567cf310b11005e3318e3b09b2152c2878016947f14a42908af89467147c7174897800238bc3dc480b8002203a3f5c0010fd51ae6000880a8aeb14bc27e450f8cc60e82179c18f05360eec26c85750052025421284850a0203bc35c40c18182)))) (q (q (q (ReplayFast.packedGroup 6 0xd8c4d08b27126e2cd42858b1b09a229d4438886d07aa27fc7e3832f166e1cdc46d8b328a1729d41de8189160a142c7d5436391ea40d459383bd12862c6c582833b1f563b3408781791cbe0d8a4a1c33b077a062472f8b05066a0d8a46dc60d1a1222663198ee70c611f5631d85b48b633ffc31482b518290cb65f8832d0b621f5444c83d50ec224a45f589dc91332fc419685b1179e1f5681a8b2d15fa26743ea83d513ed1f56267859315f516c61ea8976865b250c19685250b6238ac1198e2f0ec20f5448045b197e2250c19683d51471142e087898f03790cb64a18bf1206a0ef4196850b0b62145c587892f04663f2c27583548b6340d41de850b07aa1e743ea8bc10b2616c444c47d58f3a1344277810f0faa1c0457d8233125d1f564f38c4f0aa605e446d85788a1726344ca850b0aa615e47e68fab03c61ea60bc8bd8865b250c5f8903507aa0cb43d4903517e2250c19683d50b261f54119892f207a241a3ead03503120f5438087d90faa1c3432d8c170a9d0cb61ea894f131a269c33984cf0b26191c196870c92872fc481a8c5707aa250c62c8233123e28cc47f4c599c56147c38089cc8e1b06243864c57924a25fc11983d50e022762627c9e71d9a27ba4e8c4170b1e16da4bbc9d112ed312e04b81c293a324845f589d0982f06241de8469182e275a57dc32f1db922461198fa68a23154c288468b91221a2c57d4c2b882e16da57dc12f15f530a668081bc9843164c3234c178256025c0e04c158b26178a386cc15077a2b9435c83b500320bd41ec870c982b159c232854c981b129c2b54c0589521bec2394c01865e134c76e43918722021a5f9c4331c112fc619d8bef871e1232353c5950ce21a9a5f6c5fb17cb0c0c3144be1982e0af24a1c943146625d25ecc10f03792f4625885510aed2f3e3b0898297872fcc39b4bbf8aa214e25ccc5511a112da612685c296cf19b433489d49663005404b842712f92c5e4fb85231395296658b8a5896532ca44b9899d0a4625fa594cb23164b142c2948962964725a42938976962f14a45244adf93a2149c4e14add8942119423e4a3d80f6020405780bd1fe1180e56f8603147a2b7256fcb17182a2b7a58bcac315b614845404ae580fa007c35c4a398a4a28e256fcaad0a322bf256ecacd0a3a2a2a54ac52f1a6d29ce28f896494df129c2548bf8947327c434349fb8b2a17ec2f149f18cda19ac4a249d7868e0d2401449b580fa01ec0e049a38b4208b24cfc66d0cd626d24cbc4b51c4d25f65cc848292f7039c265495b819215aa4acc51d0af1253633f82650b36174a4a5c5150a0523a6266864511d125263358bbe8d17194c27a868a9247133427e4713821e1c4a482c5d70ba6240e256843a91eb19847fb48e99a021402473c1790a79238621187c2912314bc44842c386060b0a386c70d0195236e0f181bc919f0c0c610462b860618aa45bc59b0b8122663808a028da308cc3e645758a2a1a2210ec66b0d09006e21185bc802f006c7aa821d002e116c46786d1002e006c10e85751a120f5444c8b0f163e2cd459c8a0309a622ae3398b9e9133236c3de88e90d0d224609785028da30874368488b8a5e3e8a41bc10f0a5e3e223dec51f0a522a523d4c93b17d6280a347c31304fd005e10e801b002e15d65e88473082615d210ec01b0cc613645b3401780363d5400b41f78caa3c8200bc1f7043a267400b899508b638844c6421d802e07dc00d821d0cc63fdc1d086d108b634241ea868f11da24dc5938a75166627fc0f585950bce0f9c15a87008f3b27bc39acbeb12611ca633f85a70cb90bce02180e5013907de17980170036116c0fb86d10d1e20da35cc3b505ea0aaa179c01b043a005c35c801b002e0bcc3318ff707421b4445541f78cc60e840fb42f385e6005c35cc45b0d1f3a742fc872885e7005c00d86630742006c22d81f70da2342417986b90bf2178431d85950d1e2aba35cc69d0cce39dc531868685e7001c59141f78986162c35c81f6802f006c00b821d8cc634720d2c4171059034e087900e802f006c26c854b08ca11a400b80d3179202040d2880b05e5069621187c3043a116c3ce81a50e6a23ba3cec4230f861cd453b41a588461364280879d021e152c0bc845b034a1f0c59587358b2a1cd42f047598b4208f42df401781a6006c00b821d08461f0c26c84fd0a2a1d6474488b68eb30204232842309b21404087854b031a05e40d48083090a131c61586130fd6032a179c18d07760bcc3ac4017803613642118501021e13f428a80171aa21a1a00bc01b08461f0c26c8501021e13f428a821d0a9605e400b879d0f52069474488988f533a244cc479d8986162c0db8484802f006c26c854b08ca11a40c68bc901020eec00b86e70eb119e62d0823f0b7d034e3ce80d308b634246158b330bf21ef2069c6790036034c448801b043a13642a5845b0d9222ac3d48f43000e145414584fd082e10947e58b17045e222c1a382610b4e08b2455c8c30f5214542948bc30b0e2382448c89111561e7622d879c915729444558f5514dd22ae2948e891a1229ca448c45b0f3a3d5426c854b02f2224408784ff0a2a1a1c71786691a120f544fc4891835206941aa83511266190c15c85e68f531a1c71586691a12222a069c01b043a034c3d48d0911311ea65fa83d51121034e00d845b01a6) (ReplayFast.packedGroup 6 0x11ca6e2c5410ad5370e1328dc18c2a168c33d85d281bb153c06e85489b7f17e43134d39884613f2257c4af1a713466236836899ef14b42814cef809613f264ec5a319dd310e64e8cf71885040607e81010a9533e61be8f1e9957130c23e4c9d8346310a629c6650cb9314603b80751a312d9617b82b0968b127c2204b43968a2d940d18b42968b06840ce8b44988b31140d0819d18a5311662281a319f130c66288c3099372b243c84c33986632740cf8caa98a3329c0cf8c9a988731440ce8c4299ef068467b4dbd90e21e4411987b09b770f0c0df422984520aa26dcc1d907663cba032c3e100c936de1148e6880b3100c24880589b5b1a1c620c66d0daf19ac4df46a383b60642172c52d0b19015e03b80751881002e1728057001503ce36b86a309aa03ca6d5c46d0a9d369e2af854a9b4b035c70d80669b4718342e8440b871e092c3ac8e410b7e0d84205804b024200a26cfc13b1f6933fe3328cfe9b3b099433f85a30ba518265e586090bdd366e2638ebc86f70dec73e4d798b2635e42da4d99809a28826cac5c91bb536460e8807d01da3a52283c1d1032110d60e7850701e50ab62488403086905fe07a81c702fd08ae15682a9045617ba1f6c3ed0d25363e2ce85f09b1b3a1431a4d8b8c0e18ca6c4c6070be1360e02e805b1b051fde2d187f69b0f194c34c8f688007126410a80029b0b00044004d8383fe04bc0b64d8182f63b326bfc4491be535f61ca81749af708bc7d34d79982a08bc14582d49aef181c7b64d75863e18ca402c0011009338604d848299770f1c65d438b877e0e2a54bc5ed152d01461dd80508113033c044471987723382001c5c90e32000a6b8c1c901e535be229803100cd0c7601f8e78861b0c7418680ca9ad719d47774d69848e34a26b3c3c51f3d35966b38d650732280a6b3ce471406359610e89e29abb0f143494d4f8a2a16326a6c20b1a91352e29684fe9a9318447b14d4588ca152269cc2f11fb1325e1e983d10195096e296825a95af157c2c54a878b36325a466c8cd150e14a456b4d338be20fd42ed4d2f80f602042414d2780fa02042a74d25886e3092691c14706f1183e189860f0c6d2da62138b689a4319fc13289048843167c21085bc9a03340452f4d1f84be08b2282c50509d9346e1c2828899b319fc2eb4b1799b22c5a689c12f136934360e981ba9a0f04bc100852d0b1206ec08584fe9a03295428c8a6699ff0ce47db4cfd8c1633a431a4cfb8c1617c252bca570a36149c5254cf3899e2632678c42109b61402677c6050be133ae03e807f0769327e6cd8db5056e31d2510c0811441061e0c38c9e99d30bac17885f099cf0bac1544ce5809a16f2671c21f055d338619d835e99bf07647494ccd851a3d4a510c407005105160a28a130a4e28820a2c525199903ce07981449997332c47d4cd995be14a466c45058182141266ec0c10a0a2b4a66dc1830a9533664de89c30a4a272a66bc2ed0ba5077e0ef816c99a70cc47f24ccd8a522832665c957051a269a092c1250051331e19e833f00510d0e1a18cc69993247449a85231249331e1a28028998b38b4014812709fd330e0e181c103ea3a4a65fc09b090132ee0968364962f2c5c4ec4cb794b2295452f852314e1296652c85270a4a293a65ace25144932ce51b8e2513dd32c62938a0e8fbf0d2c32e40ff81fe040432e41fd83fa1f7a657c1bf02ba0702656cf5f019602444254c9f89c2152a5f8c29f0792026c12382da8f3b0f543ce4ae5931614844b8462b896218aa231c4811e72118c726479d95ca00641de901517e225e4564879d0a4e146c4df8beb12c91e763ce85210f5a25d23cec79d12c52b2656485270a362442564c91f0a42243a4bcc979150e14845644a579492148452b4a8d993e149c28d8a8c993f2b042908a7e95cb006464f83bd15ca32a6327869295cb0cb4654880b077a2b941ec83d718b132a6643832c993f26e400c4c878a2a321a649c103037932460c4854e991b24e411989a49913097c1bc4c8784021632642c5870b1a158c7af4c81880a10fa00cc9dd00310e2e1c58f5a98ff08042a8858a98fb164c61540198d12006263dc7d50d050d764bb835c803300643278ff698c7164c76e4c5f8abe3da2420c5fb10811e765f589bc8e1b24f411989a88583024c46b401998c600620c0c5930009006662f870d103200644928bc10832247200cc0c1065a0ef45728233003205e40c0853b0a7a154422d83d70582202c62c42c18b1606b42404019865a0ef457286b9076a39b41eb83d900320a2c7df8c590582158c041869d09521202386cc5f0e1a31ec1ea879c98f70cb463bc5311a6d318e3248ff698bf317c5f8881912fe2f0420c897290330ef440c40c189a2030262fc70d077a2fc440c89948b6317ec2d84c59898a12f40654af795ee14845534c578a2a38ba627c521122902ae2d280aa985719b400247298e5200a2491c4171245305e4c1852112d12f667168bcf883a1402592d03516492b5628f8525123d28e61198355069e043c3218c2b0a0128ce20b8502865b0cb44eec6631fed25de11d82490051142e22d853886c70e547ad432d865a23d4285836315aa1d8457b49558cd619b44ef450b86c623d4196850b07aa14944a1ce2f1ec2277a285c50b07aa274a285c9551c5d0d8e196903511ea2b8c1e688f5206a)) (q (ReplayFast.packedGroup 6 0x2e10c800a9e2f082478b4f279202412c4974215842a16d278fcec10cae36aa78dc41909e53c5e19183fa9e2714747054f0f89b211b406e85009d7b16747608ebb0f92087c02282cb1d793c1e33d85630c3a1a72780c191032e076c2a44ef3882210ea777c2f91e2930e60118027187210a2776c04b06ed3b8602383769dbb0e3438c4ed9815e02e41084e9184123a4271ac38f026a13fc32d84db09ba38d2394c33919fe1ca276ac3c1202938ae07e81929aa3104421f4d0d8bea11e416d45618ac2336a636c6491cad0abe01382a9055e0bdc0504b1388da1b1a578c3b302152bb61c78cba95830a7c1dd82da94c3136c69049db863e18e2305c60b1e1d26062128500924f0efc7a748d386720dfc0988360906b20cc3358aec906719ac58988d3130219b44ed86670cd22bc434e8565079e2984132837d106a20cc2b183db019601bc71548d3962619ac33689db0cce19a4578894d15de1a742b288351066158c1ed80cb07aa082c03783851aa2043c0b68177033214b456081170da2234c49383c903792c4e3358c6d0c1a2c4c6868aec99f30f141218cf8952f0b5c16e83bb152e12026ebc5270d1134362fc90050c3a187c3358d0d0aca20cc41a80cb0d1214546eb4d0d8aea161a636c66b0cd22bc2589c783162531ae04084a71fad31866868c6d18c20ad46354c0d83b630326fcce8b1bf2032a0d0c331046633341468f8d03420d4a769c6651ab93b462fd8626979b0cbc5e68f5c9d9f105c4754c93992605b2766c29f0be93b0623685f49d7b027405a80e71cca0aaa5eccbd90051365e2418d6181ce02726afc2fd1fb534366868d9705723582686c2bb056e357a317c1d91a190bc6178862f065512562fe86be86130b7c184406180c212540654ebb8b3a1702756c0ef1d590fa61f486929d6b17a4759c54b08e53abe34a865c9d5b0bc47604ea988220942751ce551f710c2615a83088a83129c2a04091879202440e14e9f8196352479084a10c69310e193863901d20a22245c31b091530be6218c2e9d37022c1444e9781aa07ba74aca5f1172045c4b04e8b8ac63c82741cbad174617245c14e79809604fa707ce0f05b539b62b685329cbb011c6f74e5b880e10a2723c1d91cb538fe08481909c6b25dc1b0444d889a11146084e2b9d0a0a1a4dac13b1369387608b857a9c372f346944e1982f633324dac3c71369385e09689b49b470dfc7bb4c3382c20a22616c28d10852086040807f0be91e2e3c5851b0a4a20e23c5c8170a3e20823b8c6570ca6368a0ddc07b00fa06ec3b8878b18590dee1bd87488237046c6194e15884634ba708c07b00fe3c4a707c00f003e0c6c1294e0b8aa615da6b8c3330c8d311e32b85f4982b0a3460a4c31863618ca5d9c02108751d263f287489743020403f9022973b16542fd828d0bc52e5e03d807f05b12e361e083b700392dd61ca83c303fe2d841fd4b73988e30c25b0c3cd062e00725a7c0bb017200741ef487b89f610a23f2c07f00fa0ee47c3478b8f1621ec14687e48dd7009c012834a8db7099418d8bb28db3090c65d46d388461b647ba46a3804a137c2aec54f0d461522295c4650aba152224cc07f01023c2211fc5a1047e3dd2245c3c504860b52183cb41060e2e9a200cecf080102b6226845301590d8e23385ee815b02b45d14307889a2e8a156c0d901ae2e3210ac643069d055606f830682a7081c2c440ad973601346f7402d805a01b40a98def0cc619842148407172609f40b2827502aa2e8c5d28b9116ee2e0c5b1807909220b840564153805a0d8c28a8153172609f40b2827504f605545cd8b9116ee2e0c5c08b63088e114417082151ae22e8c5d386db1c7e3a7c2c4825d0b8a3c2a0a9cb9b0cc613ac53e402d8cbe198c5a08b93070a054c01682ad173613ac5458435a02626f2156c45508ae2e5a016cb411726054c016806988aa2e6a016c4b1055a127c5a08b9302a60d8c01686610d22197c331866500d21acc3758b9b09d62a2c4b18a830a5615b43e686d1099608bc48780ef1da90ab65a08b9302a60d8c01682ad00d21ab4388866317362e8c275902b1512126431342ad8a2a10da0a9c363005a105c70582ad02a639147818b9d1c1e1ab422786d316c210d45d042ad88f6105c156844f1e062e745b98b4d0d5e1aec24542ad88f611d403486ad0d5e1c4435d8f03055a122c5ba42ad969a0ab45a74e0b974e115c7058e0f8cbe198c332860314fa259410081171179382e28a865f0cc616343014dff9502045c4604b9d80d23b7c22b844f019a2e745ca847b169900b60168b4096eb2dcc1568b749bf7198432f86651342045c4764d6f81b235ba24ac02108850d8e3488df1092a08341b14d858cbe198c3328a8b12e6226608b88ca892b12541c28b92892b14546f886131132361424a48998c9e1a4405d8ceb07bd184e0fc81e10b1112566fd84951c96226224acdf11bf614542c485870982032c24a86129bfb239408b8ada9bf714546f88df98992375a6f8c65f0cc6180a41dc6650cbe198c5948661199208cc41d8ae29bdf19843318ea09bd708bc75f4de9810212026f1c2fd0ba5377e18986138c2618ca6ecc4c30b1912be25786309baf082c2c64dd58b4617c26e9c5a31b9f18542f84dcd8bf230526e5c09105b935e617f8d789b93198c71d4dc7851a0af22a0c4130a82) (ReplayFast.packedGroup 6 0x20061058ad68fef18543fb47ff8abe1a721aec00106b91fae6848a168f73181c7be419188da3dac2a68e3909c20642391c55f0b111b9e507851b14191b3666d8ef4872f1e6450741258c2a341202fc41d09f9016e000813702490006000805b072e021c02d405d8b2a210202dc80b0d9a017c000805d00b60fcc6be46cd8a2a00041e7889680bf000402f805b0d991b262698fa88d8b0f0c75b44978c421a7221cc24b1eb902c66048e24800302c41c28000877f17ec4b74001816210e400087b9077e3a143f54439871e1b9a108c3c904210efe4ae8bb48423026c16e40b18162021c405800100ba016c0ba85151ec2200205fc13b078e140432d835e816302c4043880b000220041df8f608163021c405800101621ee421c8c57183502c624b841700be01740f98af9017e02c410844978fd6021c24b81e307ca1faa24bc80b00ba016c3918175092e1b1429684fb025e201469e81eb0d91125e28a8be28873043c09a900f0dcd08461688210877f0efc293852110250efe400851b0ffd0dee6548f72863b0e5433184e5077e10e4493892906f6092473e87450cb6195419f822f0a2a14b42978fbb12ee0c74481805d016202fc6c1880502da027479981e3112e203c436884d0afa15e42dc844508a6155c2a98bdd178e125c5dd4d7f8ace03da627c3951e2d045608a8c231afe38121bdc3bf026a0dea60dc05b00ba05ca494c1350872196c27f4917989e24a2226cab11fca245a114c5ef0bea0bdc1144115822a113460d4fbb8872196c5e74ad5882e16e2490cad51252146c4904cd58cc6180c5d44cc999aa33227dccdf71c1211147094fb794ae299c28c8a5e989301cc03c8c489f6b1a1c31e853b12be20d27d8ce2d0a01356e32e8d5389c2137c0144cff882633fa69acd5b1aa6172469a41d58b1a07542c34fad8b1203b42c34fa3828639e42e04fa18a363a22078c06f041603c27cfc4c90c693e7656c8b2f1622145c5754f6988662dca768c5ab053a17c26e7c3bb053e0b623a2c3c50e890b4e03f82d2876307641d88e3e9b7f39945e88f6a9b2b005c1904cd58a4e149448a41cf8396073c66a491f8a42149c48f4c1d9bce36546b9446f88de3d52474c0ef09951dd626186cb8c721204072802a859b195432c85d280571204015847c823b0f2446583c9059a23b408e88d108323072166c3c911b21b2c33782cc8d970f2408e88d111b2232c28c84cf0d9613b41e488cb023a234420c8f688d970f2408e88d11196236426783c5113a0eec459833111de3ea44768e63082e3f9c2de42cd9ad223ba08ec11d059a0c6c3e242cd87921b2c47688f3078a22741dd88b30662236416688ef0cde1dce7d487c10dcb105c47442cd8dca19ec1e486cb11da04743ba877907760f042c7859311e2185468285f10aca0b3417a8c5907be1214132871f0bb51b9608e83c90d9623b43ba87790d221b9425884c50b66105c6df867b1e0e34142bf856509fa032c32b865b05f21dae77985da8dcb047478383c90d9623b42d98417090a11f41668af90cae136426d8dcf08e51b2e21186e4892b34e432b8f7488b3147426985531cfd04761e483c111720f941e488e508b235a43b583c9078a22741dd88b311da23cc75f82351d8e0f241e088b9119612d40f681e709ca0eec1e488b3078a22743b98777078222e43168627060217e47618efd01ea0a2c08e8dd50d96125447848498bf21c3a3b5c3c90ef2236a22cc3c911de0eec1e2889d11b21164479876b078a0f247ce889c8ed70f2447288d910920f240878f8909b2140420b85150ed6108c476476b87921dd43bc882d11e211b47b58dab0aa2076c768876b09013b4616680950c1617ca424c84911c9116647788e51da2043c22c884991be134c2a988491195116647788e509b23e242808515082e232c25a84589f3b0eec768cec711653a1e25a8ed08ae313440bd8fcd09de15c47434f699ad223b279bc55112bd3a6e25184ca9a17116c5b2c6151e6d19e6123831b0b8618cc33c8f5d0c7211ec5b24ccf83a63bd25ebc07b05ad24fe41a8684913f24fc44f81171359091611c8245005100266878cf51a16333c0048bd69d2f11b4240451189a61442481c43b095610fc4818d049d23048c099802881db03b47b44bd5872a3a42351c4690d4520ce0e48e968db315b441942f181de0bc20ebc38f0db105fe0ce817e80af01cc02b419983ae066218ec05b063900d6068803491b72f5446d471f9c9e3c0c24046cf9d360a1a24bc71f0d9e125a606c54518190fae1f586929f2b151472641f38ca607ca7c8ceef1a113e36322839e9f0f15dc29c8f7989623dc622d847c9763108c21085bd0cae168428087e317613d3e20b8e629aeb35d47a789da9e43159c79049a782f2153a4b7c96f134e0e647b8896f1cf6269a7b8c96f0cea269a7b7c1071e1a13fa4c4c3c31f59098e13182650c4125be4c4866b0d0e14844b74f698946357a7b3cc13098607e41058d490d3a18d4324867d05de0f7c60984c30742005c6558481008e038c8104f63812a118a62ac429008e1202066c07300a6033462a4f5b8ad23d5e0ec854c9eab032c2b386190a9a15247978657079a0f547d985f69e33159c78c4105820a0d2a5b2c2dd05ae0eec5b24f4f89460f047ad80ed1abd12be257863890f7012c43d4f4986620d4a10cc2f904d1))) (q (q (ReplayFast.packedGroup 6 0x180a1cbca7f02f60e5a23fc5790aa23a246848a84872f2a2c7448fb517322a12071c2bf072e038c3b2860308fe2a945268a9b114e22fa23fc583155a232c2b8880508fe25ca2c1c4d11d12160c4154a979a12246c48c8ab70bf2305248dcd090d3a19f44e3482b91822aa4409cb991e211d963b280e319da204c54e8aa512ce244c4158a9a90270afc67683970eca038c4098b2919924034370c6e1154d204e48d8ced1026281e4b9900d1239204e2688bc1082e3a2450385831025281e676896912da2e647c3491b90962ad2473cbc1082e3e1a425c8091d12236c557476581c60e5c15f8765116a212c552896715361f4445f484b8c06212a45ac31b04221ed410f88b505630bd415848b580020f2471d831b172e1ed432586490c0e182414c86351b361a72425c4d1178213bc20b810f10960f2404d8ce10382116c473476585660d343b28aa5149a2a6c54b8525114f07ac2bc85511d12342454f47658c0611fe2688ced08fe29544658aad02f60dac5e084b1082e14f448d8f4688ff33b423f88b502f63f342a88d091d12294a23fc4d119da2f0420b8e8908fe12c43b28f1106d615446848aa88ecb23044628b990aed11fe67688a702f63c4429e855108b6342423f87651551229e462860d1b191b9e0bc828b1ea5038e1cb82bf0dce315c5038bbb01c62efc45340e389862be428a85870b1a118c071802b179602725dfc4c3190e134426184ed082e11f422d8c7f0a71281e62b866519da1a4c10d8515177e281a10dc4c31806163423180e3043600ac5e5c0151c992efe6768bbf02f62f2a62bc0012016130c303863518ae15942b18bfa99ff168c6994c578c0e162c34e867d1fa12efe26888cb09da105c7448cab118a116c5df8d089797134427684170a7a116c65546e7857e0e5c76986e703aa2be64258a07954a1b64343499b8986181c4cd41d58002402c2618515180607542c68563061e353431a484b90962dac34488ca909713444b988931e2215447448d0912d91b9e261809b197e0c6c5e58fe91e710e5e15f8a15143a281c1cb89090dce051450987bb10962542373ca15057e0e5c4848a1109a2130c3738af90f76254450884d11c5e13b474489ab082e285c23e8d0919fe3932373ca11057e181c3738f33177b38bc4d54397872e160c509484b99da22bc0f587eb8af2154474487ea872f130c7698951109622bc08b83969097026c100889b0aca212a453c967201a244a15fd035057d1b5e7278d32886b08cc10a42bf857e1b5c54583cf08691b5e15f8bbb114e1b5c7fa8973177a24741198d710786315a6b8c23318ae07fc7a487a98f523b0a62bc8051e912ef64b98aa51d860f040bc817b1196026c80c4bb58a6e2af236bc6d7057d2a8e1e789c08daf0f3c36b4047808e086a36bd0130dae35c2550c59318ad2a5e489896703ae22fa453ca1d176a19ac50742bf857e21ce54586850cd629f215fc8731a32229c54e8aa3154a29345508d7d105a259c20b8ed312260c0c1468e27057e3d0c258891b8106116c23f48a790e634645dd88a7157e2af47ff822f14aa246c4e58a97105a105c7428d7912e61eb448e8bbd09d60d425decd7912e61344277810f177a20146c1c2011f5d35e633e84d11cf9246e1998e251df23f94145817b123a232c08e82db81360b6a453c8a7123527266bc86289237295c34448a792361a143448783114d246e68c8873177627246be891b0cfa1344344851b1b71246e6be85f917ca189c258891b12de20b474e84171ee135f67b98827904e1a1248dc5f90c4e12c433e86650672301448d882d082e11f248dccf91235272680989c91afa20b44e38d830bf23dcc75b89409ee715ec27586889d6f134475b83c71a0a2284764c5511e213ade33286929b0720b420b8e9d1ef2189a5eecf6115212eee55a8bdd0d1121ce4398aa51776160c41a4bbb951a1a0a439c8731a32360c75b8bbb1576168c30a85f105163a141ce4bbb89a23b247998bbb0d122ca42bd868509d6209a5ddc6890a4a2aa41ff8bbb02f62302799c001014219f480b869d07b60f742a88c590a72116c78bcc5508f93b2630a876115253ade68c8d8309a23e9c1178007157e295454b8e851f5219bc54c4bbd845e3adc4b98233100a24747588ce1042203bc5de4eb78cfa39f2742c67d09a20cc44b98e7d8d3a33b42a88f1111952a5e2fc8be50c4e18a448e84b105fe084454b88cb010633e40bd8b6d12e536e634e89650aa233b478888bc9b0713446c18db91c4a0a2c8098dd3157536e64e38b650c2a116c29c85511a09360e26885911afa0ccc7644d7d939619a46b8c6830a3626fa68cca1d0dce1a225dacaf90d0521ce54e8873155e2d9422d84d1176a14e2439c873156932a62c88d7098af0ccc336864698370ccc4e54c0980023fec30383250c623e7c2608c9697c70c6c6c54bdd956a2f1e28d8a9097773f345dac55102492be628d8a0e9253180c3414927800e2a12439c669152221cc55a437b87760dea481cce901ca0caa44cc897076636aa44bc46d0d3617ca436cf6b1a32195c42643ab80023fdc24c859d0d260eac75e484d88da3b046dc854c87573b0421382a70756356a2f4c55f0cae19442a485e90ffd210644982331185204e3dd8914901f1974384c0010e11202e000855f19423eb43ff480591322a2a1aec12106b9) (ReplayFast.packedGroup 6 0x41a1487b800232b2439c00112ed212e00089d6903b00047ec480580023efa3ddc0011f910c3e000830e8f33000479d476180023d7a374c0011cd51b860008f648a7f0004772447f8002392a226c0011dcd09060008240819700040654029800200a21cbc0011c590e365fa838c863f199481c4019803240d44394019a06a006218ac33b071e359a189c98f0b150afe380900f01c708bc0878211074a3eba00cc0190c060c4c00c82bf0c06038c267876109de043c4028973071e1c6215fc0190c060afc189c68915310afe267801901c62eec3018761155a0afc6768972857f13b42778417021e14fc089c91d17d6080a00cc0e31776006415f83b902260ee41dd8761119625cc374891c857f1a4c33281130cca1d846c28973201e080e1ea89ca82272a646be8964803300045dd80e3077a3fdc326864f19d60f641eb8c590406145408980191136026c62f846284070004642411380023164100889b0ac6032c747809303861204235887a81c740d41cb80e30226080c15f89da8407044c54180e3072e0c7c10188bb15162924189847e840722d46768315121d044e07183970406044c7fa82bf063e1134465895312e511363dd8a8f12d237fc3cc420381c60e5c0898e391a4e0f0c3498203116a3fd415f831f0c0614cc22686e1157a25cc48e828d04662e1c6718b7e8dc33a244258a1911b62a4a226c96b06621132089c0e3072e1b842378313063e180c089881d14aa2a645568abd1196133c1b584ed09de12c420b8d85100a11f4349897308b60f147a1828d1239207640e8e8910963d8452588bd1e6e266a425c807071920761598ed3103a1eee50c88bd0fa22592237c0010c0e3fec2368b1308de28447ad8299061e39c47aa411381c60e5c37083130c062ad45288aa711862a4408984cf06d613b42778e2f0962105c08789c5090a18e475c8da2862700042af8ca10986304c10581f91a9218d418980a88dc3038c18f8397116a33b448d86e1140e180c42587bb143319ac7bd47bb92221eec4b2484b9ec22a3a370cab50dc2212a508c60708da2c4c17a822a92370004676855f1942246c7b3447f950207ac301847e93b72a04545885f14f926f65ee8ab4840700041e186071ff61a4c324864b1e421a742f78c970a8a0ca41018dbb08ee18d24cdce891c5e2a5a237c001019202dc063846e82272ad454881130f3120ae4158aa6922b245442f89109237181c3ff85e90ca619f46c48fb31b4d14c633a8530903b26f454788c10d9b045c74045318a62202a2c1cf2f0a990e5e81a831f01c60e5c48d8a8b0b061b342a8855f155a180c54c8579099e078c27784ed082e15dc2588e65157a207448e83cf18363f9240ec10f1cae3ebc6c246cd879e272c1998a8b0d9a395c48e8a99099e19cc7d48abb1fca049455e46cd8c9a19247b585490d3a276c55e4583957e2a2c52a8583155a1b342a88603153215e42bb895f1f5639840f184b11196043c20b84851cca3ebc0418abd185a2472366caad0d9a20744e5453f9f5e14fc758481d8cfa1a742fc881d12e63b4c48e83f903d60ffc465481d9dfa3b0c14581791e3e15344cd8abc8d9b0ccc77c8e2502f20a2c2a58f1f153213346318abc8b072954545858311962844333863f10160e7c366851510391b3608b89731da606741fc891c8b0700042af88110b06272c366891d176a157c23685e90a9a3ecc76046cd8abe38ec71e86490d9928460008a55102228444e5867d0ffe0bf41ee8c59131e2b5a508c3331df238940bc828b1b4e3c7c2668c211579276e2fc899a937b245476989689237246c30186889237038c48d80e30d12145428d880b0cfa404c4df499b88b63a7248dd013137a19f42ba880a90af2a9c55a882b90be2a422c1c3db07ba316444d439797762a0a18fd0351a310afe2af820d18250756000900b0986159418786350c0e3d8c6a440e3a06a038c0ea82bf141a2a0c4878ff5062b40344b142bf81c60afc18a86030a2a130c765431581c60e5c18a80e303aa0c7c7fa882b057e038c0ea831f062a3fd42688583123638bc42b491b910e403444948c78cb20cf4453ce691b11215e4538f110c0e1544744891a90572ad448e8973100a08cc7a4458382263faa18ac0e3062a0e5e5528e2f15450c5615f80e303aa0c7c6768315140e2ad21c6c8db15510c5626883151782105c7448e2f071a3e1c2a88d09079e271a1c6c3cf13850c568058314863f28741e78bbc862b00041e186930c92130c74582570aca0c5434d863483ab038c15f88b51336160c0ea8a7f141a2a0c54588bb10ae229a0eac2bf01c6160c45a831f072e0754552838d15363a2454f860d1a122f4431a438d8986276a0eac1d511960e345b5897283ab0754268899b1da620ac268899b114f0f3c463482b879e229a0eac82b03aa1b824cdc00120220c7c3038635098e12fc64b438d871a1faa463cf110aa23a2468489c715422ada453c8c7112631f4450482b956a230c3f5838d104625aa3f5c001202235d21cbc2bf01c6284450e839703aa05121cbca1d09a20e5c50988b5115e1fac27781e3022e410c1c68950872f287450a899b1fea28644a88593079e30ac4d540e3857e038c53f8a0d15062a2c1cb890f201a258c67688bb124e1d960bd8d090aa23e3429d4397857e038c5068a49116a22ec1cb858383aa)) (q (ReplayFast.packedGroup 6 0x3be44a0900d11f9201e18c87ed06fe044c00c88071012221c5f58892901300643cd8112900f1e6c45047ed8a5e044a3b2c37f02261b6c18c87650032201c80687ed12cd201e3318e5712261fb62af825a8ecb044c1e7837f17a21b6c18c80190cc604ec0898e570eca1fb4403880902f60ccc8018bf712dd202644988410e01201e0898c0902751fb64a088a1137e08cc26988131f4e271a3b2c8f7110e244447e84d310262d4c48c46db822620d400c86630226395c1bf83cf121225445f589aa86ff28540898019063225ac1bf8aa71012230c36d8a9d09b20f3c2f289c48db73604548452f9daa00621bfc113027600643318e57041a096c29685630b1a13243f14319906a044a0d0c17b0a79044e18c81a1156a00641bf89730a1e044a1bfcad50633068455a801906fe14bc4b98a1d1842372418c452f86fe0684676831886ff00640d0852d179621dc4658aa506fe28744b9838d86623fca1bfc1a1003214b44088b6a83ab184c0ea41a183420f5460d41d587ae2a820d0c13b03421fb400388db14a506861bf81a1003207541c6852f137a3afc1198914871b07541bf81a1003204ec5e5852d10ee0e34003852f10563afc11989130eca2462297c00712a2242450b8beb147229844d5438d9126221c45788411d7d07561bf81a1003204ec0ea852f071a001c40389bd1d7e08bc36d8aa910be2a4a403ce77142514be6e487cd045e404c00388a10db623120eac1a1003214b443b813b1b92001c403852f03aa043c763882b92ce1d944b641d5803214b443b813b1a96194c74583e503c607542c4452f8a5e285a403c8c50a5f1834618437f834225ac1bf8019179620aa1bfc8c310562854198813b003214b454888770cd62a740bd876509a63d4c55786470516163c2ca8d89156106860d0837f149e217c525437f911606842978019026a270c1bf8e770cfa006440388bc938704ec1c6ce77100e0e344e148bd86723ddc117824904760e5c00089d118a5222e0d088bd0032198c81b452f9056068600c81a10fda0c762968b6a8437086c34941a18276006429683e503c6376209dc0190a5e222c00c852f063a292409d8c03119625cc1e789cb185a0edc1e08a1d123a2fd40d08fa7157a2aec36bc6150b462d9433d86d6985b204462783cd13b6287477c817902f635fc5524c03980614ba615c4171297043c4a54c03879e306a41ac019063b04d418e452f8a5e34dc6018a49106a00641ea86631836272c4b98beb0742247260dcc410d09300e41a8ad59cea006241ac52f1a6e20d452a821d149520d62978d3710692b3e56a850291d704d427f85030cb6105c4758360951f0e5c27f4835827614bc41a83190a5e04ec41a88bd0d0a19ac73b8a8e917b230442f88bc906b006443b813b159e15b441a8a1d10222a64552817b09a63c4477c8551139619f45dacbb50d3920d6342863f0cd620d47f98a0e959f232c10e88bc94932ad410e8a9090ef13647c48da70abe2b3a297c52f010e21dc09d8575063114be1c2852e940f13646d3452f803214bc09d88770a2a36b418cca55155a39dc465430b86160c64065487b83a602a243bc52d0031215e7c484ff09ba330a09dc13b10131e6c00c47e3879e2d3c4ed479b878640523bfc2610f491a2e2b1856507a221ea09dc01913ba00643458019027620444048d13136a1e6c1e4877e827704ec3f18bd10032215c097887709b213745248a07143a0cc41a78c2d17e929265e8801909b204bc26e8689185a292243bc12f10ee140428a84170d12300c5fa85b898070f247d7809b1c8a32bc6068cbe97f711b45b24a0792e626f64b289691ec11f8e09d8bd100321f8c42b89bd025e21dc7c484dd185a281c524c9690da2245c28f891092d329cc4b449bd8276215c3f18019025e21dc7c48a4890af2f4442b47e38276006428a812f137a1f8c26c8a4989ba30b43448c0312e51f8e524867d0a2a006409789bd0fc62f3c1a18bfa98072fd410a4a49803204bc6158653149218ba0fac17702e607d40a54a49803230ac6018097072e136c32b86531491300e00c813b183630ac26e84d9025e300c616c3c90136330a615c13b003221dc28a8c1b185604bc7d78c2d1fa20842616cecf0a0130ae60d8689140f281c50e4c2197ea3afa601cc0317ea001c55c8a531f8e24625facbf512e5300e6018ebf0f9a287216dc3c905b5306e55a9013138918be3178ef494930984482413b80322fbc19e833f02762bb41248a48980725cc003896c94c3195c530476b8cae196c3b5477f8da21dfa5fdc6630a02197459fc417167d2fd6119891c97bb2a8c3b080cb01ce070a5ecc0c70c412f4600c8bcb9a0e04bc29682010a062efe23d858c94330c8c50c400180023ec2169c00105a52ef60008d5a977700046a94bb580023eb2122c00104892ec60008e9081db0004076498980022622257c001095d2e660008bb0972f00045fd4b6b800238d257cc00118d52ade0008c389547000480d40ab800202aa394c0010e512a860008df88c1700043054a9780023aaa542c0011d452a060008d9894fb00047564a518002357a524c00117b128860008e9e8f5700043d54a1980023b8a186c0010619276e0008c9693af00046c8440b8002102a4cdc0011a9107f600081fc92ef0004510491b80023312487c001198d22ee0008c588687) (ReplayFast.packedGroup 6 0xa344924aa191da1d4e52089ff1ffa2c6a395cabd0ea62ba233bc4190e5616ca052c677014929965cb8638824f38542118126847f1b4c70a842319e225f40228001047e027405b80e708e6399a52dca5b0a362992531c67d0ffd277e0978d8290030f7478383db11762004065428f851e0e724d3ca63134e404c6b249a7934e404c342866b139a375c62049a794c614b447e89a6836f06dc04e84c50b19269e80989450d0a1a244d3866b1882214c4e6494594c614b44a2813513bd25168098a630a5a1a1433589450af6043c4ef4a6b84963e2c4ba4a63a026387c3444a618c1e1a12517c52d11f9090670a81350481277e4ef8502849f1b4c211823f049e0002514c07f00f6383c16c4a1f9c220c3c6e580ca92eb0e3c7bf496392c6149c2908974941b28342908a1e81eb2b2c2908a88801703d400549ab89a62c222f2c9ab0bc927965cb863493c702bc05d832a90ef385411f88771a7126d62af8d049247164c2d989230c8d24b62118f848483108c48480f904821402176c2ed04d124ae21185c2922f10cc6d449099eea385448486d291d7183c34148d3994229821aec33b06b91f8e1e687e28d7b007c35e44158cae1052435c4c309091e0e2cf88d28e9301d462440f989b62f3a079c0f901e51af60098ab6882b105475a453f9c2a2e621d8c66f00b90e2e6e88ddb088a37820c9ced3032506ee32d83b11b4d064e54381930cfe09941d781ba832706ec0c98749064a14fc1c54193871e1af43f2833b06ba2fbc0c946bd8baa06ea31bc65b09ba136c43983608a7f183468483d10a7e18da0ddc917079e1af448b81bb0f0621ac34189f9003225e44298a6a83770f540dd8ad90d0618fc335892d145e3f9458641bb87aa0ffc09a89e31db206ea435c38f063a14b4475886a923f22ec2c549178d7a2794342476b829e09fa35ec67b136a099435e8f070ed60ce41be83cf07aa0de448b892b045e1a0c6d1863d0cd6043c0a8814d029e13bc2c6858904fe205c2264917803214842938a57123e25e45628303105a1144316476b84ca199409a831d1a9601ec040876b0bf2401424046bd936a0ce433d837d04ca0f541e783790032245c514837d12561a0c117863d0cd6368c087814f09de09fc56182ff0d7928a600c89b506fa0f541e78917026a3ddc117892a93c70df409a8f7704761d941cb8728925731ec341863f0cd628a44958fe51601245e3408a630c0614842948a3f122e04d4513828d1eee08bc15e49b58cf619944f187e507720cec1ec838f06ba2fbc7298027002a169472f865d177a38c220ec65b179e2a8205fc9b500b6107405f4365825221cc1b24aa1867a04a44c0890e8f770f641eb87ba8327009c01280150b4a0ee419d8e531cbe1f94332867b177a0f640c94a9d8abe333c56b49df882e277a4f1c6850c7e19ac336890113c63f944d749df8d0a18ec335866d0b66277a529c26114a52a461e1839503fe324a541c67b1bc529862af8f071a0a187c551435d871e0ee41ae871894a70a6c1164a4b8cf6202a292cadf0a4a292a527cb251645292e28f89cc94930f0418b86da94471284251869c93f32b8428d8b0293cb19ac33689e481f705dc07d8174821b195c32c81dd021927ce336866913f106360c681e10a9927860c6854e93ab288c61348f98cda23e2307c66913c1049e32b81270f550d7e4f9852513a904de1928289050e0be4045405b826e092411d805a826f0f1c7928365026e243a02dc3c700b6243c1af45d59a120784306867b1f220f7c2e985d50c1e16941284a398416032a50bc65701b92786335866d13c1102e12585bf0cb2102a50ac679003127f6340860292c7258c28d896493a7377c134424189ba09024e8c24b15d9271623d850102c613f24e1ccdf0306157c77a49bd983e25924d5c5210a4e2b124d3c9c50a4e274a4c5ce2f13f9256e062895a93130f24381496d8cfa099420288b692d707f40e146f781361bda202c59b2062101448249699e8a23f24a8c1791999250626e891492332eec2a449158eb20934014491182ba161a484c59f0b4204a20a4c14903f205b2093c1270a0123f62118f971a7123de01487ab11a7107c2de46c38842108c36185bd0b422ec2462c4a70055230e26384bf01951f165cb87c4917b04bc100852d1796140c2c683bd08f6070a457c22b0be522862968eca8f7b1ef455548938cc6136432e488b87b6032a09ec44d0c6104a609e8128910f21dc27f84fd083a2ec243bc4db072e2ec421285029083169c32b85a5176213fa41ac47d1dc21202409ccef09fd2036132867f075f183468485d30baa1694782419789b20eba07ec0fd032d20267b0898a900f082c5284129825200a2394c67f04ca0e141a286650eca1ca21a2c3451a450ebe33183af04451fb60558bbc8ecb092446946db872a20322f2cbc7150506fe1e4809b037d14be09a877c86ff026c42b4329840e40244c48152827708040de819902e1006681a8018822715ac77a401982260f3400c8ab5022604ec50e87ed123a20241948abd051a37347be4329919628741e7846f13963ff45524319865239c200cc113079a044c1e786db0eca0dfc08980190a5e0c6440388130bc920ae22d89a690272fac33689690d05201e4e0894111fa136451c45e591ee244c26c85e48db7044c1e786db06fe0c643f6880702f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51e72a8488817702ec0a381930c0a2e8446d414781760e3c384814717ea145409a8497003214842948838828f02ec3848bf5028d1d6e805867d07ba3a2c3e244978c6e13fa0a3c709026a03e424b8147071e3ddc11d85ad178e1d946cf83391fea199433e801900021974449807d00f602f476c84f511ae046c25887630eb63c4c3af47098176051c34087090a2a180c6ec820104161d9404e8c028ed3402c261867d07b60f74745837708fa032c37d820b15ae11ca384c49700321a0c744866b160e2b1c4298afe8c2f12a42c14285829e0a122fbc021085234ba157c709055e00a2260c9110b15125e05d814702e719f40a6c6071ff61a74318844d1b15051e05d89a70c0e0e3c0a38e73026a231c24b8360828f02ec4d3838f0d0219942608e5319760534475814700260cf41b086030c2e05ca0a3c38f0176269c0a384c18176269c303838f049218c42e687191112048426084c915620f6440245cd8c0e125e318823b14220de630384c3097e39a46c486511dee1a720dbc4c30a6505ce0db886a828f394c303814706c204c40908ab119ce362a0a6ce530c0e05340098023067a2ac41b083f502c20a120a6ce530c0e051c1b0813102c2048455883f50d1e0aa20a3c659114d02ee1c7866513160ce40a38a8513160e3c0a38d9f0d12145419c87651ce604d41b0822f0476140c27f840909ba18dc72889770176145427f865700fe17d43108f890ca6133434e8551029a1f843b48f1110a9053628a8ace828f262c0a38dc3032503d645880f4828f262c1ea838f13161a2428a867d028e0ce40b986650b9a053400f80210b5a12220a6c5cd13160e3c19c83db0cfa05cc34485151fea17dc11d825f1eee0de43b5814d03ba0cac07780b70b1a15ac24b45f7931619f43328339071e1a2428a81470eca00a42088e5507b60f744fe8bb50ac6032c00c806f06b1051e19c8121028e0d822e6c98b07fe1d9433e81730d120ce41c786810cca2b544ea88690d46173411d85ad177917363b283ff0d463fd433e83391d323ddc090802904be1dac11683db167e0bca0b9c17307aa262a0b9cff5071e262c34487650d0231042e6823b02e60484117867d067219942fb80211052138c32e858f0b6a20947d0883e8bef19f428a80290e121bec73485f70bf21a6c5da8a5915b22f944904173845e19f428a83390cca051c622807f01022ac42fa85f90b1e16d452d89f917ca1e220a3c147068a09bc0b945cd8eca0ce47fa86651eee048433e85cd188f1c24622865d004e39222e6c07f010202bc05d8ab10bea0cac2fc858f0ed6095441486690b9920a6414851b10891dae3b58378988b1c2401486fb05ed31063b283ff0bd2180a5e8c0ef1d2d2a1633f81930b46197409a87510c6d000631b800118a639bc5e848939a06224c7c28e6f150926b619c8361049208ec6cf8665135a30e651e8c2681bb19f46cf83391a06136423680dd112e0d82616c17b1a55309e33e839700022a1477483dd03293096335866915fd308e2c885cc9843358423e45e98bd22b561ee855f14c60f6c7a08582912f08ec3b2866517763dac6db88968bd319f419c866507ba157c5318ca10bd2160c5de815b0476347a4c5c31f131526b618e813500fe02046238d4a93173fd44d3840d14c124ce0dd872310160d842aec6531e62369a206c67b0c2a168c2ae43f79fea19ec30a85a317420fdc02d85db004e10347348ad48343273c4d681a1114515762e983f79dde04921b2cef9184238921afc6690cda0d7a094c4d908e2340c7fa867b0b46224c19e833f02520d942ae887307ed21362af85e91099222644483d90fca0f5c30388c30c61222619d8bef111117462d4867b0c2a10442e84889871e308c7398e53045e222463d8525a0261492444c9d513160f941f18303126607ac4444c23871e3fd47398a59133e1a0a610c28b02f23c7a35cc6b91c5603141558c1098372ba44928a250a6e2762608c1d9076930265f289069807130c2428e5b00552ffe28c88d094bb19941b0865b0caa196419e833f055e2084114802908ce01b452e8b9704fe388c67d826897eb402c18e4bc79a5e2f1a5f3c24b0b7e19641b042ed85da0d825e8c665150a0d825e7cce90655185e30b8376978f18dc2804baf83be162a5ccca41051a24da30bc4290ca20aba179c2f3065603bc24243f79c9e33fc30b850112ee010414483f715da052c0b64b7388ba2eec2a54b0197ce2c0469e4aa795d22a9c51244e989e613a42764b6b8b520abe1578ade88a33ee42288df3089637b2228c451088e3812592c89509e12c8e1248df485db0cf414482ed05090bde2fa82f70bdd2c363c8828d0fd10d96681847106c92c0e0628aed0d9d2c062248d3e88e30094238855c95db0314059832a94bb03141548c9d14b92b8644a84ee90d31e2c41888690a2e214256fc46b0be92b562d485f686b30d646924ac596e62ebc2248c45186a2b140cf8c98958b32942248ca688af2b1422b845508a2308a22bcc1108ae37ca565c02508512b166fb8e1308a6309255bce4f1faa3db255ac4fd1c2a0e5a17bc2f705512ac62f885f301021c22557c04b085125e66d98db108922ffa395c9790e552aae33287e506762ef2474c49f11d12aa62fd85ca886f10447288ef286b310dc1ac45df9c1a38042ef8da890eb303c43a8de0954f) (ReplayFast.packedGroup 6 0x1994157818b000206842998377003235442288d6112fa1bec24141a1867219943b4400197ce19f419c804b1fea199400c8d510eb6000403d88510ef221e476c8f688317181c0d0403b85e6043c025800d0482284401d818b0c060bb460d80191e361f12179c04b0076062c006824114220e3c5f38c1b0f8a1a8c299860300320bcc20c822f0492338c2148da109d22a9a179cff506c2196c32a833d1a4e3c8410c890f00da05dc13f868f103a333a120c241021e00ec025818b114d0bb65a7840a8483062c01d800d071e012c5f385cd03ef306c02588951542180c4468018831700341c78665048204d407c8bc703ee2844681841d06c208ec4398893031611d434c83208317340c31886110d2a03dc0c58a6483ef0e3c0068135178e105c120803b03ee2d3c025841d06c208bc2db8605148107de52e8607047606861bc8630807700341c786650986402c349831d081600ec2af81bb15ae13041b0820b04923b6c601403ba016102c18e86650d26130c01d84c106ae15942b18b970c6a181c34a8c05106900ee2618ff50b9a00ec655886b007a051c01280150eda2eba0a3ce4d08e6304c064861110f500ee805840b063a199434984c3007600942038481007a011c5d7403b885231541248e4d08e607dc1b0400d8cca35740d08765071e012c0a386a30bd200340878135007624cc44440dd90a220c44348e80807704d409087650cfa0ce47fa8665049628f43d585c100763a6424b400d83421d940a385e90d4619f419c838f009625d406e82ed1a4e20c4434800d1a5d0bb67bb823b067225d43b28665177a21cc44b8e6e81bb3ddc11d867d0672199406e8892828f068419c867d0096199417680fd024204d40a382f3045e0d92179c04b05da04d40d0867d0242051c0878765071e0ce4332883905e6181448889210f022154570857110d23e7449a8c470b610bce09a833907b619f433283dd1dda3fd469782f311760a2401e8484828f012c3b283391fea199412581470b3a1eac43f879110f21ff45f68882828f051c2e04839821e1fa44858a251462291c50e8c470a322422176c04b071e068419c867d0cca3ddc4ba822f055e0bb41b2c365107124464778b0b163a3604595460591da2c6c5828d81164d0d961b28fa716162b9c297c81f00310d964768b3316362c140bd80191aa22442176c38f1eee08ec19c89750eca012c33289ad184e21fc3c888790fd221c444185fb18290686176822f0c0a012c0d08ff50a5e0d9453a8fa714ed0d9641c836512b23e9c59d49599f4e23bc49c88cf16550d964ff83650f8920e65218fa7148114be176822f0c0a012c0d0852f109a20e460d85b70e83106400c42ed85da043c1c784f10c0a012c7fa8741124225645338a711f56297a4acc75312b2262c5888fab165d262e4c581eb1f560fe4497498b965624d44fb8bed06ca2cb24acc9d906ca306a499c0190a66180c21f86771c122b9c2198acc8e83043c1c784f10d46012c7fa89330abe213428a816102ba162c3a08b03097a13347cd8eb30b05229e3a988a71243234446c8fab11c9229e3c088550ae205ec77c89f690ab2bd47d58b148f032b345698d8115b51d4e5128a311f5628ea302c04b0c0a068442a80190f021d4c3e08419144a27647fe8ad285db0e3c1b0833d04323fd4176828100de3ca2302c1a1071e04d400c84f1045e08ec124860500963fd45e38a3d082e0e5c2dc84ff14ea23b459b8b270a2a1b02302cb4f063913c609a83610cb610746a58a3c83430e3c025824b048218140878131024206847ae84f10c0628f43d588a70b8113c609081311266157c650815d0f56162c2e084751eae160a0d0c2411fea092c0258605026204840d085c11a5e1eaa0d0c10f082e06845928c1a8343105c4ac8921021e06845338a5f14aa3edc74041a197ca17e47b68d8f08b60a2c65980c109e232d40d0495996222bac7318abe924324744928e63125d18164ba8a6b067a0cfc20f84270c0924462198d2a8b6316c459649099d022c2c5188b9d161d235e74c82f50175231e43a801891632b3457384331515000619c8f770476092c1248000914f105c2798ae915ce2a9c4fd8aea8177181c05d4889960a2b8c7d58b2690ab290c4778b1d1ffa280241ccb35166e2ccc4fd882997322cd23e2c7c513fd2096254869c8fc307ac2a989588f8b2cd45208537126d1e265858ae70a2e2caa2e6c745118e17341b0478191b2234440f88ec8ec717d42f7861b1fa51d7e1258a170b7d177e21985de822702cc05b81128e8313bc60d437d8abe061c32d865506f916de2db8fcb0b222ce2384c581199d18165a780288adf15941ef4489927620b449b44398c0e18d423b85ee86fb270c6d342af83b20652025ced30095064e2b48cda81773c5434e404b8176012c21c8192809702ec0258e40808725f40218d61013a11f405b856e8097122415780bb04960df472983391d3224247bb8f251fea012c3028c43081602748058ed900fa1a043c585331a6235b46d78c8b1ab20ae43a046058176092c244837d1eee1a041578e5306723a64090841f0096105c1ed8909021e3c947fa8665092e1eac03d80af065631843c08c9b09e5125e33e865d09c62b5451e8d1f00510abe21c80ba8077012c32e80ff055e097c3b5822d09c62f3c01d8bd0891302ec1258f5d134d)) (q (ReplayFast.packedGroup 6 0x90c1a24401814217c4153802887ff04ac62543fb88da32421fbc46d030615321e3c3170485054e103900902a61c8c1e6868a84870f0c1ca8242878b1ea476343b987a60f444ed8a210ca218221d5c8d71b110d8e09a83628723045c1a9434580020d121bacc650b92320a1b0c5af00310d1680983610da2269c1c883ab0f9a08bc14f8e1d06e90a7e1dd829f1582026404a834500f6212c60887bb026a119c2f943758da20dd447f43ab934e22143fb800711510e461dc83610756269c1ba857b022e227c4e7817b0d0a3d4c1c88b668773269c2368b6514c10eae2bd88270d12043c27584170a2a140c45143918516374a1c5c38b0d090ce6303846f06721c3a1c5c9f10cd619b41c58900871f2bcc4ed438b84661f521bfc46d1d9a0ce632b833886fb0f745cb437987ba19f409a869d06ef158c44543758d12209c615857a84831fdc1204365872a1faa1b0c9f10d090d7e191831116c2032a1aec4d908e10d6e2118ab48677169c19d4357895210521a2c5a915bd017e26d805e81e70154079433f87920dfa111c00104450cf633083aa86770d1c5294339913221b218ec65f19a90c56293882285e7255434242ed8dd61bea158c11502d60e2a157ca0d0a3632c20b7c0cb041605ba14ec97712310a6634e8f350b15030e18180c2850b19ac334884484df28fc3de425f97623e12125c4cf1dd509261c28de4848707fc1fd4177827e05da11fc0ff1f4508ee3038d8e845b305c2948a7283ef0eec14f8d0c821311b43878ec1053a00a45dd854f1ed6042475741f58aca07e42c541dd88023bfa0ebc1f90416182a0d6c4a30055068608a801883331eac5de4131917604c43cc858c832718546c7418b893204d20b8c3dd1115052e1ed88ba827700641ac8f2308ae006209ac61b0c32032a096c68906be1a12094c537125d044e0bd88d4821b04344f3866f14010436338867316150376496823e817f2c3c596851715d102be391855d101502ae59388ed03d629d2052c6070d8e17bc32888d680b710b4257404b8abe2b5c0b48586801b154c29c4001800219ec006833b07721f94332838f062a0d745f78b230e32009c2d285d115561ae2006c001014a000402d880d00b60ce4057804b001a02ac1c7800104ca19ec1a287650cca02fc087810d047603743f6410d867200041328285183102fe00082650cf60d14543813b1eed02ae00084d91a061ca202dc38f017e02bc1e3800d1c2e016c00080ab197604b401284df0326052c2d2853308d207d40b885490a9e09bc0d68567150625aa05fc0ab001a02bc1c7804b017e0f146b38745067a0cfc0878b2301ba1a8c01440bf8156043402580af00022a1c3e28c1b0c0619dc00c40ab871e02fc00681351f0a105c025838f0e8a340c11680ab083a0d8411785b90f8902ae006838f00023fd42d181a10251003602580af000202ac1ff8113101a062c08789210ea6180c006418b81560e3c7bb800104ca19ec1a28113150e02bc09dc23b0eca0ffc19c8cf9000219ec332853300320ddc21b8a3d08a21ca40148d610826120a089c0ab0eca0ffc19c80af071e000433281351eee203411d8c388157012c1c780010156044c0eb83f713a232ec11787c50276306a089c0ab015e0e3c02581130e8a043c453413b803210642dc4113809602ac057810d045a07da086c0011fea1032055c38f017e0e3c09a8745169e04d420e8135071e18dc0578745000219ec7fa866506c2197412480ab02260abc0868ef50ad6128446240af800204ec057814799422002057c13b0002051c40680ae828f1994000813b04ca0e3c19c8c190cfe3fd40c5834504863c1c1ed8765150e012c3fe8146815f04ec1c78cf9000219fc19c866504ca30647fa818b068a090c74c8f0707b61d941ff8199150e012c0a380af0ef21e443f4887f10b6220c794817b051a0c0c687414783ba3c7445d820b0b1a051c2c542438b4618541ba87a5081e138a0c5c13b00020e3c543804b063a14b409a88710a063b3c7bb413b9fea090c09d837d17dd04ee12183c7000219ec1c78ff5091a04b409d833f0315090e0008ed300963fd4543867b071e090c1258a4b03762a7465087ff0abe1a8c1788ef503b2369c270887318660d82125c6d70f8a306c125825f10a6006212fcd6511e23ff458f424b8a5e28c2121c0011da61b5c7fa85d5071e012c18e84f10f221fa43fe888310fe08bc6e342418c2a375409282990add08b65438000834319ec684860d1dde174a0c5c709138606f20a3c57f0cca0ddc0a386fb08f9051e726857f1e2d00061c88000826322ec2404121918618e2000c31f19da0002006cae10f0100061c7800d0002090c1e28d6709160c6c32c833d056210e416e403b8c0e3fec46189e4800300041c7803b067219f40068665026a051c3518f210d260d6c0c5812102620f742fb8b970052097c3b5418b828e00043af80810815051e006803b000205cc09a8e990cca051c090813103160d6c349418b8cfa0ce433285f706ee062c01486fb1b2e20d20c5c02704be010c1164147801a00ec33e800102e604d419c804b1fea199412585bf1aa2167c0a386030a66102c428887917e620420a3c1470ee900061c7803b067219f400686651eee2f9c11d82490002284435188930b5a17dc5de400180760e3c7bb8249047600345f3867d0672) (ReplayFast.packedGroup 6 0x2444ed40d589ca125c04b8a491616133c272878909dd02e659c8b330b260f3c500833301aa02e457384cf16150356086864681733b5404bc09710f202e405ec6c31665025e5858001134a025c5738497099e16b427740b9927200044d283cf17d6280204bc93900fa0f3c500843d17d62cca03ec001134901ae47a879d16650186456811713b10166426855f0c9a1a44324854b0ffe076417e83ff1176025434f8ad701d60b62001c003072a01840358059079a031c749810b08250166188850d03fe016401283c30e061e6c04b406b83fe0f0c0358161037901ae19483c3063a1a4a030c31109d207fc03e80b90179000e00184ab17660352001c395062207fc001805910e9000e0ff8311000601660f083430899000e02c839500060184605901d01a90186001869b04e607fc1ca83c306460c446ed84ab03c2018450c82cd00fa2dd40a78462800701ac02c839508061a6c607827304f2358c6b980031bcd035625584e880d714341ca8ddc80b3078402c8063079e3c34548405983fe016406a80d91aad01660ff839500c605b40cd806b0d5e1aec0e3805903623f1462d4059838e01ac35786bb0d5a14340ff819b062e0c4402c869b02ea07340be85ea839b3f1461e417d8ade1b7c02981cd02fa3cf41cd82e704563f14626417583fe0e546a04059838e01ac35b872103fe0e5403181750a2a07842868551064601ec50c847f090e12ac02c8d550af212e202cc39503fe01ac356871b0e220c9469f8d470806016423085fb0681071e03586b30d520e540cd83e103de20cc0e38cd100d61acc354819b07c220cc35786bb03fe0e54031816d03623f1461d45eb9f8a30da2b7cfc518b9143604084a709d3078450c414f829e06f21a1c07d017b02f4374402980520d0c644448d891a23ea21ec3c30e050d0600089710682286c6f59035157e0064694800715710d0600c834111ea23221b0c4271d762cc21a0c3610681104611784059c521a121b0d035157e0d842028a8886c30d845598423206a2afc2bd894b0d11101607a882283ef16740fb8eba868300044b8426584ca2a4c81a80071531099600c800112ca10f433f859b0cc209946908cd9080a104445b8341045e3afc507443d937e00044de409985f2026220fcf0702e10cf65d88f8884431454730410584420412180c30107c5025e240847d012e10a2152c07b1bd1076e8128f230c6104260848a050672042450283fb116a2842084c10903b6105c4ff846d16ca1f0450041db82120a9445689ff08da338448385df16ca3e9c50041098cc2076c456833d021238dc4dd433d87f611b4670856e821313a42fc87d9083e042460441db93ce11b45b28a010002253c27486190b3a066c30581db1d7a1364270843d13b23e8c4e58b170a661fc2152c60b13ee00040ed894f13ce133426c850d13b1076e0cd82a5082e3dac2368b651402187434a81db1e1217ca0edc2a5082e36ac7b581db0bd60cf471f865d0f8219844ff433d854a105c19e85f28c3b11b45b28a01054a105c27485f38f8227fa152cdab1ed6076c0bc846d0fb22b7473287c901ce032c000861b129e17cc14582a51ea626c2305c19b1099182676389b08c0b0e547d245e98bf627222efc2330bbd17863138f790bc1177e000894e8bb702d405983de8bab1604283854a8b6f3bcc75485b68023004456545d19cb2390a2e6cc71176e112463745b9804600441294021817a0084221807f10f2214440885b9122d172605e80210886020403f887f10f221442ef88108b732c3443f45b78956162a122c24505ad16c614589fa8b5b2aec28c8ae6821319842ce872d021116a62a9902e8b4f197c71d45a5825e108c67b440f9e16129421f840f0a9115c62528b45190211f22b7c59d1d7611b43b145178a2e15ae2a985248abb1d645b488f684cf099c5dd452f808a1db2292c4d111cd006e2ce801a89e3166c3c18d2089d3167438744c991861212260c4cd021e352a257c8f1022e2ba224bcae7022e23ba246c925022e223a245c17b132906b605b8467035a22ba212c2331b8d04e602f891b084a04e42814471808a3582237ce4f0e3e120a235cc210905118e1328c1881271324049846282970f740a540f18a5a19f41ee8bb50ac60f6c078406d87ba230a027c06d009d115e00785f681e322ec065830b012a03c204cc0c905fa10ec2ed404f813204cc212804e885b3ffc4b743ff9a4e14ac06543ab80fe2f5a157c3450756026c15789a70636373c45a43ab855e11ac26384bf068a0eac1de8ff70c9e1eea1d5c3ef134e0abc19f846b014a11d41a282d10d120abc23584c30a490cfe32986570755047e44d8201117a402c1de8ff7023e0ffc22b864b0802024c0f0860a855f0cfc1a2846f13be0cfc4d3834508de026c00086890b5e08047d7810f0032149c290842d12c627347f782ae88df0cfc1a288bd08d612c434483ef14ae03d47138ac888d70cfc1a282011a9e1a2222bc481090a070c2358aae852b094c10f8294887311ac014433f8002269c1a286890a2a0e2c04d842d0a4a04bc19f442d8566373c560827704f210b221bc16902c63eba1fdc3bd1c660fea216cc0f03ba31e220ec2710ba51056329852a830b30fc2da411f830a047c0de44138ace3512205caf91049101e2b3861d1a090fbe1a2840707de0f0c5c98692880f))) (q (q (ReplayFast.packedGroup 6 0x8ec3298da70ca2195417d802b02b6000402c8ca10abe11a438181af07962f24023815308ea063e48a85c0808f14bc02385c082a732842af8485084e0a7411e89a280b3157c579815300b21f8a0c1c55f109a304c310415382a612f456b4153880e031c064855f079e0f341038583093a161c1f883f302ce1b3a02cc153194201620a9c18f0782157c650815304ae060c1e8819717ba0c340b186c4832f10545114059879a016472b418f878238cc6d3418d8336157c08e8e3d058a14ac2b0823b11762a8a0bec3bf1351046e15f8906812b02f41e5405b957a10cc5874049800225ca022cce50b7d00ae01584c30e3900fe030894e8057130c0fc820b0c62402c4cd4017812a00ac0078189077a0fec00b400f8672003a00bc6930c9e397a007c017031e15040158095063e06341298f9503320a6c68e82a1032e088c0248045009a00fc819800f10d61214258805b0aa2393c299860306b2046c0be4199843e1a820c7c017012a063400786cb097e083a00bc02b012a0c7c0c68253002e3654365886108e2120a0c6c18d08ba2f242ae418d805608f43c1824d031a13845dd8e51087640d43b883d50d36269c2e4418d9a4e15740c7854f08ca07840c6402b805619842df85c316d2195c32c86510b42349c0cc818f1792153c232847503c22992015c02b162600ac04a829705b2377c1ec86cb1186003e0078d030bed0b660c4829b1fed0afe2ef89fe85431a6400b429b8d22193c1da4297863e005c2328081041f15a40c6cddf01b100ae015846d031a0eb42a286930cca005a0c6c095005611b435082a100fe06342b488c3207506362a580170c9a40e20bec577118100ae01583a70d2500ae03f864d13c200ac0be8480805719344f0807f005605f61eb88c28057193464880951dae00aa04ac3bb041e0a6c0c687031da628a418d817d05ba0b5404a829705a6230c31a417d85360eec3818ed31452063410782bf052e0b2c0be42bf86360eec51482d9012a11fc319429b841e0eec2a28465057e1a4c1dd864f063607841da8805012a131c14d42bf841e11a4232854501020eec1a481e1076a20141878297012a0b742648703057d083e10787850a910a6e1dd82d905ba121414d8a80841f0dfc000801683f7083c0fd83d11e0e032a084c3250c7218cc1e982fd0d2e03a451040d1821227ba067c0cf01a234ea166c3d10599091e12381f686530374211852d0266017c43b832392fa02745dc846a862f2b94404431187b601b431a42e788ea1c12166c59b03263f4c2df411f8792026c08f82da84a7009c00a8252857f405443040bf919a02fa154d03515b61a143358ac2842b0854216428784761d82124c3db1de908ee17e87fe845702f400c41b5836a1a4a110c53508e507f615d81dc83df1c9c37681f0839b03a40778286838f2d7c34941c1969e236a0bec8c30901047e37381c0821706241bd40d9972e048205ec2470b8635a438186d50ca224ac7ae8679000240cc06c85150d12145420b806b023a024408580bd082e08841d88ae882172bac7308b1081b3091c7ae892b1ad2170c36a858f01b20004085811f02eb146c0a7c52704c9047e08f8007158d047e290892682171cac1dd806b023a024406a866f086614645548aea81b332041dd80011c1209244d3811d01b20242078c519205d0366035843301ab28c45668953131902f65668601131902461dd811d12e62a2c4a98a1c80fb1c5c4d4406b80fa01ac33080d50742290a035c06b01222b9c5998001134a125c2a184191575024603e80d50a1e290a03ec06b00fa00044d2849701aa290c80783d5140101f643c80bd00022694646821480d701f40488a7700d62cec7e3893880fb024400089a501aa290c53b83d5057e2802035c0d5148601ac47a8b3280d703545218ff70002269406a8a43077a01ac1ea8a01065e0f5c30388790c92192c34e8d890bde129c1d981fd185101ae06a8a4307b201ac4ee8ae7077a21e459c832d00fa192418d83d7144202dc50f8abb045e1b7203ec0d51fee290a035c07d012229dc0358b3b1f8e24e404bc3e507c6078c17f8faf0e260842035c0d514860ef404b87030986047c03540d581aa042c06c40b981720f9206cc09114ee23bc06c88ef01e2280400089a51df205e40bd8b1d0abe03dc4a98ae681e3053c47781751672035400089a50662024453b88790dea0d44573810f01ba03e45998593087e2aec2d983851bb603c4222844706d62caa0bac14f11de00044d28331012229dc43c8e7716560de437a8ae7041614b4391838d1639053e06a810b812229dc00089a501c70cc475f80e306a1036673b8b2a81ab00044d280d51666323475f40d581aa24e404880d914ed035649c8001134a0cc41cd88790aba008c6ef82a90476035206ccfc7167503567f28b388173078c1e240979862025c57380d511de02e400083d5134a1cf450040d5817221e434d83d90dc102e652180b9079233b44d28201078902e604b8ae711de01f44a98a42812f198c1d08a430002269471d88ef1d8605e40bd8a071639024604883cd1485024600089a5012223bc04b83cf14020ccc1e090150dea2b9a048c43d01b223bc0488b1d02f6000476189a48123025c0488ed515cd024603e809701720f041e78a0101aa0b1478c8091201d03661e380968123025c43c810f03fe) (ReplayFast.packedGroup 6 0xba43cb40098b4e197c0cd809f014e028c038807500ee000433a81b314de06d40dd8bf91ad60d5c07280571a2e00242ed82ed14a233d40e2847708e6345429a857303de156a0e2c05700ea01dc30384771206345468785730fea1e1c181886280130f7400440e58bda3a62004c07101960d9c03a807700ae34443cc80e101ca0dcc1b88008837706cc2d381b518a229bc33a865f03c237146db41b5836619d42d3865f036a3a642f68bf915e236da0dac1b3038a303403980771ad607640dd83de8367197c0d981b500ea01e469641c58cbe06d20d9c07300f201dc634874903663eca0ddc38918cd06ce1c38c72836321640d7c07500f214f4269884e835701d403c8f3f1c4220520cfc0010f5d06767a987e68333000434687af079a0ba43f341979e961d0a0c7cbdf008d063624589568103020421c418b9d7e28920c4c50300822a3a0aec2d7044a0a0a0adc8770b4a0572089c0010262269c10e8515022601ec04087a107aa211c3ee8ebf045e125424181a5107d044e0ad81310a2a269c33e8bb50aa2004410e86850c7a19a436c853b03120f545158bcb0225062620f8187841613141724131843a056c28a814f102e00443098a8d2026273433e8685176a18f42a885630a720f6c22d813082b7056c4fe415d80be037421181331f260c8a0adc15b021e00042bd822c82b714540ad815d04de2bdc0c1ca3310590576000815b008e054e28a815282b7147c294826482a7104424a4151880a25ba0a3c001019d050e4cd80cb05de18d209bcec3033a3b1a095c2df042e0a42092c421123504561f18ebf05fe08bc43282d4821b005c50841099c2a093a081ce150d850406307810c81d708e419d40cf862e26a2054c2b108a102461c18de4811b37ac7ae4089821204da003c7a7000e236c4cc4007a06a001c4ce4047808e40d44ce4059879a0b32025c4d91f0a1f2478781b11b55011e342866b130500de11982c28053284c81a8a3b1292289a008c011149614b42af8011024a00a40a389a6805300444da861f1e0e328401b8da703b200a201bc53100b200dc00889b50abe3c1c33d8ca10c9a012c02383a11c660474403814715ae3bd40ec854d08ee30ba023c011136a187c7838ca1008e0f64014c8bb0051011e326804700020164075404b8c9a011c0dd80370a62000400889b50c3e157c525867b00b232840b4804b02d616dc45d83d903b2153423b84750d260f2c0488ac50239011e01b80110cf6328478382872082234c02c855f008e052c23b862e808f004465088d30abe26d430f8088806f0004008855f149619ec02c8ca1020200dc04683210a9a15240ec80a906d23bd40b181510256011a054ce79028622da046c0111496057456b84750f8600de2af8011136a187c5258ca102ba2b5c01b80898112153201bc0111496057456b801902c6058465080590abe049401b89a70a6200044da861f0b8a15b4727847708ea0234326854711760f6434981c50152066c0c6812b05e22dcc1098261160225e46b9845f05c207c4752825c8153269c1e582b3023a2c042e6819f03ba2f6a046c011136a187c6508da70113076445d4037802226d42af812514963c1c6848ca1083e00dc0b182630399011e13381f2806f004478389b5194200a64038ad6802300a40088ad7032e157c01b80c5008e18841fb8182808f0044023403780521a5c650801115ae08ec45d40298abe1ffc32985490ca2004456b8ca1006e061c014847508d2063a014c55f00b21ffc3298da703b200a40088037208202a417c8a631f86066c7d981030a9212943288bf90ada14d400c80890be2269c0358d931a6a073c0c48115019e07ba044c55f0ffe194c2a4847715ad00de00880290abe298c02c87ff0ca6369c7d981d902061524252865117f2000456b853502b602a47e182f902a6006423a82c508ee15b41e585f10566269c0358d931a6a073c08a87250d7606240678089011a00dc65e418986ea323a0a9c0110abe1ffc32985490ca2054c56b415b80221ffc3298da703b22b5c65083d7117504ee49d85fb127904562ad85590862126c706402980522134014801115ae157c60984bd022a194c3248da70d2607641d48f9a822b08ec31087fe805300a432986491b4e06cc349402980222b5c650823b0052158445d40af968202565d18449173500a6008855f0e46040402c8ca109be02540ec81891dea058c0958151005102562af854d002208ec023846d0531011e2af8c12802332842af8011008e08140d58da70a9a194c11d840b050d011e2af8011020201640238095199e02bc32985d4812b157c04a86530a92369c08a858707ae275a08ac15d00210256008815d10150046008804794c6157c1ea83dd1942080430b88068023082c0238ca10abe004452880ed095a161c0258167118d00460e980590ffe194c6d38fb3012a0be41eb87ff0ca6369c2af8549094a19445fc80470efa0804283801102ca17c44d38c1d00d503ae1e5869280230094008858508ea04ea008c0190022045204ac7ff0ca60ffa023c0590056011c0758f290e060eec7e7404780b2157c023854d0a9207443298ef507521c0a023c0590abe011c3ff86530ca2369c0ad809513ae012c3674095840200041eb80950e05056e0b3858702a711d42de4047805612a40238621041607e40c54047817a)) (q (ReplayFast.packedGroup 6 0xce0a28661032216741268e6900b210f400080f304321d8c34083e103a614cc0bb847907da0fac1f48d73193e00ca082c10503e70514734869b1b1d04160c881450cc21674000865d069603fc7c081050ec6119c24c868113b62bcc2998bd482ef1c140a240fb81f605da0c8c191041a05140c8867d0e062e340f8c3d107a61a6448f41918cce19440a2868103220f341e886971b1e3f4c7ba89288323044c7a6415193e61a120a2c3cf07de0bca098cf07098a276a048c0110122340c3c58688812304c41e68091028a044c0a783ef128505161ca856708da051410489da828b3e941e8869b115d000e001824282630f3402b83d3032102460f880110d0214cc048412d822623aa048c01103e200040488131149e3d741178ebf079a0512048c01103e202440a880bd00b204b20a8c0bd079a02440f881511a5223aa044c39501110546048822f00e9022646d808880eb01d4000866b0cda27c40a889af19a624020f8c3cd00ae10f41ae892b1a0608f42ba833c83df19bc12541db919625cc3008a8a827b18cc09e869c83b3150434e41d38a2a0d6c30141d18a52148c56941cf829e0aba007c00f039e053c52f41cfa096003e00790131365003e81a8a5e800f054c01089a7000200ac081806b000e27644a78a030b2a04044f384cf1d023bac01f832d1361001e00781cf082e16f432881930b8608bc00081530042269c0158701000e25bc4b087b1131a133c39b833312ae0cb41ec889d172e28241b5400f820600040a98021134e00ac4bf892515d20cbc39b8cd319ba2894196800e839f040c0a98021134e00ac0e984f30c02073c19681d903a2398458741d99cc224ba0e9c00102a600844d38cf309d907467308cd31461073e19788d90a1212ba06cc32f0e6e334c2688a368043412c0a983d5005613c4081860301b20084142868681b30f7433e819307b603620e6c15300ad064e3088a230c61054e3038d770b3a16f423a8630829f1a14344866b0cd2044c00081cd029e261c4c2815312c5053e34481131b86053a0a9c5a303261c0c1648f74829f1a1434486690cd6054c0a78ac682a71a240e6868502a630920e6c1cd0d0a19ac3448113000219a46e18986839b1a240898dc30d121a14334866b0c7e18ec1a88515021e16cc20b84eb0a062b1a0e2c529055106ee5f28a5e831700043c18831045e25fc46d8ddf1516076c0dd88c307b2062a0ddc63904f209dc43a40f38cc208fa004c00901e506d60048ea68367002435541b180121afa0d7c0090d4906ae00487328353002438341a796223f1c497419f93ee279c28e89ca833b0cdc1388675075d065e291867681cb03940cb80190682067401588031536236c54f86690a7e3dec53f419d800200ac4018967153622fc46d87d1153e29fc334896881cb08ac0724197a06a2a92072d03501ca065c0ccca6d1f8e24c20cbc0e51226293400c8be50bf21a1433686691382253454f4127845e24aa085c43d0031039681a8aa5079e404c4e040a78c2a37046ea83cd07e9028e267874e813f0d840938f7480f301e415c82bb170901e65bc82b716f500ce6da8d43197231d41708033034612ea03bc6950bdd01d6098868280e700445934071821e047a004c00900e61a1433481a71b8601c2039c009202601cc03b807100ea01e43e582471f061dea03cc2af001101ce03987cf001200ac3e3885f0f7d01de004807720261eca03bc0771c4a0004174879280eb002403c80a307de01d441e8949003101d603c80750cc2347203ac0a3000201d403b809f0f261e5419983a2813f028c004809f00ea01dc7a987b2813f19b404f40a3879e01e204fc685001101e600486850cd61fca039d013001101c6004805782261a22004c00900e2000454a8072801301e402b800901463d2c3c3400981460004004809f032e011a04fc0710732028c03c80a7013e2a5469b8e7b17d60aa428a86510c021cec42e40a79e9601e204fd04b0f8d01e600480790e8e412c0384079801200043a180570e7e1c0403c8077045e08cc3b38f5d0b7e1bc43b7405780e22a54000805700ea01e405387a31e7e027a053c0a70146015c5e2881b03560aa2053c057001201d403c875d1e7e1d52039c009033201d4039874d01ca1e5a051cc7700e1015e02b80090332000400887430f2e3d2c023405780ae066403a80730146029c3ed83bb202a03965b687ee814f028c7a58071014e028c008900f0e7a20dc15440a780ae0044053802907aa1f1a053c0a300ae06640538f4b0fb5029e051819907aa3d2c3db40a3801201c402b874b0cbe0e8202bc00900ae0004174874280af015c000801105d2011a02bcf4b00ad027e000879e80af0664000805680e306c40cc87fb00121ddc03a807303523d2c08788670efa20bc5b6819e8013002404f878f00e206643fd807300ee210c0158880813f002404f80a30216029c43e40a38012028a053c009033604747a8870310dd028e0518858813f002404f87e6814700240d74071801201c43eb809f07aa1f9a04fc00900020ba43d740718012067c00480710f1e002403c8077013e21f47a1898910dd027e00482e90fce0cbc5f8810b10de21643fb81a70ce23ea43e08351099a134420b810f0a0220ba038c00900ea01dc0ce82b3065a00243808beb045e3d744374009833231dc40c800880af) (ReplayFast.packedGroup 6 0xb9c03a8017017a016c24c802b0cea028c588892f1f8e024453340a380b619442f882f500b601d47b684670932005c05180a983f228e2051c05b00ea3db422d80170cea004466e867b00d601742c5855101e214e4072407580b6005c32880750c0e17bc261846719fa07d401d407580ea19d433d806b003210cc02e8017002219242b880a30152105c28c8504815300446f68419166e2c6c49b80a91c6e34744768a41022e05ec66080fd1a5502a653a80c30151028e33a805d0cf601ac00c80750ae2028c32486930866047408b8cc102c6376a03ac675002e004466e867b00d619f433389e7173e2c1202dc05b002e31b403a84bd098a1f8a051c51917e501d600b805b0d321c5202dc67d134e016c00b80110cea337433d806b0002199c32480750c46028c4a789a112c205f45f288fb074205da051c9a700d6076c051800513fd028e4d3806b03b62e7c6b285fb0f82105c2f040758cea19f44d3805b00ba1924051807507421a4c08e8117201e182203ac6750cf619f400b805d0022269c66e805b014601ac0ed80750986006407f84190b6503fe4ff8b050e7a14644768c7f1cfd028e4d38001028a268203acb37140a2fac49e405b802e00ac00880010cea19f433d806b19ba016c59e80cf208a281202dc05b00ea19d433d806b017a24bc1d8891c80eb19d405e893a80b7005c33a867b00d600ac000867d00b6253c0be896f002200043818be512c210f41db889d031a328c4ab405b802e004433a867b00d619f402d8d6513de17ec381807517ca26ea03ac6750cfa10f41db88ad1c3226c202dc32f002e004433a8cdd0cf601ac0c580170cea19ec03580750bf6016c2b880a31f8e29e2051c0110cea2c7c381843d07a60edc4788195185a291203ac0170cf6004433a8cdd00d6199c03a843317ca172c2ca887f14f2024610681f080eb0cbc39b8abc80bb005c00880010cea19f433d807500d62b4c4bf8acd13b2017457485951801017602e867500ea19f44ec8001179a25fa03ac6670d09017600b8011000219d433e867b0cce01740358cdd12fe27645cf8ae280bb199c343867d0c9200042f283451c762b243688962802f005c03a8f4c802f01d433a867b00d6028c02e819101fe005c048812903a62bf41d88aac83a719d433d806b0bf6074c13284b50c4d074e33a867b0d4e01aa094c06b0a66103c02d8e088123005c02e81910cea19ec03582a915d23a1c545401780ba028c33a86510c9204a41548aeb0122005c3498ae3144a074c806892483a719d43248e57023a39dc007412980ba064403a86750ca204a45878e61082e16f43a08b348253028c07f805d0cea19ec03580750ca219241978737099e2c4400b8a3103a638ec09441d383a6133c73084170b7a13bc00c811710a623b20e9c8d904ca180420b84190b7a2c1207fc05d0a6a028c33a80750cfa276406886750cf601ac2ca867d13ce133c33380ff1b0e3bac4d8418b8e6e2c3a048c18b0b7d017633a8cdd014619ec035867d012201740ed820b03a607ca105ccdd1612279a0e9c6750cf601ac048805d03b601d433e81d313de154c29289d883b716442ca8b3483a7028c33a8cdd065e199c323405d8cea024466e80750ca201743a78a8a80bb19d466e867b00d601d4333865100ba074c2df85bd1f32062a02ec1db15fa017459641db83b63a1c58741db9d0e2ba42d48b1e83a72cbc58884591641024633a867b00d601d404881d30a662adc0a98b1116420d0459784330ca2154c710845b00ee381a0e9c0910cea3374051867b00d619f40e98a05162222ac59b41d383a619d466e80750ca2181c00c85ef08b6082c0ed888d164d082e4468b0483b738844468b1a83a719d433d806b05522b3456984590031024633a8cdd014619ec03580750cfa199c04889d9065e074c7d48ae283a70aa45668ad30aa6188c2998a8b11622adc25a8e070ba2380a048c6230cea3374051867b00d619f4333809113ce2e7c58281d30e7a23620e9c675131210f40d38a66812319d466e80a30cf601ac03a867d0cce074c0488b1b0ad62c9a048c0910cea19f403a867b00d6028c66e81db0416083c39788de841f154c81789cb0e7a232a105c43d0a2e0394104c931132e29b20edc67b156e19d4299806b00ea2fcc55640918cce19d433e80750cf601ac0518cdd03a6076c4fb8b27131202420edc6670cea19f403a867b00d6028c66e81d303b62c6c07282059e9e1c120edc6750cf601ac03a80010aa640bc10287051312105c0ed42058cea1bcc0f1860501560cd47d741d38b22207c73080e5082e074c0f985530e5e2e7c456850b19c107ce57d89f683a7145c448893483231944329870f0d2a3daa051c675000225fc4c680750ca2064405189a08323000433a897f00ea19dc4b941779952255a0a2c96f10a625ca096cb0f095e3eaa068c0d1140503fe4f386cd1159024639e88e480eb19d4301405985462ac2021cb370e1a3e9a019c145017a0f340198145087a02440a780ff0b3e016411785bb00ea010c06e40599256016207fc145087a00cc1e6819100b219840008f7501ba23f411e80ff09ee1f7a02cc12d17d201d2019c3cf079a05140198001087a01642ce8f75020b1a14336866916ce23e44548315138d00ce0a2823d16d6051424c8105128205142ce876308ce126401981f3071d)))) (q (q (q (ReplayFast.packedGroup 6 0x1345aa8b59056a3ecc5ab404d806200945c9815f0d2200b401e81bd072a0e140b5801901fa17e432f86631702013402980691bb206ec575404d80162e3c15a8fb3170d00b60128b9302be05ac018801901fa1a4432f86630386019c026808300ca2dc45a38b7f03462ffc01640658d2200945c9815f0062070c07e806502d6019c32f866504660e141ca889d1f662d0a041c00b16aa2d6415d8c3480cf006432f86630cca24942468b5d0a3224ba018cb9302ca0096012803100ce130c18e407980ba2b32034c5190059019e0188663004a197c0db4031804a002c31c4025804a0062017cc0715c500965a08025174e02b4017803080cb198432f86631bf62b8a01ace5d08dd00be0128ba7006a020c032802f00f2002c5c88b81056a2e22017c0650106002c0128b41055a00d403483e10702388c5c88b81171200bc16f81550e161ac40338d6f060e32045cd406980ca00d40348079870a388a034c083001600945a082ad006a2e445c08b8900d20c1c04684a5175a1bfc5d24069801600d40418b41170200941568f2d0d5a1bf468d800b17222e045c4829300f204ac2ee8bad07360bec5ec83de80cb020c0058288806b01940128b4100d2173c5d38bad006a2e04041c26d172500d631282e300f2114c5cd8e5d006a2d4203cc02f0cbe199431280cf05c619843318da50466017459b4069804a0c1c00c406580162e42031c673125d0136005807916962d1c15a8b48804b00940328b4117022ea4026806280cb020c0348b4100ca00940058b9117022ddc1448bad02b20b8c24d81ab16c5020e5a080250016346c251801900162e445c082830106025423d81fd16a1020e2e7842f004e110a034c65f0cc62eac2bf853280cb197c33185850a65018e00c800b08aa113c5ca8b8b08f607f45a640538032198c048883a809b127c00c8efb00d100c60058282804b2e4c012826d0c92192c0268def0bae03f432f806b1d0619943308031104211d414a85f516820b2c5a88b8300162e441708ba3174a124434d80ed17562ddc0e580cc806300940268def172609b432f86490c96175c07e806b1d06128c17e8620804b00640578b9300322e6c5a080691752127c325864904da00942e98440804b00c40ac8b6300162e445c182e101ae014c0b48edf16ee1ab40e4869b03622eac2498e4f1749005602e848c801704145a0864b0c9202742b8800b083a002c04e846f1cba393c0328ce10cca030c23e849f061609440128663002a04fc18d88e900c619240fc814901f6042c34e400b813a393c2378e5d08fa0944012864d00ca3384061849f0616193c1638e471e020b3c0938663002a199409f83fd0ae2171434885cf1706071c5b7800b1711019604e8e4f08de397423e825101061984332825300c90276031809d00320254183847b03ba2d4204ec0190cc2192c32486630cca0acc04e825304f221841358905087e02ba04ec2b3016e03fc0828b4100cb047c1288015168a3c0c07780190cbe198c0938069175214cc2bf858516a22eac5bb809d0986072c0cd806501e1049e018802f16f9047e082801916a211ec05740ff816e2d4400c810501fe0c1a085c58103bd03fe7278e5d08f902de07f82b3016e020c2378ba2816f0064215810b00c6112418380b71735042e5a0810584fa2e4a05bc0ef05d6030c32586630d7a11d415585ef016e276c17840ff97020ae45c440c38cc6198422b40b7818e02dc064864b14fa030a07ec66300b903c657689e30c9619240778a7d19ae0caa061ca970bdd02365d38b4100320c1c77884531735012609b83e4803340d400c80570091006600c804900360172024c04901860d0404688cb01fa295400c89891f8e2472046c0ff157a006404680f081ff006407883310336177437a8a8b06a2043c06e40f1943a080c06180fd06822954078891d119e2ab419786f5151614b400c8701045e1252078c019065e1bd454580f1155a14b443b40f1877603f452a80c3068207ac1a7822f07ce07dc17f8abd1ad203c416a40fd9fea25cc08588cb01fa2a2c08b900f079e272a07ecff512e600641e789cb024e1c0207ac33106a23afc087822f023d03c62d8806a8187012400c80c3142a24743818153077a2af46698a1c8187030c4e588cb00321cf40818a8a8187006450a8020817b02f402e903515d102f6000896f00ba02f40968b2c817b412c000896f0b5e02f40cb8018817b238c39e89f4814709cc0d0405d80ba27f434440918a4e071202ec14f00ba024471d898917260abc21b85e51751024604880bd029e269c019840d014603d447540bd8d0a053c019866b0cda267c7e389008123053c000838b00ba053c47a8955012102a645d8aa30b1612a40dc84808147016c0a78e8b134e3fec051403b87b60f74008803b012501760a7805d068a0bca051c60709863b140fa8327028501764d387030066017400083cb01460e9c6e940a38002041203ac5990b2e08dc0d7405d829e02f401989a704820d140a8405b80ea016c02e80a30cea000405489a1131a207c4b940a9800219d44c6820512e5028e02e866702ea1a1a03ac05d0cfa19ec03a817511d502462f2868680eb005c02d80750932024434a86190c36028c054858a8147016c03a80a305ce3c22051c05b012201d405e87030ca217b47ae83a70ec5024603a805b1eda) (ReplayFast.packedGroup 6 0x1ce02680b714f200044b7808d148a0cc40168bf700e502d602680b714f200044b7808d016902de026808d148a00044b7843d012202e2058c04d016202dc21e8a78816f013405b80b1809a0234522800112de02c405cc93b201a00b2058c04d000225bc0468a4501620f2405c8a78816f2624015893b1f8e2cf205ac04d148a2cf47e3807387ca24ec0f183c90789017626c8030809b013402e40678a9200c201dcf0707b60f74008841f11760b02017c519003100b6017887100e600440168201012222f402d8067011a130c745803b1825019e49b802f00ce29d2016c02f14ea23b401680c9148200d449b806700e623b400089a1002200c401680c914822b8c08b805b10e20754055c5151fd500b6039801100622c14269852d005a2904476802f14ea263c00880311d921622016c073002214b44388887000200bc53a8035005a019c49b4073805e02d4055802f07ca29d2033cfc7166d00be017809d11d900be1e68a41019200bc0398031079a2c9c0cd8095000221c40128066805f0f3452080011342025449b80c3166e00bc00c84b5160a360428e80310aee13642a88f6b016d032600089a112a62b8a061c7b90bfe0d941e68829148224dc00089a100d60f3c4ff8b050cde2cd42ca89ab1dd6328c2f38031099a20aa05bcb3512a203da05ac00113420234520809d14ea0cc41f18ebf07ca078c1ce83c5056a0f2449b40b1840e1812057c0b11d7d00be49b800113422cdc01788ed011a29040578fc714e902be1e181ff078900be57180011342045c01740ad89f22aba054d03514ce02a4026c14f009902a602e8a6681430044018400b801602a204fc00b101d02760058e36812b002c72b4093801608a2048c00b1c7502360058ff68107002c68e407180161a4a034c00b0cb9018e0c28bfd00d2018c08d4069830a2ff408d893b065e248a033cb35134223b45208e19126d0196023889d12ae36044c64059915a19cc46c4057966e1c347ff405588de127c4bd404d8206251402e40458c0e1a72020c00b060a088a019c0c9035900c681a803100ae00ca018c033039e00cc01880e512922bba018c04100660114018822f080a00ca018c0330062027c02e40458002053c4a340418066167402284990062017404f823d006200cc7178515024900ce0198041009a2c82020c00b0002265451b8031008224c472b80e314d9014e0388ec68083010458d8001086a2652020c041162a03940188989087a0822020c041179600c2020c04101ca2c540268b2103a22b4c01886771636262421e8198809b002c000899500623fdc45a8a3712620cc4026802117ee2c6a026c001132a28dc19889311fca2c7c0e0815300d6224458d40418016016c018885b040200cc0208b2109863a2c6098e37007707d40a180b5012600ec05d4041801600c471d89311f8e38dc536403380163fdc018c03100aa0392018c04d006600c4020885b00490106020804d0066014c4f7832f11be00c458f86f515a6016458d8af50ce6403c260818080b300c4019804d11be010402989ef065e1bd4569852d02b5014e019804d10b600c4072805300ab00cc0268af511be01045698cdd0a321cba029c67d07ba14b40c383771769013663b803080830004018803318ee265201ec419003100ce02e803d145e00c2016c00b07421a4c10d8dd903ae00b2018d035006200cc5348a6d006200642948e2f029e26da019c041006639dc46f4033807a0734019403d829e404c1a289ea8067000401e80530066264c46e8a35206a2c843e88ad11d7e08bc02680551631013651686d28067014c026803101ca00cc81a8a6c80a312d428e857c809b014c02680e5206a00cc46f404d83d6039425a804d00a226e42be4055829e0d12029d035008324fc58a403da06a0104018803d07aa269c5368b1516420394028c6c10a3a2bd2020c03d07aa01044f6901316410106018804114da404c4db404181ca01044f489ef03d6013625a86b480830394020901316362c5425a862d05fe0c0c49887f700a235ec0354041a0262c540f5824707f224c201ec3d5114a40d480988de806b002c1d040338a521a22018c3cf006640d401a8b1b13de00044ca87351daa00cc81a80010062265201ad035006600d44988001132a27bc46f810315a6045c1e6832f06a608bc6948f5d00d6036458f4035a06a00cc46f8001132a00d4087811702122b4a01ad035006627bc000900f132900c646f89ef0e7a2b4a016c5ab0046004c76884010795009629688870b56008c0098613030e0d8c09a80590195002e005802d004a198432f8663172600c402084291d420284320827502263a0c0354031972600940188019001600b432586491736111c5d1803d168900c65c9802d004a192c3248031006a00f613a85d2806300640058ba308962e9a005c00b004a055c5d4400b975200c40168025001618cc01e802d0016009432f8663175a2d8c5c88ba705c6123c02a862501be059c5bb81c91cda06ca01ec0e90afe390a01ac035094a11f2018c393005b2e4c012803d00161a4401682dd05aa03840b58031175237c42c4861305a500f613d8024805b00945c9815f02d600c400c80fd0cc2197c331802d007a24dc4928419009a01a45d4404d96aa2d745ad8bbf00a500f601880251726057c348802d007a06f41ca83850016)) (q (ReplayFast.packedGroup 6 0x7c0088017005a05c407380e91ffe08bc0ae4017800e005c0024045875637ac06c4021800e001400b8007000a412c18d8327000e007400380050cfa064c0b8401f800e05cc002401d800200b407780d9201a057a00bc6790041002600b800908ba0c6c34d8632802f000400380050cfa0534004904b01b200440778cd302bd00260048007000a0f6c0364009800e001433e8f210c720a941be40078012001c2ec40098056007432980170012007c02281610a01007e015801d002e040c0038149003e11040d08045803a19d40158417029201ac00b8103004f1f04016401f800e184431840098056001c7ac832d003a19d400b8103000200b432983d50c621a546ca8031003e0edc27f810f0032018c004401f803a00ac80a8016803b001c0c98639054a0f645cb400787b2001a004c047026a02dc3f08112800f0f5c4618007000219e41dd8a28800f0f547fd802b00020cb40039035005a03bc0af8beb02b5001e00090350206057c0ad81530e7a055a002d035000a0044003810d000a00447fd860700120c9418c83b8801300140088f59000e001400880a5000211d403883cb000e0014008833f00560b4402d80bb12b60112003c00517c60042002c01f000a00740444005803e0484003802d004e0cc40028bf701ad001609080270002001c016801f029201ac2ca802b0c4602e407880f70ce20cc4051819d000a3afc1f183e504b208d40f681e706de389418480090e15009e000801f0115001e090801f0002001c0138108800f040c0a4806b0b2a000419881630ce2334c0ac800682c7334c06b415981fa067427386468243007c000814900d6042c06f80e5065e04840168103000e2f0c06e401f803201c40a481010cf200b4035800106ca165400f802b023a04dc0cf8163021203ac0ac8105031a0cc41b5895f0c8e1f042da84b70966155c26a84d7083608c414781b482c70f24016814900d6000418d802b0666207c0d18047020e11643e087370062105c26686a302c5068e0a4806b0b2a2c24016814900d6047418d83650056068a0b1cd2702c608e412f41a3899a165440f8fff045e069c0d182a8834f165473b800f034740040b1c4fd0a0205840b1827e833f165408580df10a61f0400286e501b904f6198832f01bd04de0548e77026d04865f580de81470394198836d01ad022e084810b004f14dc05e401f8292377c134801f0002028c80a813d0ca6067c013808b07960c94090419f833e00b40a4806b05a2066620b87c0811704f432980a3202a000401383d30795009e0a48ddf04d2009c011801f0116388c18d82450c7211ec4e284fd1866140209ec19f005a05240358ddf04d2040400f8255027a17e461140a38292388c6ef8269044e3624008808b033e00b400080a3116a0064429810701fe2fac07e40a3844e3624008805b0326007c015802d004e377c0a4801908861af405188c307a60662051c0a30c71067e0a4875913a5067605e900f01ad052646d819f064a0bfc0ce83e30291067e306863283372d4c035419990a6065e154800f1cee02c20c8c3e5022501360268dfc805b01340164065809a019202cc04d00b1015e026805680c701340314043809a010a068c04d01a104ee026813a831f01340d3403f809a00fa0c6c04d033d062e026818e8237013408d417d809a05f2030c04d00c101f6026807c80d7013403540d5809a03520c4c04d1995061602688b0830301346804177809a1c320bac04d0e2d05be026848882d70134553411d809a04720b4c04d1e4d059e0268e9482cb01346de40c1809a03020afc04d0f61056e02687d882b301343e94157809a1de20aac04d0f19054e026883082a30134441414f809a1fe20a4c04d0ff905160268b10828701344f3413f809a28c209bc04d15f904d6026898c825b0134505412b809a29c2094c04d14f5049e02688e4824b0134479411f809a223a089c04d12c1042e0268956821301344a74107809a25fa082c04d137503fe02689d881fb013449240fb809a24f207bc04d126903c6026890c81df01343c840ed809a2cba075c04d13ed0396026890a81c3013452340df809a26c206ec04d1449036602687e881af013448340d3809a2812066c04d1171032602688b28187013449740bd809a23ea05bc04d113902d602688d8816301344684073809a2baa008c0b1009a00044b78073002202dc59640b1820602d2008c04d016a00440588a7900e600044b783cf14060cbc194804d017a00044b7807311e20e4457440bd809a01cc05a800112de08bc00c8b0f12562ba42578f8e816b01340588a79000225bc01680bd046624ec52480b4817f04c445040bd809a02c453c80bd079a291205ec0011d7e25ba05ac04d000225bc03988f1005a02f40588a7910fe0f041e78a03065e313c1e883cd07a6032c522839f02f205ec6bf8030816302d41ea804d000225bc03988f1140602c439e8ae8816f04b457440b1809a02dc0588b2c80a3014400c40b9809a0cbc5fb802c816f013450180b7005a2c3c33980110062134c000896f065e02d443f83511f52043c0358beb1e0e24ec2968d4b07ae03ac3098107031205ba05bc073000225bc06980dc816b01340588b2d009a01cc4788011006229140bd80011d8625ba058c04d0e7201ce02680b5016202dc43f80730cf2040c46d80bf000d) (ReplayFast.packedGroup 6 0xbe0a48001002e0292007c00f002e00040528011005e164c016859500d6190c70d402f802e00bc0cb8017005e02c405080c100f22bec07f83d5071a0372017c02f0c8a133c1a88017022e02d2017c01700a6045c05a8afb00c20f5405f80c9045e07bc035896d005e00b401e84ec80a7005c029806f0169014e000900f00de03541ea8142801f000400b8113019a003c37c8053001e02a40008113099e2bec1ea810480a7000400b811302ce3b1c0964017811a01940008017021604b404b8fc701c9005e00280170122007e000800b803e002c01640179d7e005c117807500a603f41198385005a13c42b881851bb501d600280f5045e019403a80f1046600b4694806b173a004475d841701ae32dc730814c80eb01947e380171d8e044408c80f500ea00b401e87c1013a05ba03ac155045e16bc694806b00ea07bc0614065800a0004067808d01c203d40028001019e3afc002800100e6005c1178177005a01947ce85c3082e39840a2406582a20f740a2802f0296226c2b183db1cc23a340654017811a037c0328005002e04a4057802d01c60d340a040af81a604a44c480af01f5005e06f8065002e003c07f80e301fa38945f5816b179a00b200bc06501be005c05c80f501e102e60328017020a02e400b80df00ca04f4068801101d208bc75d841701ae32dc73080a881d3019475f80de81af02840c08bc081a303d47f280f0802f019406f813d01a2134407480f3002e14dc39b806b183e00b42c98afb0185005e06b828d057a08bc1598b9d002e046a074c4d100ca004401c80e905163d4c0bc810701ea035c08d859d17c1041e7a482bd021e1bdc06b40e99d7e08bc16d8f5d023500e600887011c4a403c1808fc700720a2c3778dd30335034603280df01d2034477c87011c4a403c1f183e502fe1b8c14940e981be0194074806b020e00b44c4859b183e035c1468be0820f019406f859301e6109406b903d018503ce071806481d32e742ca81ef01860f244c485e90059037e0328005025a038406f83e305fe0c0c072895d04210196032808d0002042a032c0010226042477c81791c4a0a2c03281bf074a1ed2032c0650225031e0a98fab027d02b60568028817f3afc0a98354817b254c09240639e02018a05bc047201a03da00fc0050002007a056c1eb019102ae8078104813b370c03540559c9e015423e409381f6028c07b401d800a08cc00e4071805a05dc07480ce801b1334006805c806339dc094401f8b5e02f41cd815f003a00c4036801f022501b605f8008807702f400e815f004900c608385af017a0e6c0af801d0142007c089803f001204c40fd80ab0b19007e01880bc801702f41cd801d019e057c00f855102ae016c34e85f905fa02b404e800b022618ac0fa401f80e201ac47080bd07360074038806b0e0602840af80c102b2116c5b2801103123a6403683cb0076007a036c59b0cf602841cd815f026210f406381f5016e03cc036817b192901c605e839b003a033c0ab8071002206244fd40718142030402d839b16d616740ac845b05ee024c011807082b314e40504157817a0e6c517801c82a7032408b80dc829b063c05441498002044a0a0c0d3019e05dc380413b81ee2244023412182563884054410d886a00b2075c55301d502ce68580c4801301ac0168591000200240af83cf026a040404585b30b9600f40be8025020d0026016806b14923e9c119800102ca16441f083cf0186040404585b30b9600f409d80250011021609f806f805e3a0202ccec7007f0834042809d021e0e5452480b30142134401f8117016a0f3c0178059021a15442b187e300de05b40a08512821b2924090403f8002043404e83cd016e042c1e7803f1ffa0282063c09d021a00041e7803f014202dc0bd8a4919460052059c0c7021a054c52480b31432158c09040c780020434083809d01621b6c1db80dd071a0282059c0c70166276a090c71515e612f43f1410d84b615941ca810f079e14b47b7875681d3264406940c581da38840a240bb89423caa056c0a5022602b425e8af302be276a056c0a50e2a044a052c02700cb02f400280319f8e033a013c095004e02dc0238113026a00c42a8808912bd00c60528027000a033c08980b7008e07ac032803100ba2ca4051857c80cb00d40324027806a042c05b815f014229240bd8113026a134c78885511df2042433e83dd004e22ec18940a5806a042c0bc8095014a011c050806d1df20f7408440a5816e044c0f581908033111400c40a3896a0062045c4330031022628e801880e314d4271406d8a6a0652018c54b0061018e2a78030809711b401840458ad200c2015c4090159009e062824880432084200401d803a033c02380270062008409a8b29020e398420b8e651b7e12c432b88490c4d009e0678047003212d4789813480432fec025806b082e108c013401d8216004400e83cf003f14dc084401d819e3f1c08940179a5201aa004c0fd1492003a003c11f03d603c2002c007000a412c003814900d6005c0168045003a002444880e4801300ac0038005002e00b4022801d004200240188367201a03dc31c801909623c4c0b4401d80020114003801f0312001400b801d0022052403585950042178c2fc8310808b00040038009006200ac02288b500c9011600380050042011431c867d0326))) (q (q (ReplayFast.packedGroup 5 0x17426d80130a5a13d40068023000a000c02e801b0d3a078405d847c803711f424180e71d35003632b808d000a00240a6801b001a116c24185ef08fa023c30c84ca801b000c02e8009000200140068121018a011c07b8037024d006e000808d00060014004814d09ba195c010846b0c2a116c035800d0275004e001801d00ba137432b8005001200ac4108025110e004c15380210bea17e422d8121018a2f9400d402b800600b400881830006007404681330056136c02e846b0047088425481d8803b000c016801d09fe017c27e88130246105c011882d0021008e0018041000a0024011807f00f6278c63080ee8047212c04f401d800a0234001802d0a5a005451e801d01f214044c0884b082e01a42d187c100d5007627d81230266027c23583470101005600480030a5a14540028001011a00b4008882d082e140408783d5031601c4051857d000e389c7ff823302250026001800911c20f34016800100060254002802302ee0594036801d0f36025406180f7011200140498155002a00441f0811f0afa006c31681e903ca17f4017c2e30351008e01680151ffe004200ac095014e002600283cd0006040c00a809500020024008806b005a010c01185fb0035008e000800900d600747d3401b8126189a00bc103000500260028008802b00141e78003003600b41ca806b000204043cd8083012a00ec09e8033002a0174025800b00c6011401185b906be0864140401591221b24061400b8096002a004c003145e0022007c8910185002e02e80668007003c00180170c46000400580150215003e04a800e8007000c00ac3cd001d000e00a802f0052037400180c6805f003c01f8015079a021406e4015866200541a88003001e00fc0264015801e0254017801506623f9401e804b00210056001834d01fa00547d580c2805f00bc2a88003018214e4788845b023e00f61988efd1fca0a2c0088f09021900be02d80170d3a17e405186268007005c007805b0006090c34e82ff0bf218a200bc005005e023400b80ed00e6003c0a28fab021e3b7403e402f828e038403980bd01c200bc07a8146805f00bc01680e10002033c0bb8ebe805f10f400740178002003c00b808301c1005e02c80ce801f001400b800f028e05d4763900f01c20f54069400f805e0d3400b800f02ce3b1c09683d50155003e00b803d001e3f1c08f400f801e0124029829e809300f400b811d005e0454064403d801e00bc024811717a6105c1aa822f1d7600f40164049805e003c0248061045e0a7c07e82331eba00b2030c049005e1c041ea80fe80a71fdc123822f00d63e9c0164049805e005c058804901b9) (ReplayFast.packedGroup 4 0x4e2006c02d00160034007843501c9003e016800b000e01ac006800f0cde0cc42c880030f821b94323400780160014000802d0012001c0548135027e051400986d7018610940084013827e002400980b5003604da009c00101ea04d2003c0070122001c0058005005a1b5c006801100261eb407b80930112382c001805d034a0b42009c003117a001e0058003005a004c36b800d0022001c0c3852d00be00743d680ee800f002c000802d000e02dc01440078012002c006802d0112007c05187ad000e15f200fc001000a015a009c02d00360acc00280130012053c09487310256028c2bb862d0c4e15f42ab855501b600ba00dc003030e14b402f801b002200740d28d2e803b3c1c29686130cf6210404c80ca80371d4401240138002009c0058005002617745b2861508b6012c6ce84d3002a14e4059803901d5004e0028003147a00b400080270016004410a8593045e00547638013021e16cc20b804f0a0201542f083970cae17e43bf401581c200a40568050802700240768031024900360028001003e042a005c035001200040018005005a003432886670cf601ac0098821004a005428a800b029a04ec045851080171944025807700150056001867b00d6194c0cc84fc802700b400680030ca6004400a81a509f900360168003003a)) (q (ReplayFast.packedGroup 2 0x3c2d985c70032189a005c00b000e000c00685711bb6004404d83c9086e04bc42b4011805a001c001800d001215c46ed806b0002009c00783850201003e19887728013001c006857100d6002c09f808b0cde00b42c88ddb0b96036400280e1000617e42fd80111da20094001813f01b200240968015086e) (ReplayFast.packedGroup 1 0x183990001000e0438001802e00b40018001000a001c03585910012002c0458135028a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28032 : (runProg 6 (evenMask 217) (s28032,get4 s28032 0) p28032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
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
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h58 h61 h64 h76 h84 h95 h100 h102 h107 h110 h116 h118 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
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
  have good : Claims4 f s28032 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4478 u100 100) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z797 76),Z5501,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u1 Z1666 1),Z6831,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2848,(R (R Z7821 u52 52) u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4723,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5665 u100 100),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z7019,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,Z3071⟩,⟨⟨(R u65 Z422 65),(R Z5213 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1191,(R Z5803 u107 107),Z1191,Z1191⟩,⟨(R Z2187 u110 110),Z7308,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3521⟩,⟨⟨Z628,(R Z5382 u107 107),Z628,Z628⟩,⟨(R u84 Z1425 84),(R (R Z6394 u52 52) u116 116),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2487,Z7614,Z2487,Z2487⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4564,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),Z5544,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1746,(R (R Z6872 u52 52) u116 116),Z1746,Z1746⟩,Z2874⟩,⟨⟨(R u7 Z306 7),(R Z4954 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1060,(R Z5683 u100 100),Z1060,Z1060⟩,⟨(R u71 Z2012 71),Z7070,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3319⟩,⟨⟨(R u76 Z469 76),Z5270,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1224,Z5835,Z1224,Z1224⟩,⟨Z2250,Z7370,Z2250,Z2250⟩,Z3696⟩,⟨⟨Z657,Z5406,Z657,Z657⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),Z6642,(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u121 Z2542 121),Z7663,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4280 u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4602 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z899,Z5575,Z899,Z899⟩,⟨(R (R Z1816 u100 100) u107 107),Z6920,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z328 71),(R Z4995 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5753 u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2064,(R (R Z7156 u52 52) u116 116),Z2064,Z2064⟩,Z3384⟩,⟨⟨Z493,(R Z5315 u100 100),Z493,Z493⟩,⟨(R u121 Z1274 121),(R (R Z6022 u52 52) u116 116),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2332,(R Z7447 u28 28),Z2332,Z2332⟩,Z4056⟩,⟨⟨(R Z703 u110 110),(R Z5446 u100 100),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1541 126),Z6732,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2611 u118 118),Z7714,(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R Z4336 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4655,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z947 84),(R Z5617 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1894 u38 38),(R (R Z6957 u52 52) u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z361 71),Z5036,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),Z5776,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3445⟩,⟨⟨(R u76 Z587 76),Z5350,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1338,Z6206,Z1338,Z1338⟩,⟨Z2431,(R (R Z7520 u52 52) u116 116),Z2431,Z2431⟩,Z4094⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z5476 u107 107),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1606,Z6774,Z1606,Z1606⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z7761 u28 28) u52 52) u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4492 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z801 76),Z5517,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1694 65),Z6835,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2854,(R (R Z7828 u52 52) u116 116),Z2854,Z2854⟩⟩,⟨⟨Z268,Z4931,Z268,Z268⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5669 u100 100),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1981 7),Z7030,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z430 65),(R Z5223 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1205 u20 20),(R Z5808 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2198,(R (R Z7318 u52 52) u116 116),Z2198,Z2198⟩,Z3546⟩,⟨⟨Z635,(R Z5386 u107 107),Z635,Z635⟩,⟨(R u76 Z1430 76),(R (R Z6486 u52 52) u116 116),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7618,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4572,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R Z5553 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u100 100),(R (R Z6881 u52 52) u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z314 7),Z4961,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1070,(R Z5688 u100 100),Z1070,Z1070⟩,⟨(R u71 Z2019 71),Z7077,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3327⟩,⟨⟨Z476,(R Z5278 u107 107),Z476,Z476⟩,⟨Z1228,Z5843,Z1228,Z1228⟩,⟨Z2259,Z7380,Z2259,Z2259⟩,Z3757⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5415,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u95 Z1476 95),(R (R Z6694 u52 52) u116 116),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u121 Z2550 121),(R (R Z7671 u52 52) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4290⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4610 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z904 84),(R Z5588 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1822,Z6926,Z1822,Z1822⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z332 71),(R Z4999 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1107,(R Z5757 u107 107),Z1107,Z1107⟩,⟨Z2076,(R (R Z7168 u52 52) u116 116),Z2076,Z2076⟩,Z3390⟩,⟨⟨(R u76 Z525 76),Z5321,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1280 121),Z6054,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7463,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z4064⟩,⟨⟨(R u7 Z710 7),(R Z5450 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1546 126),(R (R Z6746 u52 52) u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2632,(R (R Z7728 u52 52) u116 116),Z2632,Z2632⟩,Z4344⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4668,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z969,Z5625,Z969,Z969⟩,⟨(R u102 Z1902 102),Z6976,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z367 71),Z5043,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),Z5784,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2145,Z7273,Z2145,Z2145⟩,Z3471⟩,⟨⟨(R u76 Z591 76),(R Z5356 u100 100),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1355,(R Z6254 u28 28),Z1355,Z1355⟩,⟨(R u127 Z2443 127),(R (R Z7550 u52 52) u116 116),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z4100⟩,⟨⟨Z773,Z5481,Z773,Z773⟩,⟨(R u95 Z1633 95),Z6786,(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨Z2757,Z7797,Z2757,Z2757⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4508 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z808,(R Z5524 u100 100),Z808,Z808⟩,⟨(R u65 Z1701 65),(R (R Z6861 u52 52) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2859 127),(R (R Z7838 u52 52) u116 116),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z287,Z4937,Z287,Z287⟩,⟨Z1044,(R (R Z5674 u100 100) u107 107),Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z7046,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3206 126)⟩,⟨⟨Z450,(R (R Z5249 u100 100) u107 107),Z450,Z450⟩,⟨(R u84 Z1213 84),(R Z5814 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2210 u171 171),(R Z7333 u28 28),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3642⟩,⟨⟨Z646,Z5393,Z646,Z646⟩,⟨(R u84 Z1435 84),(R (R Z6526 u52 52) u116 116),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2509 57),(R (R Z7628 u52 52) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4248⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4584,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z873,(R Z5557 u107 107),Z873,Z873⟩,⟨Z1770,Z6894,Z1770,Z1770⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨(R u71 Z319 71),Z4975,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1075,(R Z5694 u100 100),Z1075,Z1075⟩,⟨Z2030,(R (R Z7105 u52 52) u116 116),Z2030,Z2030⟩,Z3353⟩,⟨⟨(R u76 Z480 76),Z5290,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1242 57),Z5853,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2287 76),(R (R Z7393 u52 52) u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3854⟩,⟨⟨Z683,Z5429,Z683,Z683⟩,⟨(R u95 Z1485 95),Z6715,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2570,(R Z7689 u28 28),Z2570,Z2570⟩,Z4308⟩⟩,⟨⟨⟨Z88,(R Z4616 u107 107),Z88,Z88⟩,⟨Z910,(R Z5592 u100 100),Z910,Z910⟩,⟨Z1829,(R Z6936 u28 28),Z1829,Z1829⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z337 7),Z5019,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1116,Z5765,Z1116,Z1116⟩,⟨(R u57 Z2089 57),(R Z7178 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3417⟩,⟨⟨(R u76 Z576 76),(R Z5328 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z6094 u52 52) u116 116),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2401,Z7471,Z2401,Z2401⟩,(R Z4076 u100 100)⟩,⟨⟨(R u71 Z733 71),Z5466,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 (R u95 Z1588 95) 127),Z6760,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R Z2660 u116 116),(R (R (R Z7746 u28 28) u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4360⟩⟩,⟨⟨⟨Z194,Z4688,Z194,Z194⟩,⟨(R u84 Z1001 84),Z5636,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1914,(R Z6994 u28 28),Z1914,Z1914⟩,(R u57 Z3033 57)⟩,⟨⟨Z386,Z5052,Z386,Z386⟩,⟨(R u71 Z1165 71),(R Z5791 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z7285 u52 52) u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3495⟩,⟨⟨(R u76 Z595 76),(R Z5360 u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u95 Z1372 95),Z6294,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2461,(R Z7590 u28 28),Z2461,Z2461⟩,Z4112⟩,⟨⟨(R Z780 u12 12),Z5488,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u95 Z1638 95),Z6807,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7809,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4558,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),(R Z5528 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,Z6866,Z1726,Z1726⟩,⟨(R u127 Z2865 127),(R (R Z7851 u52 52) u116 116),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u102 Z292 102),Z4947,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1053,(R (R Z5678 u100 100) u107 107),Z1053,Z1053⟩,⟨(R u7 Z1996 7),Z7060,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 (R u95 Z3256 95) 127)⟩,⟨⟨Z460,(R Z5253 u100 100),Z460,Z460⟩,⟨(R u84 Z1220 84),Z5825,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2244,(R (R Z7341 u52 52) u116 116),Z2244,Z2244⟩,Z3649⟩,⟨⟨Z651,Z5398,Z651,Z651⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6614,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u57 Z2522 57),(R Z7645 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4596 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z891 84),Z5568,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1791,Z6910,Z1791,Z1791⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R u71 Z324 71),Z4989,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1082,(R Z5699 u100 100),Z1082,Z1082⟩,⟨(R Z2052 u38 38),(R Z7133 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3372⟩,⟨⟨Z484,Z5305,Z484,Z484⟩,⟨(R u121 Z1265 121),Z5864,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z7432 u52 52) u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,(R Z3939 u107 107)⟩,⟨⟨Z692,Z5437,Z692,Z692⟩,⟨(R u126 Z1533 126),Z6723,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7705,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4643,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z932,Z5610,Z932,Z932⟩,⟨(R (R Z1839 u52 52) u164 164),Z6943,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z341 7),(R Z5027 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1126 u118 118),Z5771,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2115 121),Z7220,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3427⟩,⟨⟨(R u76 Z582 76),Z5345,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1326,Z6126,Z1326,Z1326⟩,⟨(R Z2424 u63 63),(R (R Z7484 u52 52) u116 116),(R Z2424 u63 63),(R Z2424 u63 63)⟩,(R Z4086 u107 107)⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z5471,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u127 (R u95 Z1595 95) 127),Z6768,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R Z2664 u116 116),(R Z7751 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4364⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4704,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1008 84),Z5648,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1957 102),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u1 Z402 1),Z5203,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5798 u107 107),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2171,Z7299,Z2171,Z2171⟩,Z3505⟩,⟨⟨Z599,Z5376,Z599,Z599⟩,⟨Z1391,Z6354,Z1391,Z1391⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7608,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4116⟩,⟨⟨(R u76 Z791 76),Z5494,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1649,Z6814,Z1649,Z1649⟩,⟨Z2825,Z7814,Z2825,Z2825⟩,Z4461⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4484 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z798,Z5504,Z798,Z798⟩,⟨(R u1 Z1672 1),Z6832,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2850 u63 63),Z7823,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z247,Z4724,Z247,Z247⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5666 u100 100),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R Z7020 u52 52) u116 116),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z424 65),Z5216,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1197,(R Z5804 u107 107),Z1197,Z1197⟩,⟨(R Z2188 u110 110),Z7309,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3522⟩,⟨⟨Z629,(R Z5383 u107 107),Z629,Z629⟩,⟨(R u76 Z1426 76),(R (R Z6442 u52 52) u116 116),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2489,Z7615,Z2489,Z2489⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4566,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),Z5547,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1755 102),(R (R Z6876 u52 52) u116 116),(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2878⟩,⟨⟨(R u7 Z308 7),Z4956,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1062,(R Z5684 u100 100),Z1062,Z1062⟩,⟨(R u71 Z2013 71),(R Z7072 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3321⟩,⟨⟨(R u76 Z470 76),Z5273,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 Z1225 84),Z5838,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2253,Z7373,Z2253,Z2253⟩,Z3729⟩,⟨⟨Z663,Z5408,Z663,Z663⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z6646 u52 52) u116 116),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2544 121),(R (R Z7665 u52 52) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4283⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4603 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z901 84),Z5579,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1817 u107 107),(R Z6922 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z329 71),(R Z4996 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5754 u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u102 Z2070 102),(R (R Z7161 u52 52) u116 116),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3385⟩,⟨⟨(R Z514 u12 12),Z5317,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1276 121),Z6038,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2334,(R Z7449 u28 28),Z2334,Z2334⟩,Z4059⟩,⟨⟨(R Z704 u110 110),(R Z5447 u100 100),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1542 126),Z6733,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2612 u116 116) u118 118),Z7715,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z4340⟩⟩,⟨⟨⟨Z141,Z4663,Z141,Z141⟩,⟨(R u84 Z948 84),(R Z5618 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1898 102),Z6966,(R u102 Z1898 102),(R u102 Z1898 102)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z362 71),Z5038,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),Z5777,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2131 u107 107),Z7265,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3446⟩,⟨⟨(R u76 Z588 76),(R Z5353 u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1339,(R (R Z6226 u52 52) u116 116),Z1339,Z1339⟩,⟨(R u127 Z2435 127),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z4096⟩,⟨⟨Z758,(R Z5477 u107 107),Z758,Z758⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z6780,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7763 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4498 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z802 76),Z5519,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1695 65),(R Z6841 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2855,(R (R Z7830 u52 52) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R Z269 u38 38),Z4932,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1023,(R Z5670 u100 100),Z1023,Z1023⟩,⟨(R u7 Z1984 7),(R (R Z7032 u52 52) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u65 Z431 65),Z5233,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1209 84),(R Z5809 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2204,Z7320,Z2204,Z2204⟩,Z3547⟩,⟨⟨Z638,(R Z5387 u107 107),Z638,Z638⟩,⟨(R u84 Z1431 84),Z6506,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z7621 u52 52) u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z4244⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4574,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R Z5554 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,(R (R Z6883 u52 52) u116 116),Z1765,Z1765⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z316 7),Z4962,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1072,(R Z5689 u100 100),Z1072,Z1072⟩,⟨(R u71 Z2021 71),Z7078,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3328⟩,⟨⟨(R u76 Z477 76),(R Z5279 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1232,Z5845,Z1232,Z1232⟩,⟨(R Z2264 u12 12),(R (R Z7381 u52 52) u116 116),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3823⟩,⟨⟨Z679,(R Z5419 u100 100),Z679,Z679⟩,⟨Z1478,(R (R Z6702 u52 52) u116 116),Z1478,Z1478⟩,⟨(R u121 Z2551 121),Z7672,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4295⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4612 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z905 84),(R (R Z5589 u100 100) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1823,Z6928,Z1823,Z1823⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z333 71),(R Z5000 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1108,(R Z5758 u107 107),Z1108,Z1108⟩,⟨(R Z2081 u100 100),(R (R Z7170 u52 52) u116 116),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3412⟩,⟨⟨(R Z545 u107 107),Z5322,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1282,Z6058,Z1282,Z1282⟩,⟨(R (R Z2344 u110 110) u125 125),Z7464,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z4067⟩,⟨⟨(R u7 Z714 7),(R Z5452 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1547,Z6753,Z1547,Z1547⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z7741 u28 28),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,Z4347⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4684,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z997 84),Z5628,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1903 102),(R (R Z6980 u52 52) u116 116),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z368 71),Z5044,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),Z5786,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,Z7274,Z2151,Z2151⟩,Z3472⟩,⟨⟨(R u76 Z592 76),(R Z5357 u100 100),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1361,Z6266,Z1361,Z1361⟩,⟨(R Z2449 u107 107),(R (R Z7559 u52 52) u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z4103⟩,⟨⟨Z774,Z5482,Z774,Z774⟩,⟨(R u95 Z1634 95),Z6788,(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨Z2758,Z7800,Z2758,Z2758⟩,(R Z4422 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4554 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,(R Z5525 u100 100),Z811,Z811⟩,⟨(R u65 Z1703 65),Z6863,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2860 127),(R (R Z7844 u52 52) u116 116),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4940 u100 100),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1046,(R (R Z5675 u100 100) u107 107),Z1046,Z1046⟩,⟨(R u7 Z1992 7),(R (R Z7051 u52 52) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128)⟩,⟨⟨Z457,(R Z5250 u100 100),Z457,Z457⟩,⟨(R u84 Z1215 84),Z5820,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2212 u171 171),Z7336,(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3644⟩,⟨⟨Z647,Z5394,Z647,Z647⟩,⟨(R u76 Z1436 76),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u57 Z2512 57),(R (R Z7630 u52 52) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4255⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4590 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z882,Z5562,Z882,Z882⟩,⟨Z1773,Z6897,Z1773,Z1773⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R u71 Z320 71),Z4977,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,(R Z5695 u100 100),Z1076,Z1076⟩,⟨Z2035,(R (R Z7116 u52 52) u116 116),Z2035,Z2035⟩,Z3355⟩,⟨⟨(R u76 Z481 76),Z5292,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1248 57),Z5855,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R Z7409 u52 52) u116 116),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3866⟩,⟨⟨Z684,Z5433,Z684,Z684⟩,⟨(R u95 Z1487 95),Z6716,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z7690 u28 28),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z4315⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4624,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z915,(R Z5593 u100 100),Z915,Z915⟩,⟨Z1831,Z6938,Z1831,Z1831⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z338 7),(R Z5021 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1119,Z5766,Z1119,Z1119⟩,⟨(R u57 Z2095 57),Z7181,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3422⟩,⟨⟨(R u76 Z578 76),Z5334,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6110,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2402,(R (R Z7472 u52 52) u116 116),Z2402,Z2402⟩,Z4082⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z5467,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u127 (R u95 Z1589 95) 127),(R (R Z6762 u52 52) u116 116),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R Z2661 u116 116),(R Z7748 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4361⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4695,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1002 84),Z5638,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1923,(R Z6995 u28 28),Z1923,Z1923⟩,(R u57 Z3034 57)⟩,⟨⟨(R u1 Z389 1),Z5054,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),(R Z5793 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z7288 u52 52) u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3498⟩,⟨⟨(R u76 Z596 76),(R Z5361 u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u95 Z1373 95),Z6322,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2463,(R (R (R Z7595 u28 28) u52 52) u116 116),Z2463,Z2463⟩,Z4113⟩,⟨⟨(R Z783 u12 12),Z5489,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u95 Z1640 95),Z6810,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7810 u52 52) u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4435 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4559,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z827 1),(R Z5529 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1728,(R (R Z6867 u52 52) u116 116),Z1728,Z1728⟩,⟨(R u127 Z2866 127),(R (R Z7852 u52 52) u116 116),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u102 Z293 102),Z4948,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1054,(R Z5680 u100 100),Z1054,Z1054⟩,⟨(R u7 Z1997 7),Z7061,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨(R Z461 u12 12),(R Z5254 u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1221 84),Z5826,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2245,(R Z7355 u28 28),Z2245,Z2245⟩,Z3661⟩,⟨⟨Z652,Z5399,Z652,Z652⟩,⟨Z1447,(R (R Z6622 u52 52) u116 116),Z1447,Z1447⟩,⟨(R u121 Z2535 121),(R Z7648 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4268 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4598 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z892 84),Z5570,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z6915 u52 52) u116 116),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z325 71),(R Z4992 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1088,(R Z5700 u100 100),Z1088,Z1088⟩,⟨(R Z2054 u38 38),(R (R (R Z7135 u28 28) u52 52) u116 116),(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3373⟩,⟨⟨Z485,Z5308,Z485,Z485⟩,⟨(R u121 Z1268 121),Z5866,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z7442 u52 52) u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3947⟩,⟨⟨(R Z700 u110 110),Z5441,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1535 126),Z6724,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2596,Z7708,Z2596,Z2596⟩,Z4330⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4644,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z938 u20 20),Z5611,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,(R (R Z6944 u52 52) u116 116),Z1871,Z1871⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z342 7),Z5032,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1127 u118 118),Z5772,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2117 121),Z7231,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3428⟩,⟨⟨(R u76 Z584 76),Z5346,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1331,Z6138,Z1331,Z1331⟩,⟨(R Z2425 u63 63),(R (R Z7488 u52 52) u116 116),(R Z2425 u63 63),(R Z2425 u63 63)⟩,(R Z4088 u107 107)⟩,⟨⟨(R u71 Z746 71),(R Z5473 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z6769 u28 28),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2665,(R (R (R Z7752 u28 28) u52 52) u116 116),Z2665,Z2665⟩,Z4371⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4712,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1010 84),Z5650,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1963 102),(R (R Z7014 u52 52) u116 116),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u65 Z415 65),Z5206,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),(R Z5799 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,Z7300,Z2177,Z2177⟩,Z3506⟩,⟨⟨Z609,Z5377,Z609,Z609⟩,⟨Z1421,Z6358,Z1421,Z1421⟩,⟨(R (R Z2479 u64 64) u176 176),(R (R Z7610 u52 52) u116 116),(R (R Z2479 u64 64) u176 176),(R (R Z2479 u64 64) u176 176)⟩,Z4195⟩,⟨⟨Z794,Z5495,Z794,Z794⟩,⟨(R Z1658 u128 128),(R (R Z6816 u52 52) u116 116),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2826,(R (R Z7815 u52 52) u116 116),Z2826,Z2826⟩,Z4463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4486 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z799,Z5506,Z799,Z799⟩,⟨(R u65 Z1689 65),Z6833,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2852,(R (R Z7825 u52 52) u116 116),Z2852,Z2852⟩⟩,⟨⟨Z261,Z4922,Z261,Z261⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5667 u100 100),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z7028,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z427 65),Z5218,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1198,(R Z5805 u107 107),Z1198,Z1198⟩,⟨Z2194,(R Z7310 u28 28),Z2194,Z2194⟩,Z3524⟩,⟨⟨Z631,(R Z5384 u107 107),Z631,Z631⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6450,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2498,(R (R Z7616 u52 52) u116 116),Z2498,Z2498⟩,Z4226⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4568,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z5549,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1756 102),(R (R Z6879 u52 52) u116 116),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2888⟩,⟨⟨(R u7 Z309 7),Z4958,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1064,(R Z5685 u100 100),Z1064,Z1064⟩,⟨(R u71 Z2016 71),Z7074,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3325⟩,⟨⟨Z472,Z5275,Z472,Z472⟩,⟨(R u84 Z1226 84),Z5839,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2254,Z7377,Z2254,Z2254⟩,Z3752⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5410,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u95 Z1474 95),(R (R Z6666 u52 52) u116 116),(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨(R u121 Z2547 121),Z7667,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4286⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4604 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z902 84),Z5582,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1819,Z6924,Z1819,Z1819⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z330 71),(R Z4997 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1104,(R Z5755 u107 107),Z1104,Z1104⟩,⟨(R u102 Z2071 102),Z7164,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3386⟩,⟨⟨(R Z515 u12 12),(R Z5318 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1277 121),Z6042,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2336,(R Z7450 u28 28),Z2336,Z2336⟩,Z4060⟩,⟨⟨Z705,(R Z5448 u100 100),Z705,Z705⟩,⟨(R u126 Z1544 126),(R Z6738 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2613,(R (R Z7716 u52 52) u116 116),Z2613,Z2613⟩,Z4342⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4666,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z952 84),(R Z5619 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1899 102),(R (R Z6969 u52 52) u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z363 71),Z5040,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),Z5779,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,Z7268,Z2136,Z2136⟩,Z3469⟩,⟨⟨(R u76 Z589 76),(R (R Z5354 u100 100) u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1340,Z6234,Z1340,Z1340⟩,⟨(R u127 Z2437 127),Z7547,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z4098⟩,⟨⟨Z762,(R Z5478 u107 107),Z762,Z762⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z6782,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z7764 u28 28) u52 52) u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4500 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z803 76),(R Z5522 u100 100),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1698 65),(R Z6842 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2856 127),(R (R Z7832 u52 52) u116 116),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4933,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1032,(R (R Z5672 u100 100) u107 107),Z1032,Z1032⟩,⟨(R u7 Z1986 7),(R (R Z7034 u52 52) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨Z436,Z5245,Z436,Z436⟩,⟨Z1210,(R Z5811 u107 107),Z1210,Z1210⟩,⟨Z2207,Z7325,Z2207,Z2207⟩,Z3550⟩,⟨⟨Z641,(R Z5388 u107 107),Z641,Z641⟩,⟨(R u76 Z1432 76),Z6514,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7624,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z4245⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4576,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z859,(R Z5555 u107 107),Z859,Z859⟩,⟨Z1767,Z6889,Z1767,Z1767⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z317 7),Z4964,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1073,(R Z5691 u100 100),Z1073,Z1073⟩,⟨(R u71 Z2022 71),Z7079,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3351⟩,⟨⟨(R u76 Z478 76),(R Z5282 u107 107),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1235,Z5848,Z1235,Z1235⟩,⟨(R u76 Z2281 76),(R (R Z7386 u52 52) u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3824⟩,⟨⟨Z680,Z5421,Z680,Z680⟩,⟨Z1481,(R (R Z6710 u52 52) u116 116),Z1481,Z1481⟩,⟨Z2556,(R (R Z7680 u52 52) u116 116),Z2556,Z2556⟩,Z4298⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4614 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z906 84),(R Z5590 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1825,Z6934,Z1825,Z1825⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z335 7),Z5015,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1110,(R Z5759 u107 107),Z1110,Z1110⟩,⟨Z2083,(R (R Z7172 u52 52) u116 116),Z2083,Z2083⟩,Z3413⟩,⟨⟨(R u76 Z573 76),Z5323,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1288,Z6074,Z1288,Z1288⟩,⟨(R (R Z2345 u110 110) u125 125),Z7465,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z4071⟩,⟨⟨(R u7 Z716 7),(R Z5464 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z6754 u28 28),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z7743 u28 28),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,Z4356⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4686,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z998 84),Z5630,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1905 102),(R (R Z6990 u52 52) u116 116),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z369 71),Z5045,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1161 71),(R Z5789 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7275,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3475⟩,⟨⟨(R u76 Z593 76),(R Z5358 u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),Z6278,(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,⟨Z2454,(R (R Z7562 u52 52) u116 116),Z2454,Z2454⟩,Z4106⟩,⟨⟨Z778,Z5485,Z778,Z778⟩,⟨(R u95 Z1635 95),(R (R Z6791 u52 52) u116 116),(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨Z2761,(R (R Z7801 u52 52) u116 116),Z2761,Z2761⟩,(R Z4424 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4555 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R Z5526 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),Z6864,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2862 127),(R (R Z7846 u52 52) u116 116),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u102 Z289 102),Z4945,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1049,(R (R Z5676 u100 100) u107 107),Z1049,Z1049⟩,⟨(R u7 Z1993 7),Z7056,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u127 Z3254 127)⟩,⟨⟨Z458,(R Z5251 u100 100),Z458,Z458⟩,⟨Z1217,Z5821,Z1217,Z1217⟩,⟨Z2242,Z7338,Z2242,Z2242⟩,Z3645⟩,⟨⟨Z649,Z5395,Z649,Z649⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6602,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u57 Z2518 57),Z7636,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4259⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4592 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z884,Z5563,Z884,Z884⟩,⟨Z1787,(R (R Z6899 u52 52) u116 116),Z1787,Z1787⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u71 Z321 71),(R Z4979 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,(R Z5696 u100 100),Z1077,Z1077⟩,⟨Z2047,(R (R Z7126 u52 52) u116 116),Z2047,Z2047⟩,Z3357⟩,⟨⟨(R u76 Z482 76),Z5296,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u57 Z1253 57),Z5858,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2295,(R (R Z7421 u52 52) u116 116),Z2295,Z2295⟩,Z3868⟩,⟨⟨Z686,(R Z5434 u107 107),Z686,Z686⟩,⟨(R Z1498 u125 125),Z6720,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z7693 u28 28),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z4316⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4628,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,(R Z5596 u100 100),Z917,Z917⟩,⟨Z1833,Z6939,Z1833,Z1833⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z339 7),(R Z5024 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1124 u118 118),Z5768,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2097 57),(R (R Z7200 u52 52) u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3424⟩,⟨⟨(R u76 Z580 76),Z5336,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6114,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2406,Z7474,Z2406,Z2406⟩,Z4083⟩,⟨⟨(R u71 Z740 71),Z5468,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z6764,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R Z2662 u116 116),(R Z7749 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4362⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4698,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1004 84),Z5641,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1951 102),(R Z6997 u28 28),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u1 Z392 1),Z5193,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5794 u107 107),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2164,Z7295,Z2164,Z2164⟩,Z3500⟩,⟨⟨(R u76 Z597 76),(R Z5373 u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u95 Z1379 95),Z6326,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2472,Z7605,Z2472,Z2472⟩,Z4114⟩,⟨⟨(R u76 Z785 76),Z5490,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1643,Z6811,Z1643,Z1643⟩,⟨(R (R Z2770 u118 118) u125 125),Z7812,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4560,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R Z5530 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1743 102),Z6868,(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u127 Z2868 127)⟩,⟨⟨Z294,Z4950,Z294,Z294⟩,⟨Z1056,(R Z5681 u100 100),Z1056,Z1056⟩,⟨(R u71 Z2007 71),Z7064,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R Z462 u12 12),(R Z5256 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1222,Z5830,Z1222,Z1222⟩,⟨Z2247,(R Z7358 u28 28),Z2247,Z2247⟩,Z3663⟩,⟨⟨Z653,Z5401,Z653,Z653⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z6634,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u121 Z2538 121),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4274⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4599 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z894 84),Z5572,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1814 u100 100),Z6917,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z326 71),(R (R Z4993 u100 100) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5703 u100 100),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u102 Z2058 102),(R (R Z7150 u52 52) u116 116),(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3375⟩,⟨⟨Z486,Z5310,Z486,Z486⟩,⟨(R u121 Z1270 121),Z5869,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7445 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3955⟩,⟨⟨(R Z701 u110 110),(R Z5444 u100 100),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1536 126),Z6726,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7710 u52 52) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z4332⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4651,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z940 u20 20),Z5613,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1888,Z6945,Z1888,Z1888⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z343 7),Z5033,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1128 u118 118),Z5774,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2119 121),Z7241,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3430⟩,⟨⟨(R u76 Z585 76),Z5347,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1336,Z6154,Z1336,Z1336⟩,⟨Z2429,Z7494,Z2429,Z2429⟩,Z4091⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z5474 u107 107),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u127 (R u95 Z1598 95) 127),Z6772,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2719,(R (R (R Z7757 u28 28) u52 52) u116 116),Z2719,Z2719⟩,(R Z4388 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4715,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1013 84),(R (R Z5663 u100 100) u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z7017,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u65 Z418 65),(R Z5210 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5800 u107 107),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R Z2183 u110 110),Z7303,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3517⟩,⟨⟨Z620,Z5378,Z620,Z620⟩,⟨(R u84 Z1422 84),Z6370,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7612,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z4196⟩,⟨⟨(R u76 Z795 76),Z5496,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1659,Z6818,Z1659,Z1659⟩,⟨Z2828,(R (R Z7817 u52 52) u116 116),Z2828,Z2828⟩,Z4464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4488 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z800,(R Z5509 u100 100),Z800,Z800⟩,⟨(R u65 Z1692 65),Z6834,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2853 127),Z7827,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z264,(R Z4925 u100 100),Z264,Z264⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5668 u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1977,(R (R Z7029 u52 52) u116 116),Z1977,Z1977⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z428 65),Z5220,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1203 u20 20),(R Z5807 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2196,Z7313,Z2196,Z2196⟩,Z3545⟩,⟨⟨Z632,(R Z5385 u107 107),Z632,Z632⟩,⟨(R u84 Z1429 84),Z6478,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7617,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4571,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R Z5552 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1757 102),Z6880,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z310 7),Z4960,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1067,(R Z5687 u100 100),Z1067,Z1067⟩,⟨(R u71 Z2018 71),Z7075,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3326⟩,⟨⟨Z473,(R Z5277 u107 107),Z473,Z473⟩,⟨(R u84 Z1227 84),Z5841,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2256,Z7378,Z2256,Z2256⟩,Z3756⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5413,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u95 Z1475 95),(R (R Z6682 u52 52) u116 116),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u121 Z2548 121),Z7668,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4608 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z903 84),Z5584,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1820,Z6925,Z1820,Z1820⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 Z331 71),(R Z4998 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1105,(R Z5756 u107 107),Z1105,Z1105⟩,⟨(R u102 Z2072 102),(R (R Z7165 u52 52) u116 116),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3388⟩,⟨⟨(R u76 Z522 76),Z5319,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1279 121),Z6046,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2339,(R Z7452 u28 28),Z2339,Z2339⟩,Z4063⟩,⟨⟨(R u7 Z707 7),(R Z5449 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1545 126),Z6741,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2630,(R (R Z7725 u52 52) u116 116),Z2630,Z2630⟩,Z4343⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4667,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z958,(R Z5623 u107 107),Z958,Z958⟩,⟨(R u102 Z1900 102),(R Z6972 u28 28),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3018⟩,⟨⟨(R u71 Z364 71),Z5042,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),Z5781,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2140,(R (R Z7270 u52 52) u116 116),Z2140,Z2140⟩,Z3470⟩,⟨⟨(R u76 Z590 76),(R Z5355 u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1341,Z6246,Z1341,Z1341⟩,⟨(R u127 Z2441 127),Z7549,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z4099⟩,⟨⟨Z768,(R Z5479 u107 107),Z768,Z768⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6783 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z7768 u28 28) u52 52) u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4506 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z804,(R (R Z5523 u100 100) u107 107),Z804,Z804⟩,⟨(R u65 Z1700 65),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2858,(R (R Z7835 u52 52) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u102 Z286 102),Z4935,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1038,(R (R Z5673 u100 100) u107 107),Z1038,Z1038⟩,⟨(R u7 Z1987 7),(R (R Z7036 u52 52) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z3120 u128 128)⟩,⟨⟨Z440,(R Z5248 u100 100),Z440,Z440⟩,⟨Z1212,(R Z5812 u107 107),Z1212,Z1212⟩,⟨Z2209,Z7332,Z2209,Z2209⟩,Z3613⟩,⟨⟨Z644,Z5391,Z644,Z644⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6518,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2507,(R (R Z7625 u52 52) u116 116),Z2507,Z2507⟩,Z4247⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4583,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,(R Z5556 u107 107),Z864,Z864⟩,⟨Z1768,(R Z6891 u28 28),Z1768,Z1768⟩,Z2914⟩,⟨⟨(R u71 Z318 71),(R Z4967 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1074,(R Z5693 u100 100),Z1074,Z1074⟩,⟨(R u71 Z2023 71),(R (R Z7080 u52 52) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3352⟩,⟨⟨(R u76 Z479 76),(R Z5283 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1239 57),Z5850,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2284 76),(R (R Z7390 u52 52) u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3825⟩,⟨⟨Z681,(R Z5422 u107 107),Z681,Z681⟩,⟨(R u95 Z1484 95),Z6713,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2560,(R (R Z7683 u52 52) u116 116),Z2560,Z2560⟩,Z4307⟩⟩,⟨⟨⟨Z87,(R Z4615 u107 107),Z87,Z87⟩,⟨Z909,(R Z5591 u100 100),Z909,Z909⟩,⟨Z1827,Z6935,Z1827,Z1827⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z336 7),Z5017,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1114,Z5764,Z1114,Z1114⟩,⟨(R u57 Z2086 57),Z7176,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3415⟩,⟨⟨(R u76 Z574 76),Z5325,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6078,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7466 u52 52) u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R Z4074 u100 100)⟩,⟨⟨(R u7 Z723 7),Z5465,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 (R u95 Z1586 95) 127),Z6757,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2658,(R Z7744 u28 28),Z2658,Z2658⟩,Z4359⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4687,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z999 84),Z5632,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1911,(R Z6993 u28 28),Z1911,Z1911⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z370 71),Z5049,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5790 u107 107),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z7276 u52 52) u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3491⟩,⟨⟨(R u76 Z594 76),(R Z5359 u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R Z6286 u52 52) u116 116),(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,⟨Z2459,Z7571,Z2459,Z2459⟩,Z4107⟩,⟨⟨(R Z779 u12 12),Z5486,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u95 Z1637 95),(R (R Z6804 u52 52) u116 116),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7806 u52 52) u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4431⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4556 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),(R Z5527 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,Z6865,Z1712,Z1712⟩,⟨Z2864,(R (R Z7849 u52 52) u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u102 Z291 102),Z4946,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1051,(R (R Z5677 u100 100) u107 107),Z1051,Z1051⟩,⟨(R u7 Z1995 7),(R Z7058 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 (R u95 Z3255 95) 127)⟩,⟨⟨Z459,(R Z5252 u100 100),Z459,Z459⟩,⟨(R u84 Z1219 84),Z5823,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2243,Z7340,Z2243,Z2243⟩,Z3647⟩,⟨⟨Z650,Z5397,Z650,Z650⟩,⟨(R u84 Z1438 84),Z6610,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2521 57),(R (R Z7641 u52 52) u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z4263⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4594 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z887 u20 20),Z5564,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1788,Z6902,Z1788,Z1788⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨(R u71 Z322 71),Z4986,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1079,(R Z5698 u100 100),Z1079,Z1079⟩,⟨Z2048,(R Z7130 u28 28),Z2048,Z2048⟩,Z3359⟩,⟨⟨Z483,Z5301,Z483,Z483⟩,⟨(R u57 Z1254 57),Z5860,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2310,(R Z7424 u28 28),Z2310,Z2310⟩,Z3914⟩,⟨⟨Z689,Z5435,Z689,Z689⟩,⟨(R u126 Z1530 126),(R Z6721 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z7695 u28 28) u52 52) u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4319⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4631,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,(R Z5608 u107 107),Z928,Z928⟩,⟨Z1836,Z6942,Z1836,Z1836⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z340 7),(R Z5026 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1125 u118 118),Z5770,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2099 57),Z7208,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3425⟩,⟨⟨(R u76 Z581 76),Z5338,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1320,Z6122,Z1320,Z1320⟩,⟨Z2408,(R (R Z7481 u52 52) u116 116),Z2408,Z2408⟩,Z4084⟩,⟨⟨(R u71 Z742 71),Z5469,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 (R u95 Z1594 95) 127),Z6767,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R Z2663 u116 116),(R Z7750 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4363⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4703,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1007 84),Z5645,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1954 102),(R Z6998 u28 28),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u1 Z398 1),(R Z5196 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),(R Z5796 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2166,(R Z7297 u28 28),Z2166,Z2166⟩,Z3501⟩,⟨⟨(R u76 Z598 76),Z5375,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u95 Z1386 95),(R (R Z6342 u52 52) u116 116),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7607,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z4115⟩,⟨⟨Z788,Z5492,Z788,Z788⟩,⟨Z1646,Z6813,Z1646,Z1646⟩,⟨(R Z2771 u125 125),(R (R Z7813 u52 52) u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4562,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R Z5542 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1744 102),Z6869,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u127 Z2869 127)⟩,⟨⟨(R u7 Z302 7),Z4952,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1058,(R Z5682 u100 100),Z1058,Z1058⟩,⟨(R u71 Z2010 71),(R (R Z7066 u52 52) u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3317⟩,⟨⟨(R u76 Z467 76),(R Z5268 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1223,Z5833,Z1223,Z1223⟩,⟨Z2248,(R Z7359 u28 28),Z2248,Z2248⟩,Z3668⟩,⟨⟨Z654,Z5403,Z654,Z654⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),Z6638,(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u121 Z2541 121),Z7660,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4275⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4600 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z897,Z5574,Z897,Z897⟩,⟨(R (R Z1815 u100 100) u107 107),Z6918,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z327 71),(R Z4994 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5705 u100 100),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u102 Z2059 102),Z7154,(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3382⟩,⟨⟨Z491,Z5313,Z491,Z491⟩,⟨(R u121 Z1271 121),Z6002,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z7446 u28 28),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z4055⟩,⟨⟨(R Z702 u110 110),(R (R Z5445 u100 100) u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1539 126),(R (R Z6729 u52 52) u116 116),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2608 u116 116) u118 118),Z7713,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,(R Z4335 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4654,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z945 84),Z5615,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1893 u38 38),Z6954,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z344 7),Z5034,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),Z5775,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R Z7250 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3441⟩,⟨⟨(R u76 Z586 76),Z5348,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1337,(R (R Z6162 u52 52) u116 116),Z1337,Z1337⟩,⟨(R u127 Z2430 127),(R (R Z7510 u52 52) u116 116),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z4092⟩,⟨⟨(R u71 Z749 71),(R Z5475 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u95 Z1600 95),Z6773,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2735,(R Z7759 u28 28),Z2735,Z2735⟩,Z4394⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4716,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1017 84),(R Z5664 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R u102 Z1972 102) u110 110),Z7018,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z421 65),Z5212,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,(R Z5802 u107 107),Z1182,Z1182⟩,⟨(R Z2185 u110 110),(R (R Z7305 u52 52) u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3519⟩,⟨⟨Z621,Z5380,Z621,Z621⟩,⟨(R u76 Z1423 76),Z6386,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2485,Z7613,Z2485,Z2485⟩,(R Z4208 u100 100)⟩,⟨⟨(R u76 Z796 76),Z5497,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1663 1),(R Z6829 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2829,Z7819,Z2829,Z2829⟩,(R Z4474 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28032 ok28032)
