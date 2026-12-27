import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s36048 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819749693805658123) (lf 90117) (lf 90117)) (node (lf 15100813471) (lf 1008906378532306998) (lf 15100813471) (lf 15100813471)) (node (lf 15235375299) (lf 81370840432660) (lf 15235375299) (lf 15235375299)) (lf 57731273252903)) (node (node (lf 106507) (lf 9150341751067296202780) (lf 106507) (lf 106507)) (node (lf 127005875298467) (lf 8855446079352376918102) (lf 127005875298467) (lf 127005875298467)) (node (lf 990904631520952460) (lf 8781623044573571514400) (lf 990904631520952460) (lf 990904631520952460)) (lf 1080995317645164718)) (node (node (lf 1812111379) (lf 9150503887250951602216) (lf 1812111379) (lf 1812111379)) (node (lf 97318390243469) (lf 1103486372243030036) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 111057654382666) (lf 52232641372183) (lf 52232641372183)) (lf 2105565)) (node (node (lf 118757994430600) (lf 8855256909476329340980) (lf 118757994430600) (lf 118757994430600)) (node (lf 135802505322663) (lf 16442523728) (lf 135802505322663) (lf 135802505322663)) (lf 1826911) (lf 3309867))) (node (node (node (lf 1204359) (lf 963870384875814966) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 8265096210403906191418) (lf 15235080355) (lf 15235080355)) (node (lf 15369543813) (lf 792716004769005590) (lf 15369543813) (lf 15369543813)) (lf 1108016365720617126)) (node (node (lf 95118293049477) (lf 8486457122796149047324) (lf 95118293049477) (lf 95118293049477)) (node (lf 7046766631) (lf 1117019159478976602) (lf 7046766631) (lf 7046766631)) (node (lf 14966972619) (lf 8191327237512327004198) (lf 14966972619) (lf 14966972619)) (lf 140753663541424)) (node (node (lf 12147925139) (lf 1116985074618417192) (lf 12147925139) (lf 12147925139)) (node (lf 7449600047) (lf 1103489671180615706) (lf 7449600047) (lf 7449600047)) (lf 122609976533143) (lf 3195139)) (node (node (lf 1286173) (lf 8265096207105371308084) (lf 1286173) (lf 1286173)) (node (lf 8120606761) (lf 792708308187611144) (lf 8120606761) (lf 8120606761)) (lf 122609909481630) (lf 3227975))) (node (node (node (lf 9463472261) (lf 1035944469373550603) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436579) (lf 8486529206778466173004) (lf 125906229436579) (lf 125906229436579)) (node (lf 14430101703) (lf 8781623039076013375510) (lf 14430101703) (lf 14430101703)) (lf 15906660523)) (node (node (lf 647215) (lf 7895981175048344272936) (lf 647215) (lf 647215)) (node (lf 97318121808009) (lf 1103469878763061256) (lf 97318121808009) (lf 97318121808009)) (node (lf 6107603027) (lf 891809488611885104) (lf 6107603027) (lf 6107603027)) (lf 2007269)) (node (node (lf 1237015) (lf 8412526040109193527340) (lf 1237015) (lf 1237015)) (node (lf 91882494582086001678942224) (lf 1103490771363348516) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14564384981) (lf 3244303)) (node (node (lf 990879889489084564) (lf 8412724202890844700724) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 516155) (lf 7305577262904345001996) (lf 516155) (lf 516155)) (lf 1153045214564909216) (lf 3342687))) (node (node (node (lf 1237127) (lf 1117015861950873696) (lf 1237127) (lf 1237127)) (node (lf 8412526040113757855876) (lf 8412724220483030745172) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12175202411205714526218) (lf 792721500716531744) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16175177901)) (node (node (lf 5435957261) (lf 7527091329569755938856) (lf 5435957261) (lf 5435957261)) (node (lf 12550758563) (lf 1103469879031496716) (lf 12550758563) (lf 12550758563)) (node (lf 46734747664404) (lf 7969903271426765963326) (lf 46734747664404) (lf 46734747664404)) (lf 16577781975)) (node (node (lf 7896026205551422750854) (lf 1026915279752085548) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959873587) (lf 134701986414640) (lf 3959873587) (lf 3959873587)) (lf 1843417) (lf 3326235)) (node (node (lf 10805829783) (lf 918834385582129206) (lf 10805829783) (lf 10805829783)) (node (lf 4228259873) (lf 792710507210866700) (lf 4228259873) (lf 4228259873)) (lf 57181383442500) (lf 963856087935844363)))) (node (node (node (node (lf 286727) (lf 819754097288069172) (lf 286727) (lf 286727)) (node (lf 15100813457) (lf 1116992771199811638) (lf 15100813457) (lf 15100813457)) (node (lf 11953868503918561476612) (lf 7010456384819777716246) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 4353927054535982596134)) (node (node (lf 1155085) (lf 7822230220953321111580) (lf 1155085) (lf 1155085)) (node (lf 8486322021408760414342) (lf 9150611998930776129622) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1695823) (lf 7969786163542802956324) (lf 1695823) (lf 1695823)) (lf 62129856716849)) (node (node (lf 14161191059) (lf 8486457129393218813992) (lf 14161191059) (lf 14161191059)) (node (lf 1062944631225090188) (lf 1103500665894404116) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 4353854988144777674774) (lf 118754235842640) (lf 4353854988144777674774) (lf 4353854988144777674774)) (lf 140753864851676)) (node (node (lf 50031738724379) (lf 8412553066105004310580) (lf 50031738724379) (lf 50031738724379)) (node (lf 135252682399910) (lf 1103512765085892696) (lf 135252682399910) (lf 135252682399910)) (lf 53332690001951) (lf 3244337))) (node (node (node (lf 1597587) (lf 1080963973643681803) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 8412679170193105797178) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377182341) (lf 8191210135125922136086) (lf 125908377182341) (lf 125908377182341)) (lf 57731273498665)) (node (node (lf 774704907479523460) (lf 8486466129995403804700) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 57727649128485) (lf 9150612004428334268512) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040845519) (lf 792726999885283370) (lf 16040845519) (lf 16040845519)) (lf 811091)) (node (node (lf 117110136283283) (lf 9150593959243499175976) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 1103472079396962336) (lf 16040468655) (lf 16040468655)) (lf 8191327264458147414166) (lf 3350935)) (node (node (lf 18143888187405) (lf 9150539922645040398388) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576115739) (lf 8191246156226359771144) (lf 34638576115739) (lf 34638576115739)) (lf 53332689952801) (lf 3162443))) (node (node (node (lf 10000375941) (lf 1008923973335646294) (lf 10000375941) (lf 10000375941)) (node (lf 99517145063557) (lf 9150621000632472748108) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466157489704943750) (lf 7010483408616565243930) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15235375275)) (node (node (lf 1433745) (lf 6715425583125804515368) (lf 1433745) (lf 1433745)) (node (lf 96768366002312) (lf 1103478674856214536) (lf 96768366002312) (lf 96768366002312)) (node (lf 14430150867) (lf 909823887121399856) (lf 14430150867) (lf 14430150867)) (lf 991351)) (node (node (lf 10256777044238822162438) (lf 7527091331768779194412) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 97318390276241) (lf 1103503965503078436) (lf 97318390276241) (lf 97318390276241)) (lf 136904298930391) (lf 3195157)) (node (node (lf 1302559) (lf 8486529193584326639668) (lf 1302559) (lf 1302559)) (node (lf 34638576148527) (lf 8191020978444014092300) (lf 34638576148527) (lf 34638576148527)) (lf 6778806339) (lf 3342697))) (node (node (node (lf 9740061023700435124228) (lf 1080990361923141643) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56628540203047) (lf 8486529211176512684116) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893198019) (lf 8781442900588476366880) (lf 13893198019) (lf 13893198019)) (lf 1957999)) (node (node (lf 3288604689) (lf 8264961092519480180776) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131661) (lf 1103478675124649996) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307415701) (lf 8191327250706466537534) (lf 119311307415701) (lf 119311307415701)) (lf 2039929)) (node (node (lf 10805764233) (lf 8486529189186280128556) (lf 10805764233) (lf 10805764233)) (node (lf 3557187605) (lf 1103503967247908926) (lf 3557187605) (lf 3557187605)) (lf 51683154083914) (lf 3195173)) (node (node (lf 12819095707) (lf 7896161326730020814902) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 891789699013197836) (lf 4765294659) (lf 4765294659)) (lf 125909316706469) (lf 1116978477548142603)))) (node (node (node (node (lf 286739) (lf 1008905279020367879) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 9150593966940080570422) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 720658410730946582) (lf 117111747289283) (lf 117111747289283)) (lf 135805726941383)) (node (node (lf 42334217805837) (lf 8412526031313100505116) (lf 42334217805837) (lf 42334217805837)) (node (lf 26940786663461) (lf 1026943867054456922) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 8781623046772594769956) (lf 7449747535) (lf 7449747535)) (lf 62129789599792)) (node (node (lf 945840594210685075) (lf 8265105207707556298792) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 3288719399) (lf 1103472078725873686) (lf 3288719399) (lf 3288719399)) (node (lf 122610110881943) (lf 1071978764487688286) (lf 122610110881943) (lf 122610110881943)) (lf 7919616062)) (node (node (lf 85232590957989897410068490) (lf 7896125296833490157620) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 450613) (lf 6124949611188743929864) (lf 450613) (lf 450613)) (lf 105784551419033653416149022) (lf 3178809))) (node (node (node (lf 872488965) (lf 1116994970222805003) (lf 872488965) (lf 872488965)) (node (lf 55528894275589) (lf 9150593969139103825978) (lf 55528894275589) (lf 55528894275589)) (node (lf 12027664488512300269574) (lf 7969885235038023893014) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 66528037642341)) (node (node (lf 918828892453707908) (lf 8486529180390187106332) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288670217) (lf 8855473108646722584676) (lf 3288670217) (lf 3288670217)) (node (lf 62127843418129) (lf 891806191687614506) (lf 62127843418129) (lf 62127843418129)) (lf 2023669)) (node (node (lf 12147925125) (lf 8855473075661373751336) (lf 12147925125) (lf 12147925125)) (node (lf 12819226791) (lf 134700912476192) (lf 12819226791) (lf 12819226791)) (lf 9076798001593970114710) (lf 3260681)) (node (node (lf 17594132365324) (lf 8486466143189543338036) (lf 17594132365324) (lf 17594132365324)) (node (lf 34088820228122) (lf 5682263784414951669772) (lf 34088820228122) (lf 34088820228122)) (lf 53332220182560) (lf 3211601))) (node (node (node (lf 13221666949) (lf 1117010363385823239) (lf 13221666949) (lf 13221666949)) (node (lf 125906229502117) (lf 8412679184486756958292) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564237449) (lf 7969849208440028119066) (lf 14564237449) (lf 14564237449)) (lf 129757540335786)) (node (node (lf 1695879) (lf 7896017203845363302440) (lf 1695879) (lf 1695879)) (node (lf 10994466657705893576714) (lf 134699301863432) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14430134419) (lf 1071953475720052784) (lf 14430134419) (lf 14430134419)) (lf 974951)) (node (node (lf 12282159251) (lf 9150422824656682041388) (lf 12282159251) (lf 12282159251)) (node (lf 797232803100295312) (lf 1103500667102363686) (lf 797232803100295312) (lf 797232803100295312)) (lf 16711885015) (lf 3227927)) (node (node (lf 6375612447) (lf 9150620987438333214772) (lf 6375612447) (lf 6375612447)) (node (lf 860289795624386718) (lf 6493974566855176880140) (lf 860289795624386718) (lf 860289795624386718)) (lf 15369789603) (lf 3342703))) (node (node (node (lf 1188972292932182022) (lf 1117024657037197323) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 88859811120685952419553286) (lf 9150621005030519259220) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921869) (lf 855771897110446112) (lf 44535388921869) (lf 44535388921869)) (lf 13503521126143398363182)) (node (node (lf 10805715085) (lf 9150404808059149271080) (lf 10805715085) (lf 10805715085)) (node (lf 26391299309580) (lf 134699570298892) (lf 26391299309580) (lf 26391299309580)) (node (lf 9002984002601856041108) (lf 909835983359918150) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 66528373178456)) (node (node (lf 14563942549) (lf 9150666019036560490540) (lf 14563942549) (lf 14563942549)) (node (lf 16376045716) (lf 1103503967650562116) (lf 16376045716) (lf 16376045716)) (lf 423388398255423514) (lf 3211559)) (node (node (lf 14966841503) (lf 8486457137089800208438) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 6125039689778361270292) (lf 13356277955) (lf 13356277955)) (lf 1099004218327990436) (lf 963862688294420520)))) (node (node (node (node (lf 1106053) (lf 1116991671687872519) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 8855473083357955145782) (lf 11208532131) (lf 11208532131)) (node (lf 15369609413) (lf 765694407004733462) (lf 15369609413) (lf 15369609413)) (lf 1108016365720846534)) (node (node (lf 86321394720901) (lf 7822239228152575868956) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288670247) (lf 1035953265466703962) (lf 3288670247) (lf 3288670247)) (node (lf 6375989319) (lf 8781442903887011250214) (lf 6375989319) (lf 6375989319)) (lf 140753663541484)) (node (node (lf 46732801122309) (lf 9150548923247225389096) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228243499) (lf 134700241584150) (lf 4228243499) (lf 4228243499)) (lf 122609976631495) (lf 17248952545)) (node (node (lf 86871888846994) (lf 8486421107193269551156) (lf 86871888846994) (lf 86871888846994)) (node (lf 991287) (lf 6494001586253917896712) (lf 991287) (lf 991287)) (lf 1008928926440472734) (lf 3350935))) (node (node (node (lf 1409392645) (lf 963886874261880843) (lf 1409392645) (lf 1409392645)) (node (lf 99517145063587) (lf 9150666026733141884986) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217821735768159698950) (lf 82470352060438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13282196226605860044900)) (node (node (lf 253963) (lf 9150666010240467468316) (lf 253963) (lf 253963)) (node (lf 3837138962656239321096) (lf 1103458883646619656) (lf 3837138962656239321096) (lf 3837138962656239321096)) (node (lf 12396716473473078771728) (lf 855780691592855600) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2023635)) (node (node (lf 117108525670533) (lf 7527082324569524437036) (lf 117108525670533) (lf 117108525670533)) (node (lf 3288703017) (lf 1103473179177041956) (lf 3288703017) (lf 3288703017)) (lf 66526963769431) (lf 3244301)) (node (node (lf 88521223348365) (lf 1026919677798596660) (lf 88521223348365) (lf 88521223348365)) (node (lf 104466155389082) (lf 6272559594774731063308) (lf 104466155389082) (lf 104466155389082)) (lf 1153045214564942040) (lf 3277145))) (node (node (node (lf 188423) (lf 125351037190155) (lf 188423) (lf 188423)) (node (lf 8412526040113757855906) (lf 1008922871206723668) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 118760544960648) (lf 8191327230915257237530) (lf 118760544960648) (lf 118760544960648)) (lf 1941709)) (node (node (lf 927837191354318982) (lf 8486313014205142695976) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 1103512759717183496) (lf 102815948431523) (lf 102815948431523)) (node (lf 46734814781461) (lf 999895881279586352) (lf 46734814781461) (lf 46734814781461)) (lf 7986798647)) (node (node (lf 14429905047) (lf 9150539918246993887276) (lf 14429905047) (lf 14429905047)) (node (lf 1080961229026295952) (lf 1103490772168654896) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 16711885013) (lf 3162395)) (node (node (lf 4228112407) (lf 8412553067204515938358) (lf 4228112407) (lf 4228112407)) (node (lf 105015575691422) (lf 738667311682322444) (lf 105015575691422) (lf 105015575691422)) (lf 1859779) (lf 810733698323546123))) (node (node (node (lf 11342585993) (lf 7895963154052764991516) (lf 11342585993) (lf 11342585993)) (node (lf 100617059377319) (lf 1080981565830021206) (lf 100617059377319) (lf 100617059377319)) (node (lf 42336164282380) (lf 87967910199328) (lf 42336164282380) (lf 42336164282380)) (lf 132507192058063)) (node (node (lf 11879587985) (lf 7822338313941447966760) (lf 11879587985) (lf 11879587985)) (node (lf 97318390292621) (lf 1103469879568367636) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775721031) (lf 8781623065464292442182) (lf 52232775721031) (lf 52232775721031)) (lf 136905708437720)) (node (node (lf 972865490509791368) (lf 819754094268170292) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4228309015) (lf 134703731048522) (lf 4228309015) (lf 4228309015)) (lf 14832804045) (lf 3326247)) (node (node (lf 6509830173) (lf 8265105215404137693238) (lf 6509830173) (lf 6509830173)) (node (lf 13624729795) (lf 8191210134026410508308) (lf 13624729795) (lf 13624729795)) (lf 57731273482311) (lf 1035920280117379083))))) (node (node (node (node (node (lf 155653) (lf 1116987274648551468) (lf 155653) (lf 155653)) (node (lf 10805813393) (lf 1026920777310224438) (lf 10805813393) (lf 10805813393)) (node (lf 8338874188302428700867) (lf 1071938082557263892) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61029808365639)) (node (node (lf 221195) (lf 8486276978811053899804) (lf 221195) (lf 221195)) (node (lf 127005875364007) (lf 9150593984532266614870) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062962225558880396) (lf 7969759141945038684196) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1974385)) (node (node (lf 1812127763) (lf 7896161319033439420456) (lf 1812127763) (lf 1812127763)) (node (lf 792728653582860428) (lf 1103489670777962516) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 4353854988144777773126) (lf 8191327257303536304202) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 2007277)) (node (node (lf 1269787) (lf 9150404814656219037748) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 134706147213392) (lf 135802505322647) (lf 135802505322647)) (lf 53332690034775) (lf 3326251))) (node (node (node (lf 1335431) (lf 100061598367755) (lf 1335431) (lf 1335431)) (node (lf 1017906985415508131) (lf 8412670162993851039802) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 125908377247941) (lf 8781442895090918227990) (lf 125908377247941) (lf 125908377247941)) (lf 9076870067985174806694)) (node (node (lf 112710479093893) (lf 9150539909450900865052) (lf 112710479093893) (lf 112710479093893)) (node (lf 57727112241161) (lf 1117024657037197402) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714443) (lf 972868785957175334) (lf 16040714443) (lf 16040714443)) (lf 140753663525040)) (node (node (lf 14295408787) (lf 8412724196293774934056) (lf 14295408787) (lf 14295408787)) (node (lf 11879702699) (lf 134700509823002) (lf 11879702699) (lf 11879702699)) (lf 135804653068439) (lf 3252619)) (node (node (lf 18143888236565) (lf 8412670159695316156468) (lf 18143888236565) (lf 18143888236565)) (node (lf 991273) (lf 8781442887394336833544) (lf 991273) (lf 991273)) (lf 1843297) (lf 3260743))) (node (node (node (lf 10000343173) (lf 1117009263874179079) (lf 10000343173) (lf 10000343173)) (node (lf 99517413531813) (lf 8855464088253328293964) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503843527) (lf 999881587628425238) (lf 15503843527) (lf 15503843527)) (lf 16040878283)) (node (node (lf 81605370723245044590002182) (lf 8412490009113151242280) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 792726454291169416) (lf 1103472077786349576) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6107619411) (lf 7969885249331675054128) (lf 6107619411) (lf 6107619411)) (lf 2007253)) (node (node (lf 47830836371475) (lf 8486313016404165951532) (lf 47830836371475) (lf 47830836371475)) (node (lf 97318524526761) (lf 1103492970386636836) (lf 97318524526761) (lf 97318524526761)) (lf 136903762043093) (lf 3260687)) (node (node (lf 990879889489084556) (lf 8486511179185817124916) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 516151) (lf 7453151215494289850380) (lf 516151) (lf 516151)) (lf 1153045214430691488) (lf 3178857))) (node (node (node (lf 1368199) (lf 1117015860944044043) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 8486511196778003169364) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 7969786161343779700768) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 15906676941)) (node (node (lf 2214731785) (lf 7822239234749645635624) (lf 2214731785) (lf 2214731785)) (node (lf 837765199746654370) (lf 1103472078054785036) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 48384216432660) (lf 972881979022901310) (lf 48384216432660) (lf 48384216432660)) (lf 16577781943)) (node (node (lf 10805764245) (lf 1116987273641672748) (lf 10805764245) (lf 10805764245)) (node (lf 92484965266054652776169490) (lf 1103512762401538096) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 16711950553) (lf 3211553)) (node (node (lf 12819112095) (lf 8412634131997808754742) (lf 12819112095) (lf 12819112095)) (node (lf 401441) (lf 7969849200743446724620) (lf 401441) (lf 401441)) (lf 57181383442468) (lf 85767946993675)))) (node (node (node (node (lf 155659) (lf 819754091852234763) (lf 155659) (lf 155659)) (node (lf 1008894837821505680) (lf 8412724203990356328502) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13758931139) (lf 693636812966674454) (lf 13758931139) (lf 13758931139)) (lf 131407143526599)) (node (node (lf 24740957921293) (lf 7896017197248293535772) (lf 24740957921293) (lf 24740957921293)) (node (lf 8486322024707362447494) (lf 8855473100950141190230) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5436465227) (lf 792723701350400036) (lf 5436465227) (lf 5436465227)) (lf 62129454063665)) (node (node (lf 10403111059) (lf 8855392010868080934952) (lf 10403111059) (lf 10403111059)) (node (lf 1062946280693858444) (lf 1103503964429336596) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311441748167) (lf 122052770775120) (lf 119311441748167) (lf 119311441748167)) (lf 7449862207)) (node (node (lf 50031738740763) (lf 8486340042399976734772) (lf 50031738740763) (lf 50031738740763)) (node (lf 135252682399894) (lf 134705073422430) (lf 135252682399894) (lf 135252682399894)) (lf 6510338079) (lf 3309873))) (node (node (node (lf 1597603) (lf 1116992772206690358) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 8486466146488078221370) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172895966150788) (lf 855766399552307222) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 66528037642343)) (node (node (lf 918820095555379332) (lf 9150548916650155622428) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 2751766537) (lf 8855473106447699329120) (lf 2751766537) (lf 2751766537)) (node (lf 53331750412365) (lf 855777393057972266) (lf 53331750412365) (lf 53331750412365)) (lf 811059)) (node (node (lf 10537312389) (lf 8486529186987256873000) (lf 10537312389) (lf 10537312389)) (node (lf 11745452199) (lf 1103475377931894816) (lf 11745452199) (lf 11745452199)) (lf 9076798002144061571222) (lf 3178761)) (node (node (lf 17594132414484) (lf 963869282344288308) (lf 17594132414484) (lf 17594132414484)) (node (lf 34638576050203) (lf 8191327221019652587528) (lf 34638576050203) (lf 34638576050203)) (lf 53332287299617) (lf 3195211))) (node (node (node (lf 11074117765) (lf 1008923970718318603) (lf 11074117765) (lf 11074117765)) (node (lf 125906229469349) (lf 9150666036628746534988) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564253893) (lf 765696606027989018) (lf 14564253893) (lf 14564253893)) (lf 130857723248842)) (node (node (lf 1695889) (lf 6862999535715749363752) (lf 1695889) (lf 1695889)) (node (lf 96768365985928) (lf 1103486371437723656) (lf 96768365985928) (lf 96768365985928)) (node (lf 14295916739) (lf 972874282441506864) (lf 14295916739) (lf 14295916739)) (lf 8121147495)) (node (node (lf 10256777044239291965446) (lf 819749696221659180) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 132503030833321) (lf 134701181108260) (lf 132503030833321) (lf 132503030833321)) (lf 15101272279) (lf 3277077)) (node (node (lf 2214846491) (lf 8855464075059188760628) (lf 2214846491) (lf 2214846491)) (node (lf 4228341815) (lf 666609717644263436) (lf 4228341815) (lf 4228341815)) (lf 15504023779) (lf 3162479))) (node (node (node (lf 1188959098322862084) (lf 1117019160485757030) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 88858040197222780681601030) (lf 8855464092651374805076) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 113263389532354) (lf 855771895499833376) (lf 113263389532354) (lf 113263389532354)) (lf 7584211047)) (node (node (lf 5436088337) (lf 8412535045109425029160) (lf 5436088337) (lf 5436088337)) (node (lf 24741897609229) (lf 1103486371706159116) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330671253) (lf 972881980096708670) (lf 121510330671253) (lf 121510330671253)) (lf 8121147497)) (node (node (lf 14563942551) (lf 8855464070661142249516) (lf 14563942551) (lf 14563942551)) (node (lf 3557072917) (lf 134702925938750) (lf 3557072917) (lf 3557072917)) (lf 51683154083866) (lf 3260709)) (node (node (lf 14966579355) (lf 954863182601158710) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 8191327223218675843084) (lf 5033730115) (lf 5033730115)) (lf 130307497435301) (lf 774711497837576203)))) (node (node (node (node (lf 548883) (lf 1008905281637974068) (lf 548883) (lf 548883)) (node (lf 3422855203) (lf 8486529194683838267446) (lf 3422855203) (lf 3422855203)) (node (lf 125907840311491) (lf 7969741119849947774998) (lf 125907840311491) (lf 125907840311491)) (lf 135805726941351)) (node (node (lf 80999653353768227677749252) (lf 8486313007608072929308) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2751782949) (lf 1035951066443415642) (lf 2751782949) (lf 2751782949)) (node (lf 5302214727) (lf 7010555472807673069606) (lf 5302214727) (lf 5302214727)) (lf 62129386946608)) (node (node (lf 1220629) (lf 8412679160297501147176) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 1103475377260806166) (lf 4228259887) (lf 4228259887)) (lf 135804250415303) (lf 7382745150)) (node (node (lf 102815008792731) (lf 918833286070501428) (lf 102815008792731) (lf 102815008792731)) (node (lf 3691421737) (lf 7231799291609604079624) (lf 3691421737) (lf 3691421737)) (lf 123710025162959) (lf 3277113))) (node (node (node (lf 1409359877) (lf 112156226453515) (lf 1409359877) (lf 1409359877)) (node (lf 88253503491431971867082756) (lf 9150611983537613340730) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027736546106338197510) (lf 891795196571336726) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 62129454227497)) (node (node (lf 253969) (lf 9150611967044938924060) (lf 253969) (lf 253969)) (node (lf 7046832169) (lf 9150621013826612281444) (lf 7046832169) (lf 7046832169)) (node (lf 12396716473473078771788) (lf 7969903260431649685546) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 2007267)) (node (node (lf 14295408773) (lf 9150620980841263448104) (lf 14295408773) (lf 14295408773)) (node (lf 16040452263) (lf 1103500666699710496) (lf 16040452263) (lf 16040452263)) (lf 1777753) (lf 3293449)) (node (node (lf 88521223397525) (lf 8855401024664405458996) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911211163) (lf 5903624713299868942348) (lf 105015911211163) (lf 105015911211163)) (lf 123710025212065) (lf 3244369))) (node (node (node (lf 13221798021) (lf 1117010364392734806) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565637) (lf 8486466160781729382484) (lf 125905692565637) (lf 125905692565637)) (node (lf 14497136836) (lf 8191210137324945391642) (lf 14497136836) (lf 14497136836)) (lf 130857051963562)) (node (node (lf 1433759) (lf 810740297943646248) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833034) (lf 1103500665089097736) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 963886882651390098) (lf 8191327243009885143088) (lf 963886882651390098) (lf 963886882651390098)) (lf 974935)) (node (node (lf 14429642899) (lf 8486421102795223040044) (lf 14429642899) (lf 14429642899)) (node (lf 1080961229026328744) (lf 134701583564842) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 15101272277) (lf 3277079)) (node (node (lf 2080595991) (lf 9150666023434607001652) (lf 2080595991) (lf 2080595991)) (node (lf 105015844192430) (lf 720652913172807692) (lf 105015844192430) (lf 105015844192430)) (lf 1892579) (lf 3252619))) (node (node (node (lf 11342520453) (lf 6641584557038233780252) (lf 11342520453) (lf 11342520453)) (node (lf 88859811120685952352403462) (lf 9150666041026793046100) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 7969885240535582031904) (lf 42336231399437) (lf 42336231399437)) (lf 16175194343)) (node (node (lf 11879456909) (lf 7896044225443127574568) (lf 11879456909) (lf 11879456909)) (node (lf 24741830492172) (lf 1103500665357533196) (lf 24741830492172) (lf 24741830492172)) (node (lf 9003002017000365523092) (lf 108858631127110) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153058410315284696)) (node (node (lf 14563844233) (lf 7527091336166825705524) (lf 14563844233) (lf 14563844233)) (node (lf 134152566636692) (lf 134703328591940) (lf 134152566636692) (lf 134152566636692)) (lf 15101305045) (lf 3227943)) (node (node (lf 8191210140627843104918) (lf 8855392018564662329398) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 765693307493105684) (lf 13624713411) (lf 13624713411)) (lf 9003074083391570215076) (lf 92365016858635)))) (node (node (node (node (lf 1204357) (lf 1116991672695062580) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 9150620988537844842550) (lf 11476967587) (lf 11476967587)) (node (lf 13758931077) (lf 7010555464011580047382) (lf 13758931077) (lf 13758931077)) (lf 1108016365720846502)) (node (node (lf 95118293082253) (lf 819740900128636956) (lf 95118293082253) (lf 95118293082253)) (node (lf 26940786663433) (lf 1080989262411497562) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 7969849215037097885734) (lf 7449731143) (lf 7449731143)) (lf 1153054011731837104)) (node (node (lf 10182836931262867980292) (lf 1008898681950912552) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7449468971) (lf 1103469879971020826) (lf 7449468971) (lf 7449468971)) (lf 122609976631447) (lf 141303889133792)) (node (node (lf 102265185861787) (lf 8855355988668131672116) (lf 102265185861787) (lf 102265185861787)) (node (lf 8120623145) (lf 7969741112153366380552) (lf 8120623145) (lf 8120623145)) (lf 123160269340830) (lf 3178821))) (node (node (node (lf 4630618117) (lf 116554273030155) (lf 4630618117) (lf 4630618117)) (node (lf 125905424130211) (lf 9150539935839179931724) (lf 125905424130211) (lf 125905424130211)) (node (lf 13893165251) (lf 1071939182068891670) (lf 13893165251) (lf 13893165251)) (lf 13282160193960349040680)) (node (node (lf 385035) (lf 6641602578033813061672) (lf 385035) (lf 385035)) (node (lf 97318121824421) (lf 1103463281693196296) (lf 97318121824421) (lf 97318121824421)) (node (lf 12396716473473078755344) (lf 7969849220534656024624) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 1859795)) (node (node (lf 117110136348821) (lf 7822230229749414133804) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695672361) (lf 1103475378200330276) (lf 62125695672361) (lf 62125695672361)) (lf 66526963769429) (lf 3326221)) (node (node (lf 121506840682645) (lf 1035926877187555380) (lf 121506840682645) (lf 121506840682645)) (node (lf 12550750362) (lf 6493920523659648335884) (lf 12550750362) (lf 12550750362)) (lf 1013431976714764448) (lf 3342681))) (node (node (node (lf 319495) (lf 126450683035659) (lf 319495) (lf 319495)) (node (lf 8412490009117514285188) (lf 1035944469373599828) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14497136776) (lf 972862188887408666) (lf 14497136776) (lf 14497136776)) (lf 1941677)) (node (node (lf 1187857) (lf 8855247895680004816936) (lf 1187857) (lf 1187857)) (node (lf 11611234467) (lf 1103463281961631756) (lf 11611234467) (lf 11611234467)) (node (lf 48933972254741) (lf 891817185193279550) (lf 48933972254741) (lf 48933972254741)) (lf 16712130791)) (node (node (lf 100615985488019) (lf 8412679162496524402732) (lf 100615985488019) (lf 100615985488019)) (node (lf 1080961228892078224) (lf 1103492971191943216) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1777877) (lf 3195163)) (node (node (lf 6375596055) (lf 8486340043499488362550) (lf 6375596055) (lf 6375596055)) (node (lf 860289795624386718) (lf 7969759128750899150860) (lf 860289795624386718) (lf 860289795624386718)) (lf 1859747) (lf 819740903148535836))) (node (node (node (lf 1187977) (lf 8412471988117571960860) (lf 1187977) (lf 1187977)) (node (lf 127005338443943) (lf 1117010363385856086) (lf 127005338443943) (lf 127005338443943)) (node (lf 43985633050636) (lf 1071944679627030560) (lf 43985633050636) (lf 43985633050636)) (lf 132507192058031)) (node (node (lf 792721505079361672) (lf 7896125290236420390952) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 130304007577771) (lf 1103472078591655956) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232775720983) (lf 999907975907491910) (lf 52232775720983) (lf 52232775720983)) (lf 140754200461528)) (node (node (lf 118757994446996) (lf 8264961099116549947444) (lf 118757994446996) (lf 118757994446996)) (node (lf 3691307031) (lf 134703731245130) (lf 3691307031) (lf 3691307031)) (lf 14832803997) (lf 3162411)) (node (node (lf 10625756950164884652048) (lf 8486466144289054965814) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161600707) (lf 855765300040679444) (lf 14161600707) (lf 14161600707)) (lf 61029942616135) (lf 1116985075625295912))))) (node (node (node (node (node (lf 286725) (lf 1116987273641295883) (lf 286725) (lf 286725)) (node (lf 15100813469) (lf 1035927976699183158) (lf 15100813469) (lf 15100813469)) (node (lf 1613893) (lf 972858890352525332) (lf 1613893) (lf 1613893)) (lf 61029808136231)) (node (node (lf 352267) (lf 6715425576528734748700) (lf 352267) (lf 352267)) (node (lf 6715398561535624495238) (lf 8486529212276024311894) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1062970472097464460) (lf 765702103586127908) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 62129856913489)) (node (node (lf 10134659219) (lf 8265096200508301541416) (lf 10134659219) (lf 10134659219)) (node (lf 1062946280693907620) (lf 1103492969312894996) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 4353854988144777773078) (lf 972888577166475338) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 2007261)) (node (node (lf 50029859676187) (lf 7527109350565335220276) (lf 50029859676187) (lf 50029859676187)) (node (lf 135801968320663) (lf 1103503968992739416) (lf 135801968320663) (lf 135801968320663)) (lf 6510338139) (lf 3178801))) (node (node (node (lf 1597575) (lf 1008906381149601846) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 9150539925943575281722) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 855766397941694486) (lf 117111747289221) (lf 117111747289221)) (lf 62129454243941)) (node (node (lf 112711552835717) (lf 8265105201110486532124) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288670245) (lf 8486529217773582450784) (lf 3288670245) (lf 3288670245)) (node (lf 14966972615) (lf 8781623047872106397734) (lf 14966972615) (lf 14966972615)) (lf 974947)) (node (node (lf 99516339626131) (lf 8486511172588747358248) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 1103500666297057306) (lf 11879702695) (lf 11879702695)) (lf 135804116066455) (lf 3260675)) (node (node (lf 18143888236557) (lf 8486457135990288580660) (lf 18143888236557) (lf 18143888236557)) (node (lf 1405189058061565992) (lf 7969849198544423469064) (lf 1405189058061565992) (lf 1405189058061565992)) (lf 53332690018385) (lf 3293511))) (node (node (node (lf 11074084997) (lf 1117009264881107028) (lf 11074084997) (lf 11074084997)) (node (lf 95119098552453) (lf 9150611993433217990732) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503909063) (lf 8781650060673777647638) (lf 15503909063) (lf 15503909063)) (lf 16040878251)) (node (node (lf 1187975) (lf 8855211866882985787432) (lf 1187975) (lf 1187975)) (node (lf 96768366002340) (lf 1103473177297993736) (lf 96768366002340) (lf 96768366002340)) (node (lf 5839151171) (lf 891809490222497840) (lf 5839151171) (lf 5839151171)) (lf 2007221)) (node (node (lf 10256632915856606773254) (lf 9150395803058917769260) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 132503030849709) (lf 134701180911652) (lf 132503030849709) (lf 132503030849709)) (lf 14564384981) (lf 3293455)) (node (node (lf 990878240020267148) (lf 8855446060660679245876) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516143) (lf 666609716033650700) (lf 516143) (lf 516143)) (lf 1859683) (lf 3228009))) (node (node (node (lf 1630343) (lf 1035953265466703883) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 8855446078252865290324) (lf 56628003282983) (lf 56628003282983)) (node (lf 13893214411) (lf 8191147090228696973344) (lf 13893214411) (lf 13893214411)) (lf 15906676909)) (node (node (lf 3288473609) (lf 7896026211044618059816) (lf 3288473609) (lf 3288473609)) (node (lf 1417261) (lf 1103473177566429196) (lf 1417261) (lf 1417261)) (node (lf 119311307530389) (lf 104460584615998) (lf 119311307530389) (lf 119311307530389)) (lf 16577650871)) (node (node (lf 10134659209) (lf 8486511174787770613804) (lf 10134659209) (lf 10134659209)) (node (lf 1482805) (lf 134702925742142) (lf 1482805) (lf 1482805)) (lf 2040025) (lf 3244321)) (node (node (lf 14966595743) (lf 8486421108292781178934) (lf 14966595743) (lf 14966595743)) (node (lf 4161142816) (lf 8191210129628363997196) (lf 4161142816) (lf 4161142816)) (lf 55531914428452) (lf 1008892084880637963)))) (node (node (node (node (lf 286731) (lf 963869285364187188) (lf 286731) (lf 286731)) (node (lf 1335331) (lf 8486511180285328752694) (lf 1335331) (lf 1335331)) (node (lf 14295802051) (lf 7010483406417541988374) (lf 14295802051) (lf 14295802051)) (lf 131407143526567)) (node (node (lf 42333143965709) (lf 810733700873879580) (lf 42333143965709) (lf 42333143965709)) (node (lf 8486322024707295297670) (lf 9150621006130030886998) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 7969849213937586257956) (lf 5436465223) (lf 5436465223)) (lf 62129789796432)) (node (node (lf 14161207443) (lf 9150539916047970631720) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 134700107366420) (lf 1433647) (lf 1433647)) (node (lf 119311441748119) (lf 130849266532432) (lf 119311441748119) (lf 119311441748119)) (lf 7919747166)) (node (node (lf 85231410240267290920763402) (lf 9150422829054728552500) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135252212498582) (lf 134706147213416) (lf 135252212498582) (lf 135252212498582)) (lf 6376087639) (lf 3326257))) (node (node (node (lf 873787397950718084) (lf 1116992771199516683) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 8855401027962940342330) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 8781505945485701529622) (lf 1630279) (lf 1630279)) (lf 62129454243881)) (node (node (lf 918828891648401540) (lf 1116978477548650524) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7046766629) (lf 9150621011627589025888) (lf 7046766629) (lf 7046766629)) (node (lf 62127843434573) (lf 7969849217236121141290) (lf 62127843434573) (lf 62127843434573)) (lf 679987)) (node (node (lf 12147990677) (lf 8855464068462118993960) (lf 12147990677) (lf 12147990677)) (node (lf 12819226795) (lf 1103489671583268896) (lf 12819226795) (lf 12819226795)) (lf 9076770979996205891734) (lf 3211529)) (node (node (lf 17594132414476) (lf 8265105214304626065460) (lf 17594132414476) (lf 17594132414476)) (node (lf 34088820293674) (lf 972852293282758664) (lf 34088820293674) (lf 34088820293674)) (lf 53332622901328) (lf 3342667))) (node (node (node (lf 13221601413) (lf 1026938371845161046) (lf 13221601413) (lf 13221601413)) (node (lf 125905424130181) (lf 963886874530332756) (lf 125905424130181) (lf 125905424130181)) (node (lf 13356277897) (lf 792718202181648410) (lf 13356277897) (lf 13356277897)) (lf 130857723248810)) (node (node (lf 1302663) (lf 7527082322370501181480) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 1103489669972656136) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 999895880608383024) (lf 14295916691) (lf 14295916691)) (lf 8121147479)) (node (node (lf 84023517546408279781031942) (lf 8486322023603420708908) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030833297) (lf 1103512761596231716) (lf 132503030833297) (lf 132503030833297)) (lf 16711885015) (lf 3162391)) (node (node (lf 2214846487) (lf 9150611980239078457396) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309487) (lf 8781316788803793485836) (lf 105015911309487) (lf 105015911309487)) (lf 1876195) (lf 3285391))) (node (node (node (lf 9740061023700435124228) (lf 1117019159478976523) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811084653856798556166) (lf 9150611997831264501844) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 7969849211738563002400) (lf 1679437) (lf 1679437)) (lf 7584211023)) (node (node (lf 5436219409) (lf 8486322021404397453352) (lf 5436219409) (lf 5436219409)) (node (lf 26941055082509) (lf 1103489670241091596) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834406084) (lf 8781623061066245931070) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8121147481)) (node (node (lf 14563860617) (lf 9150611975841031946284) (lf 14563860617) (lf 14563860617)) (node (lf 29140413874196) (lf 1103492972534120516) (lf 29140413874196) (lf 29140413874196)) (lf 51683154018330) (lf 3309861)) (node (node (lf 12819095703) (lf 8265096208204882935862) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 675621314945531924) (lf 5033746499) (lf 5033746499)) (lf 1099008066820260036) (lf 819747494782369803)))) (node (node (node (node (lf 548899) (lf 1008905279020367883) (lf 548899) (lf 548899)) (node (lf 6644080675) (lf 8855464076158700388406) (lf 6644080675) (lf 6644080675)) (node (lf 125908377182403) (lf 8781397859094644441110) (lf 125908377182403) (lf 125908377182403)) (lf 131407143297191)) (node (node (lf 81000833945388945089052676) (lf 9150395794262824747036) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 22542605918217) (lf 1080987063388209242) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989323) (lf 7969786164642314584102) (lf 6375989323) (lf 6375989323)) (lf 132507192107185)) (node (node (lf 46732801122323) (lf 8486466136592473571368) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 134700241387542) (lf 7449485359) (lf 7449485359)) (lf 119311441649815) (lf 17249018097)) (node (node (lf 102814874558611) (lf 8265060178308352278580) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120623157) (lf 8191029983444245594120) (lf 8120623157) (lf 8120623157)) (lf 123710025162911) (lf 3309881))) (node (node (node (lf 2483101701) (lf 1035940071326973963) (lf 2483101701) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 8855473085556978401338) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504384708614) (lf 7969903249436533407766) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 66527500738601)) (node (node (lf 385041) (lf 8855473069064303984668) (lf 385041) (lf 385041)) (node (lf 57727649128457) (lf 9150666049822886068324) (lf 57727649128457) (lf 57727649128457)) (node (lf 12396644407632502292496) (lf 972870984980430890) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2007251)) (node (node (lf 14295670933) (lf 9150666016837537234984) (lf 14295670933) (lf 14295670933)) (node (lf 16040583343) (lf 1103503965234642976) (lf 16040583343) (lf 16040583343)) (lf 53332287348821) (lf 3326217)) (node (node (lf 88521223397517) (lf 9150548929844295155764) (lf 88521223397517) (lf 88521223397517)) (node (lf 12752216234) (lf 6051198665889813790732) (lf 12752216234) (lf 12752216234)) (lf 123710025179297) (lf 3293521))) (node (node (node (lf 7231862348606289805445) (lf 1117010363385823243) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 8855401042256591503444) (lf 125906229436549) (lf 125906229436549)) (node (lf 118760544960648) (lf 891797395594592282) (lf 118760544960648) (lf 118760544960648)) (lf 1974509)) (node (node (lf 1695903) (lf 8264952085320225423400) (lf 1695903) (lf 1695903)) (node (lf 10994520702000933650442) (lf 1103503963624030216) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1744981) (lf 972874283515314224) (lf 1744981) (lf 1744981)) (lf 974903)) (node (node (lf 12282224791) (lf 9150503889449974857772) (lf 12282224791) (lf 12282224791)) (node (lf 8855234388183685070992) (lf 1103500667370799146) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 136904298930389) (lf 3293463)) (node (node (lf 4228112411) (lf 7822257256844736544822) (lf 4228112411) (lf 4228112411)) (node (lf 105015844192414) (lf 7010501415318493364236) (lf 105015844192414) (lf 105015844192414)) (lf 15504007363) (lf 3187075))) (node (node (node (lf 1122437) (lf 6715371533333206204444) (lf 1122437) (lf 1122437)) (node (lf 100616656707747) (lf 1026938369496268886) (lf 100616656707747) (lf 100616656707747)) (node (lf 44535388872717) (lf 891800694129475616) (lf 44535388872717) (lf 44535388872717)) (lf 16175194319)) (node (node (lf 10805715081) (lf 8412553059507934543912) (lf 10805715081) (lf 10805715081)) (node (lf 26391299260428) (lf 1103503963892465676) (lf 26391299260428) (lf 26391299260428)) (node (lf 9003002018649834291348) (lf 8191327255104513048646) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 140754200477940)) (node (node (lf 14563942537) (lf 7822239241346715402292) (lf 14563942537) (lf 14563942537)) (node (lf 1499191) (lf 134703462613062) (lf 1499191) (lf 1499191)) (lf 15101305037) (lf 3260711)) (node (node (lf 1318945) (lf 9150539923744552026166) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 792714903646765076) (lf 14161584323) (lf 14161584323)) (lf 1099008066820014244) (lf 1008898684568207400)))) (node (node (node (node (lf 1335429) (lf 1116991671687872523) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 9150666024534118629430) (lf 15235063971) (lf 15235063971)) (node (lf 15369674949) (lf 792716003158392854) (lf 15369674949) (lf 15369674949)) (lf 1071983720075411622)) (node (node (lf 112710479126669) (lf 9150404801462079504412) (lf 112710479126669) (lf 112710479126669)) (node (lf 57727649128487) (lf 1117018059967332442) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449862223) (lf 8191210143922015158310) (lf 7449862223) (lf 7449862223)) (lf 132507124990128)) (node (node (lf 10182981059645083369476) (lf 1026913080728829992) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228243495) (lf 1103472078994309146) (lf 4228243495) (lf 4228243495)) (lf 118211661586583) (lf 3162371)) (node (node (lf 102265051635858) (lf 9150503893848021368884) (lf 102265051635858) (lf 102265051635858)) (node (lf 434217) (lf 747672311913824264) (lf 434217) (lf 434217)) (lf 123160269275294) (lf 3162439))) (node (node (node (lf 2483200005) (lf 1008922873824018516) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499043) (lf 9150548943038434689100) (lf 99517413499043) (lf 99517413499043)) (node (lf 14430036163) (lf 8191327228716233981974) (lf 14430036163) (lf 14430036163)) (lf 13282196226605860044840)) (node (node (lf 385055) (lf 6715389554328785485864) (lf 385055) (lf 385055)) (node (lf 92919941079177) (lf 1103464381204840456) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728595) (lf 8191210149419573297200) (lf 1728595) (lf 1728595)) (lf 135256306630866)) (node (node (lf 117110136283269) (lf 7896017206044386557996) (lf 117110136283269) (lf 117110136283269)) (node (lf 7583703085) (lf 1103486373316771876) (lf 7583703085) (lf 7583703085)) (lf 1549304248956297302) (lf 3162383)) (node (node (lf 121506840682637) (lf 1080962874132348980) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564735) (lf 7010429357724455305228) (lf 1564735) (lf 1564735)) (lf 9445746397716005191840) (lf 3277151))) (node (node (node (lf 581639) (lf 136347495645195) (lf 581639) (lf 581639)) (node (lf 8412526037914533249156) (lf 1080980466318393428) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14497120392) (lf 7010510433512864399392) (lf 14497120392) (lf 14497120392)) (lf 16175177957)) (node (node (lf 1140957193) (lf 9150395800859894513704) (lf 1140957193) (lf 1140957193)) (node (lf 12550774955) (lf 1103464381473275916) (lf 12550774955) (lf 12550774955)) (node (lf 48384216547396) (lf 7969885257028256448574) (lf 48384216547396) (lf 48384216547396)) (lf 16712130775)) (node (node (lf 118209782145171) (lf 8486466138791496826924) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691421747) (lf 134701986218032) (lf 3691421747) (lf 3691421747)) (lf 16711885013) (lf 3244315)) (node (node (lf 6375858207) (lf 8855274924974350483510) (lf 6375858207) (lf 6375858207)) (node (lf 516145) (lf 765688909446594572) (lf 516145) (lf 516145)) (lf 1876069) (lf 954848888546885643))) (node (node (node (lf 11342585993) (lf 8486258964412544385052) (lf 11342585993) (lf 11342585993)) (node (lf 127005875314855) (lf 8412724221582542372950) (lf 127005875314855) (lf 127005875314855)) (node (lf 112713566560397) (lf 8191327234213792120864) (lf 112713566560397) (lf 112713566560397)) (lf 16040911055)) (node (node (lf 1204243) (lf 8412634124301227360296) (lf 1204243) (lf 1204243)) (node (lf 95119232770189) (lf 1103473178103300116) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106488855) (lf 1071965570348154950) (lf 48934106488855) (lf 48934106488855)) (lf 2105589)) (node (node (lf 118757323341960) (lf 8412535051706494795828) (lf 118757323341960) (lf 118757323341960)) (node (lf 34638307581975) (lf 134704670638160) (lf 34638307581975) (lf 34638307581975)) (lf 14832738461) (lf 3195179)) (node (node (lf 10805829789) (lf 8855401025763917086774) (lf 10805829789) (lf 10805829789)) (node (lf 15235342531) (lf 891794097059708948) (lf 15235342531) (lf 15235342531)) (lf 61029942616103) (lf 1116985074618007563))))) (node (node (node (node (node (lf 548869) (lf 819754091852234759) (lf 548869) (lf 548869)) (node (lf 123705863938193) (lf 1080963973643976758) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042086981) (lf 5903651740395191353366) (lf 55531042086981) (lf 55531042086981)) (lf 4353927054535982596166)) (node (node (lf 614411) (lf 7527082315773431414812) (lf 614411) (lf 614411)) (node (lf 8486285992611741450374) (lf 8855464093750886432854) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062970472097415308) (lf 792723699739787300) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 62129856913457)) (node (node (lf 10403094675) (lf 8412670153098246389800) (lf 10403094675) (lf 10403094675)) (node (lf 1062946280693907596) (lf 134700107169812) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 4353827965996922093590) (lf 8781623067663315697738) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 1941725)) (node (node (lf 50029725442067) (lf 7822257255745224917044) (lf 50029725442067) (lf 50029725442067)) (node (lf 104465886920854) (lf 134704670769240) (lf 104465886920854) (lf 104465886920854)) (lf 6510338135) (lf 3211569))) (node (node (node (lf 1335443) (lf 1008906378532012043) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 8265105217603160948794) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311429) (lf 7969849206241004863510) (lf 125907840311429) (lf 125907840311429)) (lf 66527500755045)) (node (node (lf 112711552966797) (lf 8412679153700431380508) (lf 112711552966797) (lf 112711552966797)) (node (lf 26940786647049) (lf 8855464099248444571744) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714439) (lf 7969786166841337839658) (lf 16040714439) (lf 16040714439)) (lf 974931)) (node (node (lf 117108525670547) (lf 8855446054063609479208) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 134700510019610) (lf 12819243183) (lf 12819243183)) (lf 9076798002144061571270) (lf 3318163)) (node (node (lf 15944730714125) (lf 8855392017465150701620) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 8191210127429340741640) (lf 1531963) (lf 1531963)) (lf 53332690018337) (lf 3342663))) (node (node (node (lf 13221568645) (lf 1117009263874179083) (lf 13221568645) (lf 13221568645)) (node (lf 125905692598437) (lf 8855473095452583051340) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023044291) (lf 1071939182069088278) (lf 127008023044291) (lf 127008023044291)) (lf 16040681643)) (node (node (lf 1302673) (lf 9150359772062875484200) (lf 1302673) (lf 1302673)) (node (lf 92919873962120) (lf 1103475376321282056) (lf 92919873962120) (lf 92919873962120)) (node (lf 5839151123) (lf 8781541988576371720240) (lf 5839151123) (lf 5839151123)) (lf 2023543)) (node (node (lf 10256777031044682629126) (lf 6863008545114027376684) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 132503030849705) (lf 1103500666968145956) (lf 132503030849705) (lf 132503030849705)) (lf 15101272279) (lf 3326223)) (node (node (lf 990879889489035404) (lf 9150593965840568942644) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 516127) (lf 7969660049559096819724) (lf 516127) (lf 516127)) (lf 6913040483) (lf 3309929))) (node (node (node (lf 1122313) (lf 1117018060974129252) (lf 1122313) (lf 1122313)) (node (lf 56628540153895) (lf 9150593983432754987092) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758980291) (lf 792721502327144480) (lf 13758980291) (lf 13758980291)) (lf 15906480301)) (node (node (lf 5435957257) (lf 819747497198403624) (lf 5435957257) (lf 5435957257)) (node (lf 26941055131685) (lf 1103475376589717516) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112149942421) (lf 1071961172301447230) (lf 117112149942421) (lf 117112149942421)) (lf 1117028512710705334)) (node (node (lf 14563860629) (lf 9150593961442522431532) (lf 14563860629) (lf 14563860629)) (node (lf 3557187621) (lf 1103500668712976446) (lf 3557187621) (lf 3557187621)) (lf 52232909840411) (lf 3178789)) (node (node (lf 10671579287) (lf 9150503894947532996662) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 882782499758440460) (lf 1597507) (lf 1597507)) (lf 57181383196708) (lf 1035913683047514123)))) (node (node (node (node (lf 548875) (lf 98962086723595) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 8855446061760190873654) (lf 2617548835) (lf 2617548835)) (node (lf 15369543875) (lf 7969714098252183502870) (lf 15369543875) (lf 15369543875)) (lf 127008828350631)) (node (node (lf 42333143932933) (lf 8264952078723155656732) (lf 42333143932933) (lf 42333143932933)) (node (lf 1384489) (lf 9150666042126304673878) (lf 1384489) (lf 1384489)) (node (lf 6376005711) (lf 972867686445547556) (lf 6376005711) (lf 6376005711)) (lf 62129789796400)) (node (node (lf 14161240211) (lf 963862685274521640) (lf 14161240211) (lf 14161240211)) (node (lf 3288719403) (lf 1103469879702585366) (lf 3288719403) (lf 3288719403)) (node (lf 122610110881991) (lf 999917871512141912) (lf 122610110881991) (lf 122610110881991)) (lf 7919747134)) (node (node (lf 85232590831888008332066826) (lf 7822338320538517733428) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1107989974220062870) (lf 5460866824533992112136) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 6376054815) (lf 3277107))) (node (node (node (lf 1089541) (lf 102260621656075) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 9150548933142830039098) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687883331) (lf 891795194960723990) (lf 56630687883331) (lf 56630687883331)) (lf 66527500754985)) (node (node (lf 918828892453732493) (lf 9150593952646429409308) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 57727112224777) (lf 9150666047623862812768) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192781) (lf 7969885246033140170794) (lf 62128917192781) (lf 62128917192781)) (lf 64877763379250)) (node (node (lf 14295474325) (lf 9150611973642008690728) (lf 14295474325) (lf 14295474325)) (node (lf 16040452267) (lf 1103490771094913056) (lf 16040452267) (lf 16040452267)) (lf 9076798002144061472918) (lf 3227913)) (node (node (lf 15944663597068) (lf 8412679166894570913844) (lf 15944663597068) (lf 15944663597068)) (node (lf 34088820293658) (lf 5534689831825006821388) (lf 34088820293658) (lf 34088820293658)) (lf 53332622901280) (lf 3178833))) (node (node (node (lf 11074183301) (lf 1035945571099918422) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499013) (lf 8265105231896812109908) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564253833) (lf 792718203792261146) (lf 14564253833) (lf 14564253833)) (lf 130857723052202)) (node (node (lf 1433735) (lf 7822230227550390878248) (lf 1433735) (lf 1433735)) (node (lf 90067113590792198824411146) (lf 1103490769484300296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430134467) (lf 96764003221552) (lf 14430134467) (lf 14430134467)) (lf 8121147447)) (node (node (lf 10671546515) (lf 9150404810258172526636) (lf 10671546515) (lf 10671546515)) (node (lf 132503030800529) (lf 134701315129382) (lf 132503030800529) (lf 132503030800529)) (lf 1777879) (lf 3211543)) (node (node (lf 4228128799) (lf 8855473082258443518004) (lf 4228128799) (lf 4228128799)) (node (lf 105015911309471) (lf 675616916899020812) (lf 105015911309471) (lf 105015911309471)) (lf 15369789635) (lf 3309935))) (node (node (node (lf 1188972292462395396) (lf 1117024658043895920) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 88859811120682653817520134) (lf 8855473099850629562452) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921925) (lf 8191210140623480274976) (lf 44535388921925) (lf 44535388921925)) (lf 7584210991)) (node (node (lf 9731940489) (lf 8855256902879259574312) (lf 9731940489) (lf 9731940489)) (node (lf 26391299309604) (lf 1103492968776024076) (lf 26391299309604) (lf 26391299309604)) (node (lf 9003002018649834406036) (lf 1071961172301643838) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8121032793)) (node (node (lf 10805747849) (lf 9150620983040286703660) (lf 10805747849) (lf 10805747849)) (node (lf 16376045732) (lf 134703328395332) (lf 16376045732) (lf 16376045732)) (lf 50033282596890) (lf 3162407)) (node (node (lf 14966579351) (lf 8412670160794827784246) (lf 14966579351) (lf 14966579351)) (node (lf 5570617411) (lf 693635713455046676) (lf 5570617411) (lf 5570617411)) (lf 1099008066820260004) (lf 954855489039663144)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035926877187244043) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 9150611981338590085174) (lf 2886000675) (lf 2886000675)) (node (lf 14295867589) (lf 765694405394120726) (lf 14295867589) (lf 14295867589)) (lf 135805189808295)) (node (node (lf 81000834017446539126980612) (lf 6863008536317934354460) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57727112241189) (lf 1117015860944044122) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731147) (lf 792724800862027814) (lf 7449731147) (lf 7449731147)) (lf 141303419363505)) (node (node (lf 46732801187861) (lf 8855401018067335692328) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154468903) (lf 1103503964563554326) (lf 3154468903) (lf 3154468903)) (lf 135804250415255) (lf 17249018081)) (node (node (lf 837756402579759250) (lf 8412634130898297126964) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 450601) (lf 6272640657369000624136) (lf 450601) (lf 450601)) (lf 123160269340878) (lf 3326265))) (node (node (node (lf 4630585349) (lf 963886877550231636) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552483) (lf 9150620990736868098106) (lf 95119098552483) (lf 95119098552483)) (node (lf 12027736550504854511622) (lf 909809595080851478) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 66528037642281)) (node (node (lf 647185) (lf 9150620974244193681436) (lf 647185) (lf 647185)) (node (lf 7046766601) (lf 9150666050922397696102) (lf 7046766601) (lf 7046766601)) (node (lf 12396716465226540220432) (lf 8781623050071129653290) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2023651)) (node (node (lf 99516339626117) (lf 6715425585324827770924) (lf 99516339626117) (lf 99516339626117)) (node (lf 1450033) (lf 134700912672800) (lf 1450033) (lf 1450033)) (lf 66526426882133) (lf 3195149)) (node (node (lf 86322065875085) (lf 1008905279020679220) (lf 86322065875085) (lf 86322065875085)) (node (lf 12752216218) (lf 6124985642184786214924) (lf 12752216218) (lf 12752216218)) (lf 123709890961569) (lf 3342673))) (node (node (node (lf 73735) (lf 123151745499147) (lf 73735) (lf 73735)) (node (lf 6641602578041397330052) (lf 9150548947436481200212) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13289160840) (lf 972862187813601306) (lf 13289160840) (lf 13289160840)) (lf 1941733)) (node (node (lf 1695919) (lf 8412526037910170271784) (lf 1695919) (lf 1695919)) (node (lf 11745468587) (lf 134699302060040) (lf 11745468587) (lf 11745468587)) (node (lf 48933972369477) (lf 8781623053369664536624) (lf 48933972369477) (lf 48933972369477)) (lf 7986798679)) (node (node (lf 14429708439) (lf 8486457131592242069548) (lf 14429708439) (lf 14429708439)) (node (lf 1080961229026328720) (lf 134701583761450) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 15101272277) (lf 3326231)) (node (node (lf 6375596059) (lf 837769592289312822) (lf 6375596059) (lf 6375596059)) (node (lf 105015844126878) (lf 7969732107153134878732) (lf 105015844126878) (lf 105015844126878)) (lf 15504007331) (lf 3219847))) (node (node (node (lf 11342520453) (lf 6862945485923151052828) (lf 11342520453) (lf 11342520453)) (node (lf 127004935774371) (lf 1035945568885227606) (lf 127004935774371) (lf 127004935774371)) (node (lf 43985633099844) (lf 7969903254934091546656) (lf 43985633099844) (lf 43985633099844)) (lf 16175194287)) (node (node (lf 11879456905) (lf 9150422822457658785832) (lf 11879456905) (lf 11879456905)) (node (lf 97318390292645) (lf 134699570495500) (lf 97318390292645) (lf 97318390292645)) (node (lf 1761367) (lf 972886378143219782) (lf 1761367) (lf 1761367)) (lf 1153058410315284696)) (node (node (lf 87970997764232) (lf 7896026217641687826484) (lf 87970997764232) (lf 87970997764232)) (node (lf 4228309031) (lf 134703462809670) (lf 4228309031) (lf 4228309031)) (lf 15101304989) (lf 3309863)) (node (node (lf 6509830175) (lf 963870381855916086) (lf 6509830175) (lf 6509830175)) (node (lf 15235326147) (lf 792714905257377812) (lf 15235326147) (lf 15235326147)) (lf 1892455) (lf 1008898681950502923)))) (node (node (node (node (lf 1597573) (lf 954863185621057590) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 7896161328929044070458) (lf 11476983971) (lf 11476983971)) (node (lf 14295801989) (lf 7969786155846221561878) (lf 14295801989) (lf 14295801989)) (lf 1108012517094375590)) (node (node (lf 112711552868493) (lf 8412670146501176623132) (lf 112711552868493) (lf 112711552868493)) (node (lf 2751782921) (lf 1080990361923141722) (lf 2751782921) (lf 2751782921)) (node (lf 13893198023) (lf 8781505954281794551846) (lf 13893198023) (lf 13893198023)) (lf 1153054011731837104)) (node (node (lf 10537312403) (lf 1035920280117788712) (lf 10537312403) (lf 10537312403)) (node (lf 7449468967) (lf 1103475377529241626) (lf 7449468967) (lf 7449468967)) (lf 135804653068487) (lf 3187075)) (node (node (lf 102265185853586) (lf 7896161325630509187124) (lf 102265185853586) (lf 102265185853586)) (node (lf 991285) (lf 7969786148149640167432) (lf 991285) (lf 991285)) (lf 1008928926440472734) (lf 3211591))) (node (node (node (lf 4630814725) (lf 1026937272333533268) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565667) (lf 9150593979034708475980) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503777987) (lf 972859989864153110) (lf 15503777987) (lf 15503777987)) (lf 13282196226605860028456)) (node (node (lf 647199) (lf 7822194198753371848744) (lf 647199) (lf 647199)) (node (lf 97318121824393) (lf 1103466580228128776) (lf 97318121824393) (lf 97318121824393)) (node (lf 5839167571) (lf 855780693203468336) (lf 5839167571) (lf 5839167571)) (lf 2040053)) (node (node (lf 7822230220957683957892) (lf 8264952087519248678956) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7583703081) (lf 1103489671851704356) (lf 7583703081) (lf 7583703081)) (lf 123709622509781) (lf 3211535)) (node (node (lf 720662262378037388) (lf 1116991671688183860) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4228341815) (lf 7231790286609372577804) (lf 4228341815) (lf 4228341815)) (lf 1153045214564941984) (lf 3318163))) (node (node (node (lf 1122439) (lf 1035951066443415563) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 1117009263874228308) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 7969741125347505913888) (lf 1663051) (lf 1663051)) (lf 16175177933)) (node (node (lf 2214731789) (lf 6863008542915004121128) (lf 2214731789) (lf 2214731789)) (node (lf 12550791339) (lf 1103466580496564236) (lf 12550791339) (lf 12550791339)) (node (lf 48384216547348) (lf 891817186803892286) (lf 48384216547348) (lf 48384216547348)) (lf 16712130743)) (node (node (lf 118209782210711) (lf 9150548925446248644652) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959857203) (lf 1103500667773452336) (lf 3959857203) (lf 3959857203)) (lf 16711950553) (lf 3277083)) (node (node (lf 10805829787) (lf 9150422830154240180278) (lf 10805829787) (lf 10805829787)) (node (lf 516129) (lf 7969786150348663422988) (lf 516129) (lf 516129)) (lf 57731139018789) (lf 963856091224653852))) (node (node (node (lf 1384585) (lf 8855193845887406506012) (lf 1384585) (lf 1384585)) (node (lf 100617059360931) (lf 8486511197877514797142) (lf 100617059360931) (lf 100617059360931)) (node (lf 1062970472097464516) (lf 972865487422292000) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16040911023)) (node (node (lf 1543675923) (lf 8486421100596199784488) (lf 1543675923) (lf 1543675923)) (node (lf 130303739125925) (lf 1103475377126588436) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232641470535) (lf 972888576092667978) (lf 52232641470535) (lf 52232641470535)) (lf 2105581)) (node (node (lf 118757994446984) (lf 8486322028001467220020) (lf 118757994446984) (lf 118757994446984)) (node (lf 105015642742935) (lf 134705073340496) (lf 105015642742935) (lf 105015642742935)) (lf 1008927826794610844) (lf 3244331)) (node (node (lf 123705863954589) (lf 9150548930943806783542) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161633475) (lf 909808493958610964) (lf 14161633475) (lf 14161633475)) (lf 65427989127239) (lf 810742494416699403))))))
set_option maxRecDepth 524288 in
private def p36048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1afc37a4e878db636021b7c6c506dd34760318d1c8347020c08081a303193a162ec802c8de7199c182454d8a9a1b743794e838cce11fa038c0e500e1112603284489d030a6c07287769cff074c73ec37b0eed39ee20584028f5b1e643d647598faa1d6273cc029085539de18483509ceb078406c4e73805610aa738c151022139be10c825a9cdb11142964ded87da37b23bec77d05a939ae50383991545396636a86ae8e87016c72c40c38e86030a734c5610b85276e1e089da912f0f0c44b4e67894e03623a8c0f701b11d2e0b685268e831f343a5473d80ae030c02b873d0e821f543e9872b0ea201a40a2828f06ea0a12732c0851be1398e06c80f301f2071a730c79d0e55397e02b80870e4e378a72ec0570e5601c26e9cdd3018536a618b8da88f571f5c3d54e5b8646036272cc37704e501b602b80c30e7a1f54395806d000a098272bc34d01b1395602680aa80d7015c03584309bab030c6ea81469ca7151c2e14e5181e6393e031832501b139160ea80831c8939362d184b49c97012c0584e498b4612e2723c37d0eed3916081837d1be1390e06583589c830dd41ed4e3f8062025a71ec72f0efd38be07284931c5d378e24580571bc538ee02b84329c73030c39e87d50f5e12da035c00700d51d1e3a380c29c6f01340544e3580ae051a719c5a91a7938c639787b29c5f0ad4391c0570e4538b639e80c29c57015c038426184c209b246fc3c111bd38a639787889c4f36940384e2580ae01aa711c057006e01aa6eec5a9097136e634183588eef015c6ee87bf0eee09ac00880051b71377602b87330eaa37726e9cdd304e136ee00b80c31b761c823c0c7bf0f011e9e3cc87a69c43086c12b473f8e7e030a6dec3ab018636f40c64d3d818612e469e873c9c3f0ca434c4e1d81e60d4270dc04f1c33086412b4e1580ae037470a4e17818e0d4270ac09300d6384e3978738859f0eac1674e118986160c2b54d9f80c6367a707c085059d383619283508e771edc3cc873a9c1703cc18083509bdf03cc1808dee9c130c941424d9f864a367a703cdd70efd1d163a280c29c0b0d7c1d74e038da638062c387109bff07a41ed4dfd820e067a6fdc33507ad0d861b083cb075d37360788dcc9bf30e340f683d69bef12a42ce476f81de1dba6fac0c71b451df60618dbb0ef91dee3ea877a9be7085c30282728ee71f4c3b9472f8fa61cba6f8c059018637540a647878efa1e1c1a047378fae1cda3c2c785068137be02580a89bcb1f5c3be4dd39ba61dca6e7c05b1bc9220e02680ac8edf010405447299106224c11788b08e4f1e9c06187290e8d1c7e3b787770e3e1c9c39587a51b9d1e863a080c28e47030c39e87410e3e1c8c39587a11b9f373c0364ded818610cc3a08deb8fa61e826f4c7770f7e1e926f3c4a10b41379610b826c9bc70fb42194de187da140421c4ddf80b2039415880c30e7a1d0438f87230e561d446eec069000605123c3c7d70f0d376e0f183d69bb337540614dd19ba2030a6ebc7d30ea137563a88dd38fa61d026e8c7431ac205123c5c7270f15373e00384329b9b06e46d1474d8faa1d326e5c059006a038c6e4c0691b4b030c6d2872a8ebf1f343af4dc783d20f5a6e2c32d07ad36d66da876e9b87074c0a24dc18faa1dba3adc7d70eb5366e0638d9a8f3b1f543ce4dbf818636f63ad8dbb8fae1cfa3a9c7530f9a1dd26dcc14500d236de3a68db58faa1caa3a4c7d70e9136ce3b38db1842236be1b5803d046536b639387769b570cc41c642618eee030c393874484b3096400e82609b53085c1354da78216067a3c2c0c30f0a36963ea873c9b4701240544da180c60cc46cfc21905093676031833104320a1a6cdc0c907ad3666364870e9b2f106423f43d5894a16821e9c3d501a60f4a6cac6e502b20e2a6c9c6c3082e15e427646f78d86150c37b4d9184421af26c7c11302f936360ac838c9b1702742434d89831206aa6c3c6c90e21361609683718d8a0dc237cc6bf0a9a1be26c1c6df1af9360635f87150de535fe1cf89409afb1afc37c4d7b9ab600b26bcc6d30e2135de36a87109aeb04b435f83709ae7080c09781c09ae31b0c26485450af604bc2774d6f8d8604d41b84d6d81f20d423cdc6bf0de51c7619682e28813102400b879b0faa1c726b5c6c10bda1c1c2764d6984360eea6b3c5210a320442521c3f90a5d29065208a430c4a18c45244a439496189c5234a41948a290c3158a408df71c5c37d4d658ede1f543c24d638f4635863e687529abf07942ce4d5d81a200b26adc21d0d79356634c86a30652355e25480d89aab04242694d538aea12126a8c6b70d7614aa6a7c1e50b31353636d86f89a970fd41fb86bc9a9315d42434d47818a03341054d458d7e1bea6a1c0d30415350607c83569a7f1e7469ec7d50f5d34ee090823d005934e619486808a5f127c23545298a5e1ae4294459b8d8a092c2fa45978b3603542cb4d37899e134435a836f1a6b0954120802c9a6715f43844d31843e0b8a697c5750e1134b635c81e703d20e2a695c6151a3934a6084810f0381349e08781989a4b1aec35c861f0c320ccc1424a5594aa299429b8a8094ab14e429d8a549a47132c266802c9a430cf43494d1f86c20efc1d64d1d843e0cac1464d1b8b06346626185689a2f0e641d188e90a72239268ac399074623ba689c33d05dd) (ReplayFast.packedGroup 6 0x2b21a9c35b01920d4a7a0c57d014e071a79ccf391e82237431989cc9e8318dc31888d69e73274c46d863513953cd62548d388ac7158c37d4c1386f2304a794c5c70bc521b625f853509bd217e335870e90b70f0c6bb48418ae613b241ac6df0ff31c5437a47e7820e065a2aac7f910da155438b8f3910bd155641a87e7010602040d681f50aaa3ce442f8f290b8520d679c885f0aee155442d8083010e020478f88411e6a364c2768f7510693ce604380831e82216a793c4ed0d7617b22aac85b0ff221b404180871e86217c2aa8f2690d30cb41ec48658caa1c2240bc6dd0f351fe63fc8f7d1082216c04180870ae63d0442f47f99e723df442087f90a663cd427747f99efa210440b88651e721b24378863110d219543fc885f0ae6154c38c8f6509de16e434c84c903ca19d42d047f9902e219436486f10c6a1fe47be88410ab63d8c0fa885b0b0a16ba7bec083010e3c7c42d4f7b810e020420384789ef3161c7018f7787be16ba7bac40508f115c62c685709ee7029c2434f718dca0e2a7b7c41d1ed7132427848179e720e8c1cf87f91ed6205a7b6c41d09e93dae12583729ed303e42dc81e51ab13d9e38c87089ecb1c642e14f639e723d8603f81809ebf13242774f5d8aa613b27adc4230be53d66128836e9e73216c0898083010e020478f81af1e7221027abc2dd07753d5629b84de9ea717343254f5187820ec27a7c3bd076d3d362a78f4b80fe11727a4c54f0a553d1e37281591e8b15142954d6b883a35aa79ccf390fcd3d0e04180871e8316142b64f358106021c25e8f349e7f020c0438f1e9e7b0f7c3884f3982763ce279dc5d10b9e00b279cc39f102d3cde04080851e61395e1a28e569e6b15bc42d4f33825e13ba798c33d05e13cbe08b81ae9e5b092c1b74f2b8aa616e2794c083010e15cc42d8f279e3e2102792c2dd0c993c8e16e83b49e43020c04081f903593c7e260856e9bff0cb41d98dfe9e3b016c3d28deb1b5a1e84006826c9e3703c406c4f198036095a78bc3ed1e2b10cc789ce6100d1081e25281df0a32349c10385989e231b14360825c9e1f174c3254f0d8aee071a785c03708663c267308e249e0f079c08581969e0b1a142fd86709e070de40a245c18ac216ee2e087010b753c0637d820a9dff07641be81448a23058428881809dfb041c0ef81b3032d3bee1b882589df3038401d8475012d3bde377863c9d67195c759478785ce08443c34de99bd236a23bfc317042e0eac1be877e9deb151c2dc4ef389f60532742c5db1d093bc630586110d793bbe6e08da89ddb15ec3844eeb864e0d5a774c3fd07f61af26dec085063236f23bec08506320eac3be4ee78aea11fa6dacdb504d93b9614f8da89dc700d4037477f8efe0b52770c10100793b7e25284489dbb01840f680d89db70a7c7154ed9806211d47128e1301293b5e39a87b709713b5632c86509da717342f64ed186520d42767c3771b5139d60308e749d9b171c2f24ecb80623892764c5790e113b1e1dd83d69d8b0dc412e4d5783e2355a761c5410992364a760c3e908613afe33a80d88ec704140b0411b83f6025439b8762807b00f41b5811a9d7b09b475dc01508653ae62548ea09d6f0e0c35e4eb5862217f434386709aaf0cd46ab4eb38b9a19426f4cde9086d3ac62e9861e9d5f19543284ead86f6370a755c35f07593aa623a80949d4f15e42774ea58b5607ea751c50102993a8619a86809d3f11b425b4e9d8ca217342ed825e9d370fc42244e2f89ee17dc224477f9c5e1dfa74cc6011d2f0fa42194e95866a399a3c3c30f0f0e0b42749c6590e113a46013837104bd3a3e1bd8da90ea6370a746c74d1b853a2e1d383d09d13196c1834e5f9b6e01a2722ce3d00d138fe0348db71b8538ee19a83d89c6b1c546a24e2f8ee636a2716c26b1b5a1ccc0344e158e5e01a2038c05700e11cf6031873c84c3016c1304dd380b6374a6f9c0871c5d37862498e5e8e3f017438f4dcb839a372a69dc1311a750b3e04282ce9bbb123c6ee47d7863a39123eac05d1be51f4e24a8de08fa3020470a47cf839a38d23e6c48d1c751f2e0408e3e80d3015c034406f80ae01ba0c6c083031909ae02d826a812f020404b42d1810a0b420c7c083031d06460418190886b017421a443380ba10ca049c08101251186043846088630174218443980ba10e221bc05d086d09be02d826e84e7016c139426d80b609b2138c05b04e1053602c814c828f01640a3414980b205220a5c0590295051602c8144812b020404a42d5810a0b52231c08708c50b4e04282d28a9b1afc2a647c58fa61f123e4c7d51c591f1e3ea87ca8f531f543d447998f321f423e0c7990f911efe3cc87c08f771e643dd47b78f321eda3dec7bf0f9d1ee63df87c68f2b1efc3ca476d8f7e1db21b1c7cd06c51e4e3e687bc8f1f1f343dc47698f9a1e4a390c7d70e411c963eb876886c71e3c1b140178e4a005a390c721002d36a602d8da89b87040c02c8dc29ae715ec6b941a38396068a704c0631c111bde36e86f68df71afc37d4d4d8d7e35322f7c6c10bdd34ae0318d2a850b018c142428d80c60a32144c06305110a1e03182868517018c14544ef8d8613ba0b0c06102c117b636085ec8beb1b042fa45f18d8217c22f9c6c10be513d636184f489e31b0c27844ed8d8613b2279c6c309e50dce36283728deb)) (q (ReplayFast.packedGroup 6 0x38e2885c3a311ad442638c85bea20f13047e350a3a14605fa882c39110550eb61e083ac945b0f045165103878228ca880c989135e43fe1e08e02a1fb3b740bd50fb80a6121a87cc39f21ef0e4450b4427884e43d612985f2a1e7106422b50f1873e2ad2877c8b9022e29ca876c3a311b543ae3358fa6a1d3077c06c4dd980b23762873c32f0d3943960bd845102ed438e083813ea1c326041cc89d2a1bf07e40d550dd8836121a86dcb37171616a45c04b85970a16942d58b34a1b314ec29a89b4a1af0e644044b85966616a45c250d583be082a816c0e7205914460f785109b7b07546de477d83aa1df273fc29f1cfd3a460828e90a1a7039c846411b81be046a81cc7032071181e368860680d7039c0354e7d853e39f27d9c05b1f653c4e0738f129e0b126c7824e8186223a026f0c0e71bc1141e3668506a1a300cc03450718cb641c20c8c1d703214036361900c9de7076c7794fb1806a3ec27dcc49b1f713aa60708ea89f4b0c9c7d24fbb83ca3eea781c1d91e0515c62618570a19f1c6435150cd8cbe1a8a76cc0e11db10b3e18c82ce9bbb03ac6ee50cb892e118a3eac31b0fa91f4e02e87d28fa300c43e84f5d8ae63d7270cc2bd1c3143260f581989ee715f47b950c78c4a3ca27c9c3331f2543160f88e3a9ea7195c7a945498e2e1522861c1eb1a4d34c61958d30a183012c12f50bf8c0a1c7a85ec3f908ad42ee25490b9865e036285bc5651a893f261168fc8a16b1b4c38650b38a8213b2858c54f0a5142be192828aa15b009c00d825ca15708641444f159e2a09ba854c5cd0cae17ba7cccf990c99429e072871ea14b36dc7124e19808a38626cfc2bb1b3d428e3b181808e3f3c5438f50a1841e0a4c135509f895242760f8859c8d43085c350509b809e04fa283c537097e141a84cc57309dd425e07c85baa12b1b8c2e58618a1270b0407b835891fb0e8c47e50918dca14841c6508f94e2101c52440938062024a1eac51907a942362d584b8a117086c12d50898d7a352c843c5d70059421629d86f0a1070c741bb8dd2812703740498068a103038c034507f8cb21764233864aa0fb0d443308358a0f715dc83cc71920ad41de30e8619070a1b840b0507583da0f62839c219051941c616e8304a0df0c4c076868b1a7941b6836883d0a7220da836c53b0a6e2122817c605205d41ae2be81c6a0d31ad43588530a0cf06d405550658982137208dc0390235418e1ba8dfea0c3076c82fc501028d3c46032801900463c445a0411b8352046a82ec06500c61b8430f47bf8b221efc3ab46078cd6181a82dc66b07863e9a3e5c46d0f95416610b82609b9f0c5c6e750578cc21c2282ac7a31bd635843d0800b028d414e2e585eea0a31aec35b852ca09f171c2f04621863a391a30ec6210d6e1872826c1cd175d412e3a68144a0931b243864f738cce3dca823c3c11b0d3ede0e98fb69e2b00540028f14a08b1594714504388da10aa820c65d0bd93c2e25f84dc9c53019402f845a97570fa47854ba99c520d025cac06500c2017c5d58b9509fa2ea264ec3c319393fa61e18fe88ea709cc3a9814ca07f0bdc1a8503d80c601841c6503b8b96187a5d1c29f174540e6788830880d71cc43d1806aa06f191c3248618a06b0c44130471f8e3e09b2819c6bb044540c6107902f863e09b2816c4b51c2b38543d9502b803e00940158d2309e140a633e90278ba61862812c47d20470fcc23550219b220a120c8c5670321407e0e98103029940760ec80ff1e05406e20086bca03303141f9805100591a8618b827289d3014421584e908b51a7634e86ff0d41405e086851d02c140563cc86709f973f2c3385013873e26ca808c06101b1403e36586f0a01b1324805c6e50d7940262ac8d92a00f15dc2df500583c63e3a801c6c90de1400635484d90bc93ffe38381c3038201240564ffd8b9617b223dc09108f53fee37285269ff316142b44ff78cce029c1834ff5881e10840164e79803639e27f9c22b06720bd27f8c04d01613fbe19b868e9b6b36d40344fed80fe0b2a60acc2d06ee30527f5c5c70d5d3fa6614837b19393f9e25785ac9fcb157c3cd45498a92205a7f1c6a906e63f8608984e09fbf01fc0be4fdd8afa12127edc6690ca53f662ad84ee9faf19a43874fd580fe153c22284589fa701fc0bf4fd1822607127e7c6e11cd93f362b9853f1ebd3f2e3de87449f9318cc2f14f1789263c5a7e3c5850ad53f166288c6d034a2f8a709c0311c4a384c3e54fc38656087c1434fc19b6e05127dfc32504320aec1434fbd810a0c3c3a24fbb8b6a167a7dcc605086d3ede0818dd49f6b021c24a87c89f670c740ee87a09f630a5410782329f5f04c41b94fad8a3a0fec2244fab81e60be40564fa983d20ecc0cb4fa78da21c3a7d2c0f91f47078c06c4fa181f23e7e0f280d8992f0c8c17b8ba184360b8a5cecb9d17420a7c64b4b9d85660a641588b9c9f3b10f40164f9b88e211bc5df4f099e1210c27ccc6530cb211aa7cbc0f117893c4e2468f13086d3e5623880949f27185414640939c26024a7c8c0e7091637527c7c32d01b13e3632c864c9f1703fc0818bb09bab01646ea4f8980a600b27c3c5d51f0b1b8c35e4f83861e084417382d09f03126c2fd84329eff079c08581609bb307346ec814a87a30cb41e84f7d87661c727bac3bd1ec70b341da435b81e6) (q (ReplayFast.packedGroup 6 0x356297fc6d30daa27fa97ec6db1fc94bee06585a0a5f31b7c7f2c7171fc94bde1028e68a5eb13042618a56a5e715ec27752f1a38a4bbe29c8a509fb304bc7ec52ed8d161e12975c0ad03854ba637086bd210f175484352e7a26a15aa912d22500594b9613a92e0a5bf044c96f52e383ea16ba970c07f058d4b7e20284f4a5bb15047af52db8472092401652d98dc609f42ea843f0c3d4b5e1cc88e6a5ab0e6447152d388be15a2968c65f0d314b3e3728d8ca59b133c2ea920ea5970e7c4e0497d87320e7c4be49a3873e268a8c6d18d138d470e1cf91c2a2ab0e7c8aa52c980fe116289cd13913a546b68d6899ca31346244df52c78c4e18d449252c5877a45ba961c2cd05dd4b067748456a51f060c947506b814641aa95fc5810e21474638a91d0a57b1a9c2b552bb895e16c295cc33f0c661a3a95bc4050bc94ad636f92b38aca35f253cc5850b0e29e27bac33d07ca3dd49538d12a56304bc2ae84eea55f1ae46be52ad8256028c0e2426784ce1822955c41724a5399e0328e66a553060c70852a7844a0dba952cee908914a8e295852d094a1672950c40520814a7e2678d3491c30e8c4704403899e10f4201529d86761a3a94dc4cf0d794a66260853b252f137c0898370a52b49d4949c04d03894a461c88a06a51f0edc43480c703c63ffa434c3bb10d20eda946c33d0d1d4a2e1de90eaa51319ac34746f98dba1be2943c7150a99365e3318d969eef3ddc6c352798dc249e2942c5cb241d4a0e222845aa503172c2f8527f888a451293ec6e324f149ee32e9052a4f3111430f5277898215aa93ac1c1038a03c405652738d4e1372938c6c10b963e12937c24d0be923261cc83a3119149b636786cb13e149ae19d82ee872727d41c9890c872b0e841ca88e2a4d3017c030817ea4cf018402f817ca4cb10749294d738af604bc6b988830389498e09d8370a4c31bfc2f6525f8b0e16144d5525d83c607027c8c0871f21496e10181c701de05e292cc6630bd9495e1cf925587220e7447850b3899242ca85ac5872169494e2bd812f0ab613d2928c6e304fa172c30d524f8b1a42d2926c6df0aba35f2925c66b0c561a32924c39f2319491e20e9214a48b07c41db51418cc64502921c6c10cc634ca920c55d1a9948fe1de92029fa302247e8523d8aca353291dc6dd1af948e61de8e02a46f0cf43485235845e179a8f5c6d10cd647aa919c1b3033148c632e85f4a2d716148b5522f864a1a6a916c6ab06d948ae29985aea45307e41f252278b0a216a912c6e30bae1af2911c04901e602a2910c58d0b0a2a0a90fc3a311a147de8fb8107077548761e18710a2db035c8b6521b80fe115a906c573241948662c68a7ca42f174411d85eea42b19747fe52138ba208fc2f752118722253a907c6e10d79483638c8f2aa1131b8c8444f4f83063d3a200c65d0801482e2609209897e29ea903c1f507c9362e2be8d8aa40b198434c5007840a401a8dad1b50e19480e13e9148a4030da435751ff86d2400435751fd873a24828fdc07f08b547e61d188d2941714ec50551f78776460c0cc51f58d621acc30c51f38aea16e28f8c6690d3947be2808bc8a3db1ee43d251eb8b0e1c328f4c39f1139479e29d89c2a3cb10147a54e1f9c3e1a8a8f1c6e30719360636e8d80a3c31dbc22e51df869e03628eec34f0d3944ee89d836ca3b71b940ac852aa3b302240d851d7869e0d1c06c51d58dc2474e2228526a3a31b8c37a51cf82b209f4372838ca39b14cc22951cb864a0afc07b83509cb30d7472c501b87fe406a8e4c1830775471e829861d0d3a42546cf51c58a6e14ec53e51c3873224da8e0cfd70d3146fe1ae836ca37b024417951bb812211e28c7c04b0155455e8ab918f1351455e1cf91568d5b1ab41b6518b873e462a8c6c3911421444e889839f231946e68be88948d5b1ab427051b7866e0f928dac6690d3146ce2c38d86a3630d2c34e51af8c4e400a8d6c39113cd46ae1ce8900a3530e8c46651a789461a7a8d2cff50bd9468e25f84e0a343101c271519f897e137a8cec1f90a6a464a8cdc4bf2333101c26e51978a76400a8cac1f92327161c2d7519188a6011c22d518f872227d28c6c39d1251462e1c8889ca3130e44504518791ba0e5c4c1518583320eea8c1c3cf076946061da81e9077545fe36486d1156545f61ce8880a2f716143885179877645de1da81e9033145d619a869e902b0cd434e47d98fb23c8440a51738b8a17b28b8c58d0ad145be369858d0e2145b606a83d8a2d7161c53a5169865a371a8b3c39d126945961d188cea2c7007c12e51618d7e1c5c384515f899e00b28aec4e309ba0dac800515b82b242c28acc6d507861c3a8abc39912e945561cc8978a2a707f406c515188323dca8a7c4051ee545361498608880310048a5c3f30bd945263718388a28f18ac80751458dc218628a1c3bd0e1d450620c8ffca27f091c2f7513d83ce042c0cc513b8d5a137a89cc391143944de1cc897aa26b060c1db513383f206c2898c5c70c4a1782897c4c109c144b6368866b0e1944ae1e7838aa2530b2417b82c6a24f1b6c30c5125873a0e444775123863a39f2526c5850b0e2932890c7010d31447e1e18e02a23b00b488dc4d10d79446638c8698a22f13047fc51158b1a29fa889c8d50746271a888c1f90b5d443e08b81b0a21b0e444ff4e3981da) (ReplayFast.packedGroup 6 0x5e1f5803f002d4f5e0db8198a787015c6e4532386e2095a984c2bd24d308641424ee586f63b9289fc48d09fa3b02882c32b01b1435e24983ed08613a8e08590c89a8f074c0a34ca183b63a8a64ec65b0b9a44fa62cc5cd0c9930f6072806897d710743328ffc90931cc47124825909220940318061073e0e641c68808972b174c7924849904a21240318061071a4c22424c56500c2017c0be80d1019a167c40980210032212409f8c9d0b0e2e5482293c300c230f40318ca100be05fc14f837b036606e462c8beb01ba00c471f4c9d904a20340318061071a0e444104849819a0314030805f025e082c0bf4825a08a21246a388250a6649a2424c82510921ae464e906d8a663ccc8364c9d90262094424853b0dca0e646b8881e90932094299806100be21246a3817e9093209435c93d70a663ccc9e14825a646435c41290450d8e32744248cf5108932769918825208a435c06884f7019a167c8828c9d00c601844098e03077a0e1a64ec0cf019a018c41583d919394416412904521ae206c88286c70dc621ac302870c9093435c41293230ab6034427b80cd0b3e41144245323a1ae41149eb4825a1ae204c99193d70dbe1b74412839110194f5e40d88530dca4412991c5871025435e1cf93231026435c372858710194c8e0318061073e0e649918808a7ab03fc2638504a7a7117c3254f338af63cca9e8c1891c213f662bd8fd899eb12fc281484980ca018c0308ca1187a33d436387110e1a0df4302882b0dc621aa41ec41d208120962c388209027204c424883d104a1b9481e53cf84960b1a9e6c06300c24f2e35b838c90c30d7c357483da08a0e644304813a08a218440993cb107a05c49e6483da79614cc030805f02ee044c09a919f10794f36030805f02ee36146a353cb80c2017c0bf817d279604b46a353cba08a2184409c39f10254f26371838ea78f1b8c81e4f258cb63c929e2c40508ad4f0e27b906d108a14d443052b18c2a4d3a740c37b1d01446e32a911aa42715ec9584f5b8cc63d6a82ac6652425374602c8dd08907016482a448189061c1c2404f09839a4dd2035c06b1ac21f3c00980031e113ede0418fb6a78301146bd53bf888a4ef62a7845aa77717b490b8ff4a773155c84c53b7867a0f929dac24306dd4ece1948fa0a76301fc0ac854f02f945ce26f84dd06d210148b986aea75f16146bb41ff8e3216e42e181ff1ab14eb60a8838ca7571ae408853a9868e4e9e33b869ca71b00b408f819509a24e329d2c0ef015910562e784150bd931be6378cbb07c631b25efc0c704062f7a89bd249226d4e8e372852ca7430e1c15d85ef273f1adc1c5539d84ea088a98fc6c9263d4e6e30986bca73305cc164539783e20f5a9cac6e30c3d4e4e0ab817ea6d315ec691936900594e460ef819e94b3488452c8a96a71f00b40ca83b6a71b054c088529b8dca4a6a738c11f1ce14e2e2c385aca71306cc9c3c3b703c621a28d5d1ab13394e168fe89bea707095c9c0c219259d4dfe33b937d0d3d446e339864c994f1b8488d4c838cba17ba5efc19f03852f6e0ca812503892f5e5eb8ca717be0bac6444bd797ae0b9c1768bda97af2f5c1748c82928f0f0c1e08946875f0f041d74ea981ae3aa29bec323065219329bdc32305c54d4e2e685ef26a6014c2f64e1781a6385a754c0cb06a100ee01d8ea89e33009c78c537987e600b29bbc14700161f229bac0ff028d4a7e1ff846aa0171b0480586c1268a4a7a65ec7111aee32f297dc0c725f54dce334864ca6e324cc1ce89d0a63f1b4c98f536f82b24b3c7b8936d86620a1a9b5c5011f6d334e2e6865d1ea6194410d935698fb31f467483e119a5482697a920914bd4da69a18127032a04440b581c0a6cf064c1e781fd02aa07ca9acd3591a69237e1e188dea6cb19749ab8f52a6c726d49b0c39d123145961cf9164a6bf32ec64682e719594d761e08a24a6b7043435e5359824a0dc29abc6510cee0b8a9aac12500594d4e2e686511c4217ba28bc1ef02fd143628b850d0d794d460a88178a69f0ccc143534d836a06dc0c0534b8e1a1c4c36883c1146d4d261cf921e94b3161c53d4a4d949a2962465c39f0746232a9a3c3c10e214d16372911aa68715ec691802d024e13ba7b3c5771ecd4d063898fa715421614556533f814e3f7299ec159070d4cee0968372a67308142dd4cbd8da2286a637c3dd07be318a52cca4f0b1a2962487c5870b0a243a632cc6507ba0f8c6374c65997a0f7c6325337921a0e744d4533587860f044ef4b9d973a0adc15982a117314cce08486bca5ff1b2497f51538406454a998c1c302e20712997c1ef070d1df610b877ca30f0f04875514b9192461a213c5cd0cb60b7432686510946109c8a5846aa4ab0e5c4c05187a4aa461a921c9d3067e2372213c5cd0cb60b74328864d014e15f492184271fee119c18483290d2e091c11f8359018a03e40168195038523261cf88c8a65b0e7c4d5532b894a116a462c63511894ca61cf899ea64f10f422d53258f6e12da991c387077a361a990c6270c62273a98fc6d115194c7606480c707b14c6e4b7822f13a14c66117822d118d4c5e10285c2a62b1c6497bc57725ed470636491c0a6270c9c1ec53118dc6186a987d2db06dd4c362b08f64a61725c411789d2a613441440d53078d720e32982c07f2607158422e530183e2)))) (q (q (ReplayFast.packedGroup 6 0x47ec220843d088a477c0ab8521117203648ee94529deb14cc45291df03fe4b1c77a51df8d621ad403080650a593bd629986b10dfa1c0c35a91fb094e10f4a2e852b02ae22e4a2991df0d4522e635885330d6a14ac0ab81131dea189403f845d0dfa1afc38180d928be51848a980f90d4622e2a30c7050d7e071c07d834f1171517e36086fd0d7e1b0c381804d01e610ac351809d11713bd635885330d6a14ac0ab81130e0a1b0437e86bf0d8629c445b84db01b23bd48a981c7013202745568b8508562dbaa2ed1fb00fe044ca2bc52102f95156a0594538d7e1b0c36294530c4a29cc08b89d2a8a71afc36186c514e2045c4e8540b916e189445c4a4fa2a6293a963c8a527da07fa527c705038e514c06c48a583fe14cc08986c10d7e1b0c36286ef136a295c5448853022e22ac03f8181114a2a3c3128a8d149e454c7b4c44308b5293e35f86c5136a1acc358827b0c360cd41c4910c914b1afc03f818110a61bf4381887d1c3e454a43ec6fd0e061a64253845a907f0d1c13c82c8901b1b0453e8813101a189ca2b8a7e8feb1c1437e8703107d1fbe9d9869883ff14cc38286c10d7e1c0c36287ef0fea21f43f888d11232244c08b853b0c6221e448881ff122d21f629986c10d7e1b1443e89b51512214c08b86290c6622ac5468a8f114a2a0ca2b8597170a29645bf48a58e0a1c0c0ffc83703fd21f629987050d821bf4381853b0c6e18d453e8a87109a20fe8678f691ec91fd635f86c3114a295a3f7c5330fde20fc527853b0fea1fbc36086bf0d8a21f408b8f3911ae502c31388d890fb1b0443d86310c4e21fca05887c8feb1c1437e93170d821fd44919455258d293e41f85330fde044c36086bf0d8a23743fd811711025174a0e8a4f28be1ac437e87030d6a032c2208d590a4d517e35f87fb0dfa1c0c70f86fd0e06398c351545d8d7e14cc3f786c511ba045c44087fb28ab044c38286b30d621ad4222852d0a4e186430f815728a920fe299883f0fde18a431a863302261ac437e86bf0e061b1435a94591c3e1a64351940b13a221ac08b88b7149e398c22084a90a4d398e3828e62a8b703cc0e3540b8dfa1c0c34c86b320ba4efc33c807b2815516636086b30d621afc35a886f283a11149df852d0a4e186430f807b02ae12a419980d8949f1ac435a815703fa293c295540b8d661ac435a84450a5a18640ab940aa8af1bf43818e1f0d3219e48a9540b8cf6036241fc83f2815515625483332022514c8a981c6a8a703bc22d540b8d7e1b04362925b873a2732527c70524b61bf4381942f03d6356241fc5330fde14ec3178637107e293c03285330c5e1b0437e86bf0d861c0c222940b283a20dc2ca8d58949f14cc38286c10dfa1afc36184450b72502a41fc6b50d6214cc293852d03de018438286c10dfa1c0c22d81690b862a9c03d8d588fdf1b0435986b10dfa1afc36187030d6a1fbca2a8a6d107e18bc31b8a69149e514c53554558d661ac437e86bf0d861c0c35a86290c6a18cc538884528aa29ca3f7c6c10d661ac437e86bf0d861c0c35a87ef120e2434318862712162424a2ac44528a714b430c852703de12a433d80d90d4603dc22d4a4f8d821b0c2228a68914b1b043618a510c6a240a41bc7050dfa08242e1480d8d861b1445289ad022e293a3efc6c30d8a20dc3ef81171019514636a83cb0e1d513e32d944d8ba61932a25c2dd05c2096a133c6d904cd3bb63618eeca8934ccc0165447809202c2a22c2470cca17baa21c579084613b2a20d34500594ece25493b2a87f197434c543d89521284787524583d64912621c1d303ae310aa1dc707038550e626486e527b7056429653a58af64f6a020c04127490bee17d83529e8f13247a3543780a213b288dc5d3223550d633185f4a86715ec27954318ce63c3aa17c705038131c635c838898cf319c1ee8c70a85b0f7c66f4c4b810a020c625542b857a08641bf8331050942fe24d90be9e1313f4784542981ba01a2a13c1cf01d61d1aa12c27d0589508e2bc84f49d633ac4340541d9562507449789350c4a24caa10c92f11ba08bc463541f845208ac4e64ab19562507c496862b1255507e313863112612ac631786350c6e2ac2a0ed41d156a18b4559541d8c5218cc55b5417806a505aa0dc2b51c55506601a8e249813073c6045417854e01a2a0ac3ed092610caa09c5e927e11dfe5de8baf17622edc3bf8bb8a823011412e82570cca17b2752c0eb1d49503e6f782f90445503610f832b0509502e5528a690a762acaa04c49f07f21122a03c5fd20621de43e0863aa80b3c742199403801e00541304e438652390c69c4c598cae3162a00c333051525ce1cc839f12e54ffe0ac817ea7fb04d41b953fb88863b725d4c0e5175201a29fcc33320e54fde0298e7304bd4fd624584b6a7e7036403e845aa7e3014c12f53efa7d200b29f6c07f277d3d5625f8f54a7d74e049b753e982420dc29f3c63127cb1bc435285e28b3704d42ad84f087ef197412592170b3617bc1b983f700a2048401653e38d8a3e1a9f0c579090d4f7e13e86e327bb174c30d53db9a4613b28d3d1a70cea192a9ecc4450a51432e2b09338a14f014c9bc47838b5a1a14386473f8622429a169ca1b07222742004c68901da0c6c245808300121cfc3d687991bca432c33882d30ace1b441d5871080131e0c3a3800905a1) (ReplayFast.packedGroup 6 0x44c38286bf170e2d442a7856128ca2a0c0e3853101122a3c2578a3d1e82257c19e82f49ddf20341c881ff02261afc36289ff16d6452a406c1ff0d7e1b1440691391369363638286fd1ca52d7e3588d8d02b20afc0bb4b5196be0f8c599480d822a044c362880d23a60e8c1cc853116a23bba8e9c1ff2273044c35f86c516d644e25c3cb3107c62d725b5c54f1ec120360ff8113243e06042a781ff0226487c0bb806107460e648e986c10d661ac437e87030d8a26bc4bb815516d60e241938b87101a189c1a7869913620364253861e96d70e6436289770d8226bc13e837f1362189c59b83df16d5487e1d1807f23a7044c35f86c511a244e68a581590a9e05ea5c4c2f90edd2e1e08a90029633128c75041ff971207fc36086b10dfa1afc38186c50d462e1c54789b515120daca33839113fe431c58c8a8c970f1bf40ff87030d462e2408a81130d7e1b145c391d30a9e2df45af817d0d16056489c51d3822a474c2a78b7ca3bf51744d451d3971207fc08a854f00fe2d7c3459458970f04542a78b86a1a308941654b89873e07fc08986fd0e061b141d1839917121a8c777c9b311b64ec44c04b89873e07fc08a8b510a9e2df45af868b170d2d4636086c5269226bc03f82cb044a4f9a58cc27d071a05a4164480d8d821b144d78631136514c637e87030d4507fe08a880d03fe153c29847df9b6e0522298c36b168e51545be8b8701f21b0435f94630fbe05a4160853128391f7ea2a91df170e03e456988b9056e3e947278b6716a20ddc8ef8ad31172039c8688e5b0e563bbc5aa41ff901a03e408a87df17122c645c3945503fe518c82ec6c10d8a4c844e4862b139514c635986b10d6a41742228619276614c25c4c115101a1afc362921f13a6153c35f86c10d8a273440d86b10d6a2e1c5be86850c4a2e244e893b323a5487e40680f916325154a314b198a9e2032466c4071199203635f86c528ee26d490f828f0d7e1b14a3b89b501f251fc0b58175101a2e0458c8ad701fe00cc07380690e561d341cc8148901b1b1435f89b50d8226bc08a863113661584406925f1eed51fe36286bf136a1b044d7811502261bf43818b870c62189c4d989b11c3e1a6433c807f1cea05f2a3bc33703ea045435f836b28ce0e7c1c889ff28ee51e61de83e4a8ef1ac41c5838902d60aec5a354678d7e4d861cf9360a8bb101c4ce47df81f2044c2a783958d621afc362914b1b1a018c6ca9467072904560898533022a0264a3f87df28ee0e56a2e947887271afc36186c5072a0e4c4d443958d860e5436186c512ea0e6c4675479a8aa1afc362914b0416056407a817ca8bb1ac435f86c50d6a080c8a581591b2a36348ed852d06621294a2e5477a8fe045435f906d8d8a51dca3c91130a764d823efd47f0a661afc35a91df0fbe41b442954798d7e1b0c3629479133d521e220852ca90b039c0728b5ca90703fc0a4547f8132082408a85330d7e1b14a3f914b28ce3652a40ca6d045a2432a3fc099040a0454362934928c951f625084a90c9551ee35f86c5229551e686c89aca8ef1afc36186c51206295c1d0899e8133026459b81150a661c1437e86bf0d8a170c5c094758b56444aa39c5ab168951c636086c30d8a2984482822d134151be82789d0a8db0d2c86654698e5601a2a2bc09f06150456299811300fe04540c053299cc201ba87bc533170a2cc42d385ab16fd214623e842a89b7045c4ce41158a6601fc22d84db02260454299807f28ad17260ec937489b7044c08a93b10a6651a404c86b10d7e1b0c36286b50a4e11148ab86bf0d8a136c2e4853b226d172635f86c505a6413c87b41158d7e51a403f828f01321b04362946d2652136c29d90d910a2215454481150232179c2f082270b921c84396806f15ad4ca635f86c30d8a4ca2a36c6bf0d8a2a0c1cf89aca8d301fc299845d28da51a410082050b4601fc14780990d821b0ca378ad7170200cc037872b0e9a51c42908b1901fe4dd46a380bf164e40b40cc846d1cf151c606b86b30d623a6c13d867f0c3551be03f88a4a8cb1afc3629464a8db14cca3554698a6651a2994d32914ad51ae38286fd0b7151a641b820123f61c1437e80650b72129406c5467a8ce1ac435a91df23b636342c9833101b1519e38286fd040207c42de5465936a1afc3618a57022e22aaa31c6fd0e061a6470f91df0d621ad46ac80d9094e149aa30c0d50dfa1c0c6ac545f89521862a2ed15301b207aca1753f38d821afc36193f2a8ab1ac435a81e503c214aaa29c7050dfa170a9f9ca6d258f29cc3128a70914b14cc22d41ffa3be1acc35886b5088a186430f852d0a4e0ccc0f784a927e5026645281ff0d661ac404c92c7088a09ec30f52c7822607fc45293b10d7e1b1496386ef05a54b1e08981ff114a4ec404c86fd0d7e1c0c37790f70c4a4b1c70f8a1ca58f07fc04c8113114a4ec487b86250dfa1afc38186c50722387c4e950f78d7e1b0436290f71399026629988a503fe01fc45c86ef01313bd636086c31dea18ac3188a689deb1b043618a4f94d6189c53748b98882116a04cc1ff00fe14cc45291df02261c1436086bf0d861b1445c8a6d139a045c4599153038e05e40ab8a4f01b210f404e80990856117245cc1ff00fe14cc45291df02261ac435a8ef523f622e4222852b02f2079435f80d922a64774a2a48b98a66)) (q (ReplayFast.packedGroup 6 0x2cec042834b1652015c0a787050d821b0c36283450d062d0c24584bb1c4a000c0198afb027e06dc0d080a7163a36f4562842b03962cf498683f11ce61d843a3818f0636159c5a6909f169139ce5a087a70f6e378c6ee85f716920a1c84f8e728977122c39587350f3a1edc86984b7168e11b42258ac51682378c5a585f70c020a1c59c41a386960d141728683080a00dca48948106022d14712872f0e6a1ecc0d193f51685068e1a583011c4a1cac3ac8b4505f22cec0a786c30d8a0d1434187a70f6e37745a484a1294211b47b980a5097612dc09f90c90b46124457d8b1d169a068c84f83ab167952865a5846b148600ac1f38b4122360a1c24684330c022ce2a40c2e5068a0d2ca488037080a1c143308683090e52045788ae305ee40e471287350f6e377457a949f09524fd42358aeea7eb11bc9fa549f8d661932a40c14f05ca00dca4f94811689527e01b86c30d8a38943e8872d034206a439b909b1df22c1aa48c03716522cc47058ae129033be4a4d87389d3f0e7c46c4e7396962d345a08b39063e0a8c85f4ac58d821b0c00e8e72852f0c7c151806c829f053c08286c50696008435886bf069a452c08f838b158a52041a2802706961ac40a781050d8a1afc8a5838d050e17dc1c58375020e0a5c03386c1215a008437e834d0cc21a0c0bf8db31d3e00d415580690e661ee415585f7077a1b1435f86fd0d06158488986991aae436c8e0863c9d3f1b043618b11163a2d145a08dc3091a2eac3ab8b3f0f6e3a7c73c548186961ac40a781050d8a1afc8a5838b06ea047c08382970d8242b4010834d01c62b145878b1b1652370c01a82ab243f3584398806e958b078c0b887f50415053e14b80670d6a2b140a7811103be05da6d9d2b10d312b16362834b0d7e2b141a580fd0d8a1b0485682972902008472b8db3091200a400d86fd0d861984341921f168a2bec5888033293a38945a0872b0e6a1d343db9061096e2d2423684a108562d0c2378b3ea43f0d2c07e86c50d8242b414b94810042395c6d99491052e00d424480670052006c36086fd0d861984341949d1c4a1cd43db84b708da487aa48c297069603f436286c1215a52040108e571b661bf41a68661162a5244395874d293a2dd4830949f16fd52762538698a923506414b4db38d7e1b1417280b301ce038c06e8b0716622bc40b582f9162a2d4c8a58375028a1d345a282ab1b65520614b806706965202718c0e7097238c471254818d8a1afc562817ca8e31afc36186c5290251c429a8539135151c6a4086bf0d8a528ca3854818d821afca4094710a6e2aa41168928a9031b0435f86c30a6a14e4a404acd8d621afc3629490852f0d2c1a682970d8a008437e86bf068a198434c8acd0cf203640a794a1293a452aa50c6fd0d32053c33c8021004e1ac470494a10fea0e2c01086bf0d8a355c7d290f7970a43dc8894b858d7e1b145be8b85222552860a786b10d6a05cc1c581e902215276358838c959b0d2c1a28027050e51ec358838d0d7e1b14562c15122952ae6546863512290a5e14b8ad089673e941c542978d861b0414b8e7908da52841a6834b28f6054455e837501fa008437e86610d061a649d98ad5091e076c0a287570f6e12dc25980e10b4a2ae456980a702e2527214bd4a1069651ec0a88abd00b20dd436286c1215a2b0c07e8021004e1bf433082e5159a00fc56b86990bbe4ecc56a81db028a1d3c39b87251df22ae417c8ac7010a0844390823507d20a5c56792b11589528656080eb069651ec1ba834d01fa0d1434194a7020a041c08f8abd157e074c0a287570f6e528456a811f2952041407580210d621afc36284b7091203640f894ab8716452aa54c02900361b04361846d085602ac56684751571529e1a5834d0cc2527c56087050dfa16fc56a85a9294b1afc3629112a94714dc4e354a1891e00a400d86c10d86377425b846d015610ac57084751659527e01086fd0d6a35640f781eb0221527601086b5293207840ef8110a9371cbc712473b8e7612daa4cc20b0ac21fd2a4bcfc31f7e0c22a4ac49d1b9540e6015801f2071524e1ba914aa9230e348a553dd8ce64f72a47cdd50906004c218548d840216eaa45c2010b79066e0f5819aa6ff19549bf548999ca0f7c63c5435883250d2887c091221d45ce25f91729ecb154c7b2547f883a42caa3bc3191ba1519e13e82c8a8cb130c2b5545d976a177c5df54598d3a41f434c5433834a07eaa17cdeb08654ade3d394268fa7074c08185010fa61e8c6b08146a43f10ac22b51d3897a1aa495b9432a273048c0a9854502f943d617c8327077607a406c4eef85b20ed2731c4a308d510a6332842921e92e1e16e907116d70c2407980aa96bf18ac3474b5186de0dc4027944a901b16e40ffc7070d31026629c8098823320341cf880d06d6045435f839d16d62d1c08c854f123104660ff8113101a0e747778b512272045c5c3942f16d60dac59483df167a07a41938b4501d604545a38705038e03cc08c86bf16be21544298e630912158403f8a8302ee2b0c0fb85a906fe4f0c5a48b391aae0c7c5a64b6b96a207fc089880d073a3bbc89c836b16d544e635f86c30d8a295c5af933696d7044c3828117170e2dac0e34b8782261afca328b5f11012dae19b86c10d7e1b14044830104b22dac17a895e96a320341b581ff022a) (q (ReplayFast.packedGroup 6 0x36bc77087410ed508ce24482ab006a1c1437e820b0b4616e425282331caa11b4037902d0e5a1c941e4423380ce115210ac6c50d7e452c358838b03c608548c28dda842b078c0da8ec6823b06e40c7403d807a1c14986403d80320be4012803500ce053c35f86c30d8a0d2c1a682e50d06452c1559113007a063c3e8817700c2055472b848900de1cb439a87490e4a1edc1e480e7096e11b472a81f915f20474596403d86961b1435f914b06ea0094155801905f200d403382e50342029c10a8533007a05dc08981b70eb208441198b1b161e487c6e14233855600d435f86c321021cb4392823504660e7c48091a112191d6658f8b131656038c71f403d855600d40b3806f0e561cb46e087490e4a1d6457f8daf002200f23acc375055608446d48daf15fa2be41bf83df16010f265a98db1160d08561a586c50d7e00948a5801905f2019c1a2934d02fe0eec0aa8159031a2ccc1ef83d716cd063635f947120d9006601280350e0a1bf435f86c506960d34330801901ce3894395874d031a0854155875915e61f441e48ae10b8651d21e4c20507911f4635f86c510e60e7c44043c98d8a1afc8a58375222651c42d2811915ea2b6c0f2816304162b740d983c88eb3039c01a8e250e6a1edc39687490d8a153c2b088250eb22b840b8816b15b62b7407f803c8eb31bf43418ddd07be2bd49808aea8793370c56f42158696063400c80e7004a00d471287350f6e1cb439287490cc20894184814f0dfa0b9434182ab042a4fd40198aee823b1b043628daf06d6004446b88cd023908560d086bf0d861b145768b4d15b636bc1b581190022047446e81a9897e14dc26e418d8032039c01280351c4a1cb439287490e6e1afc362834b05ca384c3e88ef908e2068415581a9031a36bc1b5811900220854109811d11ba12fc36686ae83531b1433082250612053c37e86c3027e01440198b6c831b0b9400c80e71c2611c40128661044a0c2437e8b050067191c34c40198cc200941128309029e1b0c362834b069a0d141728033003206a409f80510eb2037470987d11d961cac0c68fa915c6069459b83c916592b8e59083c9164d063606e808100ae2d94598818d039e0694591864721922e0c5bf8321093a1f221e4c6c10d7e1b141e447598d821afc3628aed15ee0f2615785df125e0b461cf88d683531c140d081c30fa22b840d183df15d5068e0f4810187660f5a00cc17102c6068c00c81a10fa22bc200cc6c30d8a04fc00c80510201068e35886bf0d8a52aa080c7050dfa078c7c7820b15e216e406e8e1309420632019cb07004a0d2c1a682e50d7e1b0c3628af10fa206840d481a716622c8c86a836b02320aac46e88cf0ac214dc5be40258202039c1a5802500660bdc81c81a3068a198434182d107921d645768e230e6a1edc25b8489091e123457a8f111f411d6633082d10dfa1a6401280330d821b141a5805304ba0864572866102021c1436182f7207210ac242802301ce068c1a6834509462bdc73a8e571f4a0a8c56e81c90c422baa1e4c6c10d8611b41e484bb80a610aa1e4c06715da11bc577949f0946115c22e854f22361122168c1010696009401982f720721b140d18067029e1b0c1a682e505a20f2423a87d10342426c58181a716424c0c86a43c981ce384a168c0e70d821b0c0298ae6820300945788101006506365bc847316dd040601882f705ca446c7df8b4f17022d4c10b831705460b4471e942880672d140128ae30062037471287350f6e0b943e881a11c2611b40d186c10d860d34341847108ea2d0c59f83f3006610ac5a08051091a2bec25c81a70b46435458e403380ca009457180310cc2068c37e868308961a645a393b31692123c2d28e30804b00946de84bb06020be459d808503460d341a28661167206840da81b9163a2bec019810100ca015c37e8699094e4ecc7128f1b1cea3e945a4872b03922c4459e848f0e9a1d643e4818d0792051259cc02500ca36f425d830105f22cec04281a300ae053c36186c506960d14330818f15f600cc739801d293e129c9d992b11e362d2459c8e250392123c18b8da49ce70d34055802500ca36f425d83010346053c37e86610d063b6c34c848f27662d22012cdbd09760c040d18067029e0d343418b411ce6009422b418f809204fa012c48d06021b04361804d10a22d0c76d842b1caa00940d081b503724ecc58e8afb16920404019856703ae526c3ae818e9db71b0c362846d014e12dc09f87b315f61cbc0198e249ce71bf49024851809a1b0436188509c1711bc9fa87b18f621eac2304dbd86022d1225dc30101ce2d120d1c34b068a068c07180dd1652382c57041a383461b04361834b068a0b9425d8b4516de382c17b805315e240e4573d0431c2512ee0d1814f0d861b1417284bb1b7a2b9c5968aed0fa206840d4909b16052b9e1a582f720721b0436182e500a610ac2368ae71c262b82573c6c10d8a0d2c029825d0432083401186c305ee40e4215846d029e0b94739909b1c262b9c5728adb062e00cc712872b0ef60b42739c6c10d860d2c81c842b08da1c1417281a103861f445728e730f661cbc76d4e738d06377425b8af5091207ac72b4dbd8d861b145948b3f15c61f440d081a915f62d36028813e8977068c36086c306022cfc02684bb10a30fcc42844bb83460c0459f804d05f2) (ReplayFast.packedGroup 6 0x1a143d287b91dee1bbc14782a1055a18e45db8bb50bba2c3e10c8ec4960f03d4246878f086610c430084fd09f22edc5d78bc90666078425490108f1f03d402f848d0f461e946f58d611b5a1ecc3c78b0b17762c1c5844b0b81ea017c19493b31f4a036473a8bc9177a077c5d78f8b06f232823c7c7a30f1e12a45e484f90b4a1bbc29e4b0981da1a2c25c4b078b4a2f240f280d9061a0cbc1998bb9176e085c300829d04d92c16173829106812bf62fd945d1f0247b431d426180b61d1c13087ad002a118a0d1caff17722bf45c783e317760c9c07b81a31762020c6e9826106f6083c5d78bb51dba0b0417b8ea883470c9c57f81a317712c0e24f861c95ff021482c4afd80b62bfc57e808501060dd45dc8b019bfe2ec257fc7c904c21cac002908095fb09c46e98dc1000251a257dc29d17950bce14c868901da089418f86050936501457d87890f660d0425c83c70b161c4436986d51bd20bca57dc605093637ac3b98433002a40ba57cc0ed063e0a6c85f4af5891a2f123ccc5fd053a373c3bc879915e73ad4577c49117892bb61ba83d895d71a1c2fe829d06222b9c006826d202a1de2573c31100b63f2a572c7bd0ce10a5e2fe8adf052d2b8e05f8bc503ee2f043438a4308da12dc75a87bd0f692b862c584b895bf00040068db495bb021c245806c95b31caca0d46119c562e3a305c60b0c222b6c0f283d50d792b4e80b8ef0959f391c5d74acd979607de15981f68b130f845de41f78bf60c5424681f708661e943de8f0483ef1a2418a80ed0bf6123402e800f03ee10dc3d28deb0f721ecc3d0863d09720f1c2c58d8683ef003c344831501da123402e81f70f661e8425c85890da60f1c38841f7801e1a2418a80ed0bf6123402e87c50c7a3c143cc87c70e8e1ebc25c81f70b1214e42d74acb857a39ba563cbbb062a1a24246828f01da2f2c5638acd0f160d041728aca959b1e943998f81000e01a2565d0bf176e08642fd87b90c7617745d58bbf06e24fc2563c06705952b161f18bb295870a845e54ac18d0a2f1255ec49101ce0ac43448ed71c552aee04d81c6944701dc22e49db8e1e1b249a049d989923d12466c54f1fa521f61e08a228eb30f0c1e089d889670f0c4ed44738a32147c6c84395872a0a2a237c2cf1c0e407a1cad07305950d1629286bc831b057c0a7c6e50a55047631386f0823315f423f409981322ffc2398bc4813311d42378bc2807b039c70a93f480331ac41a58019013251ec08e838d00c200f456081e11cae046443e411d823200f400c809915820d2ca3d814f0dfa0d341a28661023a0a046d984b2823b2b4c38286b30dfa1b0c36294971f863efc08e8ac302fa0e540c68e750b7212a432644b38132116c08cc09900320d2c01e8ac128f61ac437e866102e205ac55d838d07162af403181e31cae0464a4e8acf0a022b5425482158dfa1a6204cc6bf0d8a0d2c8a58215007a1afc362834b09661d640b4945315f20264599475989660854358817b071a0e2c02f86fd0cc21a640f18e570d6a0d2c1a686610cf223342519499269e4cfc56244b389660d2c10a805f007a1ac437e834d0cc205d40b68af9165e2c3c1c6838b159a2ca422881190d322cdc2808ae08967085402f86b10dfa19842278699094e395c0aa84b302f5085602f803d0e0a1ac435f86c50d6a0d2c0b7816502e64c34599914b071a0e2c5668b29031a14ac296844103e2395a01ec6bf0d8a0d2ca49803c83f70fa47c0403d83ea2b2c10a81770696006410a8acb157a2b44a3d8759007a018c0a786b10dfa0d341a2866107162b1c56c9497050e07ec01584890a9e112256cc2811b652b1e3588acb0696006410a947b07162af4568803d00c6053c1a68acf091a07ec01e834b0cc2525c37e8abf8ce61a620fdc1cd01d61b0c36282f9031e06dc56381a1157e02140818dc31ba2375c18d876515b207ec6ab85a915a908563ac817306961afc362914b069600f456687591596018c358834d0cc20e2c0fa87050dfa4c3422784510d3208546ab8ae3294a2b7c56e4ae38d7e1b1486d911295c3355c56e4adf8b522c1c58a8b750a02046256ec2ad0d821b145858b7106d6177c46b42158d7e1b145a291130b520852566c0450ed52b2e3ac803d00320d2c0b6947b06fe0f7c56547d18a02244a3acc6fd03ea1c142e18759007a018c1a587d115ba1afc36280750ed6452c0ac8acc95bb1bf40fa87050b860d2c1a6947b170a0554a308e568fa300f435886bf0d8a0d2c1a68661295607d43e84acd8d7e1b14889818d28e523360318d5708a6476c3a447d18dfa1c142e180630d7e1b1434c8d5721ed1d2625387488ed71b04362821904b91d2695886150056112204cc099222500f60fa80190e0a0d2c1a6803d00c21d24a3d81551cae4c3435f86c522262b442d4946115a91d661a5801903ea1afc3628ad328a651d45684749807a07d435f86c5069605940b694530e922c2488985ab160d1d260fa803d069605b4a2986b10d7e1b148a5911307120ef47018118822b423c55940998d7e1b0c362811501321d0629a93368793073427e814a8467123484642159aae2d220dac0ff1ba100f61a58acc804b0214a3b40198d8a1b0c0a78019007a047417c80250d7e0d2c1a6834505ca452c155821502d639d40f08159046606840da8205031a2d545848b250422))))) (q (q (q (ReplayFast.packedGroup 6 0x1a274ac3251f7e0a1c5da828f1dc53a2e1ee8bbb1ce62f343858bc91cef143c7dd4e7381f218547df8bb5006a0aac5e280e71c9e38fc0ef8bb09c93078c5854e47894e03d402f9005065e2ef406c8e75063a07940ef8baf17920df47c58e470eaa36b48508bb51c9239861ee8bba9c930b0417b8d6c9c8f3bcc71ec44f178d38e630085fd17823a545e64d6581da2f123a9c3e1176500460ec805906fa00343d08df10ee60044139400d801600343a94b058d1203b41868331065a2edc5dc82f315f62ed46e78d65160938c63448e388f1b07340e78785975e0dfc5de4295810a18545e0805d1796036c06580c701920a545c780f50ea22f145d98bbb091a1a2c18782e705521e141a0878d0f6e2cec1198bc6852b2f2c06d8035055e01a43958733052a1e2c5dd830f05ce0d04716c68b17890a565e28295091a12445e0861517990a5607c8bb3178a036c063874d0f3a00d42fb808515b60a545e08f130f9a13dc0098e2d017a0c6418d8bbd179a18343098e31175e14040a28bc906ea4312718c37f26b60582716c0571b961f245d781cb039e2ec45de837f1efd0a5607c8bb3178a00d43c785f7044a1cac39987351b821ee43db8295176e18545e68bcb055e1a1431d90d328ba384e2258bc6852b084418b829504d92b4e07b8b8f006a2f1406d80c715b60304245848d091e12445e18bc117922f34290940915a618541ba82ab1c5a2eda239c0f7171e00d407c8bb3178a036c06481cd1c262edc718848b091a11cc5e18bc1050e0a34a04828f06ea13dc0348db7029538c606d80f7171e03e45d98e13176e073401a80850196032456d8e3d178238c4143828d051e0dd40348dcb0e560c643a68bbd02960e0427b92a49c7b03e45d980f7171e07340428057178a036c06580c700d61404a0c84f717921cac39a872f0f921edc5a3831b177a2f3475c86831c6739242cf4e3181b603dc5c780f9176600ac0e680570196112427b94190e561cbc3a68b47029638565de8375263911ce56d848b091a123c5e18bc1179211cca044e13839a0c5c73e4e0f861e0b9c7458e0e9c1b2f34703c5fb17952cb627b8501165937a60ed81d1175e2ecc0b48b31171d36f61988adb004e36f435e93450dc20a326dec0fd004e13dc19880630c1a0a1c146828f06ea05243ab8d610f4e1cc46da8bc10c86435c5e14db583d2129c06c8db380f6036c3084db18f3a1d346d8837506fe052c5d74db19a5634745e08daf8bee10da6d2c33703ea01ec07d4bff8a422f225d5c48f1c652e160f885a087a30ecc0f883d096fb39f45db4b718f661ebc6eb937696df2ccc78a475180be1d425b6c3df17792d9e7868ea296cb2f1407c8bb301b6032c0638bbf1f36388c39a87b7096a168c2d48b558b322f225a9c2b708662d3e7308e2a968f021418c87a08c1705645a38b4f03022f14246848b091e12445e08bc317922f343059408969f2d1c5c780b7018205641ba8bc5091a122c2488bc117862f342259409177e17dc30a8e23176e1cac14f8dc104e12d1e5e2815900c21234245849117822f0c5e69409168e1b8c30a838896930f7c5d94b47891e12445e48bcd00f6355a5a1cd4b1f112d060318adb282e01a45da802f043200dc0168d4b177d2cfe2278b3d96362f02393c1d90e4d2cee0e6816d175d2c4e0b68bc685230a441078311091a03b425484a317922f0c0438b131766074459990349627021c246805d167637ac3d081db16252cee1f68b3988662cce3008bca966301745dd80ed054e00d4034872b0f3a37045988bb70622083c57c826b179a0dd425484a317922f0c7da90d703b6075c27b8baf1efe2ec2598cbbb01da0a9c01a80690e661e2c395879d166217dc5998bcd0952128c5e48bc321ae140427c8baf166f05ac5e34b3397760a9c0768315158e1a247e1834105ce2ee2598cde31786128c5668bcc965f00d478b4b2d82c22eba591c21f04320c0c07b832520fa0c223b3c49117990b3e10c8bb51656087c5e58221089a17c4a2e8b231c9e2efc01f844f1772083459682e5046a1d9c3bd8b2f03c6077c5de82cf17612cbe5e28bc7043e00ac5d985ab124616ec2ca81eb03e211241dd8bbd05021d62596c219043e2ed45958bcb044211342f8945d1c1a2c8e5dc8bb517760c0c1738b229657088410f8bb9044a03dc5dd830305ce11345e585f128ba2c8e15488c296232ebc5888bc716462ca607a80f7164f2ecc592c3e317752c8e02f822508a2153c5df85f11796177c2fd82ad179a244c590cd5723dd2c465d78331044a13f45888bbb01ee41f473b4b1d84320af41434b11854a2c74588830f062a2ee45e690d7163f191c5e14b1d8f461e9c6b08735079205240a58bb3000602cc0348b8f16372f2c58ac63917892c465888b8f01ca505c395874d0292052c00980bf08612c465e2848d01da10c40078dd91766011c5e54b0b87ba2ef23c7c0e700d118e6023842f82ea2f1a023c047085a4732023c0f500be123402e80470c72003c1f68bc316221e3c2518b150c0210bc5db833301b207240f281e317922ef42d2906f17762c2c3ab86ef0f7614f258ac48d16292c46023848d179a17ec5888b15886e13f4589c169175d2c460fb8bbb0d0a17ec31c80130f461e946b087b91dee0a841568169176e2ed45d78d9f09fa2c1e1ba81488c732c1c5e685fb1f02) (ReplayFast.packedGroup 6 0x37445da831506362db45dd8de117713b6e392802301c6072476d806900163f0276dc0570e4a072407180231c7e37245d8832103d22ef2579c035176923ce0fa814102f61f1e2278bc10a022f240f887c717791f46217817a82af1c9406a80d305160a14a069309059e2f040ab8baf085e43940bd87c70a9e2ef45e5928103e251743e88bc882af2ee40f681e703de055c0b68bbd17620ee45e48bc7075613e4479472581a63ad4392930915e51c9675a8edb0e4a2eba76dcee11db63ad2779c7570f4e10da770c28f01a60a1410c8af29db73b6c140814117962cf476ec2b317753b6e0698b1d15e72bcc5da4eb59d6a2f2a1aac35517753ad615b8b8e9643034c14392b117820a141ba85f703923ad45e484991cee2ebc2808b209cef07b40f08e769d972f2475ac1f11d692c9659e8b249d6b079473bcb6d17652c860a585138eae1e9c0a1c501086d040e147810303c6050c5d94103977a144c08147cf8e561d347814103971e2ef41908b6d1766077c0f28bb1179212743e78035176a0aec08180e517751f3e0ef8f8b051e487c781414383d22ec40418ea3171e1f3c59081431ced3a8e15f8b24964307c45e4849d03d22ec40418f8b0392034c5c780e30f9e4dac5908bc08f9f1f3c5e540238cd20dd406380d3050a5034145821917722ed4042831b1d16050c0118b8e9d170de45de4dd989063764042800f177210e42fb8fc29d03370c5d84e7784322ed2723c3e11775040e081808303920de46e847cf81aa031c06980cd171e02d418d8321062a2ee45de8bbb043e40140f681e903e22ecc5d78bb11f162f246f08bb5006a0abc0348e3f0e561ccc1ba874d0f720a343e790610bee13ec5e08bc708965174560863a9bc3367c1e78c969643020c7db873d09f600dc5e3844b177d1e6603280d91f1e0cc41938bb9176e1e645dd4ae1863e0a8c24484a5093e2f245e28bc301ce2b8456e47218bf64ca421b414383c607c45d994951791008e198842f00462f04227844321f9008e10f8bb9179a0c6c042828104320cc42eb80270bee10b424d8023086e050c5d781ed20ed050e2178bb3039a120c0758bc48047009c27b8e47175e008c28081f11791008e5da8baf0a022f24106802301b212845e28bc302862e3c5798acd1795050e1f6805d006a378c6f0879f02861c8214ac21f177208645da80231cee185414a8b21178139de10f8bb904322ed427b802b004639845e0850109fa2f245e384a91aae11cc7dd80fa9ce71854730c4a70891392618d8bcd061e2eec14a84729c8f07b40b0492b8546180478a41a3979612345d7837503462e3c0738177056e03e4715872b0f3a1d346e18bb11256077c5da8e4f1f7e17dc6f1843717861404706c4a117912cfe0ec8b4692572e3c157832500c605dc11a90e883472f2c5d78375057e2cf4110821905022ed415681a308a251742f8892a967b2ebc2178bb30f1a0afc192837500c60a1c2fb86e300ea05ec872844f177e2f145e083e9091a10cc3d18d611b86052c0a28bb10a0203f45e4802d03d61754a2f87508e4b10bc5d985ff86fe2db22fcc2ab176913fe07c8e74846b123401a878f0e6a1edc395879d01ce08d45e686850bf612e47898de3178612842c38bc8846b00d43c787350f6e1cac3ce84a309522f0c5e48de321ae13e428084ff0bfe17e45e38baf046a37740b58bb2846b032c01a878f0e5a1c9419286830c4a0d5c35782e5042608d258dcbaf162b0dfc5854b1180c61af46a5810d1a46134a57ec68517952b36217868521ca2efc1f48afc958b0afc5668bba83471f1c5de8e0d0bee12340d18bb702821dd45dd82bf269e3f0c1108b108eeb10bc56241a39666083c2178bb301d6073402f826f0eea35840a581a307c6140418f8bbb17922f3407b8d5695e70ab45e547c7885e2d2231cc3ed0865142e1bc8bae885f2cf42178169008e142c5e582ad05662ed45dd8fbf1b3e185c1c5442f808e142c5de80f5085e2f240f284a51c9e3982217c639085d1dfe3858bcc8c73011c2538639059e4ac231cc0470a162ef4289c2bf1cc110be5e680470a161c2c5de4175889e2f02023c42f178a144c0ba828f176e2f2c07a805f008e2f042538e470c72036473a81e303be1dfa31cc513066a0ca47308bbc8a2718e42288bc717961134289463997962edc5e685fd02ea0a3c2378b3f178e18e41608bbb0dde18f43e187c715e511be5608bca82eb2edc2378bcd179617f418f817502d22f1c5d782a10dde0dec13887790f8217f4560863c8c732ed4a2e940688df11bc5dd8b1b1782129c07a805f1c92036419a8b0a88df2f2c2378bc5089e18e45e0446f976e2f1c02f8bcb27662f241948169175e13ec6b682e5178a18e45e084a71c8e3e943a88bb9177a077c10b837d08de2ec2289cbc1008e2f12285cbcb0a162c545e0450b80be03d40f1833101b22f142538bcd0d0a12945e484890a162eec15980ed1c7a1bbc2d284b90f661f1431f8ef70bee2c74226945c8a17017c07a81e30662036424f84a7057e41f46b68f0f292d01c628a8baf1cee2f240ed806500e22edc740829f17763e945de862101ce2f12038c515175e39dc5e481db09ee052c6b0873115b6142c2898d911d162f3473992b117760a3c0384e8b83b6052c6b0873100ca12747518bbb1f4a3a2c5de4ea381ca0ac418a8ddf0002)) (q (ReplayFast.packedGroup 6 0x8c1eb831f179a128c5e184a717820fb42548bc9062e2ee418e8bbd018203f41d383b3176206443ae8deb167112d62488bc3013212d41f587b0964b07445d54ae18bfa0c7c151826d0ef21edc570422184420512009c333006a0a3c081802317962d240348e4f0e5603e41a7879d0e9a37845d78dd900262c943404de197662db41bf931c9bb32ecc0e68f031c2a0512590c1d90e5e01640818b4717721cac3ce81410046002c00987c9063a0c4c5db8bbb16422e3c5928fc31f7e0a3c5da8bcb1692393c6a3c3df01f22eca5a4c4a7046a2f02592c5f70c2a1f345e04b21843e0afc59e940c8297076402c810315b22c7c395872f0f3a1d340a5814509ee002c0098acd179a1d245e0848d0f9a2d1c2fb8fc317712c7e0818e2495b3076402c81030002001c0018035028a2ed43ab8dd71f7e1e9c2fb87cd178218545e68acd89220c843d048f3853630f243bcbc11c0e2f041f4848d086637ac3d98afd1bb91f465df8bc107d2123402e8103004612843e88bcd10ee2ecc22b805f01ee1d447278e5b064e2edc5dc8bbd0c0a073ca178b4690ef2f042468103004610bc07c8b8f1c9e2edc302831f0e491f46250802306521d4422b47bb8f4e2efc081853d1782123411983e91d821a0c344843309f22f342fb8bc91d72162229ec5ab0a7a2f2424787af96122f2a29ec5ab17962c24248853d179912d60818bc30132122c25a453d80ca0f845de8da51aad120e2538023052b0ca43a8426582062edc5e0820f205e1de43db842f17662bf411940e381c638920bac2bf0c3903365e58235176902ee241843080db1244036404780460c3418a804680db073402c81030b561a145b884b8808f1d445dd4023978a008c2478eca80472f140818023176e07241328047176601b45c780bb052a2ef40f681e903e22ebc7c58bc90b5203345e384fb1baa051c18f87570f76366429e40cd80da2e3c0668174852b011c5a440bb978a040c0668bc100462edc04180bb1762079c0f481eb175e2ef45e4801109f638f2036cbc50206008c5db806d010600040058bb103ce07a45d78bbd214a3bfa036cbc5020609940118bb703922f2c151806d063a2ef40f681e9175e2ec4134ce2b0e561d347564047978a040c0118bb70392011c0f081e3171e2ebc8918bbc8207039c075810284cb03345e08bc500462edc1328b8f085e2ecc226844f17962efc5e385fd0b562f341e480cd17822f140118bb700b6072413482950f921ebc25a87c788da290a14ac023176e0c5c3238bb884d32f145e1809907d61ec425a4265852a008c5db831d04d209945de82210fa10a560118bb710ee2f1c5e582a30f8e000414a4877819a2f040118bb70392112c5e58bbf05460a5c01b8bcd27860f260428087163e2ee2066cbc500462edc24680cd175e07b40f08bbd17660c7407583c9171e2ccc38f87d785462f2a392c29f0e3d0f265e2848d019a2ebc0f38bb1010607240118bb700b607845d980eb03da2ef418e87a11bd607bc5e480d501a62eac3418725178e13e421b8fb90bee1a045e640cd978a12340118bb703920f245d980eb019a14045e481f103d62ef45d88f8b063a0df40418dd08e4b11445e58e99177d03365e283c9176603ac2468725177a07a45d88fb70fae2f141e48bb30e4a2ef40f88bc90b521234075806b171e03345e38023176e0c7c18b8bcd1772114421b8bbf1bd61ecc25a864701311f5e0118b33176d1c965e283c9176612340758023176e0c74599801087932f142468023176e011c0ef81e503c62e3c5d88bc9177a039c28087d6819b2f142468023176e13f40668bb3008e077c0f18b8f17622ef407387d6819b13f45e2848d00462edc02d81c901d616ac06687571bae1e9c3db87bb086210dc7dc82330a7a003c3d0831116bd03360118bb707921c9406647c780462edc15187c7179238ac395872f0e9a3ecc5de81ed03d22ebc5d884fb1f16351a14ac023176e016c0e48dc901062ec40f381e905290a5e151831f052d1f1e0118bb7039207bc0f88baf0c422ef214acacf177903361be8bbc80df1c1c3514023804603343a6887717760afc0378bbd1692078428587c682072ecc2178b8e80df03343a6806f004607240f681e90e4a2ebc7c58bc10206051c5e682951f2521de1f183dd1766078c5de4725839207b40f481f1175e3e2c82f8bc8819b008c3958725019a2e3a392cbcb00461c940ab8bbb05763b8c5da415781ca506a037c02302ae2e3c03782bb17762f2c0728ad9004601bc15d8bbb06ea21da037c157171e0dd43928bb5006a01bc395874d0fa22ef41ba874d16921f1e0f081df0f8d21de3a68b0b0fa307b40f487c79d022eba167c42f164d055e01180cd885e3a8c5d940239cee008c0ab80cd1781055e0ab842f17661c9406a82cf164903365e5815706ea10bc5d980cd179a2ebc0e4849b0f8e2cf45dd80e9062a23cc6ec47c7819a2f343928219159a2f12110cd610e6238aa066cb21175e1c94110821900461f442a784510f8e2f2c2f8945d1225008e0668023175d03365d981e3177a07945e480cd16421dfa066cbb303c62ef40ef8bb10e4a035406980cd043e2ee41dc83ab22a606c443b4023971e1c940718023179a2c8410c8bb5006a01a4395874d16da07240f482951f16051a011cb8f01c61c940e48aef00463b6c0008003006a) (q (ReplayFast.packedGroup 6 0x9845de8643178617dc77884931781190e32183830d79124e28980210046125406c80db016a2edc0858bb100e2124ca0281cb176610bc38f8b8e8e47016c04181d71ba6030c1ba875f07b60e9c0c844638ba6118c73083ed1781144e24a80b5176e1d0c5e5438387060f6224ac2fb091202d45db810b176201c424a81d703962f245d984a9094a10bc5e68bc1171e181439244958912032c05a8bb700b6042c5d8808300e21d143d087471b5a1ef46f587ad092a2f34289849f178218143918015205e0a3c57d8bbb1b7219c2391c4890865144e0858bb1010601c424480b5176e016c3a387ad092a2f0c5e68489010601c402d87470f5a1e843978deb0a26159c5e484a51782181431c45138912118c1f683eb17822efc2268b8f17960a8c71544958912129c25484a317822f2424a8bc284c302d45db805b02162ec4041807103aa144c17d82610912129c25484a30e8e2f045e48bc30f5a12562b383ed08c5098628982fb02162ec40ea80b5176e020c086807100462b6c24a85f71de22f045e58743165e2ee4391864717922f0c24c856704c12cbe03882170756373c593c7710efb379416a474380460a741518bbb0ea22e3a391c6450e861af224ac0290a261c8c17d810b176202d45db810d068a016c0118adb0e861af432284948e87148c2d047238a260bec0858bb1010601c40ea80b5176e016c014810d068a1d1c3d687230ebe03f456d8bc90e862f0c2b3819107562ee432286bd08c60fb45e085251cc11d0e5d8805b0c8e12563be8bb8868b2b6c3a18bc9093212545e08bc31cc2190c1a247438e861d7657a8bc08e87148473047238a260bec0858bb103aa02d45db805b010604340388adb01861c2c5e48bc5091a122c5e08bc30a423bc4a04470b891e2f12289c2fb179a042c5d881d5016a2edc02d808300e2144c38587450f4236b46f5872309ee1d745e08605087200543a1475d8a420882391c72304411d6e2fe8bca8e4702d45db805b02162ec4041807103aa1c2c3d08deb0e8a36b40148edf178218141bb82739d7609ca385c10b093a126c24b8bc917822f0c6b394088a27042c28986b70dc22f341de80270e162f2439184a1287a194c32d83b705c51c8e01185a08a27043456d85d30d7902d60a880b48633126c1478ac5171e381c39142218e162f2205ac10d004e2b6c14680b5178205d630786170d7902d656d810d004e0a343d88bcd050a042c5d88071085a02d40ba8b8f05f608840eb8bc909422f0c5e2875b158d0bee0818bc484432b6c3d88175171e2f3424d828f0bee020c3914175885a10bc0ba8b26816b2b6c0868027051a1ec45e68285016a2e3c5628bc4816b008401180d901b62b6c0868027051a1ec45e6849b050a0a3c2fb810b1762020c03887230042008c06c81d703962f245d98f971f422b1a038c02715b60c343ae82fb179a02d41468071175e04343d84071861a008401182fb179a009c3ae80b5051a19f406c8071178202f407e8221004641840a38bc909ee13f42cf8bc70b6a3762110c30d00460bec5e680270eba02d4146867d0bee01c45e080c10eae1e9c0a18437179213dc2d040b585f62f340388bc10eba030407e802315b60dd405a85f70c1a19f43d89345021a2ebc2d08bc90a26328205ac37505f62f343ae80bd016a0c3407e8027050e0a3c18c8bbb06262ef41bf8baf04422bce3ba8b8e86333efc15f8bb5171e004c5e242fb80e22f043ae80c1016a0c34013866906360c545dc8bbb06322f0c1f6875b05f60a1c15f8b8f179617ec5a942fb9e1e09f432a82fa8eb72f0414682851b3e17dc1478175176a2cbc5c7431986422ef4186802307b20c6c5dc8649062a2eec1908bbd0cd201c43ae80b5061a009c56d837506fe0e0435e8baf021e2ec430c82871f7e0a3c15f8bb5171e00d471f40718eba2b6c0388bc30e9e2f34190831917791d3e01480271f261854321874e86330c34010802300e22f0c24f80d9263a2f140388bc30eba030405e80b501fa0dd41bf8baf028a290c3ab8afd08da4c92038c75d017a02d418680fd004e117c5a4837506322ef41bf8071175e1d6c5e6831b062a2ee45dd871d192e196c5da8f0f050e2cf41478b8f006a397c0a2475b975e00a430a8e6109a236f408843198eba00a456d832106322f345dc86150c8a1d3e9a28e6080e30e9c5a483750eba02f407e837f175e01c45c781450e9e1d6c57984a7094a2f345e4831b03222ee41d98bb095e70c34010802300f60362038cbc5017a2d243ae837f175e0dd407e81451ac21cc403383710702117c18680290042009c0118af3179a129c958861501b20a3c7308e951b6a359c268852b00e203ea579c01b004e19a418d8f5317720b7458f825f15e52d2622f875d061a00a400d8021004e2b6c14682851f26174c7878617051e2f347a9865917960c545dd8ac11b3e0afc35e8bc5176a2e3c6918035007a10ac5df4b39829a358c86b47b18c1a4e6a3b0c5a117911d765db831717720c745de8b39076600a4010801b0f620c7c5e6802715b619143ae8bc9170a134488e852302211d765db831717720c7c5e6864717860c745de8b3907662ec41d383111776008c18687b10ea22e3c0108fa51766030407e856703221d743b0872f0f5a118c00380e296732edc011831d177a0c5c6e28bb88f632edc18e8bbd061a) (ReplayFast.packedGroup 6 0x17dc146864907021af20a3c2fb177a01b45e080fd016a2ebc0c881db0a0201c46f883c90efd00360a3806d178205345e68605016a2ebc0ed850100e203f417d800d1be1053605a8baf03b601b45e0850100e203f417d83c91ba9030e78e9403087102de0a680c3179a02dc5db80b5175e074c038802306520bec11087511cfa2e3a110c0c3179a02d45d781d3010601b45e0805900e2122425184a90e8e2f0c5e487a707da1404218414d816a2ebc05b8bb706f62eec6b283db0441030e17d80b5175e02dc5db837b00da2f0424d80b5175e074c038808300b21d1c3d387451b5a02dc5db860504e502de17d83db016a2ebc0618331016e2ef2061c0c3179a020c05a8baf03a601c40a6806d1782009c143831986322f12061c083016a2ebc0e9807100b205341ed80c31ac203f40138333051a0dd40a243db80da1d720a6c18300da2f0405a8021004e008c0a6833105f60f6c14283750222134411084890932036497d8bc887b72f1413e814d05f617dc05a8baf03a6020c0368bc100b201c424683190e8e2f343d38143218a2f221e8c3751ba1088605a8baf0106074c07e80711ba105365de806d17822bd405a82fb175e02de0e9808300b201c407e80c31ac206440a240b38d760442036c0b5175e016405b8adb00da02cc5db814d1762074c038808305f61d143de8bcb0c2a2f342fb8ac10ce105360878174828f02d41bd8bae816702d45d7837b016502de05980b5175e2f142458bc3044202da036cbc50052053422484d101660dd405a8baf00e2008456d84951792143c28f806d028e07340ec81d317662ef45d88fa517761af41e885c507b62ee224bc037020600f425b87c717850f6e5c78bc702062f2c22e941b0d160ad420287330f161ee41a082e70dde179431f41478052053422480b500da2e3c08184f7175e01c407e814707b63e446b08bc30e62088471587d7176d01b6014814d089212545e4850f178e13dc05a8baf00e203f42178bb3179607340368147179a1d5c24187b70a7a2eea24ac1030052053422484d109ee02d45d7805900e203f42c081db091e0f6c5c7842f089e2ecc5e58bc70a5616ec6ea8b711bba169c36e85550c56218a1edc029029a112427b80b5175e01c407e814707b63752237c3b3177105360598375016a2ebc01380d7051a02de1bd8bb6816702d45d7805900e203f40598489094a127c2538bc917862f145e681db010e040c3a38df10f6e13ec5e3844b177e2f2c34293f4816702cc6b0873108de2e3c05b8bb7029a2eec1c1cd6528362f2a110cadb09221d3c5e6414d95b605345778221178902de2378b8f0166358439887551b5a01c42318383177602dc0a6446f81661d5c3db842f089a113c5d98bc5178e1eec5dd814d09061d9a1c1c0710fae0e0c0344463853623cc1c1c00504d502ce05a8baf0052008c56d8463177a11bc05980bf03b607340e9814d17922ecc5d88bbb085e043c5c78383176e0a6c24b8449092a3bc47cb818b83162f3224bc0b5175e03f427b8148892b05345dd80710052008c56d84490bee3bc41388bcd0ef21a243db8e328927168c2cf438381660cc41c1446f816a2ebc07e814488c702d45d780fd03b205120a6c0b5175e016403880fd0052118c192832706462edc5de8bb903b202140a682fb0f41118e05a8baf00e203f4010802301b21d4406d80f9171e2ecc0e681451ba20f6e6b0800110910e0e010802301b202d45d780fd0052009c56d81db039a074c5e48bb3176210bc1038b8f02ea0a1c224828f09ee1f7c715422189162f343a78bc2832302d4285414d9bae1dcc0a68e2f0d4102d605a8191179a0ca45dd8333176e0a6419a8bbd065e2ee476780b503222f341998bb702162ec419a8bbd065e2ee41d5821700e22c9a0c8c0b503222eec1938323064a2ef45dc8bb707061dc411085f706ee1a82110c3830ee202d40c88bbb064a2edc1938bbd06462ee41108bc106ee1f52110c0b503222eec0858327177a035c01484491ace08821c1c10b176202d40c88bbb064e2ef41918bb907560c945db821700e21df20c8c0b503222edc1a2c3311615064657781911aca2bac5e54191816a035c064810b176201c401080b303ae072c0ea8bc917662ef46ab842f1f4a0cc45e68b8f17762edc14d8191217e2f020c8c02303171e645e540b58042008c05a8bb7092a036406d818b179a06445e18345176613fc5dd838315c62f2a1c1c0210046125406c834517663e5c0c58bcd09fe2eec344849101b602d45db810b1762020c1c18ae6868b062c5e68aef06890e0e0c58bcd016a1d6c5db434582162ec40e580b5176e062c5e6875b016a2edc02d810b1762020c03880210046125406c80db0e8a1ef40c58bcd08de19c2130c42f217e2e3a0c8c18b179a125c0108023092a036406d8261177a02d45db805b02162ec4041807101fa0d145e0838302ba359c1ed8bc9074e075c6df819087070d145e0818b179a125c28980210046125406c80db04c22ef405a8bb702162ec403880fd005211242fb87230ec10d160c58bcd016a2edc30284928317144c0108023092a036406d8261177a02d45db805b02162ec4041810d00e200a456d864317861c941c183450d7a19141ec8bb906ea057410b8da90ee21dcc6f287ab0f420b540c584628707008c130838317791c9656d8023021a)))) (q (q (ReplayFast.packedGroup 6 0xf243a88489057e2edc147842f1766016c5e6848309522f045e4860103a2501202dcbcb00461dd45dd83c90ea2122415f8bb700b60b045da828f085e2ecc2fe90310ee60f443d081d117922cec2528bc504ca2f1a1e8cbcb176e17f433480870aaa2c0c5e143c98eea2eec15f8bb7051e2f2c2178bb3061a0ca41938323179a2ef45dc85fd039e2bbc57f4383866a162205dc311091a180458487b31bd61dcc75e400f891a073427e80bb001e523a14ac4a305290cae5d9802303a2072c5e48bb109422d9c2cc42f3885e2ecc2d58b128177073427e80ba8523123474b406d97822edc0368bb505222f3457c8af280db0c44081848905e62f3425184a917862f240368b33280901b60e881db17662ebc217806d171e2d3c86b429186220cdc2518bc309522f24043810309120a445c7803516624f0c0e88bb286330cdc5e684a3178612a45e4808700ba040c2448219043e2ed45dc830f1bd21d143c08f8283472eec3458d650346086410f8bb517720aa43c341a3893e2f0c2528bc9094e2f346b2800d051a0a1c147827303462bca139c1db03ba1e120d1c057010e0c542448e3127863e6c01783f11ab900f60a38bc9091e040c7df8bb5006a0534253849f179a2f0c5e582af0d0a01a401e8735177e1edc25c85a51c25051e252814d03462f1c252806300ae008c5dd8273089214845d783830e5e0c640a380d88633040c198832b06662ef45dc8bcd03b202145664273820600ac1f383f107f22efc5e1848b04e60a3c9a78bcd0d12382a139c3f1177e00dc1fc8bc3007a09863458bca83471294225850f177e502401b8bc3179605345dd82b50d1600f20a6c0231c9e004e7df8bb5006a03e45d98bc500ce036c006814d215e34741478013177201a45e684730e6a2bf45d787b71bba14445e4414d979603e45d9814d0bfe2eba0a6c0db1f7e2ed41578e2b0e561d3407c8bb306ea11cc6e18bb917620f7c7e1821f177a0d247be41479776019c29980c9072a0f745de837f02f9038e01a80db01c601a45d982a701f22eea066c00d004613dc27e8baf06fe0582061c29b1aca02de3978e2a816b2ebc0ec8ace80db13e459b406b864a01ac5e0828707d201b2038c2b7179501b62fb8bcb178a040c2468b5280d70c94142837f050e1b8c2fb8063001a2b6c9588ee9179a2f2c59e8aef15822e3c01682b7178a00bc0818b1f0e661cd43dc87b71dee12dc5e3846d08962efc297809880430c9c6b640118cb60c2a006c06d17822bd40088bcd07920bec06680b5175e01c407e800d00d62eca006c06d178202dc5db802100222f340068bc927662eec061842f171e2ccc39f40c380222f3405b8bb7001a2f2401080c3176610bc9d98b8f05362eea061c011179a0f2417d80cd016a2ebc03880fd00d707346ea4011801a2f2400882fb019a01b45e080b5175e01c407e8023028e2eec5e280c3176607340358b8f0ea212845e180871ba9030e061828f0022051c5dd80cd016e2edc038806d1782181407c83591f721a0c57287a4818701b45e080b7176e181417d80cd016a2ebc03880c3039a09845d9414780da2f0405b8bb70c0a0bec06680b5175e01c457d80c3039a2ecc2178b8f15f22f12008c0cd016e2edc0368bc1016a2ebc03882fb028e2f343028011177a0c9c5dd8b051789051e06680b7176e02d45d7807101fa0cd41978bbd177207641be8e64819b0bec0368bc1016a2ebc27e8bc709ee02dc5db800d179201c406681cd176610bc1108b8f179a0a7c85f40cd816a2ebc05b8bb706f602d45d784f700e203f40668bcd07923742066c0cd016e2edc0368bc1016a2ebc02c80710c0a051c3d08deb0ee609ca0a3c00d1792008401180871786128497d80d8819b00345e4802301ae168205bc0b7064a2eec1988bbd0ea602dc05a8baf01ae00345e4806d1782033427b84fd1f762f1a066c0b7064a2eec6b280b5175e0cc45de81d906562ee4042807101fa375205bc00d179202dc5d8810f016a2ebc03880fd0042009c0118adb05f6051c0668bcd0f620f24254828d01b20dd46f881d9177a36f497d40cd828e2f140068bc905f601b45e080b5175e03f4013814d171e01ac5d980cd0bee10dc3d187a71ac21cd40c88b07050906461478e2a819b05345c7806d178200840138287051e2b1c7df80cd1f41051e5e282fb016e2ec408780b5175e01c407e802715b6051c5c7842f176607340a68bcd0f620f241e8828c829b01b45e080b5004e2b141428bcb167a07dc5dd414780da2f0405a8baf09fa2f1c27b8bc5001a2f2417d807101fa009c0a68147039a2ecc2da8191178608845e68bc500da2f0405a802706320a3414381a3158d0c660368bc107da0bec2fb8b53179508862548fba832312846a7414d801a2f240148023010e00045e18e25094211ac39a859908da1edc726414780b237443a3873d06ea1e9c003828d0bee1f32006c0b71762043c0368bc1016a2ebc0138adb0a0200345db8147066205341ba828d050a1ec41478bcd032235945dd8d9f057e2ed45e58b8f006a1c820c8c0b71762051c0a68375004e00345db8331051a2b6c08787b11bfe2ee40428bcd050a02d45d781db00da2f040388318829b00345db8147066202d45d781db00da2f0428080b71762043c03880fd004e2b6c65087570f4e0bec6f88085010e003c5dc8bc30872) (ReplayFast.packedGroup 6 0x2ebc0b58bc70b4a2af2002c1a31782011c5c7814d176e09cc0028baf03b22ef401180651f1e2ee414e872b1b823b92002c18b178a02d40d18bc1007a05345db8311008e2e3c14d800d004605841ba829d0e5637041358271000a17dca048e9b178602645df429d808e2e3c01e814d04cb2edc14d8d651c55062e1328bbd04e6068c5e0806500460a745d781db1792355c0c5429d978a02d40d18bc1029a2edc01e8047171e14542908bc71792169406187b30f5d099613981a3178207640ee826484e70a745dc80b503462f04032803d029a2edc1888047171e0a6c6b28057004609cc3d080871786127c06c832f179a0a8c2fb8ade854705345db875b0aa90a7605a803d029a2edc1888047171e359402b80850f4209ce0238b8f007a05340618bb683ef07345d940b5978a1c2c5e4803d029a2edc1888d65008e2e3c14d81f7016a2ef40d18bc100ca12446ab8bcc83ef068c5e0800d0046182c0b085210e162f220d1cbc5007a05345db8311008e2e3c14d8d65091a2ccc38f414d829a0d1401e414d978a018c01e8337008e2e3c0118bcb056a036414e81a3178207dc5e683190952128c1468bc917860dd41398b1b0a022ce486b800302990a765e5829d08862f0214ec5f7008e2e3c01e8d6503ee2f342518bc31bc61e9c39a941a807b2eec01e8bca852b1dcc3504217864640fa081d40d1b3e0c2204cc09907d61e3c39587a908c101c62d28ed70f1d016e3b68732807b011c5c7805b0bee0a5401e805b004617f43008bcd17820ca4733405b80b6011c030802302ee05f42b0820b0a9e3614412405b808e2e3c15b805b179a011c5c7802302062edc0388e5b17720bec6e78dc11cb9040e08180231c9e110c5e08bc5008e2e3c0068adb042e2ed46cf82190dc62d0c5df8291006e05363d387350f1d040e0238b8f020600f65db814d1f7e2ed410b8bc1007a2f1211acd91050d085e0238b8f046a2f12081c05b179a008c0388e5b17720bec6e78dc10e56011c3084071863e011c5c7848905f61c7c5e084a5093e2f145e48bc30d0a2b7457081d703ba085c5d88bbd17720ecc64b820f1769016e0238b8f00460ca45e280d90206122425384a309522f045e18bc91bc6021c3d28deb1b5a01c414a8f17006a2ed47df805b176d0a560238b8f05460abc5db8fbf176901c65e28047171e128c5e184a71782378c3d387350f4a36b46f5808709522f2424481030652016c5db8613052a01c40344295808e2e3c0068adb006e00d4119cbbf176a01b610c8b4280b7011c5c780231f6624ac5768bbc808f008c02f8047179a01b4594877517760ca402d867901b102ee1f6942e80db08cc5e08bcb085e2ecc1548bb70c0201b406480cb01b603dc3a18bbb178a02ec188848d05e64134a02406d84662f045e582a9176e18040238bcd085e2ecc02f8023059e01b45dd8329052a2f1406c8bc3091a12a41f68bc9086634fc6ee406d976e08cc5e5805f00460a7416a80d900da2f1216ac047179a10bc1c18bb2859f2f2c341805b1c5a2eea02dc047179a016c19483588553011c5e6805b179610bc5d9805f00460ccca008fc3269e2c743c68bb9176a0aa406c8bc516460b3c341868b06a90b3e2178bb3008e2f345e284a91792040c04282331782017402d8bab061e3aa45dd42a9810a08cc5e0805d1796036c07b8bbb178a0c3c17382a9091a4bb2119c047179a120c5dd8233085e36945d9426597fe2eba119c047179a129c02f802301b210bc5d98047179a0cd45de84831c8d011e5e5805f001a011c2fe85fb176e2f045e2810309221a141198bb5008a086401683e707e20fe45df8e0b178508ce5e580470bf62f042fe8bb70bee016c11980c916560a1a119cbcb00b6011c2fb85fb17822f143428491020617f45db8fc317720c6c2178bb3004611342278bbf178e16ac25c84b50f6a127c3c58e4f17760aa41738340808f011c5e241ff862a1e82023c047178e07fc5e08bcb03ee2eec3428103085e2ecc2288bbf052221dc6f58bc90f661f441324047859e15540ff8bc117961a14081849b00ba10bc5d982330f661edc6f58433086e0fb427b84f909fa2f0c5e48baf065612840238746859f07fc5e08bcb03ee2eec07b86850206126c334842f1766008c30e8e4f059e2efc2288bc704661ecc6f58433086e0fb427c8e0d17850b3e0ff8bc10cd218745e5802303ee2eec07b8e4f0d0a040c2178bb3052221dc6f58bc90f661284132d3f5178507fe132844304ca2f2c5e28685085e2ecc2528bc90b5207fc555844f0b7507fe334826517962f1434282cf05aa10bc5d984a5179216a40ff83c90cc219744b28aa504560bd21e4c6690d321c541d18aac85ab10bc5d984a517922f142d4805b088624c449281ffa2121c640ff42cf84ca2f145e586850cd2016c19b869d059e110c49842cf866e2f1406b8bcb053a2edc22181a284cb2f2c1328edd04ca008c07b8e4f15862eda132c02304ca2edc3ba8bbb01ee393a132c2cf008e017c01180f71cb61d445dc8327177a373c3b88de5042e0f0416a405b85f61dd45dd82c1176a0afc5db820f01ee0a3c5e5842f1766017c006802307921d44244805b017a0c7c18e8317178a2f345de8bb909060a542548e3917822f0c5e483ed0b5210cc3d187a50f2636b41378375165a16442b38b0080b72f2c01187751776)) (q (ReplayFast.packedGroup 6 0x2e3c06d82688023011c75a4003800200140238b8f01f22eec1888313176e2ef401e8003054e00445da403d8002001407c8bbb06262ef41878bb9062a2f341888bb7018202f400a8baf007a2f04038872b1b6213dc0668501178e08845e4403d80020c4c5de830f17720c545e68311176e030405e800501b6032c0238b8f001a2b6c30a8d2b07024a9427b8b411b621caa000c001017e00545d7800501b6011c5c78bc516fa2bd45e08047171e123c2488bc9179a18540a34011800a032410c828f050e1b8c0628047171e003456d8b4305622efc0358bba800300140628047171e003456d803d01322edc000828f00060e0415882ab17762ed410c800b80da01ac5df4003851e011c5c78da10bf1000600a8baf000607dc00180710e561e743bd8015175e076c5e481d3176200f404c8bb7000202d45dd800b070202e45e080c3176a3e0c5dc821f00223df2061c0051f2e00545d780c9018a011c5c7800d15b608640368bbf05220fa489f85f708622f1c14384f7158e08845e640b9800a3e5c00a8baf03b62f240e98bb1008e2e3c56d8147040e05d2005c0051f2e07d400180710e6a1edc39987b90e561dec00a8baf03a62ec40ed803d01322edc00080b5177603240118dff1772002c5da90730bee2f2c3458b091dee16ba005c2111c1d000e01e8099176e000405a8bbb002a2ebc00280db008e2e3c02b8dc9005e000c01b80351ba22efc5da837502d5000600a8baf000a036c0648047171e008c0428083017200040058bb9176201a41d9872b0e9a39040a24099802a2ebc5618099176a083c061872b1b820dec13540c381322ed40238b8f006a2b0c061409981c62eec561803d002a2ebc00280c9008e2e3c011814b0132074c0ed81cd17622f245d98f9700e21cac39a8dc10f6e062c5e08af9179a43141ba83d71b5211ba0c5c005002a2ebc0e68bb31f2e076c5e481d317622b0c06580c5008e2e3c0068adb040e062c5df8261092d062e02983f1005a08346ad826d0a3e17dc74d409995860264002414b802a2ebc00280db008e2e3c042808301722ee45d890630eed038e00a8baf000a036c0238b8f01f22ecc0e68e7c816b00545d7800501f22ecc0e6809981b6011c5c780571c4d00f600a8baf000a036c0238b8f177a076401e8bb70fae188201ec015175e011c5c7800501322eec07c8bb3007a2ef406d8d9f176a00d405a8dcb00d2002c3e740b5808e2e3c6cf8bb5006a001400a8baf178a076406d8057051e50345dc8b470e5e2c7a04cc03d008e2e3c04c82a70536038c5da8219176d026600280db008e2e3c02b8015175e2ef40ec80990f421dcc3e4872b016a2edc1be8462816b00f400a8baf177a07640238b8f00ae001406d80990f921cac05a8bbf029600bc01a8bb502d7086400280c9018a011c5c7800d051a17dc016937907e22f0c5e08df31795052e00a8baf177a07640238b8f00ae001406d80991b9102d60238b8f006e02d204cc03d177a00545d780850002002c5dc8099176a086c07187cf0169038e00280c9008e2e3c147829b050a2eda05ac00501b6011c0348b8e81332ef40238b8f001600545d781d9000a036c1bc80b4807b2ef401e8099176d030e00280db00d102d60a28db7282d026604c800b00020dd400a8baf03b2001406d8047171e3f047124099978a00545d781d9008e2e3c1ba80991bbe2eea04cc005008e2e3c00a8baf06ea004c13e814a807b00541318386802b00f40ac8015007a00140238b8f01322edc00986e101850266002801501f200f402380b501321e745e2803d09ee12345998436818702643ce8005002a00f427b80c9008e2e3c56d80131b3e17dc5da803501864084704851d041a2f045698436818700140238b8f002a004c2fb8bc501f200f427b828f1e2602d60c085151781026601e8005008e2e3c00a8099176e004c370872b01b603140068adb01c6388c11940998e56011c5c7829f00e336cc0024015807a00545e08521179214545e38047171e2eec0388bb701861ecc5e2848f0b4a1eba00acbbb00e22edc1888047171e0a6c01e84f701321cac3ce8dc1166609b400a84348133011c5c78bbb04ca01c65dd803d000a036c06480c5008e2e3c0068adb02b202d45e085150a3a14942908bc71b2240845e4828d1f260a3c2238bcd005a2f2c24e802f0d0e01c404c40b5807a05645dd800501b603240238b8f016a1caca0b8bb50432064414240b58f3a00f40ac84f7016a2f240238005019205342fb8394829b12643ce8436816b00f427b80050192011c0068adb0a36148c2888d911f2e0a342468dae807b00340118161016a2eec01e8b15176d00f601e8bc1166602d45dd8311008e2e3c14d803d1782003401181610c16001406d871e816b00f45e0800d004605843058375000a036c0238b8f016a2ef41bf8bb7053e38ac3958dc116dd02d66a38004807b00f40b58bb316da0034011803d008e2e3c0b0860b000a112c0b580fb16ca2f0c5e582b706562efc06d8e230e5637041ba837f176e36a414b8bb90c8e2f3201ec005008e00f404ccf97030100f60028047007a02645dd403d808e2e3c5e3800d00460584305800501b6032c19b80fb04120ac471587350f6e00f43d7409981f2060201ec5a516a900160238b8f007a068c5e08bc504e6001425284a717922f340e881db1766) (q (ReplayFast.packedGroup 6 0x270a549c2750585075632d85db05b619320e9c1d503a607340ec8c4883ab2a4c0e581d518192a4e6048c06932f0b747444965a81a3f0c3719036926316344d6492b8bb2176c3a748f38d863b22466cc3f0b5630e244bc05f00865122442c86907a521de35e837102122d0a424c085061e1e8241bc8e911e214ec47147ef8e0e1bfc98b478b8cca1e2c82a8ff48fbf08ac2f147d7890a38dc23f47d58946408a3e8c2db0bb64e723e7c2db04451f26a2186bb1eb51f1e13a82c68f7f173441e47bd8ab603323ddc6d122f51e3e257869289a3153c0ac93ff0f1e01fc01384d1053a4dba3dac4190ce11ece0ac88cc8f5f00b42ed900c8f5b06241b047a988be193a0c6c59503191e961eb832722e91e66222871e8f171e2c2f647938052007c09f478f82b205ec9ff8043027d1e36166911a8f173cec12985f48f0f41548d2478594864a7c2964781a3d222123bfc3c1112d1df611b824500591dee3728dab1ee11de626488408eeb1dd4630868718f51dd6345868518d11dce1cf910a8ee3459c4e9476da4b624ba3b3c39f23511d864e081f911211d7e1cf89968ebb25cc8d6475ba1e2272a3aac3c11c091d4e1e58e028e9f048c099802c8933054484440df8396037a14ec6e10539050e24c8142801f03ac00747478caa469a289c55b0a250afe19282be83bb1b840ee4743808a2b2a39fc65f1dcd1cf610e94128e4b3bd49f94723806250a238fc54528711c2e2b088368d430c9c6ed469780c6441234ac5411edd0a8e0dc82a283bf06cc0ef46718cae3b4a324c6552861079e0f38da68c87017c9e04621a0924d2a308cd871979182e32a93568c0b006c74846018aea39a22ffc57d255917f63df93748bf7192c32884a7217117e60788e548b7f45548c445b581e2419a2d4c04f1af5037e06f943285130a241438375061a37422d3c3851dd1168e32e86790886471a093c139024e421a2ccc5751b2d164638c91f28b130cc414545559e02428a29ec13525b914be2ad8f6c8a5315a422f81188a4f12f435d92a109b9149636590848a470a1c7df85d10bdd147622e8e9b08b5146e38a90b68a2704cc20f84f08a234054a13450f881a13b2285c12f030114062b08180896f06242b544b587ba1a3a250c4450dc2132429344978ae63caa24ac54b0a51120e11d826c88fb1c642ba85be88e74384237c391073e2872231c6e10a59113e9f7813106e1111e04882f48873173421ac419208110ce328864b065e1a02218c7ef0d4510be2bc84ec87d73c6484d43e985c2088a1edc35f06d908d61c5838d066208d21e8c3bd1b290f2632c8d3287070e74463437d8cae17d21aac15903b64e0a1a2c37106de04c4737432b8b8a1a947eb864c863f00f430d431b9d0a3aba18cc1f1095243142d086e5207a07c418c909f0952168418d8eb90e323634432431b863207c425485a1213e0c6c37f8e5286370cd40f8831903860f5c84f90c5095216840e383b3032a174c33986510636121c028937905021b9419a84a921223ac218dc6e5253e290c2a593da863315dc84f43178d2e1a54384414f829e3fec0ae8f9c85830bdc02282c106e2388215fc2bf050d0c4e0e1804903810bee027804b03890bce20384e085d704248af42e78b2616ea16ac573026a13bc26584cd25b60dca167d3e324490abe21e86e509921b0c20f844d22724b3c6c8802c8553041c0cc41df820e077c0cc42a381e202ae02480aa853b153c736429ba26e4632148c0d706520c8c7cc42738ca20c24251902484e3009c00d825a84db3cec2f8426b8cb60b741844269895e1a32132c65f0e3234ba0d1c1370345098e32a94312236290c81b4261a776485c79d8ff524dd08ce0aa912a844319cc5ca421f8cee3afa108c4070bc1083e32c867325a2081e380848683ff1a9c26f41f782b2152c967827d05020dbc0fb84cf088e14b20fbc1db03a107762ea84470c31076e027804502f9074601681211d89068e1278372832308242e0418b89423e7a006c00d17c22f641738bdc82d71a143448cd8829729dc2c38a92828f29e454a41258d720e2a080c06300d9038e3628708819b105ca1140c38d6e1ae46b540c18cae0b847fa8ed2817f18d448840bd8a6e466a05cc65b289e0c1405ac6691fdd026600d812524e901c632d82dd0ca101ae0ef8371020e48ca034c667267d011e52c870c807b1adc1c4402f8cca091c8294023891e07743e44015866a3e8a009c10727ad004607481fe801b003465482eb1915003617682e91909002e34084a30ca10016371838a800711f44414001802a2ebc0058e8b00160dd401e8bb7002200545d78047171e000c000800501b6003401180131b3e2ed401a8e4900d22ee4395874d00d63e2c6ec4013808e000c07d8004801700545d78047171e000400280db001a008c0058bbb061e0c4c5dc8bbd1796506c035872b1d1a2ec2005c03d176e000400a8baf000a03140238b8f001a2b6c0098071177a00bc5dc8e4906362ed45e682190576184c005402f80e22ef401e8bb7002200545d78047171e001406d800d0046087c0358bb11c7e00bc01a8bb505760bdc9914071800a2f1401e8bb7002200545d78047171e000406080bd01b60c8456c8bcd00d21cac590904a80d70ecc0cf403d800200140648023063a0c5c5de8bb9007a04045d8403d802a2ebc0028011008e) (ReplayFast.packedGroup 6 0x42c228805f1a4a118c6cf85f70012003c012802d07ce0042012c10b0242009408840119b3e0af46d08219008a0974a0683b5050a0ccc34e80d701a6042c0048451089a017c016840d007204b40cb81430b3e01743ba8011015633346648c4d0fa63302055c3e101bd00e66cf82bd1b42086414283330d3a0c3406b80d3281a042c0048451089a00940a1859f00ba1dd4008803917ea1a1c6014039815603fc1f0803880bb2af463e8cff18ae159c0a3400f808a1a74226845100be3494231830d01ae034c2fb80ef005a10340074059857a01140b78b0e801f003c02e805881df011412e805f00524fba05dc44d04320af402f8285066617a47fa80ef0c3101760a18abc80b301646408c7718da318c6398c0f0922021c31c80ed00ba1c9a02cc10f0922016461a8c271862021c31c805d256d016624880eb00b2073405d8cc3195e2b947de40bb839a016407581691976338465680bb109105a602c8169051232ca0b4c1cd00b203ac0428b47164a509c6f587b70c7212e42498d02821f03ac6768c41196e33e468381cf00b202142468dec801f1dd43458685001e335a077c10b021e0484077410f804a4eaa007c68b0d0a308c0078cc682170024228844d057a0864022805f02d250ac0b2810b021e367c14290ab01a6035c1998b0f0bd2451463781430b3e1bbc52c8c64828716842e0410f9d8a05447fa410b9a9a4ad485540df87c631aa00ac67d0029009610c805f057a01141b8825d083217ac2f480df004a11443b5817b0b6a03bc08782bf1f860c1a077c2bd08a242ac6a6914a81d324d419e88c681bf086402f87431c32011420793ee815730746658cc119a23c2427e818a8073309465c8cdb19ce32ac67181cd01d2126c04284fd1ba900466178c17183a309461d805d1f0202140e7849b1bd60042012c2bd0432011402f80aa801300940048039187102ae0858ff51d8900e60b48c7928560f7c672400980122b7c05583332612086415e934f0c1a17dc30980ef02861134004802501be1234022876b00be10640e48ff5268a043c5888bed186e3084605863901da1e7c39b8039179e0bf402040398072069c7ca41c981560ccc9848219057a4d3c30680ef0286113401280df008a1dac02f8ff5039204347c241c99fea4d3c30685f7091a017461b8c2118324d1408780870c7203b41878c0b1bd61e840e48c4309521682055c009057a011410c80ab00120af485584511a9a0dc48a54289810e4adc31c414380120af40228289028650348558c59289e39ba0a1c009057a086402280ab81563f0c0a142898faa106456f40ef80123efc160911b064a424a06fcc3302d250aca168c7480db124434484b8804b0024228844d057a086402f814100da50346cf82851b4242ac692833308c6037c6798bfd19fa33146588cdf01fe124407681d906f2009206fc69d0bee0164144848d01de0e1427e84371bd60e6c5f98bf701be2fea1cdd4830b9233bc65f86891a9a2a3c1cd8916870b301480e8cea81df12343ab8dd70f4e03bc27e8436851330046848ce51a1a13f42e4818b89363bca036c00908a2113415e804504320dd40368c011a1233cc27e94831d8a1d5c20c87a721ae34044b287d518b101b600482bd043201140368fc3269e050e62c8ec481df016466a8cb519d6037e0768b3e80db01b4228805f0bee0a0c077848d05121d5c3d380df028610dc27e8c7f1a1e03d40c54289815618341ba800908a20af4022876b0432017c6e18ec50512520c27e810f18b50a260878bee81df02ac306806d0012114422682bd008a1dac10c805f18ea33dc5fe80f51d8a103c2f5841901de05267318650821f3fd40878f8481df1b8c0a086471fea3e14678838b021e122c6ab8c55188633ec27d85670b4a17f206fc48d070902ae371800908a2113415e8045212a2b7430c8e6f0e0e199c35d85d509de10aa036c451001207d40a0817a80130af410c804502de2334004806d02124db4a44406d8012041c07e8029029201b40e688cd06ea114422682bd0432011402f81451bae1d941448cf718aa16ac75280df03422fa43b780ef015634ec20c825c851303f40e680eb020e0af40228219091a04247e18c4b0511002602f8219057a01143b5800916850e1621b863909fa3412004c8cd008a0af402f8219214e052403681cd00b205bc228844d0dc60e0456c8fc3050e4d3c069830d1fea00b4737825d07ce0b941da812d0fce52241c2800907c21e8a004ccfd196233c40048c54870b2b84662406d919a05241ef82bd008a1dac10c805f00da30ac9b6838116860426084812124e20972036c2bd008a1dac02f8105070a01b2466c149057a11442268219281a367c1428da102ca0c341998ae3188e30e46198c2b119a308460c849101d61a2402e81cf010a34f2571cae3198a0f8466f4ae38f460f84570cccf001e33523d1cce5001e33aa0a4c2bd02de05246cf8da118cd052622882bd02de31fc2268c7502ca304427e8c79091a01143b5821900be052415f936d18cd05261ba85f70dc610dc3d18d61029203f45a14add95ba2b7e15e8219008a3b1256ed0950b9611342f64adb82de0dc256ccfbf02ca0012569c2ab21012b3e084909a9597170c0f285b8958f139c6aa4ac58a6e451a561c07109463c92560c20901f52af652a8aaf151e14d45394a95873e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x483a587c70709d92c2e2678adc88f712bc23d4b0983463d5c0ca877487970f2c9d742d58aae0b523bcc573161114fe29f8778961314fc2dc45c38e3215d42e14b078cc20d2c1824b05859a0caa3d0c5750f412c0e2e98f8c83cf15dc10281c103ce05ea580c67d0cfe036257fc67d2052127c7874afd8096097257dc6c30af6219257cc4050bcd0d0e1a1834901b12bd60648d42838b15ec27784cd023b04740e24af3830205f40fe816095df0c141848aed81e60d62575c27504bd2b9e0f4925c870b0664154827106e502be07980ae80bf017c1c24ae580be42ea571c05f21d1065e02f81968317017c0c540ef80be03ba085c05f021524ae02f892a8f5f017c3d745a980be16a23bec05f0ef91d3e02f874e8f17017c3c5449980be12622fdc05f0bf51e1e02f8786824f017c093444f80be113a218c05f08612b8602f91d68637017c18d42af80be0aba16ac05f05a9030602f80c084db017c13641f780be07da0e8c05f03a10bae02f82ea95bf017c8434add80be4ba20a7c05f029d0b3e02f82ce843f017c10f4ad980be2d0a4b2c05f214d24c602f90f491d7017c79d48cd80be5182452c05f27491fd602f87f487ef017c1fb489780be4fba43bc05f2765098602f826090df017c9c7486b80be4e32433c05f22a5214e02f9368909f017c9bc484d80be4d62424c05f2015211602f93429057017c96d482580be3fd2410c05f2009207e02f8e5a9037017c7d0481380be3e92404c05f1cad200e02f8d568ff7017c6ac47f180be34ea3edc05f1a691f4e02f8d3681b3017c06c402d80be00b23d3c05f1a451e8e36282648f43199c07147758b563c923b2c4bf0a6e4a5a3abc6c510c91d0e0968f408e4f101c84286a50bc118e62be809d17bd185e68985e3059a171432646138cce029c18444778d0a11da2fed37d01e60d5a2e4c6bd0b57017c74245a5824213f602f930e8907026c4cb4323859a0bc2121c65b0e11063e02f8482823b4e440e340d180be063c0168d23019f104421740c580be04dc9aa406581f20c8c1ac406385024c42030c0a70cce0c2a02fc05f07320e7c030880900c636143ed406380c2017c1cc839f1012018c2ad813524cd018e02f839900c2207c714806100be0e642b0854f10264674410406180be0e8c0318061070e4c1c1de80651c5214cc2b08813104a4f1c1b786c92366047202fd04500c601842e4886f00be206c1c8882b070e0ef41c686e30b49019603280610a9e4e8a02fd04500ca017c0628243277a214a062d0450b9221bc06880cf018a018c030805f0ff60d641cb833f10560e1c9e3886b1d4213f2121d0450b9221bc030805f0c2e14cc2ad8845097e16ac12185fd0c25090e031805f066e0cf416182431005185e82285c910de018c030805f02fe07d42d593b707ca200c19b82430585172682286170b92214a30bc54f1c511726822806500c6172436985ab10d63f5c30e4613a40e05da2fec11309bd1726822806500be172443385fd10564f3441e9041108a101425f88a509b917f6031805f072e0e443fd93cf103517262e390450b921fec1ce862910364a9c79445c980ca018c02f82c7044a4f142f245ab80c601841de8387078620aa2d2d0eb10d504763f8884f04960474426456786f6324a27ec66b1746326225cc5730b71124e2b98f6489170b841dd445180a24a4a21bc44d0c3d0ffe20e85590f361bfc3808f2687c315ec27a439b8d6e1ae42ac8d6a870b1b0c99984e70b510c362e882190bdd0b062a5948c857f296415ec39f02e50856381821482e7497c49889b6828715cc269410f8cc6414a02ec3b5033d00260b982bd021e0504004821900ba42ac7e1936d269e4e7c9b784532812194a02ec045057a050c10c800900ba04840b9805f005a10fc2294289873222f20b9c1730285065e828818a8287086415e814321564db40878141032d0a1619c833f12e1073633090ce8393154c2b984f483174a6ca20416982d20e641cb891882d323941d189fe8287002415e821902d1043e00482bd0432043c0b2816902ca0af410c804500be42ac0a88ec51e76062a087c009057a08640878143057e42ac9b692b5039a05bc0e486712839073615e8143215608649b681978012065a0e4cc1118560f846104197a73e062e1b894108287002415e821900ba2b6c004814308a6086415e804502861dac30b860f087e225c0bd414384320af4004805d02e60dc2087c009057a08640878173028605a61b8805c82870af410c82bf269e1a72087c009057a0864022805f08a64ac434e8fbf00ba485421f81d082171d3c27840ff87be0f8c60d40ef804a113a06fc0df142e0e8c47540df87320e5c49740bb8a76242a055c0ab072e0e8c44e40ab90ea0e64440405d808a09742e59410804b0ffc9f140158cce3522007d36d1f860ed2004c21900120af400790ab256a4d3c15f869d1f863164a0e401183c63b1a007c00f00be0af403d810b0dc601142268011004a00541c5402580be011410c82bd001e00947fa810b08a204240bd40598a6e14ec488403983c6082a012c05f008a0af4226800f00221834371876b043221dc12e40118dc6086484a861904ba1754227400f889a0af4022821900be0a141998011214e421c893800e80230af405d821901dd003e2268219057a0a1419980bb00b250346d0804504ba) (ReplayFast.packedGroup 6 0x5040af41dd83221b8c34e8055a04e0a04141843f0886183c3a788091ca21d440af8259083e01520c8c6e30c361aec1c7851302a22b7a0afc6c30f4e3e120a0c41f08ba010c27a40f5888a13242a0846323aa057c0a086790cf6036494180f509262d9a0a0c4c90a824754222846303ba2db205fc0050a0e064405f814103e207ec0a081f10b42110c5d58b3a82831b8c1c5838903de2efc2d08679175502fe0c880050a0e02fc0f8814103f719e42d04141800a140c1418191017e20ac0f885070b422e142cb40bf8322160405f8669209102fe41580050a0e1b2428182830322160437181fb08862e1430c80bf22ca4d249cf84bf028214120fdc82b000a141c36485030506064437485a1018e1a7483e9119017e07ea281c1910a0607c40028b3b0a0e1682281c00516760644283932f0b4106463718191175e0a0c0028bbf175619e42818bc3877a1b247eb45038716055406c807b0a052ebe0c886c90dc60e245d783bd1fad2f060048456975f1b8c5d7861a97570a043718bab0c312efe140843f089d140e0a886c508ae116c080816706e507ee889916503f64d220c8c005105645942839349177e1b24002819110561ba488981fb86ea05162c387110b5e073c0a290b483231c642b08190828b3d5425f8f0b27aa140c28281451ac607ea0bac43f09a605d25dfc533017e1c640c8c1910cf220325dec70108fd02fe05f8bb90c6a2eee9778a609773240c29c89049693293482440bfa38a14dc29d80be83231c642b08191101a52345a445078dc611140ac8ab10a0d13a62748456976f4ccc1b84bb5879a0f3c06c4bb380a601441b94bb18e924f225d7c5d7175717542274129827a04a2208c579174613bc27684110e9d2e8e2bc84cb0f4e1d3c21284f4971f175c5c741278af61aec09384ee971f1aec2ea874f09dd2e1638c80cb28b12bf61828afd060d2df638c92d096e303141b84b6f840205fa5b3c4c916ce1854231815f1bed2d9e84f914883bb0a040ee84c902ba00b45b3870722412db6848861c96cf50dc277406f8e32425c03785b896cb1c6432f8b558b2210c42e14b4f8e0e1c0434d4b498cf603625a3c34b03992cee33c84430c392cce8ee80d88a1310b40a0850890ff197c20b93e09057001416ac27d00fe20fca33834f05aa480a08dc11b05e90b563718df90466036432a8afe800b1ba4415941d05aa21fc0024b1b8a82132403f871f1ae23d1c89c851327fe110421e802d15ea206c13a82c890ff0e7c990905d02b2153c03f8b15125a2c6c21e819690570b5455882d50c0b111437281590a0f153c8ad90510c32427c6ca42d5800a18c428386270dd25074302887f14de0b54415450b840a142a43fc0050c4e18c42838a8b097e14dc30286e90ac250748f284dc8a0f1ba443f80050c6218d448b8605073e3ce42838d6f1215141e36285610dc60dbc1b8813102422b7c283810100121172283c6e3071a4e540a0842d0a0d2ca6083819c90ff2cec30245a784ea00b420685a708b1181600286270c6218145558a8b10fe22d429c81f90b5e160c54f48b1a812115a43fcd8510570e7c99046058c0a001431a86310dd220ac4938917233a242c1cf8d6f1e7120ae371827d25b201fc9d69467058e0c7c415877d1a8221fc361855b09cf06047a584e70b5121fe002863110fe0e7c4e2487f800a18c480980050c6209f41cf88b1134d181600286350c621814599887e916312fc2c38539116248e401e48b18d924e5421685028c0b09f437186c9116100163748605000a2ca4a0e8b438a8e01fc9ff820904022d0c13c92ce9687151c06c8b41888247ea59ec54700fe08149ff4b298c0a0014558c159053a111435d915b272a16542c9828301b201ec9df492d80fe2c6c58a8b29125a00b248ec07f275a0b1c56c802d1dd21162002c0050c0a2474374941d150e0e7c4e582d50eca29aa496c1211fbd04a6094802c923b00143028b3b125900163158005150a1bbc374941d0c0a18ac1cf89c905aa29a447ac4bf252d001631b8605000a2cec489400595622cf431b891d258a24742c68005227a35e41db83c111e92cfe2c68389077a35e259ec60516774b6413e86e300fe4eb4a3382c70efa0c7c59cc357166f4bec0c8431f8dc60c9c194831e95632ac459b8d85164d2cde3158d8516252ac65588b338dd236145994ab18c0a081413e86e30ac201fc0c0817f0256047c0aa8adf07124e5430d83350886036454dd2fb0b75181654d8d850c092a9e140939495372c9c3028d850dd22ccc31586eb16261b8c13e88b1a4060ef42e98fd70c3521ee1cf89ae8c0b21ec5538637124618ac5528605259521ee377887b15363dda43dc6370c562ac443d88b10c0a2cc61cf889095632cc45588b3706de0dc402786c50dde18dc6b78121120e0b3c25e9296966f1ba4599c39f1e712cc6598836f049208e4302862b06e21b146b7812114d216ac0c58765150918161b78249276a1b14371827d071a181427e8adf1dd24e52598c62b1626480c1de807f28ce0cdc9144b2f82ba20aa596c3c107c92ca603f8b15165124b61d1892c965701fc58a838d16532c6c0a8802c964f0e7c4e54b258312441a591c3c11c012c8613e927c963f129406c4b1d8b0e1e0a54dc58515352c6e13a8239058d2c561248fae8fe30dc43f8836e96270e7c4e44b1185d6)) (q (ReplayFast.packedGroup 6 0x5b61a582471fd902c636085cd268900e601c80050042287c32e8261003605b403f83f702a2047c41f817702fa4ec40fe8203015a02c40ca821f10f24cc2058c65d1bb64e8434e86690dd20af431040398042001403f80390696091c1654039804201fc50f80050cba098400d92170d8217340c580390a66147406a860e8073001432e802104c2006c36092170b9a062c338840507ee054405880390d3a19a444f8b4881631b24002865d0042098403f815102ee041c00d86c1242e17340c5816d01620fdc0f9869d14424e820f9c6690cba1c3c38683bd0b024e840f980fb043d28861de82bd0e21287e002865d00422476130801b242e1b047fe86e304fa40ec225891c8c1f147422d80cb0c1d27267e1934f0c99169e065851c8043169c00280210cba272412a8241057e41042078896939317bc7d782be925b209447585ec922319d481149038dca1b042e68671268a1e1c35e842126a6388447ad29f09461932453ce610d312036143934f245d169e002865d0b4e10742ad880c8b4f008445385a711ea1f1429c887c91eb14ec29b8a7f0c5e24422d3c0210b4e00120f8c1f12545169e32e85a69153153ca4348a7800a008432e85a706ea228636486e922ca444c0a29348913f4194785932c90fb298c31789048f8b294c31789028f8705541e7838687d71ba48898e0326910afe3b0815111d50086002865d1ffa103c93d802127d21f6a010c0050b9618ec32e8ffd0dc649ec18785a3057e008443386430f0e0faa33dca1f0a722882321c11f26a118ee371867b0506186a1f5c0050cba3ff4210927b1c42446a187c44d001240ea010c0050cba1b8c36085cb00421e1c15f927b04df05441c68009041b4ccc0be4021800a0afc923927b0cba3ff421085a30b961b8c0b686830bba3fc412b8e2107d608341868063207619ec226817d02aa036406d86e30bee0dd41c4818100422e7431d87c30f8a1f046e087890e6a09bc7158b9717222e6418782e906810afe00285070cba3ff4371844b20760a04412815107160ef437486c9057e1c420b6c65d02da190c13048798e0250fa321c4350b9e1adca1a841900fe3d2c87993ad0a9e0aec739869c82db10d42e786b70d761064a1a86c102da117400493ad0c8505b621a9435228219743b0854f086a17442e79141083205440b6802d21e6012ca0484809093463c183480d882a17b435d85d102151d8635b87608ecb1f6c2e78848807319749d0834f00711d861c6838b061a4db22d3d36f061a4b3a168c0cb01aa082a0bccb430ba901567f8804108b9001600282d102f201542d385d48c1b0f048b745d58e3215848fd8f4b1d361294253880c8b4f0b445a181788a07002422c44639a964b02168c4630b4e0b440bc85032595169e16885d5025e05e458d8d6f0d86118c43d839f0ab601fc9298fd902fa107c35c84cd0b4e26e22eac17905a22c6c6b784630baa14e443d45d59ade21ec2c3839f0ec216ba168c46305a21834530839f13821d9453e42d185a2118c30692f10baa294443c8d85134521e62c39111113d175623185d51b0a0e7c4d784bf1c060ef41db81831f8e26e22eac463073e17542c38765222222422eac463135e4a6453a42d188c6183497884630baa18341cf86cb05a221f47008a5085a3118c1688d8522010b462ea86cb08c6001443c83c11c060f0416888a690f31754365846306ea0514514460d90f218340bc487982f2001403f883f03b917562ea846300aa35bc58945d588c601545528a69073e272494c8a988a13103442244638dde01540bc84630c1a189c2848a7f0baa298c6b78a948bab12fc1cf929713851426231800500aa05e4306807f0a1236142ea855b15f604bc7ec817d03021bfc35d8155040647ec307d4090bf51756313805506ea20ac1cf85d51349142623186c900aa05e430686270c1e156c6b7850910570e7c4d8460f8c4e015430785870e924444450474986ea1752307c62700aa294c1cf89b1253229da306c6e502b2153c9d892cf046609d47a5805105d64a8a2d3c5a7167d14262c3807f232607d40bf850923f5118e377839f02f2001403f883f03ba189c02a84631b0a270c4c590ff13611756364814488c7189c0bc805508c629fc4e1850311ea298a231c6c90c4e05e402a84630a06262c59189b08a07156c24cc135125a103481544638d92189c02a800506ea118c8ca81451141118e51588a907820b460fc83e5066e47c438741dd80fe153c9ff8ddb1b2905e61d186ef00aa05e4168836f06e235bc9f58113120e467c0ee417980aa189c31a82d106de0dc46b793eb022624247aa817885a3118c589862f05a1118e31386351d3d0e3e29d890883f700ac00f825a83bb244c3178a848323486454841798dd2189c55c40bf8caa2afa02ac0bf1ade015207ac12906e10156002882b017e03d45e1805482bf07e443c40558ab6064402a80c70d3a41f434c8701171e0504031815e80ab1b8c34e80550ab6064434e86c30dc62cec30d88130ea21aec2eb85d508ba144c24c874f02f106463718283064e186c5a78b8e81eb02fc2ad8005105603d40c881dd02aa2ec48c893c9050218340af41dd800a20ac05f80f5032219e433d855b0d86036403d845b08ba1d245d8841f18e212620c8c0bf0ab620ac002819105060a040ee80c70d3a41f434c8701171e) (q (ReplayFast.packedGroup 6 0x1fc5284b1d88163522028c05108552c6e218859096232bcc7ae4b0f9a4e21a257dc6e304fa4b6459549e9873227a2579c41f081a04a455fc7a727712aae2658128886f3ccc92981270d7210da3f7c56106b6047c3f7826089fb225c01384fc954b153c5a04a998dfe0c124fcc07f1e96240c21545018ac227e21adc07f040a1402180c30106b52a56261858d096d12862a084a08b4b16941b841eda14607b40bf4a9184820dba467c8d50a76233a4fcc4191e9527a64f489f913d927a629d853913d12a2e4d2853713612a1e19e8446950b044c53ec5611ec125d64bd853b12e929de29d8537135929d65358537150d04160c0810502fd29a600289f30c6227ba530c1e91c75294e20f804f09e9143e3d384ef8ab613bc2ad850f0e9d06468b5819093f314dc4fc4a5188b6117421f842a945708042e0480990120bdc8c04a21849e3eba1cac39505911b3e35386cf0d9649b451089e4945347145dd4a21a332284a317c0050c5d287e120892d005221320a5c14b0b0a4452485c8252081240e2a7932691e7189c259462f8dd218ba450c399073e25fa317c0df000a189c31a862e913f479c4d248838732283243ec3e11106071243cc07f109335c4097855b1fb21334579483d86de08e45b840c5818a0dca3e2c69d1b3e18723c3c01f01511d9635485e48e93076c12f46eb873227920bcc22502f118be1cc88ec8c572124182462181e20c1a307c113036117c633388f28bd715142648579019e168e3a792dc8a57237c38744f38d8a0dbc1b882390492048424acadf16210a1e10c8286882701040e343f788264962186c34900f20b2a15fcfc306190086025804f038d00460ac8494800b001400881f100410af620e85531eba0e3c265826f899a05720f8c41d035301fc10641798be217d435d85cf0ba21c1c3a784f280430e7c00880052152092c010862b02f207744d2417983e2008431580050ce2101400890a904960e7c0bc81a9136100860028671080a0044854824b00420e7c0bc89a7035226ca0f8c0050022077632b891c8377502490d40b18dca1b0432b90a90ce202c490b8ad882f3056400886e5000a05e4126823b168601fc9d8854f02fe0bac7a488a91abd05e60ac80110dca008400286c10dd22d0c03f93b10a9e3fb4163817f0e3609e46a080f903ba199438482330376082a0aec24d047600b20adc7a703e100460028657002200141b78255048224b4014844e80230e8c01080110a5505164858537122d00460a28005002217ac3384011828a00442b080050b961b8c360815b04de1e1a0adcffd081e014c8a0825702b611ac9a94145a1520012008c005002210741fb82bc817705949834011828a001415e817900420afc31b862f14de2aac0088009017605743a48a8a857f0af41b88005004205e415e8145002200240ae8165070e0ef415f85a2857b00840bc82bd02f20084295c39f0c1d05161b7802102f202ec1ba852b057a0512307c8d90c56236a295c52b002211340ac8d9521620ef42c086eb0e2114ae00285f10d6e1aec0bc80110d8208d403a815104d900460108179000a004429980bb083a11721c7c5f10bea1aec58740bb8a5602ec315838f124902ee05d89268a5718dc3178aab0a7629ba291c41d07ef0fdc12082550f4e166a1fbc5f106e6173c2e8812887d719943c34011800a004420e820c8023008400883f707d6148c002825106a62e720aec6e5071a05743b2452382f20fdc9f586c900420dd429583bd0a45168e4938e03122d14ae1fb83eb000a09440088021070e0dc40b1816706a631ba291c523057f18ac4928e031229094e12982bf0bd9051636485230c56249448481451229148e493890b028a245a1fbc36f07d700441ba92cf1141004600281791f86004410c934f18b10c361438325060900461b78005004205e4360830d26da0e041bf801d004e09b42028011046a153c25e82bd0d92137443e87c5163a242a008c17906de0c347e1936d06fe0cc4013817d02fe2d340d98010861b0dd46ca88a0857b18dc317839f139d05e60028179083a19c2106c55b08b905e6010800502f20fac15e84050b961b04106844d212a19a47c284bd06190fae52a863700b301645dc420d800a0af420786e3041a42a41f593ad0fb50fae00285cb0dc6083430d86c120763bc40bc8c71077a0faa106c005057a108420785cb0dc61b04140802d02a2083415e844b000a0af436085cb02f23e1425e90950cd21014186c4dd16910af6338800482f3172c371844520760a040bc80b1104905e65e085f082b7172c371830d00c6129c81d40218042001432e815b0f1605e40a88b47219e1c6470f85230a5505e6002802102b61e2c371927b0b960014360856104dd056e00280210cba0af486787191c3e05e41a7865d04c21b8c2d1827d02b6036215ec0050cba0fdc85482bd0482095449680050cba008486787191c3e148c1b881050a570e1c1de91c087ef001432e82bd0d823ff4371927b0b96103c5db87da857b001432e80210e32387c86783511c2e03dc0f985cd215210d448185610c1d07ce38c80be83e31d3c9dc415b82b60e3201cc0b10ec90086002865d004209840a88005007220f435b841d2462197401082610036485c3d3924700520e2c0bb838d0576002434e8e6108ad05de2a081f10a5500e600280210072) (ReplayFast.packedGroup 6 0xfd629985ab07ea2fcc06b8be9086519ee364867b14aa0f04875814b0e2118262e386088f8b12a421947bb9e5229ba3d8c75901b91dfe335928c8eb3001480146eb969211fa33dc67b0a6e14ec513404d809a126a36cc6730d9f174c93f460b814e102c00a45938836288a2b3c3b523020f6227ec2090b26087c5b343f592ca16ac1fa413d827a2c42279d37d06ad138e28b90a28937126c08e40ff81fe0f8c2b344b3981a0dec62e449b815a031c0cf446388161964233811887fb08942f143fb89c6400426e43f58866035c5f9428d8192032c34040dd9b0a03720f6c5d90c1505ae194835681bb03749da81ed02d6169414683f106e200a42408df517fd0de603c820902fd0a3606e85a5051a00a45ff428d83da05ac2d285d9051a1ae473d428d8b4a4ed40b581ed06e237d43628d4b090107b60b58b15179105ae2d286c502d6158c0f6816b0ac247ea0b5d3b5051a1694362816b03db10f41fd83fc82d701fc22d807f0b4a1b142a7816b0dce352c22b416b82d60dbc33987c482d74ed414685a502d61b1403f89030dce118a0b5d3b5051a03742d2843f00fe3cb46b784f3276a0dc408980290d8a2ffc60081ed273214cc0b38457080a0fd46a587b10d8e05ac1bc84e3149a1c421bcc3710226138c2cb849b17ea29a41bc84b30d0e1a1466644b394ba489c532449b878627d21bcc59717ea29a41bc8c4482d7165c8018a591a22342c0b58bfa83db2fdc0f181ec81bb4ed406e43f987f210ec219432f96d60c1206ecf2d093603743628265162a03746b7849b065e15844fc85d48937053479680dd0ac60cbc24d87590966135e5198ab5230e2aca259c399142643ac50a449b865e03746b7856306de089424d8aa1148212cc20385e50b8e22d451a8a9f0f5a2862259ca4f14e5126e2f385e31e521a94355908f0de2226426b840709363fac375908e89371b2484786d913cd0cbe1978d6f162a2c8a197c56101bb0374146c07f247a159437c8e351806428c0d3c2d10a390676165828d058d037606e814d86de051e124823917920cbc2ec889681bb0dbc7258d6f00fe092c1248239044a0f4c1478147266a037444b807f0052176427e933516462f843dd8aa10bce431c84740dd8a9e225c014819d14b2165c0d38c53174e2f940b380dd006230a442d8e3e828f0dbc1248239112e35bc1b782390496092403f877f07a6392c0a3814d093628a4259449b80fe0a3c27b843d1646126c1cc89ee89372f8c5d286cf19ba00c424d89da829b35bc1b782390496092403f877f07a6392c0a38225029a2c8c3778f29110614ec52d414d851e2f8c5d284b3235e1c8c27b843d1b0e1cac0a68cdc8eff0dbc0a3807f0492092c11c85330a9e225c259c6c90052176437884b30c16213c85e44b397ea2fba0a3cd6f00fe0dbc1258249044a051c25944fd8c16213c1fc845889671d6452884b2828f1d643bf85330a9e4f9c36486f111e613f421f8147223619cc698861c828f28b47358147098612dc282837913b90cbe32c8ed5065e192a44cc3991131069e52c859718a62fe45f281a7115645bc4564c098e021e6a259c4b311e63ca24abca6f1a26255a603c6c70e1d301634e86691f4d300e0698c0107292c463d38b1091e71d6447993348c171954305864a9803034c063835697ff06644344bfda416137a523c5e71e52101c5234449889211525fdcabd14e62ad48d08a4a80d701ac89e817e97ef0edc7bf806b02fd2fd60a3863103212fce1718bc297df4bfc3884bed9ed20362563c4671da92a8e2ec86528c3f01f41644503887e352c281861e8f772adc55187bb155d298e2038a7294b72b1c53193af14b52a863128631116e286c55087ad146d0ff621f83fd0dce1af25f4d40908a52f864598a9d14661eb450b4bdf8ba62c2a5eec6550d452c2e6538b0b00592f660f28df6979f13b438385f2979b08ac2234bcb866a18725e4c46709f92f1e0738e2a978b422c5df405b80b63ec25e1c00b0c990cbe19782e297832efc69c800b0bb235725dfc5ab0c992eee5dd8299053e2e7a5ddcb9b05623252540ca8106f60ddc6134a819826326a53ccdcd17ad051e53c8a810b1a051a5dcc5c704211cfe2ba87190b221cfc5658de687ab15cc4208719241a114c56583d4976f2b7c7c241ff83fe1bc234bd3b102b21b9496783bb04ea1a5c17588a893ab1b343784899913227544f58189075d2ec63668b86975f10149824bab880a3f525ccc6cd141714e437846cf8d9e1bc24f7ca0b13dd21e643c914a972f04d43de4b918bc21aa42704b878a6e1bc25c2c53323c914f62bc853c96db16048654743840a1d0a573c86f15ce00b253bc6630ac2450420c85991a9250243b78454933f29dc4cf853913412d9e570869e9693502422a4b418aae42640c0817d099a08040b042d985b20aa61dd918105512bce0e48af3047a0dca426c06100ca184a1fbc3f710992b9e0ca8ae711092cfe7b9884f00d12b4e2b9947e958f27b44f887bb13d50a36192828c8baf1b147b3450b8f4e0b64819431f864a0c7a076c5570a1501b6076806c80c7175c03142c18b2a0b02466c3f5158d1c8601a8ad28dc3032c46643f78b9e0fda139c2730c9907de37081f683a3074412e42cf8d8a0b3a24dc49b0e412cee32d8b86802f021c00b42d391420b4a595c65726a52136426836e9647)))) (q (q (ReplayFast.packedGroup 6 0x222443984071772084405e85e70e521714590888a8c1f02447f946078ba63e12277c3c1160902be057836f119102d616683ac815f1ba403580b5053602bc31886270dde11cc45086e900d60e643c091110b0e1b6456340af873e01ac37480b505361d74393915707321e040fc855b015e11cc95d8539158e29d4216c42d05a502be03f806b1fda0d3c1a3834b015e24dc0488bd305a239d4307817c816b2b04374806b016a155c239842d114215cc03f92e104ee13bc26484cb0e9e2d02216c6310b8e413c3038405085a4b2205ac06b0dd211cc318875d22ae400c29b80b5158f0e7c56340b58c6201ac5dc88a11fda02d43674ac7873225da560c06b1582189c0f988a0958307cc374806b05a64c14551c405209d2a862e3914d1e512a7e32a80d3065a12a253ac07f250505de0bb8f7094df09f49704a6986762f3227cd12d09f2181a49fc07f0ac22fb21f4c5db07d1063e00e818e888b01ac9f543ff8bb22b1a067c4cb019d0e6e1cd83fe82eb11140ba44378ab610da0bbc4c902ed0abe157871e8ec3172c3b040d180920342498c767235503ce0798930927324fc49c872712751ea616687a894cb0b7459d801b22ee3d5a531c071158611aa52ed2450b3d296e2e3924b042212bc4d04a558cb60b74792918116022f0a4b5c9c50e4e269a462c999080e269211ac6c309921b940ac82348c6f18dc31888c48c6f230c31b896a949f01ec5604a4da5f6425a523d27b284a09f492882c701ee05aa511c4051445277641586f0857f277415f4111832a047c0a88d290221290633493d283db15140f64a3fa69214e488947cf84ea1f3a51cc27507d124462e686570ca2244462c4a3588822ed2516d2730de120ae36686cb105528a61d18058944f459429b934894474594785934894371aec11a4a1989921514372815925452856210840f10dd214e17088528217156c08549f988be3d4a139c2dd04e527be1008209043d07860c0817d03c205824eecfc304fe2bba4edc1551b8925a6203845f2375258651d809112b12576339911b0c925034521861c92b70b6c139495780d6255a142c255057503a614280e892af4fac1b749538cba433a1fac3f506e5242e0358b5091e70484098802c907b116c0b785c08f6301ac1dd918107091c765188a250a6a28ba17dc2fb24e90c0602583008cf722fc5c388c08c8313242cd461b872e286a2d2c8f7147218cc519440980d642ac1b7413d898e102207acaf3027a00ac07a4249849228fa219c9f5086627fa07ac36f047a03d226bcd170de1126632b892c8577090415d443b87464b52219c53514210e3e02c8929123214d448642bb91d6242a124c535147903761388bc480d701ac57d80dc836f299c2038a3e809b04740269294829b0cd430d406b829a03741b8806b0576197c124883d20fe119c33a8fdd036e02744414249857601ac0a685a520fe19d406e836f04922f2432f838f079e1c721c7c5a50cbe0dbc1db913d0f620e1a15dcd85276a0dbc124806b0cf61692125c2dd055105369da814d00d508e653d886d152d051e52b8a5f27a2299a08acdc71bb6070a07dd32b0a3901ae6c2806b0df203ec06e806b06de08e41b882490d8a062c2ec80f50496014415486410c8a10cc15d8009022a15fc384869d0e3504562a3845c80d701ac95a80dc80d7051c07d93b506de092c1b882a9059a044c1128d6f01ba0e3c52c8115263e195438687110cd20ef41db8183227a4e7c035864b0a66117c5fe856d14bd0e3e0a380dd01f60dbc1258d6f276a0dc415482cd022608941c784050b4a158459b806b176a10ec2294115871e2fec08a90c711e501ae1b783b7227a01ac0048386871f226452288b3237a25b20f6c41d071d03ee06e92b506e2044c6b793b51e5a051c1b782250472092407d8499089e07b4521921a81f7135c44c8115218e22d203ec07d01f523ce5448a6d10da2aa245aca63149522662f286a90b8e138453847c3951a29c429a8aac8f77193432785d908d5051e9da814687eb2cec024826a828f3cb41fa814705aa0372219c24904721b14372818b071a17645974147886603741b7824907ea19540a385a5179241fc33a87b10f861c76570871c8f630aec38ed0cd08162ef2254c21f0c9910ce06e84331ade12a2219c43300521692254c36f01ba09241fa837102421ec425485a50f861c7433a821f15c2187a38ec5ab0f8619545df864b05be11a459944a986de092411c83f5093212a406e87b106e204841b7824904720fd432a8bbf17421c741c38165107d1ec61b8812106de1b2406e83f500121ec43dd86750a3a0014299900291072ed41db47bb849216ac2d280091b0a0fd432a80050d8a192c80d8381076e01ac29986f08f630dbc1b88121049208e41fa8655093234c45df84a9a4363984a0481ec893339e4215896503d910ce58a86c5259e09d421943f581ba0fd43d8853309310fd606e8afb0d8a037400287b107ea0dbc1b88239049208946c285a50bb2062c8fb82cd095219ee5e4907f051a02a42058480895312a453a8a470f7512a668984a912a6255c4b480bd12b912a6794912d12c216344ad43f581ba1b1458a836f04720dc409083f5086716ac0c543f586e204841b78239162a1ec4299867b07ea1bfc3838acb0b7210cc6ae85a088672b2c2dc85a101ae12a42348ba11545) (ReplayFast.packedGroup 6 0x179c2e3839f11891906372806b27624eb484d4509873e267a161c5091149071603f92530ab63f6420f840d0d761334422877d04ea088c161850b1f56071231ac6670af2105c03f855b0f7a13b406781230d762e8c3be82750586503c243414b801a089400285e7080a001427881130496178c35585c702960db4823898a8c5f01fc07641c58ab604bc0e2453d8ba6446c3398649046a0b7c2328866846b15f411a411991620462051c57d014643ea295c57d0146437227ec25f04363a7204ec6591aa6192c76a809d15c9135e0ca83ba88171f143254061814e19642be884d0c2601847a081c305ae0b6c08383591fba40642434235846a112c1c2440388ce102c2ec8402893b48b42f1444b832a047c0e043f988ca04621d0c43f07f10e1683f8f8d05c200b211ac12b20d5016602c83a1133d084e32d8a63023a0bf447a865083a700ac8b141618c8221ba05ec5dd042602f43188635046a01ac3178d1503a6058211ac0bd0c4e18c410986e9119211cc16986490ce6117c5be91550536445c3779156817b0e642ee80bd064601ac3648213070a08d429e84d6846b1ba411a9002870b1ba405e806b04260e1421d90030a6e05a4364844b1a2a0e8c29586690cd61b3c476444b84261e8c05e43858aae04d406640bd84261ba405e829b070a400c29c8ec3158d0e1637480bd0536465c8ab40bd8426232405e8297882e4c1205ed0030a66232410986e922ae14dc563829708e64fb405e82d2802f005c7f542978aea196438c85c30b222b2c27e4235874620da0e9c673223619fc3b341618cb2174c339806b0d3a4df45be86d90b2e446ca06861d0c92119411a937b1c2e35b470e835107a6237c01383850ea2083c43f80db02c2074c22589e919da326c5d28ce9093a0a5a3b3c69d192e0dba33fcf230d5e19fc8b68809274d1ca611782ee8ddf105c0d446ed88ca193a357c2dd20e209ac1da80f3a2da03ca33fc2dd0acd190617083b48a23269c29b89b2885b19a41668f8c84271774109806b0956084c21686310a2116b616e8b950cfe159a288c06b0c5e257468a442d885a084c006822500d61b2437885e71a2e10142038641087512d62c38fe6885b10b4109806b09570e64470442d842601ac21686310c5e07cc68a442d842601ac006822527ca179c2998405080e10ec2b9813509e90f5616e8f5714c64604014819886c7178c2f385c7080e2422191c37112160aa211ac90b0f61084e4b9839f0dd20e64403880b046a18c431386ef08e622840f986d9042508d61cc88c9001a089437493e50a6608d414d89750a722b1c03f84c92272144c2d5832308e609a4334927f08590c8e36c8f29114108d6006822511922ebc2f3421385362b1c2c39193216a361c2d68321095614420c3c07f09c5004622f8ff8801b42a40068011030e01ac47e4187a15200343af8011830e01ac008800d21520e8c1b9891302264ff40ffcf55120d061e008800d215207fc0c3839f000a26bc5cc89c083ff42a4006818700220e7c1d188d7000a29bc2ea8b131396075e33584b521d505de22f82cd0ca100461b7839f001a42a40bb81870746004446b4187a15200344be4177873e42a400683a311ae22444be89b92762134408981f503623624048898914ca2502057c275259d004638f84c92762144c21e81230f5d00361b7800d0ece02bc008817714de0e7c4ca8991133214e48d74177815e0564372801102ee003405787672762044c0088005073e263c4ca853b03fd00460068767015e00140088a6f0baa05ce1cf8999133602f633584b51b31004605782af001a1d9c05793b1022613440fa839f110e264c6c480111309005e1b385e2801b0dbc00680af000a0e7c0eb80bd002e14e49a48a6f136214cc8f2904e802f1bb41cf800506ea1ba4889888f14de270c4d688110b8e413c79489b702e62a5426185690ad61abc0c3821306c6005a0ebc3a3073e003405780bd03ae023c46741d7801a02bc0ac86e502ee02bc00687b3239e4ec408981f5017a0e7c002889f1772296c444896b03623fb4048834b127102f63ac80ae811f1e6411a408d952600b2006c36f0019004600290030a6605646ca8379077a361c2c08010801b0234057888b14ca023c1cf83a3117621cc048800d0f324d24469916f077a0f7419183b4801b02bc4458a650746023c1cf88bb000a400c299808d0ae62364827840509da07241ea84cb0e9e511c1a982e10019023e0578005200614cc046888b14de0abc3e78405083e10342f085c51472056a046c0af11160014801808d144e36541de8d8709a216041048011946a0042046c0af000a42a44458a650e520e7c537808d017a175449d89a50efe269a046c07f051e13dc0ac87b3276236540fa81130f2601441de83e5036206ac6cc8d87062a0204047808d0122075c24e8fb7278624ec2038b9291170e8c1cf888b015e24dc4658873208e16047a39349152a234a49bc0af14de222c0578005200614cc1cf82af0f9e101482789b11126262c54a89ba8f9f175403f857309da072459b86b90d76132c3a782750f9e0b0c7758388855f0abc29f488b815e00148018533073e0e8c44588cb144e45948238159177216049ec88d891170014537888b259e36541988ddb09a1222e1cf85d5017a26944d39187130d02f65dc80bd13611ca6002839f0746)) (q (ReplayFast.packedGroup 6 0x2ac413f43e984461ba488981450392088c8b2853b0eb1088e0a28b430446177405d8145015e06343d9854f05a220447f6859304bd0b160ac86e52762153c08f812b005a0bac21e852c831b177405d8145039205643728005058a096434b800d0a96081417393ff02f61e140208043023e4c54558877b00f61a0406c85ab0c960634696943a858b02ec2ee8145039205640028223001a08949f2853303b62bac320422383fa05120e4cec31ae20abc40341738cd23c3a0a2c1730392088c162806b017600141d187590a660dbc11285e7080a1cfc0a283fd0a6e0fa446043fd874622fc1f4d28d0cb219a430b42c58d9201ac51480050de1088e0e48b9702e5072611181c9000a0842111c39f0446072416285d50a221d621c6c66b09f24a3449e42c5800a072428489dd044702ec0e48173000a088c15fc07f28ce0c7c2b08b651671088e2849002839305cc05d81c90446156c43f841723c1088e05d81c902e60014374822326921b342ad87bd082e11743b7816f0de214e488986010dfe3522111c0bb039205cc2bc85dd0ab61ef420b807f019e04cc11182bf0152196424342bf81961122111c38d14dd077e16282c702ca01e4775838683934aac0b9c0bb000a05cc0e482231b0a01ac0068225057e178c2e381f30746077a15fc06b001a089436487a50bce0e8c33d8145067a348417a847511f614dc47c4223817605cc0e480050bba0844111800d27ee4c12111c00502e608440e485dd04464c54801839f0a21088e96c8a6f09764c120e4c0050c6a01ac6c28a290f4905ce6b782230ae6155c05d85dd04c6003412c8a5309a208740b9930d0baa0804104863b127d05ce11185dd0176098c0068005071a0724089800d044a05cc2f186ab0b8e0db44a18893150e273a131c573040a04bc20980ec839300341128af90391088e6b780bb0bba0afc2ad822304b201fc13185a707d219540d3804f09fa50248fd41a7834e06021f4c55b025e15ec9298fd905f621f4529873d081a34b442986550951098e3718262844702ec00286e90446444c5cc9348857f0afc05d85dd071a0034097857b24a63f6420f8d73099a1e9c24d828107d10e362ad86e30d86096403f827d25b2519c9d6831f1a82139a13cc2c7059609e41ab8d4128b50afe37480bb000a0afc112822322264d2413f8539201d0afe2ad80bb000a1ba415f8c8f044628fa1bcceeb05910afe00280bb0bba096403f855b15f21172111c00d025e15ec9298fd9252a103420f86bb099a1e9c24d827510a6088a122c66707fe0bf458e40bb81760dc4090836f009e16ac11e82450fe20afc03586c50bba15841b1837906ff2cdc3a343798cb602ec1b8812106de013c2d587f107420afc11e837f12ca0de21bfc561081620f21bcc0bb06e20dbc090804f0b56196c3f883a1057e158422943638dc6140a15fc0bb00d60dc409a800506de08f43bf82458242013c36284950889077e1b188fe83a31b0c08084f48297156c2bc84170822117410c842e817702ec0a58ab10296181405d414b83be052c05d80050ac207442ba87af03a60846513900283a7105c287845d050210ba0e8c1df0ac2052c9a480bb000a17745d891650ae62cdc031800d040a494c09780ed02f6107c0f38abf086e0dfc7774063971e1b8c0e98a5303a2018c140838d07124e5419a93fa83bf1f140a5c0bb024b1b8c13e93ad25b21df453740bb829602ec2a5812527d6077c98a87f504ca00320efc12504fe171c05d93eb000a1ba40ef8d71108a4594108893083bf21140064125829602ec59e814b017605642a5837927621ecc10081df048a1ebc09240bb829602ec98a82bf04fe171c0a580bb0e321984002856116aa0ff400642bf82962d1c05dc2bf269202ec13f8005176245945519252857f052c05d82878ac201fc07d933884ff0e7c1d188d8817719fc0a585610ea215d405d8a2714462fa474140bb8f5e199c2b0841709a202ec13f8287057d1d462b09349000a00345d891650ae6294c28782190176101400682250bcd02ee7ae81c901761172217c42f017613d233fc24502964c142028297000a1d448014245801a091411b814b0cfe13462b9850e82970014374814b09a235c44049113232e4592422c667057e4b3a404c14b03fa13460a58809108a3b0c26893eb15ea0b446ca8ddb102641c2426c009260d21169f5800c906f2a94268882b90223fb2404c14b10124ec455284d110223fb40ac8af5048a438c7b88f571bb520464098d9490133b0c403c00d0f9f3d1c38f84a50a8a286484e81e5267a00249ff414b82961f1637487b1a2264d2429c87588427196c2bd812f24a63f6420f840d0d7613343d3821312b51e96006822527c918d628487588297052c41580050d9d052e0a581c5a55607120a5c635001a091411b87a70ab6052a012c0250c911d1e38c866106de08f41b881210262361419185ab26fe27243d2838702aa12a406c82f70e8d1e9638c87a5272e28aa3d7c0a5083600523c9cd9d07191dfe3648a290de11c9e1de8c708c471b8c8f183890c4605546fd46978dd224c4889872722c9080e16e918483fb4ec43d9812b036607f4101812582b21dec372869701b222a41eb81248a23144454587678cd62d7c1ee8d988a230e7c2884751800a0e7c8278a8a8d9f1424378467f80d6003411280050bc6) (q (ReplayFast.packedGroup 6 0x1ac03d85dd036e2d0c2ea8017007e06ec1439305080a502c08b81db0c4a468c54741dba3462a3201fc01700d600f408c85dd036e4be403d9305080a053a00bc06b007a04642ee81b71686175497c807b14e229cc4d48843108e295c963931f0cd63ca48278231044e005c13a803f0e1a1c3c26284c7096212b42c783c51b7506ee4e9862513a106de03591cf024a29bc98282bf27ed053e82789d1027b179c1b58b90823300f403581190dca056405793b10f66153c16282d110223fb40ed8acf029e07949514119827a20d401e807b02320d2c0928fed044a0a3412482d5080a06ec0db42d59d9a2ab2124c2d5080a101c12481bba8da1c040dd8e8285ab0d2c7f6822507f63b343e1428d94ae299c36985870e220ef4791935c823304f441a803d00d601ec22c8119138e2a0c4b3822f0da60b5455685c705222e142f2411980f600f409e806b106a1164146811907420de47bc89b4823301fc41a8405080e102c32f81192436502423f84810e02433434c834f0f0e3982205c07b04910e86035840b0b8e0e842f2428d85aa04f2124c2490519116603d8a571352299c4ac85870da608bc38883bd26ba0f747b182ee87fb2ee44ce413da56a04f213ac66b0d1904f613a84051e9a04f20b5c749106d04f601e816b00d601ec1fe813d08b2271c5568a830c4a12fc36b80178b8e005a22cc3fd08b201ec21b413d80f6299c52b91eb14e100fe31285c70dae178c01f822706ce3fac262813c874308bc1b583a088b318940eb4437951a104e3e18f7887fb01ec1f4caaf151e0c7e55e8f78852312fc900919e82d74ad413a84051faa1b8c13e93ad04ea10140b5803d00d601ec03f812528ce29bc19b831f1a820d5c06d8f4b0a660a441f4909b07fa22bc4e38a83022e467a1fec27d0bee01ec035828f1ef221544da88ab03f2045c2d785b107ca2fc4247858b21050fa632c8d8a852301ec5338f7914ad09d695a806b007a09d403d83e9052202bc9d882c502260ff2205d31b0f860fea1f4c07f024a519c537831f1a82089430283e900d60fec29983790302044c35643e98c0a299c52b9239240509d601e806b00f609d41f493b1022602bc162806b07fb20dc112889887d301ec5398abd00f645744e94275807a01ec539806b13a6181455e915c82d700f495a8275024a01ec1f4908f116a05ac2ee83fc82d701ec0db840b080e09240b5440b80f647ac52b43e9a56a00f413a812500d617741f4829107fb4ec42a7838c852344c403d87c305210fa603d92b500d617741488533157a4ec41c6c07f1e96240c0284379938e43644d44291852244c41bc429193a64574539427580f601ac95a803d052209d445a908f036e18941c680af27621ecc162811305a210dc40882251fd90e360b586250b8e178c1c6822f06d625641d0c86d12bd09d601e829100f601ac95a807f04ea02bc9d887b3058a044c168881121a2226213ac2750f8644c455e427587d209d4985862506f329c48ae89d08523177403d923d14de4b6411284bb0c0a3d2c2998275116a06dc0b5c28d080e05aa146cf79147909d61fd8a67147629cc0b5c4b514ad0176146816a807b017401e81df8aae01fc906849302b6082441f8b1f23f5056e0aa8b6e807b017401e807f024604cc11b84d08247155c2b993b909ea1334265841f0efa0ff40ad403d80ba077c099807f09a209d4164805d03be04cc26882750056048c1d08557149a3bac1ab803d0521077e2ab857309ea3f349dc807f166e107c55f827506f231c2046cfcd240601fc59b8eeb28cd01760ef805d0246156c046834b1fda104c3be408d83be023402e43a1815e1c7c21e802c846f08dc3e3408d8ab601fc32d892b011a10341d08458811b048c3a7877d0fa101760ef805d024a156c03f817d0302054457a82d109fe102c206841f0efa02321fec2750a160ff20efc6ef03bd126e2bc847e882301fc9d881a683bf493402e81df00d6177420881230266156c24a825f0436112418d44958ab64b943a78413881a3d2a0efc07b00ba01ac2ee8411082604cc2ad81df04be086c22487cf043a4c7c7ed80468893290c8fd41df83be09d43a7840d035110de794849d13a1104e091813300fe156c3718a6f25b22b7c02f845c882301fc2ad93b1030205f457a82d109fe519c0d3440b89e23eb422a43e987d2413c4b74345938e09e64da90ff131901760e2805c83a326d48b789be80bb4aac926807b025e35c41a28279044a29648e9805d15062a5c8b7856b077a0f040c183b7146101760358fd9099a01ec9268d7114b2165c097857b03a24d9c17d81830ad626fc53d8e03077a0f7402e82cd0e5107467ec84cd0d7204bc2bd855b00fe07440c08c710d420b221a2cd71068909e6926807b1fb21aec25e812f1ae215ec361806b14b2102c51c87a700e60b2c13c8337062e1954325864d08be0b342b48729137d102e7ec83fd0f4e107c92943fd84ea40cc63889db260d0fa691a946e868b258c4b3895f22de0ef41e08951226a3842173c27d23c50516117849c8177013c12f407b828a02ec2ee807b04474b3c0c6c06b068901ee05d814503920fa403d854b031a15d41119165073e0e8c1fe88d30cbe16442e184c10b0208242b4845f0fad01ee1f481450a96056410282e727fe01ec3bd82c101b10ff611183e9028a0e7c1d188db0ece) (ReplayFast.packedGroup 6 0x8ac19c844716ca2672031d2b500f6018444a801711ba00f44e9827513a22ac44da89bf098645bc54a858d077a4b9c4c64061807a4ad400b807b0bba018c10285770ac24c548b3813d283a18cc55893610da607440a081bb266e24c425f82f300c2044c1b491ff157605ec0aa865b16022e5425a41d18bba096498a8353263203a48b38c870d0a493c8fe413da56a005c03d803d00c604f40a0933703760a3449841bb8ac215dc1028667014e3d043d7860b002a354c0e1811f267200b423281eb0bb6256c9c085a082834aac109413da56a005c03d803d262a1774205409fa556098a031c03d256a005c03d917d02821584031866116ca24c48fe803f266e045c203912e80c704f401e8561028201ec00b92b522fa1774a0e8ab126c2018c99b8117097e138417984050bbe24c400a83db0112027c2d284531e5e110c0c1888280c7005c95a803d027a1774a0e8ab126c21b4c03d8561028215cc0e891fd166e16340318a65037504f601e8561028201ec00b92b522fa074c99b828d126215d4333813d22ce1c6458d930c827b045c95a801700f604f424e8405045a352404481d7036224cc0fa83df156217049b085811af1074e0a0803d0ae6158403d8017256a0744157936103a6127496f85e683a74ad403d801722fa08941168a6511ee2a548fe41d18ae6158420b8ec31b263a0c8fe9361097a117c8b8414180f6005c95a917d007a177412c93190706050438c856116ca01544988091088e0cdc1ee90cf0d3a293c5ea8707100616e20a0c07b002e4ad41c193190bba09648be803d22ce0d4c0748447126215d42b08c8708625074319868502824cdc17782cd03a22ac448c41d1822e1b4c38783c107be06ac8e488f6828305040e94061845a0dac48682f3120100f600b92b500f6018401e88dd055a0acc31489d10c0a0d142ee8f3904422514047c78d05dd00f603092b5002e177401e808f073a4ad400b807b02b23dc41de92cf0caa1b64499936f1f863e9c2ed9372807b005c95a911326c2124c00b92b52226074403d838b1ae20e7448688f70c0a24cc01e91fc83a34ad400b807b22fa07441ce8017256a444c03d81591ee20ef42ee8061011e07e41f283370c0a301449941d183a2005c95a911306624d820e8c39d002e4ad403d917d11ee1d540c491fc837717749a385a4822b195433a8698811f1814a0e4061a56a06ec1a4801700c201ec047811503a23654967822105ba120a0e8cf23077a074208ad2b500f606ec04782031ae226a41a48061022a0ff41d4420380f64ad40dd8344811f005c95a807b037601841a4808f04f21b941198221040509e688989b50da6161c38883bd076e4aa44df408f80f64ad400b91130376263444a808f13522c944df408f80f64ad400b91130376023c13c4493a56a005c198c07b1c060ef41db81831c2247f20ddc1bb256a005c1a4806100f60cc411082dd1e460ef48fe916f26c24b3c241d36f1b3a00ac2ed861314c50cc60dd8017256a0d24030807b071635c408a8931051a4cda08ac159014e15f46ca8d9b022a0cc49e58a9e8717005c95a911300f64d841ce84928377005c95a80610692444c0dd8017256a088416e91830716080e9b7802704050e2e79183bd1c064d820ddc07b002e4ad4030834903761984241849c8377444c8be822d06d623dc0fc83c1236e06ea1a4c017256a018403d838b11ba251411583488717018400b92b5222601ec1c193190caa4ad400b807b0bc61714354838b26c24b3c6ca83bd06561b647e1438b871642d2249d0ff11ed120e2f18369096d0e2e334864b0c9a117c1668ff90e520ce44904349938e178c35485c713a2192422f8ff9137d0a565388117116d018624182950692005c03d92b52486274c4e384930d260e2c257822500c22672249d24313a6271c34984af255626721a4c01700f64ad414a9243138e120c44a8493131a0d244d481f9256a01ec15f89b528f236521a4d2b500f6005c1a489d289274ad403d8295138e22540fc801724862cb21a4c5dd09510a5695a8017052a120c03d8493073a0d2225bc39d096b23dc27783ac8693243409e8405080e3dcc480429589064ad400b807b09260d24889917d052a0dac86f84ad83063d5a1a4c017256a01ec8be834922cd124e00b92b5222601ec8b384830bba124c254d1130e3617c449882690f1e19a419b81d50cb60b7457e4493873a4ad400b807b11ee075c87f89330f324d821a4c493045a3f2424e86a9022e299c512834914bd124e494890d12422c9447b448f915e22ac45680470cb6290468d42b9946212dc54b4295893a4cdc1ce8117110100ee19d926b0d260bd401d8ed90e720a5415c4483a56a01ec2ee801704b210c44e988dd128a0cec22cc22b06a6322a218d2b500f6177400b840b84b24c641a980e919150ea636c89d087431b8c88d8d3127b9004600886488717179c2028f7323bd0d262c284b685ab0b540b38d7c85ab1e4c1c542bf8a6a3de2146c407027909d631986d10cd62a82124c34b0cc2265c7918f5705ba026c1e78227095108c67918f57079a089c52a83490905089e2ec81950b561df4050826a83cb06244df41db831238120ddc65b07b608948ec830a80fb027c03e41198cb2032c23287d6807f1c642498431241900f626085850da245ec93b83a91fd5005e08c92f9007a))))) (q (q (q (ReplayFast.packedGroup 6 0x3f2046c03b007a4be4058807f0ac21fbc0468295151a051c538408d8ac2053452b88ab241602320a6c6d30a02053425f85610cd6023492788ac829f11d40d8414d92b2228c51d8961067a19ac223870f06d60f7c0d84147897e03f6270840508b902c601e82bd007500f601d8b43007602c401e80fd036e005c5448ab30dae4c5455a866b16da1c3207ec563007502c601d80170ac6273454488b30ac200f453684bf011b045c8f284e0807b005c01d85630ac2077c2b98ab5007a1b8c9828a6f25b202345c7805e807b2a2455986d70cd61c342c68a9c807700f401d92b5002e1dcc03187b080774ad401e803b002e1db4031c54f06aa42a2023c4192282198c36086e502b2153c50d83550be500ee01e92b5002e444c3b6803b0f7e4cdc02389b506f23c2c2028670808f19749b0853522e6149c36b9271073a24ca01dd2b5007a1dc48898063266e00ec49880b1095e4d8429a938a8077005c3b6837522824cdc8898047007602c615f89b480c74ad401e807b01d2005c3b6841d24ca018c8dc893102f2111a03ac2252585018e2ad841d0cc61f243de85792282386c21786ea80774c7c01d8ab714e62a3c55e82910b0e42d43018cf4807700ec4af8025151900ee98f858723d625bc53887c3045212fc8cf81170f0600ea023c935123247ac499403d802e011c03180b100ea00f496540b181621b0403a80af02b21ecc2a782c515ea35047f6824d032e10f40ae93450bd23d2a03ac0470162018c0f881dd000a142403a86f08163018c02380172595018e07e80b100c503f602380630d9200140f886ce80c7011c03180af02b207242a782c502d5018e00b86c9000a0e7c50589ae808f4ad400b80471552018c01e92b5002e011c55480630cba09844e38a830da607c40a88a6700fe19748548671044a10148b985331b1e1ab2031d2b5008e005c55480b1008e4ad400b8aa900c62aba023c0fd008e00f407e87b3015e05642a782c50e920b4441540fda56a005c0a389cd008e197413080fd136a1a0c147837502a20e943c887971c061d343e083bd07ba3c0c31f93a11841051e02392b5028e197413081f102a219c420290a9044a01fc0a68a570d5a044c0be90e50a662964971414d8cba42d47018669077a4e8434e4147a56a005c54486d30b0e051c91f8710828f005c95a80471512161c3698f79057e1c442998a6d077a440c32a8f4b23f60fc420f940902c213f424a8410808f011c95a80b1002e2ad43028017156645fc33583d10e1d043637192d904fa291c2e582e7071205740868eb6808f051c0ee92b5029a2a3c54686d10cd6011a0a6c14703e24ad47bc87c3029747ac18f4147a56a005c55a8a89002e161c36991eb0e2248fc559403d8cba485c36085cd007904f61cf90ec824f07b42a2835481df1914323936481bb130405cd065080a14a203dc383128901d636686cb14fd018e54186d314b2011c896866924a22ab2030c0cf0f9209bca2140258c5a009201ec5ed0bde014c0c5403b80761372012c33b2511005e01e85dd004a005c1b781f70889005e01e802500c2005c1b887f106de1b8c3628f871a963ba42b0845502ca213200bc061004a00f400b80b90bba09c40fd8d850dc61b141b8818d089e16a48f1816702aa058c10e86e30712018c0a683d680c735a486185ba80c300f401292b5002e01ec05c806306e204d43f882250bba09141bf85dd283a0182031c0b9007a361401292b50d8a005c03d85dd03f604f4098813511e608742ee908b04e207ec11280630caa099418d8e6301b9018e2ee941d01d20d4c03085750cb204647c682a91d42178c03a85c7146d01862f385e30b8e423a01fd37d1781009601e86c500c60dc41b7824f047a009417587f11f0e1112012c03d00c6018401f80250fe100fe01e8371256a005c03d803f026a052c0774063807a1774111803d0d8a005c2ee80630dc602e413881fb028d018e95a807b007a049c00b85dd017207ec6b78063089e086c07783b50c520ef455c8e031559052e3148ab908262ab2031c0ef0c52018c55c90ff1559049e01e85dd0446177400b80b903f600f4030803f089e086c88d4061807a1774030815904461fc41b784cf053a1112030c061256a00f400b807b06e204d41f4863301df24a41c78f791231018601e8d85256a00f438d86c500f6049c1b8811306de0894127823d007e1b8c090813515be018415480ef15b20bfc17e80e3090215fa030d20914b2018c2f186a5091e018411c8b25057100fe01e836f044a0dc495a807b026a044c01f4127807a1b1400b85dd017207ec13881270dc6051e09e81351aaa16a209ec3710079049e00b80b9044a01ec95a85e30b8e22dc556893312de183c21b814b149102e61b7803c80eb32fc65483ab189e1f9c78380d3273e2f0a031ca310e3a3de451740619146051c512403f8bc61aa42e38a710f86137a01ec03d256a005c03d85dd00c2237401f93151e72274c13a89d100c606ec03a91df0bce178411286ab01720b3416e83ad131901d62b080ed025e494c0938075089a2a9c55f406391ba4c5492185dd1e72096422c8944807f00f42b0807b256a005c03088dd112a018c09e89450cc200fc31491190ce6274201fd2b500f6018444a8017007a018c46e8561027a2514330803f135205048ef81f3029d05062b08b64827b) (ReplayFast.packedGroup 6 0x8e002806b00c604d401d8065001e0dbc14180090046056c59b8bec804701ac09a856100c9005e0028063026a044c007806b002e0d4c01d804700b2008c8f14059831a001201dd23d001f00146c2800e804705945ce400f801e195c002800f00f6018c12a8241024224b2007c00500d6005c007802300760dc4089804707462a2454e824b220645ba01dc023000a003c035801700c6044c02383a3002e0014035800f0046018c089804700b2019438c803b0d8a22cc19c807b044a111c52285751d2501ee1b7800480cb005c03283a3151229b415f8aa880cb244c49182bf120d018e1b8800480b30014007806b002e0dc40898135008e0e8c002806b283a005c55981d71569011e48981ff125d00ee46183a312d9008e6b78004801f001436f806b06e20b541b74005802e008c002803b25f204342b0800f040a011c33286e31ffa414c2e5830f0c860faa023c00500764be400b810d001e008c03282050aee158482a8825023e04440f3400f80761584011801725f20014086804700b2003a023c6650dc63ff482985cb20aa108418783eb02a204240be400f800a00ec97c8023002e0434023800f00c9011e002803b25f2008c00b810d0cca1c640e69055223220341a6808d13de1702007c00500764be400b810d083a02bc07e84bf080a008c0079055104a05447f090e4801f008c002803b25f203f403d8119080a005c086841d00c6048c33584210dae19942fc8047047e2094007815122860e1a023c047065d048e05784bf158a46e42708117230e263208cc00500764be400b810d00461064032410d8ee61db2085c67d18b1019633282530be9011e032830a8077011c3028047000a00ec0118059a0aa4dba023c0050076011c41a87bf00b202bc07e80230cca1e2c0a887612082101478540fda6924d8a023c02300764154011803b0cca1b0400280470dc6172c95a8beb22823ff48898063126218141f5805902a24ccc87281f5257502be8b29336808f00149b78005256a011c0578059a22601643a09362815f001495a804700f61d64889814b26c5011e01d80230cca011c20e8415021501ee13f937080c704f43b840478d7610a43d340438c4218aa01dc005002e1dcc95a8005002e1db2002c023000a2d1c02181fd0075010e0118005069600ec0ac80af0a9e4ec403f87b31fda011c84d8f7100c6078c8ee80f1132e37ea002c03b1686008c64e80430dd200ec00b80af000a4ec43d98b2725961d7c02381f5021a14ec95d4005807602bc02180050dd2008c00b85eb024a2c4c96585250219010e011803b00860564332824704c2153c03f830d1fda018c9d040478e3e10f43a74043802e010c01d8159004604947b883bd15661d6c8bf885e80871be401dc02300862d1c0118c9d00f6005c0218835008e00145cc803a80f7010c0118b4700f63274011407b804604940218835002e008c5548a8900f60afc086407b869601fc00b88351552198437781c50ab622cc0d385a7153a07e4089862b1b120b745194043804632740214063820a05f40f1811f0415010e00b802300f64be408c810d008e1d6c021812500c62b1400b92f90eb6018c33580470da6043452289cd0e1e0f741ef82870d2222cc07e8117029d046603d8573004601fc0918133046e143a086c9a314d9010e0118017256a01ec0239305080a105c0dd80fd000a010a07ec9cd116629b408b91a280f7005c95a8023024a018c00b8047007647ac3ad406396262aca023c87b151100ee9658aa88047005c01180470076018c3b9403b80762d0c023c023008e00ec9a480050422005c3b990a90ac215cc297841d1c3601ec420872722dd01ee1cf91f8808f00ec023856100fe1754a33815b107e0d3c5f64047807601ec023856100fe056c59b85610b9a195c22485fb23f501ee023803b0046001400b887b0d9a01ec3178b87134501ee01180170ebe0034112801700462cc46bf8a87164d011e01d8023000a005c280887b260a101420b8043934614dc516403d8aea154c24b8acb02321682011c047007a008c01d807b0a92152c0ac8355040a35c49ff938502f64cdc02184c10226047c270840504d901ee023803d004600ec97c936300f6098c99b92f9270a12fc058c58d249e15a433489f880f700ec01e85612282166420c8be8808f00ec0238ab10076008c01e807b0e3219744a9810d02b901ee011803b007a4be48dc807b01d202c449890a9044a111a058c03b14ee00f2023c03b004600f436080fd0dca152c0ac83551436320c011803d0d8200ec07e81590dca286c093854b25f203a43b8804701624ffc0bd8043266604fa07ec023007600f497c81470e3201ec07e814c828f008c01d803d25f2051c0aa815d8b82254c70b8ea90b41055603d814d81d20d4c98f91b914ee24c404885610b8201542c08f3d17a1051e01e803b00464be407e865d12a6043670f8d6c81fb03a43b88a77016301ec0fa91b91262024422381b106d623744e882ad03ad0236401932f0ff500f601d8023002e4be43b6402380462d0c01d4023807a008c32e891d0046175401d4023807a1b04086828f06ea02341d28791007600f497c89d313a226d436b8945103220743358501133a1c3c3869237078a12c4011408d816200ec01e92f90ac201fc04680fd040a041432b826081fb29cc54784bf21de)) (q (ReplayFast.packedGroup 6 0x3142024c00f009103260078009019205bc0818c9b054233aa081c00907be317c1508c7e8193002406482a1053e2eb2064cb9b056e328a060c00f01564cd47e2401b801e0ed41b78371076e013c083801b05ee512c15d835280370dc40078009003632ec64a8377063a030463783c702de058c5cf8c1f0eee039c66540c1801e00241b88bbb009305bc637401b801e0edc0c183710226002400d829918de0f8c0b193891502012200dc00f00120f7464d400f801e0f4c6c2837100360aa2024c1ab10e9006e1e9800f06e20484060890a801f033471a800f019a45b41de8009247a3a8400d804921d602b646c839111d9006e00d839d015a19ac06683971a9a25fa056d12524a9006e65282930035012689288da8037324400d83272125006e652829919ad003e06683d3001203241968335064e2eec0818175001e012400d81e1102e152437f8af5015205e462c825917ae4d341dd40a981420c1a024c17502060324193832d01a603341e98049015a097433280a922a22bd40bec57522c102a6064832700920f4c196810301a605d4056825d0cca02a418340ad86061bcc054c5b510d101261e980c9065a0c9c0048bbb020605d40078335263a095c0bc8bd7015202b40de907f15cd003e0668049001e095c53c8178801f003c12e83030de60a8a007c665060e06e41518af50e2e003a0bac0c901a6033437c90a28093013c02483030315040e01380c9066a0cb406980cd02ea040c0f08d4501a61c5c44281b315e9040e013801d066a0cb40814175804e00748518103902e1bfc5df40c987b241d40f1817e801303240048d4d0b1100260ba836f02ea03240818009281a05f49af8179153235120bec00902fa237a0c5cbd702f105f6a0683b482f322ec1c888bc82eb03246a690aa819350340c6926921560ccca278009281a452c0ba83b511be06346cf8cbb215649a40648cad02f20ba45f1804b015a450473741798512231a004c179229600246cf836e801305e40be818b056606340048bac831b0dbc8a5418ba2962e7c004836e81bf02f406f417da81a05e48a58175076a0ac465d83a3266905e6081817902f9040e85783250db63a1c576879b06a61bfc081417d82fa062c15682a519a9062e0048c890566323a0becb9f05662eb20bcc2b105560adc66a8d9f191d05d66d0836e82d700144f68391072e26840358904827f1f6c09f40e1933e0de204ac0e10e7602520b3cb0d0e110576002915700d610ea0adc0a717b6068c59f823d05c2184a088c4270221056621c89110ce1028e856831701461dd20a7c00505a6053c035893282ab00148b641518b0a445c520870c829f001430d40118022446a0a6c00501bd052e1998d1d178504f638c85b90e0e1a8c0a5813d00d61c6425c8591212e116c22e8ed107e22ecc7ac842a829704f456d85ba828f00148ab4143913a045c4fa413d8e3216e42dd8209291a1c1c0a38143219e0d1c09e4147968e158c06641439da2433a09ece6723f504ce002897c82630014563910d1369049e3dc863c824b00446414123a842048ca0f93191289048e497941f12d903f607e8ea6823319ac36a90eb06ee1822088c5cd0d820b747928071076a2c647ab91810b5a349c303410d8cca1734139837c821300141e940fd899a1aeca118425070903be00288c8819b00148a540bf91a20e4447240b5878223da04cc6ff040d01362bd92f307c213340264033800a00ca037c34d15c500ce03786730c92026429e85d3148600cc30c40998ce6446c92980990c3a113434e8c97058d02668d88d3080df498c46440338d723f6200bc7190eae1c1c38c8017002203348679119017e191401985471c2e01bc0028b0e80df1b1435e80050dcd00ce36280b5042e03dc037845b0a32147c35e40178066004494380990e0e005c2bf855f219e02d65268216802f0e6c00b804f0169005e1cd8559016a014c00b40998d8a1c544324045800a02f2019c65f087202d420d804b0902121c32391208023004432f80a3087202d2008c099016a0114029801f00221c6422e80bf0caa151c0774011813202d40299253013202d400f8655008a014c0088715250e00cc32480ef914e115a008c099016a013c077800506e2455c2df829b0b0a49dc7a7801081df086c1718c9721cd0266338821b0132285464b80ef0d39026632e821b0ce220942e686c1077a3df407e86690cea026438086a30602204c0df8c0726650266338882500a6173436082fb01320c5c99982570212031c0f192ea821338ec10f83810c3d03f634c8701023e0bea07cc00505a500ce32a8032819b086c1718c970cee195434d40b58436097c035908a8023161438886110d4e0042057d29d085a0bba046c6ab016a0caa03dc22f0456260c03588f080cb08bc766400f8d82003a031c553019901662ae92af2425011e06980c706b100ee2b383270769008e07c8358802f13c427a86b91811003e3318d2e800b0014283800e800b003c4ab8004801f003c0118005002e485493888cd06e1008e002806b001e005c8e886c500c604c4090813515be0b3c032856106de09941b18a51028605bc986401780c6005c00786e3000a1b1454888f31a963ba4940903b00121b8c2e586c5050249c49998aab119a05d422b4017800a018c090800f02622b7c6c280170fe2008c21f824b0c45) (q (ReplayFast.packedGroup 6 0x20c04080850fe607fc41d80e30aea3cbc7a8880f105e09441fa41ff81fa1c5c2b980e381c60e74407417d83fe216432d80fd0e2e1afc121817d0ae620cc7bd883a83ff06bc0418087010206b42b681f50b0217020e7c083010e15c20d7c18903921f9407e871703921f8c04180871e3e15c43ee86f70fc106260e48f211e861f8a07ec1cf10e23cdc40281c90fd2020c040885d1e42218c0d78113010a3cfc4238fcd0aae4ee442a86bb0996062492788310cd203f453141cf83921fa40e78f2110c5073e42e87190106021c78f856d0ade211c2c084c30ef221520e4c1cf0392073c1c8881d00d6040c3fe41cf8ac600146ba81ff000a35d47a181ce83ff208c1c8880e83a3001498941cf904e03061c881a680df16ac038403f813602840538193032a0b7483880c100de16ac01f41c9800a20b20adc57d02b506d603581be806700cc37481a1028e068c29d80ef036a10140e489d51e9a04c20e4c005017a068401986e9028e06d420381cf080a03bc0d180110c4e18c407c80471faa083c29e8131014e251c70141b583421ba40198147034614ec0da86270c6203e402386d91e1604c20dac1a10dd200cc0a39197034506860028d850179004600880338dd2001405e8d7124c6068c0d08005017a1ba4313863101f200cc02341a18dd22e64098401183420b9437481d100d600140da80ab267600440e441d183a21ba41cf81a7028e079615f813083a300140e881b5836a18c405e86c91b0a1ba40d19085028d074636c81c9817a361437481a3028e074429d91ae836b012403581b48343068402241a98cbe1a7a0cdc13303922732059c1e51319010e02181a90992010c85987010b361534066406f8056080a021c4c90a2635c4761840d040e15cc275820300de010c87282d11abd01be0a9802c808713242a091d50086196c2068ec31aa242c40ff8a4308820b5c340864a80873b0c2068207040613ac26485130a8200b40a9817b081a13242898ec3040e080c016815309d615cc380865b1ae215041688af52046010c16e80b30c962f644ec8bdd00de4eaa059cd51033602ca021c65b1d5e1eec02188771aa1080e32d85db0405081e96e840d1256168c32d840d1d86080e16d81ff829219320fdc5c70c521f7a0fbc06b02d107ce318814e83e306542d58659076a298432641ed8ab60b0a0f5c5850e25077e3348b08836f001447781b5126a06dc49386f9223e245a0eec0050f01040e1ce810280370a9c00d40df800a037a0e9c0050955074600288a082d300140b440ab800a02aa0e7c00512e5073600292488393001487c418f804e063a0e2c00524ad06fe02489d2837b00141c941bb800a16fa0dcd23b0aa903fe1ef80fe836f158c49a81b5800a34520d9cc5903630b34689408d878202320c4c1891ea106ae5da8f22834f069c4e3923d035627144e1800520b625ea0d5c1a70a36271a0d3c6e9034505de8de81772375068e002829a832f065c00288e9072223520cbc005072e0e744bd4099808e0d940358103126900f620b8ec30aa600f404c8da31b9a2a6a01bc07f019900c6018803717cd06361ed800513bd01ee03d894e8317258404884da82f315cc2ab85bc82eb050c4c1416f8b9e17ca0b1c0050eb9005e2e68435002e254a081c397011d005e2e6865d02c6173432e86511ea619d485482f702062b8400b8b2a820742a432e85cd0ca20bdc9be80c706a219242ea85cd020605bc4a981751ea601c433a8b2b05822b820bac719022a1004235416f8b9a42a44a99041192e2442081c5cd0cba040c854825119a6058e88c87d52081040e1b785cd0cba175c1ea806b0bda005c48840f58d824a12075c6f5019901ee03d8a1681931afc36280cc811f00144c1808f142e0dbc1b880a584aa09040908498811f00144c188f1011e253c6c280a513be092c1b840a5800a361444e80eb143a18cc19f80f513ce199c6b789f50192016c50884050aea1a3c74184870cd2029423381d5112d03d6002833f0c661a4c2578a1101ea27d432d816281d70014330810313ce03ac0b1c005074e4cd4203805b055a02342f24103800a361444e86c51ade27d40648265142103260028b251411023e00288f1011e287413a8633029e174c081889d24c603244fa41038c660cec03d8a69015e279a072c12d1df64cea047c00511e2039431482b3029e001403d808e81cb001407280eb9ade27d2072c00500f6039450881f31e52053a072c00500f620b403385e313fe171c36c814e81930cec03d929d0bce0bbc3348407059a3e344f340c196022e52049c5432475019e3698587097e14d48c9919f27161c3438881cf01d6124419081b50a09016e2f385e1044a3f8a024c6e9008f0014239401b81ca3e0c01a8e44801f09ec5e54009825a003c004801b0192237c64d8047174a05bc0b280491502309c43a8b2918a23f147478b891959011e00780090036032446f8c9b008e32ec0818c6e808f006c06488df066e481c033800f0012006c06488df19360d94636805b008e030437480ab02fe3c1c7e2404797c6011c1a987e705ca3f1404940df8dd2037a060c0c90036237c00783650012326c636805b17c61c8c398876901822a041d240c191be003c5f18f071f8a03040498d8105ca385c3b1405b9bde488c64682e500b61c82081c0e50622058c77e8c271cfe) (ReplayFast.packedGroup 6 0x34c00d861517022e3418a84910d1200645a593f1218202ec0188b7315ee121c0b38ba908ea0254024818a803300d435f86c50d1206fc18a86c10d862ea400c822f0e6a2ad453587b70d924214036401b81a6032413b805d00a617dc36086c516ee47d422b93f1169600d400c872b0f3a50545bd864700362d5a069c05315ad031e024930a80bb014c0058b6080a70174005805316ba1a145b186150016014c5648b5d08b614cc22b840516b2123407385f7004a2d4c71583e7000e0fb41f7872d16b61cdc4288ae9012e13740de409780161b0436186c504ee0b2c9f884bb05ca11b404b40538bee002c36086c30d8a031ca4280d30d0e1a2c5c1861516ea115c029827705964fc417281570e561cb43ce8737282a2de41f9885109761f2c578405381b6014c3b540db856a002ca4286c10d7e1c0c3628b45006a3c5c5bc885115e20c2c17686370245034e06385f7056a1b140ab8049024e1cca063cad10d16017202bc62503e500661538c3c801b2bf412c400b81921acc38180190196035406386c30016034c00c80d50196035c03f87050d821acc35886fd0e062bfc08a8bc306ae0be417b82dd08ae015c2428e79001a067c998405788ae1c1436086c308d211942748e79023a0032005c0d30a66002c03f801900ae03ac9e280da81d71acc381947c81b71bf408a86b10e062bfc00586bf01b629645c540db8d7e1b0c005920909ba1c92069c01923f6035406586b30e06031e24f85fa815f12948fd405781aa032c06b856117da03eca354019803215843fa870b00fe1c1437e80570686080428b948a80af1acc38184f28033006402b405d8d7e1b1402340198016006202bc6bf0d821b140e7805d00fe1afc147800b0b3e2b5402b800525fe4c4c5b49335076a21a440f8f7f16fe036c58b8bc703b21cbc09f870c80bb001406380d300161b0435f80af03c6206c57183b700ba1b0435f86c516d2066c0199334815f002c00c86c10d7e1b140578131033600cc701933514ba0f7c59a40af8d7e1b140d140198d7e1b1400c81a280bb2964019819080331afc36285870261002e06493ed01ee071c35f86c5000a03ac0a780190d661ac438186b5015e011c3358b8d1a723cd4194800b094e052c02e90690e9644a2057c025000a1afc3628771023202ba0e3c6bf0d8a03ac0a780190c4a011a075c6bf0d8a03e407580f78d821afc362819a81d71acc00c870326fa2f0c27b862701ee2e3434084a709462e042448b7716f60fb40e3879f0f5611842388af705f203aa0e3d0d716ed03de00c86c50cd60122075c6b30e0617f200cc6b10dfa1b1400c80f701d62b8437081d720d103de00c81c701ee1ac435a80c915c20724370874a8033006470b807f038d075e253821483931454a3140ef81de048a0e3c1c928f60d3c2a781c728c5073e019819a83934b3c00c91cb0a9e0c940e48005051507260e388b915c1071ea2a939282e70f042c2856903d6028622f81728137026c0508f23176a3d5c56181950b55028e16e80a2817313042c280b883673d3c8bd41af9eb205b2099c033026506b60e18dfd038d062603f810482b301ac32e8f59118e17348548671086a0894202890102ee2204092c12502b105b60b680cc82fb0d34a2b416b82fa01ac0b589b082fb009448a416b800a0e444fd405f882a1d3c2e885ed00be17ba040c06b028d019e0408066827f0204566410d81021d12081c3650261021e2579237215219a411281b280b719aca26814e804b0e5c1ce828f004a0e8c0474025804a040c6b780050df215942b18e35141e27cc15f89fc804b040c002810d004a48f44f282750c5a19ac4f1928d1eb22522012c0250aca05aa012c005247a04fc01281d714250096002923d027e040c6b7827513e2009435b86dd13f60afc50687170f4225341158086804b48f40028275020635bc4f8813f0aca3f943cd8a0d0dfe1c0402d840508fe117c88b802482d7106492c86b71af904360028103021a35bc91e813f02d6075c509840700b505ae00281d713e104fe319862d14250436081839b0aca0dbc6a28d7d04aa1bfc35b83711b0a17b4090840f027d040e1ce80050206260c91e856512fe38d44c0866b0df2158c4bb90b5034d040e14780ee804b0a3c00283970746040c0128563140100961478005072e0e8c0818025073a25e43fc86dd13ee0dc409a82bf13d500961cb8005004a280c14783a30206281c13a80fda47a2812012c005072e0e744bc828f0746040c01286db1a9a3f946b78551140227ac15f89f6804b0e5c002839d12f20a3c1d1810301fa0434128894b004a146c503410d872e00141ce836f12f103f600283971409038e4de8005252102be07788f0814715f432c91511fee184c00c834b0145021e19d80ae810b267444a80911289020600280808107091c0864081810602041cf83a3101601ac3f640838732020604380810106001440040838102021c04187ff00d60e5c3f54083810e020400283911001020604080851e6205ac041806b03921f64002839101fa146c4144083835e038c04181f90fee05ae2b180fc810706bc04180810359038e040808506720bc2043c18901c605f40b5808310ae021c2b88043109505f679f885681c705f40d780e3039e07fc07e87170d7e090c2b98549107107fe79f80e381fa327432d87170392)))) (q (q (ReplayFast.packedGroup 6 0x102039c00300e50036001800c8113000c0444159800605620cec0031411066e001843280b7000c02d4085800602120bac00302e902ce00180b280f7000c03d418d8006063204cc0030131023e001808e8287000c0a1414f8006053a05ac0030169064600191de831f000c45a40e9800603a20c5c0032669061e00192f48303000c910417f800620620bbc0030749059e0018a8e82bb000c4ff415b800626d20abc00313cd053600189548297000c4ce41458006292a09fc003131904ce0018982825f000c4d4412b800627d2094c0031251049e0018970824b000c4b3412380062aba08fc0031421047600189de8233000c4a7411180062872082c00311ed040e00189008203000c4af40fd8006246207cc003128903b600188c681b3000c44a40c98006237205ec00311e1029e00188aa814b000c44e409f8006243204ec47b080a00ea02ec3b322d101261248230808b06bc088401b80362b0c94f807080670364983400380061ba407b85cd009219c420286570f6a01748548225006605dc022839903b900ce0248033019101261b886e9000603dc05290a8808b000c37480f72152195c0228255143d0116374800301ee49940ae8657019a19c41308405023e0d6c0d1853b20ca00d2019c0030dd203dc7ac8c9d0199000e00280bd1b0a001400180bd00661ba498a82050ac21774066804900fe29f4318810501da04ac0ae804517620e3409840458c161df4022861280db06ac33a869c808b029c3338d53167e191c0ea4011843e1bb2001c09f0022011403686e9013a012410280cd0c6229f400181130289027e04f80c9800a470a04fc045013b0d94001803280db011498a803280071ba40128205013e4c540ae80b70c62000c02e84070bce178411286a926760bcc54280cc80071ba400282050ac215dc06485dd00da196406685c10a5601fc081817f020a0b0429085ab0c7206b404e800308a9025632c8d8b07f20252064c0450066068437480cd0ac2006205bc1b5036d01e655293a910cd01062b08365008207142bb80c9008e081499c8581225a03e403c93ed01f901e699c8205000a0402039c0052421010605b80f70ac20d940e28019800a00642bb820502324c3402340198aee08142258f0d038205ec0c081931efe01e4039804103e216ac11a8ae5003104663418035025e051c09581130aee0814225800509820bcc8978163080a19642d58463046a040c7ea83f91d42058205bc365000a071497b8719266a011c2b080b7028e079c0898119006a43ac8978bab01f104660028561038a040e102807f09c6432a080c595030d03f6002807f214503ee2c292bd22f501be0ca82dd00de01c432780a90ba6089c72140f7829a01ac0cd40eb83ee04c2003c007176d039e003860681cb001c12140e3800e172206fc0072035036e0038bde81b3001c28640d3800e2c2a068c0072599033e0038ca68193001c83c40c1800e41ea05dc0070791020e0038adc80c7001c0804061800e415a01ec0071a65006e00386bc802b00542ac92af2011005632c80150f7a04d42ad801b026601840664015802a1ef409a92ab000a00f42bc84170ab613b43de81350036126c22f84bd006a3b0c0d185690b06040a01ec895131a260c05983608037018c09a82970199005695584170036154c031803d1eba033c00a82d9099a020c068401b8cb23b0c01a84170af2006c52c855b09da12f4969849a810700c4094401b882e00cc338801a80db01ac01980bd0e86039202ec6e902c601ac0e94053804a237a01ac03500ba1be402989ab000a25e4036911f034d016616e865b076a159c8b683350f75014e02e805300b20e44002805d0ac627ac02e8a0100ce020a05bc12f03cd028e2e68124812f056c0514095976a0ed41db82df03260362044c66900b5014e029806d806a158c0dd405380ba146c01a80e300da014c01a8005037602241c889d721fe020a044c03503760224036c035034e0e440028a0080a700d402980c100ba00d403689bd011300d437c923d135647ac4dd406d8722014e02e8053000a01b450040838df227da036c03512f2281c01288e700da280c04186f9129619c44fb808700ce278421189ea80db01b486380fc80db08941b5822f2266252c044826a80bb00d40dd4053800a00d44468391113500ee08b836d044a01fc940818f033900de203876505e500d601a8005006e4bf4035803b0daa009448d83c30e221be44874037806a146c012800500d606dc473905b123d00d60358037006900f601e8062807700944734037800a01ac01292d6806b00944904031804e0b848bb848a80371ba40cd806b01bd006610280138a9616ea006c00d000a19841da803b0ace4c74183833500262c248c74013800a01ac47883b5077a1e8c49493af1241003633083bb23020dcc00983088017101c2f24007800e1afc3628036800f001c0058530800f032400582c900161b0435f87030d8a001c00c941d1f8600345a5830501dd003600586c10e061b1410c800c8033002c1658005000e1acc3818d1d27f21932003c05315ae002ca42801905ca032402e80531702006c5c6861516ee115c14785f71c561cac396879d0e6e50543e68b7b07ce001c428809715ed006e14783150d120d0405b87888033032413b828f00ba014c38286c10dfa1afc36187030d8a) (q (ReplayFast.packedGroup 6 0x1bc07b803f004e007402d85e5045e008c077401d807e361400e80f700c60642008c007002204dc1b840118022006401a818100f201040984011806a361403780f70032007400d86551ae2033401985d324fe2c84334816300161c34007c5850345001e00885d31b0a033400380d304ee49e2003c00702c20ef46c280790069001e00d8019003e3614008801d005600a4068800f006a1e9c0c0800702624a3ca32400f802203446c2801b0032007c066801d25b210fc0078049076e060c01a8181030e15aa024d16d263a01744108ffe801f0ed4007856680171a9407b86d5028e01ec005401f8032007401a801f0022036c0c0804925fe0204776871b0c92117c68c921d02b9020600e8035003e004406d804925fe36142e9803f02a2009a024c019003a00446c28035003e036c0c080cd24064f7c1de86690e25004600e801b01ee053c2e38011044a0124035825b003e1954a0e85e28093004411280f7029e171c00c801d0036097c2458183006a007c86385e50e0e19540918405031e384485981668023053c00e836f0022195401a801f03da00fc36880270366441a013c01901ee01bc02481a6803f009c01585db0101004600d836f029e006400e806f01ee008402390c7003e0042019c14f00660cf48638057045e0212019c1bf031e019200fc33d00ae1e3a00ec01b00320054019801d003e053c05c80c504b60dba00fc019006a03040c08015007e130405d801f0e35007600c80350182060400a803f098202ec38d801d003f4b4c324401d803e00740a78b71018b006400a803f006603dc03781fb00920322060c6590a56100c05c8019002a00cc00d825b018a033205cc019002a00fc01a80bb0e360074013848b05c20c6c0c1845f1e3d02a601280bc813706d40df40338cb200ca00cc09b1b0a03dc00d80cd0a96006204dc0051b0a00d403c800303a10256335814e810f13040b1840705e63f4423c4081805a0b840a48bbe80f345bc098406f803601bc035807c80df006c01280ec80c7006c0398049800a012426a85dd01761bfc0e280030065016e2e286a502a1012611785dd09aa00941c880bd02ae101c1fd8065029e000c9f6819a807f02040d6403d8b0a445c0f580a10c2100ce03581a30066008c0358147007a1c6c01a85ff0982122c02d80b90d7617142ec85ab0a6a39644358e7102b900ce0358183034600fc0a34023806a008c019871b007900ce035814b004606fc0d3812f003603e42c284c10066021c07b403fa20e00d2011c01b014603dc03581a7025e00d42c284c10046052c019c06b025e4664070885b03fa04ca011c06b034e1614097857d01ba016c07086bb0d6e14ac03c844b01c500860918125034e08bc863401b81f603042bb817f03260654791805d0cb601bc01f80a9079a026c024899700460d6478680210b561dd45e183190dc6039c84b801b01be139404a84d300c600ca054c65b262638ec054403f8cb600fc135417f81f6081407d85770386109c07d83bb05fa0dbc001807081f700d47ab800d01f6048c0bf8071084e03dc035812903be4ae20bfc0fb24920e74024812881f73c8c0c183bd01f502a60548774828b051400890c682f319ac0db410f844a043c03d4177823202440ab4037806e03da0a0cd770265022e05281db0239021694481be80b7054488b86d108be19240a7401380e203e406c81cf0026021404581bf067a0bc416681d3276e07d40028133037e052c8759159029e19a42e9805b18b2194c37f80f708be05e40c891ba811705040e9808a8283073c086c1f50b81022e1f28005066e04cc8f891588027073c00981bf08fa07d40028133078645641f28669066e06a2009c07101f20cf400980d902fe00d40c281c90cda19bc32c8089059a0bc40d2808b276e04341e1879502ed004e01a81cf028206fc0ea81f5002604bc2ab85ba8027073c0a081bf03aa07d493b858d0026056a0eac07103a905060a081ce83ab075407c41cf806a073c0d341d5a76e074e00281d1878604ca0e7c5850377216c0dd41c18782001409981c11aed06e606f846a801301ac00441a98e3206a20bbc02502ed05ce03581b68167360c0dc407180e206fc0068071037e198409f80b3034e00d41e0917b0d4e05ca059c071037e04fc1e081c90cd2198406080d9039e056c021812f006a02cc26083b10f5215ba0e7c13f078245bc01a41c9800a456409940718cb601c404482cd05ba04fc68f81ba80e300d40388043037b493c0ad4071806a04bc2608071037905ce0b981c78da2053a0b6c16d01ed07062c28034836b12bc0a5407180e2117c256856e80e306d403841bd827e51440ddc005026506d62e98f232516053a0d7c365028d04f6035813c8357036403580aa82fb0e440ee400d801a3c8a0aac025020905361c88156812f146c0b6407d80e603e2036c35f06ba0472030c0250191016600b80028023052c117814c801b00340028058801b0b7400880250019004604b82dd0cc201840be86af079e00440d5406185ba018421c918107760664856834b00fa1a740368a60827b00940814109804a04a2078c6790d3101860f181d1021201840f18661027a082c0788307076600149c3413d902a055443340618e32198403085b30b6e04f434f41ad804a027a0d0d17b0069067e1c8811c80833d3ca3240038006) (ReplayFast.packedGroup 6 0x11b40ce8659021e00f408d818c8017007c009836500da062c001839102320eb41669187029e055c00786c700163acc08581b880331b5400c80950e1d003e38786690cd63aac0a782cd0ba6316432980f708be101c23b92348007004400f8013072200cc0078025017a461c0a7802f00061c6c072401f833e004e009801d003e04fa00cc6d50e1e19a400c8d1e802736140094019859a2c0a009c133002206fc68f82cd077e04bc009814128a2160404480190cb21d72009c02d034d004601480130056069c0138011038204fa016c3cb006900ae002802b005200b4021839102ea0f6a015c029005a00ac020807d008a028c07b4043805600fe112839100b500b60158013005200b4000814703ca0732015c00d005a00a4020835f0cc20eb416680cd012e2c1c07b8225011a1792009c029028e01040148043007e04fc1e080710e3200ac2c09007002500fe03880f9002e03dc003800101b2004c0ad8581097e1b4c26e803f0e2214cc1de8b650296183c06492030ba9011611785e50caa0232021c0410052016401b912f00690106014814700821014021802900c200a4008813f262a3d340d3815b0ea6019a021c0410052010c8a78163080e05b2021c029008201f400e840500860894117923101ed010e1c8818d09b200141b4811d075a0b3432a808d2236071c4304041805203340208045080a00a402180491e9a012c15f80a68097045c43681308093036400981f90b0216bc01285331e960322022cbaf00520332021c029034501060148146806f045c0be402980d6009404f802902060dbc1b88225022604841428036805300a402083f7025a4cec0358efa808301ac012802906ca023c0558041020a00043d18169071e3de4094402980d600941b2808f078600343308029020901063d6803480531fc40148a210daa1c3c68f8669059a2efa01cc01b007100c609f802d800a067a006c00d003700140208f23263a006c02282dd0cb603dc02190710c560894025803107fe00b47ab85ad020e053c1b88071218e11ba021c04101e63c8a020cf2305ba265c8c0931280773e9c387814f0d4e4bfc5d584e0804704bc03581ac8003007400080230076152c5b2403b8002008c00b80f7000a00e41b28021029a0e440ba812b00f6101c1b686ab0bc9008e002803906ca008401d8023004200e41b28005000200ec0ba80cd087204ac03d913b170a1ab201dc39100710006000803300710006002803900e6008401c83650086068c8c5839102ea04ac19e803b008214040bb82f50a960d9c00040418076008409580f700f6431c3568bab029d00ee02b804080030d941b6822f01ee058c02a8091221e00ec00081f503122d32021d18b00920d741b28147019a045c021404986ca05d419e81f921be0f940c183bd00920db4112805ba15201ea024c36703620ee2021c36d044a08bc07b809d286a058a01cc0430092009c021805b00d603a40a7802502f21a3c8ac941d017a00e4854405b804e016c3e980f480b7009c2e980cf121645e2024c025016d010e0138043004a0562021c323004f004c2c081ba804300843df80210a8213240138fcf094207bc0218fcd1ebe1c1c38080f10b39010e01384c90a823f3c0b29282804f009c021822527f9010e013809301ee053c2e384c90bca10142cd4027804e024c0a78d71000a024c01086d100d600fc024818b00b61604386866900861c045a78115248a2b8202dc021000a024c03586d1007e483492480430e0e1c0401a85852369010e049804301ee42cc202806500e50126049800500421b443888581241a0684924403f83a24afc00940218086024c010853f15a6101407b805b029e00fc03580488043008402dd3ed007f00fc09a802781260332010c093008600140a78021004e507436880f70b8e178c03d803500b605e433581fb024d016e133870d0b0a04a2013c0210126053c01f81130a82010c00a80050992148c20e947f0e0e009c0208225179e05bc2e8874e80af046411480bc80830db4012835d0179009e01381bf019203e4316833b0d25008601f8541004251fc38380c300bd00860358093008603dc0a7803f0226005400280210082031c0df91bf022101060a780f700ae05143358268807f024c02185410d2a3dac07b8405007e01ac020814f0093171c2f29131018d010601f854109923f347e784a103de02bc2ce403f8a82024c7b584050d2a00fc07b814f283a413a01fc5411ed6107c2648fcf02a6020a019c365008d006600981bf003203dc00e8657027e00140998d1f28a20b340444019837e43ac0a780130ba6177400c813f0aee11b4002813306c2347ca288183059a19a4329803508be021a015cd770e2204cc36883a1029d007600386570039008e052811f02ea05dc899400f801e1c1c00e8035000a062c01140278136069a011c711038e1c443538022801f15dc01a8585001e01ac084400f8aee003c01a40238e0e15a40508712803f01ac0aa401d800a0074054801d072e0e446c280c8803b0044002828f003e0074088401f800e1734037833d21520894126823b05de0b3426b8651109e19c200ec391016d004600d80a3000f006c07b8019000e00d46c28011003a068c09c91d30b0a04e42bd856b03060c4c22881f524560f8200ec0ef083e01dc10640118036361400880350032))) (q (ReplayFast.packedGroup 5 0x7a48c08d69001d001e00085650012001c1b881650ec6035428e4009a47a0002003c001000e48f420440078002002c0088015000200240fa801100d600946b7800b000e14cc009817b025a146c91e81730032249433580ff1c8630b2004c00906e100562b28c268013005c008800b181a01ac0128d6f000e04b40b882d115ea00246a78013185200042c3851b247a05cc340801502d5005e0008011001630340358025000e23a41b8812d05a22bd428d923d02e61a0449280158cd63052008c015000201ac012800b000e07d4008837b002e14cc0bd812d0a3648f40b98019124a19ac07f8e43193d005e00b8000803301ac701815e802300940084015800e01ac012800b0022000400a80178aca2a0200acd8500d600946b7800b000e004c259800100d6001c0128d6f00260dec00582d115ea353c7f484fb0a3648f40b9868102d619ac64f401391ca23a429a88e2802323a470188e4801f242c4128670801b00041e9837110d235d4090819880170014035805300021594000836f06e2013c1de83b504360edc083800b104a23ac9308d4480170ef448583b4800f158c00040039a9a00060068011006a001c00780010042000c00b8181249e005468c4007802600040108007067a00640de8013000e0cf400c800100420e44927800a8033000c33490a900ea3162003c003000200840038166802b117c00186691ea5004e001800100420404003c4c30161000e01a80150006004c003860d0061000e0068013000e000c000813b0ab60132009c03500260ef400a84c30b1a15ac0c1801900d60edc01280b48033004c1e1800d0006001403e81dd02c60f7403d8446802b004c1e180010042002a009c035000200848b780ea801b00540028019072200340098034803300040028d8510f1005600880708027062c04540119ade0002007c001004204c2001c0150003004404c8003001e0d940098019000200341c880370319000600c8003001e0d94002839102fa01f40a1833d088e0bbc0ab818d059a19640ce80010112493c0984019801e0064002803e8033003c1b2800302fa003c006865b00260d9408b8391000a03340c5811d1d560b34044803a802706bc007c023000606ac0018011001e004c00d80390032009403580ed01fa1b4c7018711025216040868f74803301ac008801b01d20ef41da82cd004a03b495382ee8027003c0358005004a023c0c5810528a2416c00c8d1f0cd2053c09e82cd0ba63164a27865301ee25a4076400f8006009a005c00502b9000e002801d00260d940a3801100260d94023801300da007c0c580030722046419e83e5230e0ebc0a781cb0016) (q (ReplayFast.packedGroup 2 0x38d400040118df60002005c00124821574010800a801f009400280be801b000428d86f90002159491e92b300fe47ec35b845d0a3a50241f880d7019603541ca80b306ae51140348e7900a20782005c07f1092147406580d50165001e00280010df2001a004c5650001001e003800d000e0f4c1b8812106de) (ReplayFast.packedGroup 1 0x12000c0088005002600040058007004a003c006819723d606da006c0250159002e002800b0019000691d80008027)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36048 : (runProg 6 (evenMask 217) (s36048,get4 s36048 0) p36048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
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
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h58 h63 h64 h69 h76 h89 h94 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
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
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36048 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4195,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z791 76),(R Z5481 u109 109),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1704 65),(R (R Z7165 u104 104) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2623⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4919,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z958,Z5799,Z958,Z958⟩,⟨(R Z1972 u104 104),Z7485,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R Z2876 u127 127)⟩,⟨⟨(R u1 Z392 1),Z5146,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1114,Z6134,Z1114,Z1114⟩,⟨Z2207,(R (R Z7835 u104 104) u116 116),Z2207,Z2207⟩,(R u126 Z3202 126)⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5324,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1385,(R (R Z6682 u104 104) u116 116),Z1385,Z1385⟩,Z2401,Z3524⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4334,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),Z5544,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1754 100),(R Z7246 u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2664 u116 116)⟩,⟨⟨Z290,Z5016,Z290,Z290⟩,⟨(R u28 Z979 28),(R Z5830 u109 109),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2018 71),Z7627,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨(R u76 Z469 76),(R Z5170 u109 109),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u7 Z1149 7),Z6262,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2233,Z3319⟩,⟨⟨Z652,Z5375,Z652,Z652⟩,⟨(R u28 Z1409 28),(R Z6837 u116 116),(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R (R Z2453 u109 109) u127 127),Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4571,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z899,Z5738,Z899,Z899⟩,⟨(R u100 Z1796 100),Z7289,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u117 Z2752 117)⟩,⟨⟨(R u7 Z316 7),Z5064,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1008,Z5970,Z1008,Z1008⟩,⟨(R u57 Z2089 57),(R Z7713 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z493,Z5202,Z493,Z493⟩,⟨Z1205,Z6374,Z1205,Z1205⟩,(R u100 Z2270 100),Z3385⟩,⟨⟨(R Z701 u94 94),Z5397,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6894,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,(R Z2505 u104 104),Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4666,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z916,Z5768,Z916,Z916⟩,⟨(R Z1894 u53 53),(R Z7439 u104 104),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z338 7),Z5091,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u117 Z1067 117),Z6042,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7783,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R u121 Z3058 121)⟩,⟨⟨Z545,(R Z5286 u109 109),Z545,Z545⟩,⟨(R u57 Z1248 57),(R Z6526 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u100 (R u76 Z2286 76) 100),Z3449⟩,⟨⟨(R u71 Z736 71),(R Z5456 u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u32 Z1614 32),(R Z6990 u116 116),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4254,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u76 Z802 76),(R Z5486 u109 109),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1734 u36 36),Z7179,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R Z2635 u179 179)⟩,⟨⟨Z247,Z4942,Z247,Z247⟩,⟨Z967,Z5805,Z967,Z967⟩,⟨Z1977,Z7518,Z1977,Z1977⟩,Z2888⟩,⟨⟨(R u65 Z422 65),Z5152,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1127 u94 94),Z6154,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2214 u171 171),(R (R Z7844 u104 104) u116 116),(R Z2214 u171 171),(R Z2214 u171 171)⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨Z609,Z5334,Z609,Z609⟩,⟨(R (R Z1389 u89 89) u92 92),Z6698,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,Z2408,Z3547⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4359,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z5553,Z875,Z875⟩,⟨Z1758,Z7262,Z1758,Z1758⟩,Z2670⟩,⟨⟨(R Z294 u69 69),Z5024,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z983,Z5841,Z983,Z983⟩,⟨(R u71 Z2023 71),(R Z7641 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2945 57)⟩,⟨⟨Z476,Z5176,Z476,Z476⟩,⟨(R u71 Z1165 71),Z6294,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2237,Z3328⟩,⟨⟨Z663,Z5380,Z663,Z663⟩,⟨Z1459,Z6866,Z1459,Z1459⟩,Z2463,Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4594,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z904,Z5745,Z904,Z904⟩,⟨Z1817,Z7298,Z1817,Z1817⟩,(R u117 Z2764 117)⟩,⟨⟨(R u71 Z321 71),Z5073,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5986,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u121 Z2112 121),(R Z7718 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R Z517 u12 12),Z5211,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1220,Z6390,Z1220,Z1220⟩,Z2274,Z3413⟩,⟨⟨Z705,Z5403,Z705,Z705⟩,⟨Z1564,Z6898,Z1564,Z1564⟩,(R u57 Z2515 57),Z3800⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4699,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z935,Z5774,Z935,Z935⟩,⟨(R u117 Z1909 117),Z7443,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2825⟩,⟨⟨(R u7 Z342 7),Z5095,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1079,Z6058,Z1079,Z1079⟩,⟨Z2177,Z7791,Z2177,Z2177⟩,Z3071⟩,⟨⟨(R u76 Z577 76),Z5298,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1291 28),Z6590,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3489⟩,⟨⟨(R u71 Z745 71),Z5464,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),(R Z7020 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2596,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4285,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),Z5492,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,(R Z7200 u116 116),Z1743,Z1743⟩,Z2656⟩,⟨⟨Z267,Z4946,Z267,Z267⟩,⟨Z971,(R Z5817 u109 109),Z971,Z971⟩,⟨(R u7 Z1987 7),Z7563,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R Z436 u89 89),Z5158,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u7 Z1135 7),Z6178,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2222,(R Z7852 u116 116),Z2222,Z2222⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z625,Z5364,Z625,Z625⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6718,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2423,Z3581⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4415,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z884,Z5570,Z884,Z884⟩,⟨(R Z1787 u36 36),Z7274,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2677⟩,⟨⟨(R Z298 u69 69),Z5042,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 Z987 28),Z5854,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2046,(R Z7671 u116 116),Z2046,Z2046⟩,(R u121 Z2949 121)⟩,⟨⟨(R u76 Z480 76),Z5184,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u71 Z1172 71),(R Z6330 u104 104),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2241,Z3355⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5385,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6885,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4613,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z908,Z5755,Z908,Z908⟩,⟨(R u100 Z1859 100),Z7366,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨(R u71 Z329 71),Z5079,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1046 u53 53),(R Z6010 u104 104),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u121 Z2125 121),(R Z7726 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u76 Z522 76),Z5233,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1229 u96 96),Z6434,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u76 Z2278 76),Z3425⟩,⟨⟨(R u7 Z714 7),Z5410,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1600 u96 96),Z6935,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u121 Z2542 121),Z3825⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4723,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z942,Z5781,Z942,Z942⟩,⟨Z1928,(R Z7459 u116 116),Z1928,Z1928⟩,(R Z2848 u53 53)⟩,⟨⟨(R u71 Z362 71),Z5100,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6082 u104 104),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2186,(R Z7821 u116 116),Z2186,Z2186⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u76 Z585 76),Z5310,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z6618,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,(R (R Z2321 u61 61) u173 173),Z3500⟩,⟨⟨(R u71 Z751 71),Z5468,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),Z7069,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2610 u116 116),Z4154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4305,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),Z5500,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1750 100),(R Z7236 u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R Z2660 u116 116)⟩,⟨⟨Z284,Z4956,Z284,Z284⟩,⟨(R u28 Z975 28),(R Z5823 u109 109),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1995 7),Z7587,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z2925 u104 104) u116 116)⟩,⟨⟨Z460,Z5163,Z460,Z460⟩,⟨(R u7 Z1143 7),(R Z6226 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2226,(R u126 Z3304 126)⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5368,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6807,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R Z2449 u109 109),Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4555,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z892,Z5584,Z892,Z892⟩,⟨Z1791,(R (R Z7285 u104 104) u116 116),Z1791,Z1791⟩,(R Z2687 u36 36)⟩,⟨⟨(R u7 Z308 7),Z5054,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z993 u148 148),Z5954,(R Z993 u148 148),(R Z993 u148 148)⟩,⟨(R Z2055 u36 36),(R Z7700 u104 104),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u121 Z2956 121)⟩,⟨⟨Z484,Z5197,Z484,Z484⟩,⟨(R u32 Z1193 32),Z6350,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2248,Z3375⟩,⟨⟨Z689,(R Z5391 u109 109),Z689,Z689⟩,⟨(R (R Z1497 u94 94) u125 125),Z6889,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2501 u104 104),Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4627 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z912,(R Z5761 u109 109),Z912,Z912⟩,⟨(R (R u100 Z1868 100) u116 116),Z7392,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5083,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1054,Z6026,Z1054,Z1054⟩,⟨Z2145,(R Z7730 u116 116),Z2145,Z2145⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z529 76),Z5275,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1233 u96 96),Z6506,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u100 Z2282 100),Z3441⟩,⟨⟨(R u7 Z722 7),Z5425,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z6957 u116 116),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u121 (R u117 Z2550 117) 121),Z4059⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4912,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z948,(R Z5793 u109 109),Z948,Z948⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z7481 u104 104) u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z2857⟩,⟨⟨(R u71 Z368 71),Z5138,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1105,Z6110,Z1105,Z1105⟩,⟨Z2194,Z7829,Z2194,Z2194⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R u76 Z594 76),(R Z5319 u109 109),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u28 Z1347 28),(R Z6654 u104 104),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u126 Z2391 126),Z3506⟩,⟨⟨(R u32 Z774 32),Z5474,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u65 Z1698 65),Z7142,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2616,Z4171⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4246,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z795 76),(R Z5482 u109 109),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1706,(R Z7166 u104 104),Z1706,Z1706⟩,Z2625⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4932,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z961,Z5800,Z961,Z961⟩,⟨(R Z1973 u104 104),Z7508,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2878⟩,⟨⟨(R u1 Z398 1),Z5148,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1123 u94 94),Z6138,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2210 u171 171),Z7837,(R Z2210 u171 171),(R Z2210 u171 171)⟩,(R u126 Z3204 126)⟩,⟨⟨Z599,Z5325,Z599,Z599⟩,⟨Z1386,(R Z6686 u104 104),Z1386,Z1386⟩,Z2402,Z3525⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4339 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z859 u89 89),Z5545,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1755,Z7247,Z1755,Z1755⟩,Z2665⟩,⟨⟨Z291,Z5019,Z291,Z291⟩,⟨Z980,(R Z5835 u109 109),Z980,Z980⟩,⟨(R u71 Z2019 71),(R Z7628 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨(R u76 Z470 76),Z5172,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u71 Z1158 71),(R Z6274 u104 104),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2234,Z3322⟩,⟨⟨Z653,Z5376,Z653,Z653⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6838,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2454,Z3647⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4581,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z901,Z5740,Z901,Z901⟩,⟨(R u100 Z1797 100),(R Z7290 u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u117 Z2757 117)⟩,⟨⟨(R u7 Z317 7),Z5067,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1017 u92 92),Z5974,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u57 Z2095 57),Z7714,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z506,Z5203,Z506,Z506⟩,⟨Z1209,Z6378,Z1209,Z1209⟩,Z2271,Z3386⟩,⟨⟨(R Z702 u94 94),Z5398,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z6895,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,(R Z2506 u104 104),Z3793⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4667,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,Z5769,Z917,Z917⟩,⟨(R Z1897 u53 53),Z7440,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z339 7),Z5092,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1070 u69 69),Z6046,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7787 u104 104),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z573 76),(R Z5290 u109 109),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1256,Z6530,Z1256,Z1256⟩,(R u76 Z2287 76),Z3470⟩,⟨⟨(R u71 Z739 71),Z5458,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7005,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4255,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z808 u96 96),Z5488,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1739 100),(R Z7186 u116 116),(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2651⟩,⟨⟨Z261,Z4943,Z261,Z261⟩,⟨Z968,Z5808,Z968,Z968⟩,⟨(R u7 Z1981 7),(R Z7520 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2897⟩,⟨⟨(R u65 Z424 65),Z5154,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1128 u94 94),Z6158,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2217,(R (R Z7846 u104 104) u116 116),Z2217,Z2217⟩,(R u63 Z3231 63)⟩,⟨⟨Z615,Z5335,Z615,Z615⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z6702 u116 116),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,(R u63 Z2411 63),Z3550⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4362,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z877,Z5554,Z877,Z877⟩,⟨Z1763,(R Z7263 u116 116),Z1763,Z1763⟩,Z2671⟩,⟨⟨(R Z295 u69 69),Z5027,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u28 Z984 28),Z5844,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2032,(R Z7655 u104 104),Z2032,Z2032⟩,(R u57 Z2946 57)⟩,⟨⟨(R u76 Z477 76),Z5178,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u71 Z1167 71),Z6302,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2238,Z3351⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5382 u109 109),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1461,Z6878,Z1461,Z1461⟩,Z2472,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4595,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z905,Z5750,Z905,Z905⟩,⟨(R u100 Z1846 100),(R Z7341 u116 116),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨(R u71 Z322 71),Z5074,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5994,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u121 Z2117 121),(R Z7723 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z518 u12 12),(R Z5214 u109 109),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1221,(R Z6394 u116 116),Z1221,Z1221⟩,(R u76 Z2275 76),Z3417⟩,⟨⟨(R u7 Z707 7),Z5405,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 Z1566 63),(R Z6899 u116 116),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u121 Z2535 121),Z3818⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4702,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z938,Z5776,Z938,Z938⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z7456 u104 104),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R u63 Z2830 63)⟩,⟨⟨(R u7 Z343 7),Z5096,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1082,Z6066,Z1082,Z1082⟩,⟨Z2180,(R Z7792 u116 116),Z2180,Z2180⟩,(R u28 Z3080 28)⟩,⟨⟨(R u76 Z579 76),Z5300,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1302 28),(R Z6594 u116 116),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3493⟩,⟨⟨(R u71 Z746 71),(R Z5465 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),Z7031,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2605,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4286,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z819 1),Z5494,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1744,Z7223,Z1744,Z1744⟩,Z2657⟩,⟨⟨Z268,Z4947,Z268,Z268⟩,⟨(R u28 Z972 28),(R Z5818 u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1990 7),Z7579,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨Z440,Z5159,Z440,Z440⟩,⟨(R u7 Z1137 7),Z6186,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2223,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z628,(R Z5365 u109 109),Z628,Z628⟩,⟨(R u28 Z1396 28),Z6756,(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2432,Z3585⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4523 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z885,Z5575,Z885,Z885⟩,⟨(R Z1788 u36 36),(R Z7276 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2679⟩,⟨⟨(R u7 Z304 7),Z5045,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z988 28),Z5855,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z2051 u36 36),Z7674,(R Z2051 u36 36),(R Z2051 u36 36)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u76 Z481 76),Z5185,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u71 Z1174 71),Z6334,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2242,Z3357⟩,⟨⟨Z679,Z5387,Z679,Z679⟩,⟨Z1487,Z6886,Z1487,Z1487⟩,Z2484,Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4614,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z909,Z5756,Z909,Z909⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z7367,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u71 Z330 71),(R Z5080 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1047 u53 53),Z6014,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z2131 u109 109),Z7727,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u76 Z523 76),Z5263,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1230 u96 96),(R Z6474 u104 104),(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u100 Z2279 100),Z3427⟩,⟨⟨(R u7 Z716 7),Z5415,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z6944 u116 116),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R u121 (R u117 Z2544 117) 121),Z3854⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4905,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z943,Z5786,Z943,Z943⟩,⟨Z1931,Z7470,Z1931,Z1931⟩,(R u117 Z2852 117)⟩,⟨⟨(R u71 Z363 71),Z5106,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6086,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2187,(R (R Z7825 u104 104) u116 116),Z2187,Z2187⟩,(R Z3118 u116 116)⟩,⟨⟨(R u76 Z587 76),Z5316,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z6622 u116 116),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u126 Z2386 126),Z3501⟩,⟨⟨Z754,Z5470,Z754,Z754⟩,⟨(R u65 Z1692 65),(R Z7116 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2611,(R Z4159 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4306,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z5501,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1751 100),Z7239,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R Z2661 u116 116)⟩,⟨⟨Z287,(R Z4958 u109 109),Z287,Z287⟩,⟨Z976,(R Z5825 u109 109),Z976,Z976⟩,⟨(R u7 Z1996 7),Z7601,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2926 u116 116)⟩,⟨⟨(R Z461 u12 12),(R Z5165 u109 109),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u7 Z1145 7),Z6234,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2228,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z5370,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u28 Z1403 28),Z6814,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R (R Z2450 u109 109) u127 127),Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4559 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z894,Z5715,Z894,Z894⟩,⟨(R u100 Z1792 100),(R Z7286 u104 104),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R Z2689 u36 36)⟩,⟨⟨(R u7 Z309 7),Z5057,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z997,Z5958,Z997,Z997⟩,⟨(R Z2056 u36 36),Z7701,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u121 Z2961 121)⟩,⟨⟨Z485,Z5198,Z485,Z485⟩,⟨Z1195,Z6354,Z1195,Z1195⟩,Z2254,Z3380⟩,⟨⟨Z691,(R Z5392 u109 109),Z691,Z691⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z6890,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,(R Z2502 u104 104),Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4631 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z913,(R Z5763 u109 109),Z913,Z913⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z7393 u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨Z334,Z5085,Z334,Z334⟩,⟨(R u117 Z1056 117),Z6030,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2151,(R Z7777 u104 104),Z2151,Z2151⟩,(R u121 Z3046 121)⟩,⟨⟨Z531,Z5279,Z531,Z531⟩,⟨(R Z1234 u96 96),Z6510,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u100 (R u76 Z2283 76) 100),Z3443⟩,⟨⟨(R u7 Z723 7),Z5426,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1605 u127 127),Z6978,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u121 (R u117 Z2551 117) 121),Z4062⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4915,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z950,(R Z5794 u109 109),Z950,Z950⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7482 u104 104),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z2858⟩,⟨⟨(R Z386 u104 104),Z5139,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1106,Z6114,Z1106,Z1106⟩,⟨Z2196,(R Z7830 u116 116),Z2196,Z2196⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5320,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 Z1349 28),(R Z6666 u116 116),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u126 Z2393 126),Z3517⟩,⟨⟨(R Z780 u12 12),Z5476,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1700 65),(R Z7143 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2619,Z4182⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4247,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z797 76),(R Z5483 u109 109),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1712,(R Z7168 u116 116),Z1712,Z1712⟩,Z2632⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4937,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z964,Z5802,Z964,Z964⟩,⟨(R Z1974 u104 104),(R Z7510 u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2884⟩,⟨⟨(R u65 Z415 65),Z5150,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1124 u94 94),Z6146,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2212 u171 171),(R Z7838 u116 116),(R Z2212 u171 171),(R Z2212 u171 171)⟩,(R u126 Z3205 126)⟩,⟨⟨Z603,Z5329,Z603,Z603⟩,⟨Z1387,Z6690,Z1387,Z1387⟩,(R u63 Z2404 63),Z3545⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4342,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,Z5549,Z864,Z864⟩,⟨Z1756,(R Z7260 u104 104),Z1756,Z1756⟩,Z2667⟩,⟨⟨Z292,Z5022,Z292,Z292⟩,⟨(R u28 Z981 28),Z5838,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2021 71),Z7629,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2939 57)⟩,⟨⟨Z472,Z5173,Z472,Z472⟩,⟨(R u71 Z1161 71),Z6278,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2235,Z3323⟩,⟨⟨Z654,Z5377,Z654,Z654⟩,⟨(R u28 (R Z1418 u12 12) 28),Z6852,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,Z2459,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4582,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z902,Z5741,Z902,Z902⟩,⟨(R u100 Z1799 100),Z7291,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u117 Z2758 117)⟩,⟨⟨(R u71 Z319 71),Z5070,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5978,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u57 Z2097 57),(R Z7716 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z514 u12 12),Z5206,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1212,(R Z6382 u104 104),Z1212,Z1212⟩,(R u76 Z2272 76),Z3388⟩,⟨⟨(R Z703 u94 94),Z5400,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u63 (R u32 Z1562 32) 63),(R Z6896 u104 104),(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,Z2507,Z3795⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4675,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z924,Z5771,Z924,Z924⟩,⟨(R u117 Z1900 117),Z7441,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z340 7),Z5093,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1076,Z6050,Z1076,Z1076⟩,⟨Z2166,(R (R Z7789 u104 104) u116 116),Z2166,Z2166⟩,(R u121 Z3060 121)⟩,⟨⟨(R u76 Z574 76),Z5293,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1288,(R Z6582 u104 104),Z1288,Z1288⟩,(R u100 (R u76 Z2288 76) 100),Z3471⟩,⟨⟨(R u71 Z740 71),Z5459,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),Z7006,(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4278,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z811,Z5489,Z811,Z811⟩,⟨(R u100 Z1740 100),Z7193,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2652⟩,⟨⟨Z262,(R Z4944 u109 109),Z262,Z262⟩,⟨Z969,Z5809,Z969,Z969⟩,⟨(R u7 Z1984 7),Z7535,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z428 65),Z5155,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1129,(R Z6162 u116 116),Z1129,Z1129⟩,⟨Z2219,(R (R Z7848 u104 104) u116 116),Z2219,Z2219⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z620,Z5338,Z620,Z620⟩,⟨(R (R Z1391 u89 89) u92 92),(R Z6710 u116 116),(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,(R u63 Z2413 63),Z3551⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4363,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z879,Z5556,Z879,Z879⟩,⟨Z1765,Z7264,Z1765,Z1765⟩,Z2673⟩,⟨⟨(R Z296 u69 69),(R Z5034 u109 109),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u28 Z985 28),Z5845,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2033,Z7656,Z2033,Z2033⟩,(R u57 Z2947 57)⟩,⟨⟨(R u76 Z478 76),Z5180,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u71 Z1169 71),Z6318,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2239,Z3352⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5383,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6879 u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4598,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z906,(R Z5753 u109 109),Z906,Z906⟩,⟨(R u100 Z1848 100),(R Z7348 u104 104),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨(R u71 Z327 71),Z5077,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1023,Z5998,Z1023,Z1023⟩,⟨(R u121 Z2119 121),(R Z7724 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3021 57)⟩,⟨⟨Z519,Z5217,Z519,Z519⟩,⟨Z1224,Z6398,Z1224,Z1224⟩,(R u100 Z2276 100),Z3422⟩,⟨⟨(R u7 Z710 7),Z5406,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1590,Z6900,Z1590,Z1590⟩,(R u121 (R u117 Z2538 117) 121),Z3823⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4703,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z940,Z5777,Z940,Z940⟩,⟨Z1924,Z7457,Z1924,Z1924⟩,(R u63 Z2833 63)⟩,⟨⟨(R u7 Z344 7),Z5097,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1088,Z6070,Z1088,Z1088⟩,⟨Z2183,Z7793,Z2183,Z2183⟩,(R u28 Z3081 28)⟩,⟨⟨(R u76 Z581 76),Z5301,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),Z6606,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3495⟩,⟨⟨(R u71 Z748 71),Z5466,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R Z7051 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2607 u116 116),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4287,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z821 1),Z5496,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1746,Z7226,Z1746,Z1746⟩,Z2658⟩,⟨⟨Z269,Z4950,Z269,Z269⟩,⟨Z973,(R Z5820 u109 109),Z973,Z973⟩,⟨(R u7 Z1992 7),Z7584,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2908⟩,⟨⟨Z450,Z5160,Z450,Z450⟩,⟨(R u7 Z1139 7),(R Z6214 u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2224,(R u126 Z3301 126)⟩,⟨⟨Z631,Z5366,Z631,Z631⟩,⟨(R u28 Z1398 28),Z6761,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2434,Z3586⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4535,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z887,Z5578,Z887,Z887⟩,⟨(R Z1789 u36 36),Z7279,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2681⟩,⟨⟨(R u7 Z305 7),Z5048,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z989,Z5860,Z989,Z989⟩,⟨(R Z2052 u36 36),(R Z7683 u116 116),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u76 Z482 76),Z5190,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u71 Z1175 71),Z6338,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2243,Z3359⟩,⟨⟨Z680,Z5388,Z680,Z680⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z6887,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,Z2487,Z3694⟩⟩,⟨⟨⟨Z87,Z4615,Z87,Z87⟩,⟨Z910,Z5758,Z910,Z910⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z7381 u116 116),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,(R u126 (R u117 Z2800 117) 126)⟩,⟨⟨(R u71 Z331 71),Z5081,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1049 u53 53),Z6018,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2136,(R Z7728 u116 116),Z2136,Z2136⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u76 Z525 76),Z5266,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1231,Z6478,Z1231,Z1231⟩,Z2280,Z3428⟩,⟨⟨(R u7 Z719 7),Z5421,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1602 u96 96) u127 127),Z6950,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R u121 Z2547 121),Z3866⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4906,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z945,(R Z5790 u109 109),Z945,Z945⟩,⟨Z1937,(R Z7472 u116 116),Z1937,Z1937⟩,(R u117 Z2854 117)⟩,⟨⟨(R u71 Z365 71),Z5109,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6090,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2188,Z7827,Z2188,Z2188⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u76 Z590 76),Z5317,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1341,(R Z6634 u104 104),Z1341,Z1341⟩,(R u126 Z2388 126),Z3503⟩,⟨⟨Z758,Z5471,Z758,Z758⟩,⟨(R u65 Z1694 65),(R Z7123 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2612 u116 116),Z4162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4307,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),Z5506,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1752 100),(R Z7243 u104 104),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R Z2662 u116 116)⟩,⟨⟨Z288,Z4964,Z288,Z288⟩,⟨Z977,(R Z5826 u109 109),Z977,Z977⟩,⟨(R u7 Z1997 7),Z7602,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z2927 u104 104) u116 116)⟩,⟨⟨(R Z464 u12 12),(R Z5166 u109 109),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u7 Z1146 7),Z6238,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2230,Z3317⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5371,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z6816 u116 116),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R (R Z2451 u109 109) u127 127),Z3642⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4562,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z895,Z5723,Z895,Z895⟩,⟨(R u100 Z1793 100),Z7287,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R Z2691 u36 36)⟩,⟨⟨(R u7 Z314 7),Z5058,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z999,Z5962,Z999,Z999⟩,⟨Z2083,Z7702,Z2083,Z2083⟩,(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩,⟨⟨Z486,Z5199,Z486,Z486⟩,⟨(R u32 Z1197 32),Z6366,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R (R Z2267 u12 12) u36 36),Z3382⟩,⟨⟨Z693,(R Z5394 u109 109),Z693,Z693⟩,⟨Z1553,Z6892,Z1553,Z1553⟩,Z2503,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4643 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z914,(R Z5765 u109 109),Z914,Z914⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z7414,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u7 Z335 7),Z5086,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u117 Z1058 117),Z6034,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7778,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u121 Z3047 121)⟩,⟨⟨Z535,Z5280,Z535,Z535⟩,⟨(R u57 Z1239 57),(R Z6514 u104 104),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u76 Z2284 76),Z3445⟩,⟨⟨(R u7 Z725 7),Z5428,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z6980 u116 116),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2560,Z4083⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4916,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z952,Z5796,Z952,Z952⟩,⟨Z1957,Z7483,Z1957,Z1957⟩,(R u117 Z2863 117)⟩,⟨⟨Z387,Z5142,Z387,Z387⟩,⟨Z1108,Z6118,Z1108,Z1108⟩,⟨Z2198,(R Z7832 u116 116),Z2198,Z2198⟩,(R u126 Z3200 126)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5321,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1358,(R Z6674 u104 104),Z1358,Z1358⟩,(R u126 Z2394 126),Z3519⟩,⟨⟨(R u76 Z785 76),Z5478,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1701 65),(R Z7156 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2620,Z4183⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4253,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z799,(R Z5485 u109 109),Z799,Z799⟩,⟨Z1729,Z7173,Z1729,Z1729⟩,(R Z2634 u179 179)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4941,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z966,Z5804,Z966,Z966⟩,⟨(R Z1976 u104 104),(R Z7517 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2885⟩,⟨⟨(R u65 Z418 65),Z5151,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1126 u94 94),(R Z6150 u104 104),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2213 u171 171),Z7839,(R Z2213 u171 171),(R Z2213 u171 171)⟩,(R u126 Z3207 126)⟩,⟨⟨Z606,Z5330,Z606,Z606⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z6694 u116 116),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R u63 Z2407 63),Z3546⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4343,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z5552,Z873,Z873⟩,⟨Z1757,Z7261,Z1757,Z1757⟩,Z2668⟩,⟨⟨Z293,Z5023,Z293,Z293⟩,⟨Z982,Z5840,Z982,Z982⟩,⟨(R u71 Z2022 71),Z7639,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2940 57)⟩,⟨⟨Z473,Z5175,Z473,Z473⟩,⟨(R u71 Z1163 71),(R Z6286 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2236,Z3326⟩,⟨⟨Z657,Z5379,Z657,Z657⟩,⟨Z1447,Z6853,Z1447,Z1447⟩,Z2461,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4583,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z903,Z5744,Z903,Z903⟩,⟨Z1805,(R Z7292 u116 116),Z1805,Z1805⟩,(R u117 Z2761 117)⟩,⟨⟨(R u71 Z320 71),Z5071,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5982,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u57 Z2099 57),Z7717,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3018⟩,⟨⟨(R Z515 u12 12),Z5208,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1215,Z6386,Z1215,Z1215⟩,(R u100 Z2273 100),Z3390⟩,⟨⟨(R Z704 u94 94),Z5401,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z6897,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,(R u57 Z2509 57),Z3799⟩⟩,⟨⟨⟨Z141,Z4686,Z141,Z141⟩,⟨Z926,Z5772,Z926,Z926⟩,⟨(R u117 Z1903 117),(R Z7442 u116 116),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z341 7),(R Z5094 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1077,Z6054,Z1077,Z1077⟩,⟨Z2171,(R Z7790 u104 104),Z2171,Z2171⟩,(R Z3069 u127 127)⟩,⟨⟨(R u76 Z576 76),Z5296,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1290 28),Z6586,(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2310,Z3488⟩,⟨⟨(R u71 Z742 71),Z5462,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,(R Z7014 u116 116),Z1659,Z1659⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4283 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),Z5491,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1741 100),Z7198,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2655⟩,⟨⟨Z265,Z4945,Z265,Z265⟩,⟨Z970,Z5814,Z970,Z970⟩,⟨(R u7 Z1986 7),(R Z7562 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z431 65),(R Z5157 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1132 7),Z6174,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2220,(R Z7849 u116 116),Z2220,Z2220⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z621,Z5363,Z621,Z621⟩,⟨(R Z1393 u89 89),Z6713,(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R u63 Z2420 63),Z3559⟩⟩,⟨⟨⟨Z35,(R Z4391 u109 109),Z35,Z35⟩,⟨Z882,Z5557,Z882,Z882⟩,⟨Z1779,(R Z7273 u104 104),Z1779,Z1779⟩,Z2675⟩,⟨⟨(R Z297 u69 69),Z5040,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z986,Z5850,Z986,Z986⟩,⟨Z2044,Z7669,Z2044,Z2044⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u76 Z479 76),Z5181,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u71 Z1171 71),Z6322,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2240,Z3353⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5384,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6884,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4602,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z907,Z5754,Z907,Z907⟩,⟨(R u100 Z1853 100),(R Z7351 u116 116),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨(R u71 Z328 71),Z5078,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1044,Z6002,Z1044,Z1044⟩,⟨(R u121 Z2123 121),(R (R Z7725 u104 104) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u76 Z520 76),Z5220,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1227,(R Z6430 u104 104),Z1227,Z1227⟩,(R u100 (R u76 Z2277 76) 100),Z3424⟩,⟨⟨(R u7 Z713 7),Z5409,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1591,(R Z6915 u116 116),Z1591,Z1591⟩,(R u121 Z2541 121),Z3824⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4722,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z941,Z5780,Z941,Z941⟩,⟨Z1925,Z7458,Z1925,Z1925⟩,(R u63 Z2834 63)⟩,⟨⟨(R u71 Z361 71),Z5099,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6078,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2185,(R Z7796 u116 116),Z2185,Z2185⟩,(R u28 Z3091 28)⟩,⟨⟨(R u76 Z583 76),Z5305,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),(R Z6610 u104 104),(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3498⟩,⟨⟨(R u71 Z749 71),Z5467,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1674 1),(R Z7066 u116 116),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R Z2608 u116 116),Z4150⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4295,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z5497,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1749 100),(R Z7233 u104 104),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2659⟩,⟨⟨Z270,Z4952,Z270,Z270⟩,⟨Z974,(R Z5821 u109 109),Z974,Z974⟩,⟨(R u7 Z1993 7),(R Z7586 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2913⟩,⟨⟨Z459,Z5162,Z459,Z459⟩,⟨(R u7 Z1141 7),Z6222,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2225,(R u126 Z3302 126)⟩,⟨⟨(R Z646 u69 69),Z5367,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6806,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R (R Z2448 u109 109) u127 127),Z3587⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4554,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z891,Z5579,Z891,Z891⟩,⟨(R Z1790 u36 36),(R Z7281 u116 116),(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2684⟩,⟨⟨(R u7 Z306 7),Z5049,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z990 28),Z5866,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z2053 u36 36),Z7684,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u121 Z2955 121)⟩,⟨⟨Z483,Z5193,Z483,Z483⟩,⟨Z1182,(R Z6342 u116 116),Z1182,Z1182⟩,Z2245,Z3373⟩,⟨⟨Z683,(R Z5390 u109 109),Z683,Z683⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z6888,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,Z2493,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4623 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z911,Z5759,Z911,Z911⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z7388 u104 104),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R u71 Z332 71),Z5082,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u117 Z1053 117),(R Z6022 u116 116),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2138,Z7729,Z2138,Z2138⟩,(R u57 Z3032 57)⟩,⟨⟨(R u76 Z526 76),Z5272,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1232 u96 96),(R Z6486 u116 116),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u76 Z2281 76),Z3430⟩,⟨⟨(R u7 Z720 7),(R Z5423 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6955,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u121 Z2548 121),Z3868⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4907,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z947,(R Z5791 u109 109),Z947,Z947⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7475,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u117 Z2855 117)⟩,⟨⟨(R u71 Z366 71),Z5113,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1103,(R Z6094 u116 116),Z1103,Z1103⟩,⟨Z2189,(R Z7828 u116 116),Z2189,Z2189⟩,(R Z3120 u92 92)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5318,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 Z1346 28),(R Z6646 u116 116),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u126 Z2390 126),Z3505⟩,⟨⟨(R u32 Z768 32),(R Z5473 u109 109),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u65 Z1695 65),(R Z7126 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2613,Z4163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4330,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z5542,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1753 100),Z7244,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z2663 u116 116)⟩,⟨⟨Z289,Z5015,Z289,Z289⟩,⟨(R u28 Z978 28),(R Z5829 u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2016 71),Z7604,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z2928 u104 104)⟩,⟨⟨(R u76 Z467 76),(R Z5167 u109 109),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u7 Z1148 7),Z6246,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2232,Z3318⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z5373,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6835,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,(R Z2452 u127 127),Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4566,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z897,Z5736,Z897,Z897⟩,⟨(R u100 Z1794 100),(R Z7288 u116 116),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R Z2692 u36 36)⟩,⟨⟨(R u7 Z315 7),Z5063,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1002,Z5966,Z1002,Z1002⟩,⟨(R u57 Z2086 57),(R Z7703 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z491,Z5201,Z491,Z491⟩,⟨(R u32 Z1200 32),Z6370,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2269,Z3384⟩,⟨⟨(R Z699 u94 94),(R Z5395 u109 109),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u32 Z1554 32),Z6893,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R Z2504 u104 104),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4655,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z915,(R Z5766 u109 109),Z915,Z915⟩,⟨Z1871,Z7419,Z1871,Z1871⟩,(R u126 Z2812 126)⟩,⟨⟨(R u7 Z336 7),Z5088,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u117 Z1064 117),Z6038,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7780 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R u121 Z3048 121)⟩,⟨⟨Z538,Z5283,Z538,Z538⟩,⟨(R u57 Z1242 57),Z6518,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u100 Z2285 100),Z3446⟩,⟨⟨(R u71 Z733 71),Z5429,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6988,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2576,Z4086⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4918,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z954,Z5797,Z954,Z954⟩,⟨(R Z1971 u104 104),(R Z7484 u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u1 Z389 1),Z5143,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1109,Z6122,Z1109,Z1109⟩,⟨Z2200,(R Z7833 u104 104),Z2200,Z2200⟩,(R u126 Z3201 126)⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5322,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1384,(R Z6678 u104 104),Z1384,Z1384⟩,(R Z2396 u109 109),Z3521⟩,⟨⟨Z788,Z5479,Z788,Z788⟩,⟨(R u65 Z1703 65),(R Z7158 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2621,Z4191⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36048 ok36048)
