import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s39228 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116976278524854283) (lf 57349) (lf 57349)) (node (lf 990879889489035404) (lf 8043735265026314502172) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 105015844126878) (lf 9150666044325327929434) (lf 105015844126878) (lf 105015844126878)) (node (lf 7181459491) (lf 855785093397463048) (lf 7181459491) (lf 7181459491))) (node (node (lf 42334217707533) (lf 7114063883) (lf 42334217707533) (lf 42334217707533)) (node (lf 11476983971) (lf 8486484153190006341676) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 1130511268005314572) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584211023) (lf 7010528441314304147476) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403111059) (lf 1080990361923141643) (lf 10403111059) (lf 10403111059)) (node (lf 102266125508770) (lf 1116991671688314932) (lf 102266125508770) (lf 102266125508770)) (node (lf 1745107) (lf 1130507970812559392) (lf 1745107) (lf 1745107)) (node (lf 9445854497302812229816) (lf 972878685722574886) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 101715631349911) (lf 8412670144302153367576) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959857203) (lf 125351439925312) (lf 3959857203) (lf 3959857203)) (node (lf 52232909905995) (lf 138000521297968) (lf 52232909905995) (lf 52232909905995)) (lf 3178785))) (node (node (node (lf 1335431) (lf 1080949679992307723) (lf 1335431) (lf 1335431)) (node (lf 10671579287) (lf 8486529180390187106332) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 1080990361923174502) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260004) (lf 7231790286609372577804) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 918828892453707908) (lf 981901276059746388) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 99517413499043) (lf 837768491032854580) (lf 99517413499043) (lf 99517413499043)) (node (lf 42336164282380) (lf 138001058529300) (lf 42336164282380) (lf 42336164282380)) (node (lf 1974385) (lf 101165136936982) (lf 1974385) (lf 1974385))) (node (node (lf 46732801122309) (lf 8412417942723020161048) (lf 46732801122309) (lf 46732801122309)) (node (lf 130303739076749) (lf 8486457139288823463994) (lf 130303739076749) (lf 130303739076749)) (node (lf 48384216432660) (lf 1103489671851704356) (lf 48384216432660) (lf 48384216432660)) (node (lf 901214) (lf 1071950177185087530) (lf 901214) (lf 901214))) (node (node (lf 1269787) (lf 1026904285038542872) (lf 1269787) (lf 1269787)) (node (lf 29140413874196) (lf 9150566957436944203852) (lf 29140413874196) (lf 29140413874196)) (node (lf 9224362949183415074970) (lf 1103489673596534846) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3309867))) (node (node (node (lf 4630814725) (lf 1008905281637974068) (lf 4630814725) (lf 4630814725)) (node (lf 35736342700049) (lf 8486313016404165951532) (lf 35736342700049) (lf 35736342700049)) (node (lf 13758931139) (lf 1130496974085505032) (lf 13758931139) (lf 13758931139)) (node (lf 130857387704486) (lf 7453205258689818394636) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 1695903) (lf 1008926172358901850) (lf 1695903) (lf 1695903)) (node (lf 15503515811) (lf 8265060178308352278580) (lf 15503515811) (lf 15503515811)) (node (lf 7449731147) (lf 1130507970141470742) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 828752502127362080) (lf 2023669) (lf 2023669))) (node (node (lf 99516339626117) (lf 810731500105793560) (lf 99516339626117) (lf 99516339626117)) (node (lf 7449600047) (lf 1035930175990972474) (lf 7449600047) (lf 7449600047)) (node (lf 135254830153878) (lf 1130514568285077542) (lf 135254830153878) (lf 135254830153878)) (node (lf 3350935) (lf 130854232637510) (lf 3350935) (lf 3350935))) (node (node (lf 102815008776339) (lf 774704904928591900) (lf 102815008776339) (lf 102815008776339)) (node (lf 4161060886) (lf 981901274113589332) (lf 4161060886) (lf 4161060886)) (node (lf 6376087631) (lf 1130534361507938372) (lf 6376087631) (lf 6376087631)) (lf 3342663))) (node (node (node (lf 1368199) (lf 102261695397895) (lf 1368199) (lf 1368199)) (node (lf 1008894837821505680) (lf 1116987273641459756) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12027736546106338197510) (lf 1130534357481406472) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 60480320978986) (lf 8781505939988143390732) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1187977) (lf 123152416636935) (lf 1187977) (lf 1187977)) (node (lf 101166211170440) (lf 981883681927544884) (lf 101166211170440) (lf 101166211170440)) (node (lf 1974477) (lf 1130507970409906202) (lf 1974477) (lf 1974477)) (node (lf 2040053) (lf 828753601907441700) (lf 2040053) (lf 2040053))) (node (node (lf 1253401) (lf 918817891968090136) (lf 1253401) (lf 1253401)) (node (lf 62125695672337) (lf 1035944469373550656) (lf 62125695672337) (lf 62125695672337)) (node (lf 16711950553) (lf 134701583761450) (lf 16711950553) (lf 16711950553)) (lf 3260687)) (node (node (lf 15944663597068) (lf 8264979100320919928860) (lf 15944663597068) (lf 15944663597068)) (node (lf 105015911276699) (lf 1117009263874359380) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510280736) (lf 1130534363252768862) (lf 6510280736) (lf 6510280736)) (lf 3252619)))) (node (node (node (node (lf 548869) (lf 85770967187484) (lf 548869) (lf 548869)) (node (lf 4228128799) (lf 8855392004271011168284) (lf 4228128799) (lf 4228128799)) (node (lf 12819218590) (lf 9150612004428334268512) (lf 12819218590) (lf 12819218590)) (node (lf 15369789603) (lf 8781505937789120135176) (lf 15369789603) (lf 15369789603))) (node (node (lf 81000833945388945089052676) (lf 136348502523968) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15235113123) (lf 8412724198492798189612) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 1130525561656688652) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960495) (lf 828750302432985110) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161240211) (lf 131948912394251) (lf 14161240211) (lf 14161240211)) (node (lf 26941055131661) (lf 981886979388473402) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794259) (lf 1103503965234642976) (lf 1794259) (lf 1794259)) (node (lf 2056379) (lf 7969849215037097885734) (lf 2056379) (lf 2056379))) (node (node (lf 119309428007063) (lf 9150539907251877609496) (lf 119309428007063) (lf 119309428007063)) (node (lf 417827) (lf 1080990361923141696) (lf 417827) (lf 417827)) (node (lf 51683154083866) (lf 138001461477438) (lf 51683154083866) (lf 51683154083866)) (lf 3178789))) (node (node (node (lf 1597603) (lf 918828891043889196) (lf 1597603) (lf 1597603)) (node (lf 14966579351) (lf 1035913683316555804) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 1103458883646619656) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 8191020978444014092300) (lf 1892455) (lf 1892455))) (node (node (lf 385055) (lf 1008922871206674443) (lf 385055) (lf 385055)) (node (lf 11611185285) (lf 8855274923874838855732) (lf 11611185285) (lf 11611185285)) (node (lf 112713566560397) (lf 1130525562193559572) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584202800) (lf 999881586957139990) (lf 7584202800) (lf 7584202800))) (node (node (lf 86321931657363) (lf 9150287705672744402968) (lf 86321931657363) (lf 86321931657363)) (node (lf 1062944631225090188) (lf 8412697184591615311930) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406084) (lf 134701181108260) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249018097) (lf 7453340386469849055280) (lf 17249018097) (lf 17249018097))) (node (node (lf 50031738724379) (lf 9150620972045170425880) (lf 50031738724379) (lf 50031738724379)) (node (lf 101716973625493) (lf 8855446073854818779212) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853197) (lf 1130514569895690302) (lf 14832853197) (lf 14832853197)) (lf 3260721))) (node (node (node (lf 10000375941) (lf 1035926877187244043) (lf 10000375941) (lf 10000375941)) (node (lf 87046200935750735069642768) (lf 837764092986343468) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840311491) (lf 138001058430984) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 7453250294686092181516) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1140957193) (lf 1035947767908483083) (lf 1140957193) (lf 1140957193)) (node (lf 12416508069) (lf 8855355988668131672116) (lf 12416508069) (lf 12416508069)) (node (lf 1695947) (lf 1130525562327777302) (lf 1695947) (lf 1695947)) (node (lf 2007219) (lf 7010528447911373914144) (lf 2007219) (lf 2007219))) (node (node (lf 6641530511650192507012) (lf 8264952076524132401176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 1116994970223198266) (lf 16040468655) (lf 16040468655)) (node (lf 53332287332377) (lf 1103512761730449446) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260681) (lf 7969876249829001691198) (lf 3260681) (lf 3260681))) (node (node (lf 981871590655615122) (lf 7527082315773431414812) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622809) (lf 8486511196778003169364) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195727) (lf 16442523718) (lf 123710025195727) (lf 123710025195727)) (lf 3277145))) (node (node (node (lf 1188959098322862084) (lf 1116994970222805003) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 2617548835) (lf 8486421102795223040044) (lf 2617548835) (lf 2617548835)) (node (lf 1777861) (lf 1103466580496564236) (lf 1777861) (lf 1777861)) (node (lf 16175177933) (lf 8191264172823892541452) (lf 16175177933) (lf 16175177933))) (node (node (lf 1204243) (lf 1117015861950873696) (lf 1204243) (lf 1204243)) (node (lf 58826892337187) (lf 8486511179185817124916) (lf 58826892337187) (lf 58826892337187)) (node (lf 16174915729) (lf 1130522264061280282) (lf 16174915729) (lf 16174915729)) (node (lf 16712130791) (lf 972878685588357156) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619768329) (lf 1026904284635594776) (lf 18143619768329) (lf 18143619768329)) (node (lf 91882494649641645491191824) (lf 1008926169741606976) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16711884953) (lf 134702523875376) (lf 16711884953) (lf 16711884953)) (lf 3195157)) (node (node (lf 121506840682651) (lf 954848888547180572) (lf 121506840682651) (lf 121506840682651)) (node (lf 1126004372998078618) (lf 1008926170412744794) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17248821471) (lf 828743704423596040) (lf 17248821471) (lf 17248821471)) (lf 83571943931928)))) (node (node (node (node (lf 286739) (lf 981870486713761803) (lf 286739) (lf 286739)) (node (lf 6375596059) (lf 981870487788011548) (lf 6375596059) (lf 6375596059)) (node (lf 4362584112) (lf 1080987063388291168) (lf 4362584112) (lf 4362584112)) (node (lf 1876069) (lf 5682263784414951669772) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049477) (lf 1008918475777507404) (lf 95118293049477) (lf 95118293049477)) (node (lf 55528894275619) (lf 9150593961442522431532) (lf 55528894275619) (lf 55528894275619)) (node (lf 113263389532354) (lf 1130488178797658132) (lf 113263389532354) (lf 113263389532354)) (node (lf 132507192058063) (lf 747680006213517334) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 29139004465171) (lf 1117024658043895920) (lf 29139004465171) (lf 29139004465171)) (node (lf 26391299309580) (lf 102261695447098) (lf 26391299309580) (lf 26391299309580)) (node (lf 14698569875) (lf 1130534359092019232) (lf 14698569875) (lf 14698569875)) (node (lf 2105589) (lf 101166478835754) (lf 2105589) (lf 2105589))) (node (node (lf 101715631349897) (lf 8855419023669752184856) (lf 101715631349897) (lf 101715631349897)) (node (lf 12148170899) (lf 1117024657037197376) (lf 12148170899) (lf 12148170899)) (node (lf 121510733439179) (lf 134703731900490) (lf 121510733439179) (lf 121510733439179)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 94565113888779) (lf 1409359877) (lf 1409359877)) (node (lf 35736342749213) (lf 1116978477548781596) (lf 35736342749213) (lf 35736342749213)) (node (lf 1017928978064244931) (lf 1130485978969063432) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 61029808365607) (lf 6272586616372495335436) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1187975) (lf 1035944469373550603) (lf 1187975) (lf 1187975)) (node (lf 15369281669) (lf 981883680853590068) (lf 15369281669) (lf 15369281669)) (node (lf 13758931085) (lf 1130488178931875862) (lf 13758931085) (lf 13758931085)) (node (lf 16175194289) (lf 972859989864153110) (lf 16175194289) (lf 16175194289))) (node (node (lf 117108525670547) (lf 7822194189957278826520) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 8412724206189379584058) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834291348) (lf 1130500274633703462) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162371) (lf 882809992917844030) (lf 3162371) (lf 3162371))) (node (node (lf 85232590831888008332066826) (lf 6641602571436743295004) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1098977826827436180) (lf 9150611993433217990732) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101304989) (lf 134702925938750) (lf 15101304989) (lf 15101304989)) (lf 3195205))) (node (node (node (lf 13221666949) (lf 1116991671687872519) (lf 13221666949) (lf 13221666949)) (node (lf 123705863954589) (lf 918828887084367916) (lf 123705863954589) (lf 123705863954589)) (node (lf 13758931077) (lf 134699301781512) (lf 13758931077) (lf 13758931077)) (node (lf 13282196226605860044900) (lf 7453277316283856453644) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 3288473609) (lf 1117012562409111559) (lf 3288473609) (lf 3288473609)) (node (lf 12416508041) (lf 8412670159695316156468) (lf 12416508041) (lf 12416508041)) (node (lf 16040714443) (lf 1130491477735243802) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 972878685319921696) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957683957892) (lf 8855247886883911794712) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226791) (lf 1008918473160097856) (lf 12819226791) (lf 12819226791)) (node (lf 1549291054346960920) (lf 134702523826218) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3195149) (lf 8781623061066245931070) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 8412526031313100505116) (lf 1286173) (lf 1286173)) (node (lf 34638576115739) (lf 8486529211176512684116) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967070927) (lf 1130522267282505802) (lf 14967070927) (lf 14967070927)) (lf 3309923))) (node (node (node (lf 1122437) (lf 119852807749639) (lf 1122437) (lf 1122437)) (node (lf 3422871587) (lf 8265096202707324796972) (lf 3422871587) (lf 3422871587)) (node (lf 14497120392) (lf 1130493675819008012) (lf 14497120392) (lf 14497120392)) (node (lf 15906480301) (lf 828744804740546580) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812127763) (lf 125353386131556) (lf 1812127763) (lf 1812127763)) (node (lf 90068884532267570048622602) (lf 8486529193584326639668) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16175079569) (lf 1130534358689366042) (lf 16175079569) (lf 16175079569)) (node (lf 8121024600) (lf 972867685371658276) (lf 8121024600) (lf 8121024600))) (node (node (lf 48930482233365) (lf 1116976278525181976) (lf 48930482233365) (lf 48930482233365)) (node (lf 16174686383) (lf 1080983764853276736) (lf 16174686383) (lf 16174686383)) (node (lf 16711885013) (lf 1103489672657010736) (lf 16711885013) (lf 16711885013)) (lf 3211543)) (node (node (lf 88521223348365) (lf 1035913683047809052) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592315) (lf 1026940568922259546) (lf 4362592315) (lf 4362592315)) (node (lf 15101272225) (lf 828744803935240200) (lf 15101272225) (lf 15101272225)) (lf 1008889885857349643)))) (node (node (node (node (lf 1204357) (lf 1035913685262712860) (lf 1204357) (lf 1204357)) (node (lf 10805829787) (lf 8486511165991677591580) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 8855473108646722584676) (lf 1597507) (lf 1597507)) (node (lf 57181383442468) (lf 6272559594774731063308) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 774704907479523460) (lf 112157300195339) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 10773348923200854310916) (lf 9150620983040286703660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1679437) (lf 1130494775867523092) (lf 1679437) (lf 1679437)) (node (lf 1080995317645164718) (lf 792716002487304214) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 29138736029701) (lf 702645109048705048) (lf 29138736029701) (lf 29138736029701)) (node (lf 95119232770189) (lf 918836585679126586) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 1130500274499485732) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007261) (lf 7969849217236121141290) (lf 2007261) (lf 2007261))) (node (node (lf 7969822190145161576596) (lf 1008889886529028120) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1482805) (lf 8486457149184428113996) (lf 1482805) (lf 1482805)) (node (lf 120410684874907) (lf 138003608961118) (lf 120410684874907) (lf 120410684874907)) (lf 3326247))) (node (node (node (lf 2483134469) (lf 98965106720820) (lf 2483134469) (lf 2483134469)) (node (lf 53328528777241) (lf 7822230229749414133804) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734412128261) (lf 1103472077786349576) (lf 46734412128261) (lf 46734412128261)) (node (lf 131407143526567) (lf 8191048000041778364428) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302663) (lf 1080980466318344203) (lf 1302663) (lf 1302663)) (node (lf 125906229436549) (lf 98963160563764) (lf 125906229436549) (lf 125906229436549)) (node (lf 8707854107422429315212) (lf 1130496975025029142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 7453250302382673575962) (lf 811091) (lf 811091))) (node (node (lf 117108525703317) (lf 774702705905336344) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 9150593969139103825978) (lf 4228243499) (lf 4228243499)) (node (lf 135254830153938) (lf 1130507971215212582) (lf 135254830153938) (lf 135254830153938)) (node (lf 3252619) (lf 104465953521726) (lf 3252619) (lf 3252619))) (node (node (lf 120407194837147) (lf 7822194192156302082076) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228177943) (lf 9150666036628746534988) (lf 4228177943) (lf 4228177943)) (node (lf 1826911) (lf 134703328313412) (lf 1826911) (lf 1826911)) (lf 3211591))) (node (node (node (lf 319495) (lf 981886982408585274) (lf 319495) (lf 319495)) (node (lf 123705863938193) (lf 1026915279751872556) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311429) (lf 1103503963624030216) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076801099) (lf 7231979437793722482700) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 11879456909) (lf 1026943869403299936) (lf 11879456909) (lf 11879456909)) (node (lf 12416589961) (lf 9150539922645040398388) (lf 12416589961) (lf 12416589961)) (node (lf 1843407) (lf 1103478676064174106) (lf 1843407) (lf 1843407)) (node (lf 1859795) (lf 855771897110446112) (lf 1859795) (lf 1859795))) (node (node (lf 10268893331) (lf 8264979098121896673304) (lf 10268893331) (lf 10268893331)) (node (lf 1450033) (lf 1117004865827602496) (lf 1450033) (lf 1450033)) (node (lf 1777877) (lf 134701583482922) (lf 1777877) (lf 1777877)) (node (lf 3326221) (lf 1071967769371164742) (lf 3326221) (lf 3326221))) (node (node (lf 18143888187405) (lf 9150395794262824747036) (lf 18143888187405) (lf 18143888187405)) (node (lf 34088820293658) (lf 1035944469642133588) (lf 34088820293658) (lf 34088820293658)) (node (lf 53332690018337) (lf 1130534361910591562) (lf 53332690018337) (lf 53332690018337)) (lf 3309929))) (node (node (node (lf 221195) (lf 125351036977163) (lf 221195) (lf 221195)) (node (lf 11208532131) (lf 8855392013067104190508) (lf 11208532131) (lf 11208532131)) (node (lf 58829040083011) (lf 1130500272888872972) (lf 58829040083011) (lf 58829040083011)) (node (lf 7584211051) (lf 7010483405318030360596) (lf 7584211051) (lf 7584211051))) (node (node (lf 10134659219) (lf 1117018060974129252) (lf 10134659219) (lf 10134659219)) (node (lf 102816082649251) (lf 1035926877456089140) (lf 102816082649251) (lf 102816082649251)) (node (lf 5704933443) (lf 1103478676466827296) (lf 5704933443) (lf 5704933443)) (node (lf 141303956299961) (lf 855785095410728998) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 84122774184073) (lf 8855355973274968883224) (lf 84122774184073) (lf 84122774184073)) (node (lf 16174686353) (lf 123152416636992) (lf 16174686353) (lf 16174686353)) (node (lf 15101272217) (lf 1103500667773452336) (lf 15101272217) (lf 15101272217)) (lf 3162395)) (node (node (lf 720662262378037388) (lf 8486421093999130017820) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4228341807) (lf 8855473103149164445786) (lf 4228341807) (lf 4228341807)) (node (lf 6913040483) (lf 7010483398720960593928) (lf 6913040483) (lf 6913040483)) (lf 1035911484024225803))))) (node (node (node (node (node (lf 90117) (lf 774704900767711243) (lf 90117) (lf 90117)) (node (lf 1302559) (lf 8412670146501176623132) (lf 1302559) (lf 1302559)) (node (lf 12819316910) (lf 8486529217773582450784) (lf 12819316910) (lf 12819316910)) (node (lf 106993846205060452603936802) (lf 972878683709308936) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 42333143932933) (lf 131948912050183) (lf 42333143932933) (lf 42333143932933)) (node (lf 12013854883) (lf 981879283881033772) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 134699570216972) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584210991) (lf 855785094202769428) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013723795) (lf 1117019160485757030) (lf 12013723795) (lf 12013723795)) (node (lf 102266259726498) (lf 9150666023434607001652) (lf 102266259726498) (lf 102266259726498)) (node (lf 14698586323) (lf 1130511269347491872) (lf 14698586323) (lf 14698586323)) (node (lf 1121531563521802424) (lf 999900283486847014) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 119307817394327) (lf 8486457120597125791768) (lf 119307817394327) (lf 119307817394327)) (node (lf 3557187619) (lf 1080989262411497536) (lf 3557187619) (lf 3557187619)) (node (lf 52232909840411) (lf 1103512762401538096) (lf 52232909840411) (lf 52232909840411)) (lf 3211553))) (node (node (node (lf 1597575) (lf 1116978477548142603) (lf 1597575) (lf 1597575)) (node (lf 12819095707) (lf 1026906484061798428) (lf 12819095707) (lf 12819095707)) (node (lf 5570650179) (lf 1117019159479009382) (lf 5570650179) (lf 5570650179)) (node (lf 1099004218327990436) (lf 666609715362562060) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 253969) (lf 981901273039798283) (lf 253969) (lf 253969)) (node (lf 125905692565667) (lf 8264979113515059462196) (lf 125905692565667) (lf 125905692565667)) (node (lf 5167939596) (lf 1130507970007253012) (lf 5167939596) (lf 5167939596)) (node (lf 62129856913457) (lf 7969849206241004863510) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 83417800140907063963435012) (lf 8486204919017992585240) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 792728653582860428) (lf 954865382698156090) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 117112149942421) (lf 137999715713060) (lf 117112149942421) (lf 117112149942421)) (node (lf 901182) (lf 8781559999676346351658) (lf 901182) (lf 901182))) (node (node (lf 50029859676187) (lf 8855464059666025971736) (lf 50029859676187) (lf 50029859676187)) (node (lf 3557064724) (lf 8412724216084984234060) (lf 3557064724) (lf 3557064724)) (node (lf 9224371956382669815962) (lf 1130511271360757822) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178801))) (node (node (node (lf 9463472261) (lf 1026919680147488820) (lf 9463472261) (lf 9463472261)) (node (lf 53330676293657) (lf 810742498040643628) (lf 53330676293657) (lf 53330676293657)) (node (lf 14295802051) (lf 1103478674856214536) (lf 14295802051) (lf 14295802051)) (node (lf 135255434215590) (lf 7010501415318493364236) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 1695919) (lf 1008926169741606923) (lf 1695919) (lf 1695919)) (node (lf 15503581351) (lf 8412634130898297126964) (lf 15503581351) (lf 15503581351)) (node (lf 6375989319) (lf 1130511268676403222) (lf 6375989319) (lf 6375989319)) (node (lf 2056437) (lf 7010501426313609642016) (lf 2056437) (lf 2056437))) (node (node (lf 117108525670533) (lf 7527082313574408159256) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879702699) (lf 8855473085556978401338) (lf 11879702699) (lf 11879702699)) (node (lf 135254830104726) (lf 1130525563401519142) (lf 135254830104726) (lf 135254830104726)) (node (lf 3178761) (lf 972888582535184458) (lf 3178761) (lf 3178761))) (node (node (lf 120409073901723) (lf 8855211860285916020764) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622745) (lf 8855419056655101018196) (lf 12416622745) (lf 12416622745)) (node (lf 6376087583) (lf 138002265882694) (lf 6376087583) (lf 6376087583)) (lf 3195211))) (node (node (node (lf 1122313) (lf 102261695397899) (lf 1122313) (lf 1122313)) (node (lf 1008894837821472912) (lf 7822338316140471222316) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1468229558381068294) (lf 1103463281961631756) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 60480320782378) (lf 909804095509413900) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 11879587985) (lf 123154362876000) (lf 11879587985) (lf 11879587985)) (node (lf 101166882275464) (lf 8855419039062914973748) (lf 101166882275464) (lf 101166882275464)) (node (lf 1679505) (lf 1130511268944838682) (lf 1679505) (lf 1679505)) (node (lf 2007269) (lf 7010555471708161441828) (lf 2007269) (lf 2007269))) (node (node (lf 18143619768341) (lf 954846689523925016) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446929) (lf 116555346772032) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101272217) (lf 138000118644778) (lf 15101272217) (lf 15101272217)) (lf 3293455)) (node (node (lf 17594132365324) (lf 8412553052910864777244) (lf 17594132365324) (lf 17594132365324)) (node (lf 105015911211163) (lf 9150666041026793046100) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321437) (lf 134706147213416) (lf 15101321437) (lf 15101321437)) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 85766202163211) (lf 155659) (lf 155659)) (node (lf 6375612447) (lf 9150539909450900865052) (lf 6375612447) (lf 6375612447)) (node (lf 105015844126878) (lf 1035951066711900256) (lf 105015844126878) (lf 105015844126878)) (node (lf 15504007363) (lf 972852292208869384) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017446539126980612) (lf 136347495432203) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8338730055520019054755) (lf 8486511174787770613804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 134699570495500) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449927759) (lf 7010483406417541988374) (lf 7449927759) (lf 7449927759))) (node (node (lf 7748434236364146507923) (lf 136347495776263) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 24741897609229) (lf 1008908577555349562) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728707) (lf 1130525562998865952) (lf 1728707) (lf 1728707)) (node (lf 2105595) (lf 8781505954281794551846) (lf 2105595) (lf 2105595))) (node (node (lf 88520954912905) (lf 8265123213309972791320) (lf 88520954912905) (lf 88520954912905)) (node (lf 417811) (lf 1117019159478976576) (lf 417811) (lf 417811)) (node (lf 51683154018330) (lf 134703329247300) (lf 51683154018330) (lf 51683154018330)) (lf 3195173))) (node (node (node (lf 873787397950718084) (lf 1008900880973791239) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 14966841503) (lf 8855473069064303984668) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 1130480481410842632) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616135) (lf 666609717644263436) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647199) (lf 1026937272333533268) (lf 647199) (lf 647199)) (node (lf 15369347237) (lf 9150422829054728552500) (lf 15369347237) (lf 15369347237)) (node (lf 121509793849485) (lf 134700107366420) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584153648) (lf 82470351978518) (lf 7584153648) (lf 7584153648))) (node (node (lf 99516071190675) (lf 6641602569237720039448) (lf 99516071190675) (lf 99516071190675)) (node (lf 1062946280693858444) (lf 8486484160886587736122) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834406036) (lf 1103512761596231716) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17249018081) (lf 972874282441424944) (lf 17249018081) (lf 17249018081))) (node (node (lf 50031738740763) (lf 1080947480969691160) (lf 50031738740763) (lf 50031738740763)) (node (lf 1098979476296319140) (lf 9150593979034708475980) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853149) (lf 1130522266477199422) (lf 14832853149) (lf 14832853149)) (lf 3309873))) (node (node (node (lf 11074117765) (lf 98965107064884) (lf 11074117765) (lf 11074117765)) (node (lf 87046201075363972919820304) (lf 8043618180232095678508) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377182403) (lf 1103486371437723656) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755045) (lf 8191120057635816423436) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214731789) (lf 119853881704459) (lf 2214731789) (lf 2214731789)) (node (lf 11208532105) (lf 9150503893848021368884) (lf 11208532105) (lf 11208532105)) (node (lf 1827023) (lf 134700241584150) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 855785095008075808) (lf 2056439) (lf 2056439))) (node (node (lf 7822122132367603810436) (lf 8412526029114077249560) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 9150666026733141884986) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865689) (lf 1130534359494672422) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293449) (lf 8781532989073698357310) (lf 3293449) (lf 3293449))) (node (node (lf 981886983952629915) (lf 7822230220953321111580) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 136351858458776) (lf 1008922871877861460) (lf 136351858458776) (lf 136351858458776)) (node (lf 123710025195679) (lf 16845176902) (lf 123710025195679) (lf 123710025195679)) (lf 3211615))) (node (node (node (lf 1188963496369373188) (lf 112155286831115) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 2885984291) (lf 8855355984270085161004) (lf 2885984291) (lf 2885984291)) (node (lf 1613961) (lf 1130488178260787212) (lf 1613961) (lf 1613961)) (node (lf 16175177901) (lf 909804097522712588) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 1117015860944044043) (lf 1543675923) (lf 1543675923)) (node (lf 58827831877675) (lf 1008905279691817012) (lf 58827831877675) (lf 58827831877675)) (node (lf 1974497) (lf 1130525562596212762) (lf 1974497) (lf 1974497)) (node (lf 2040055) (lf 7231979450987862016036) (lf 2040055) (lf 2040055))) (node (node (lf 48930482233367) (lf 1035911484024553496) (lf 48930482233367) (lf 48930482233367)) (node (lf 11216124835161333678096) (lf 1026940568519524416) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101272277) (lf 138001058758704) (lf 15101272277) (lf 15101272277)) (lf 3227925)) (node (node (lf 86322065875085) (lf 981870486714056732) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004372998013082) (lf 8855446081551400173658) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101321377) (lf 7010429355525432049672) (lf 15101321377) (lf 15101321377)) (lf 83567178874891)))) (node (node (node (node (lf 548883) (lf 1008892087498440732) (lf 548883) (lf 548883)) (node (lf 4228112407) (lf 8855419025868775440412) (lf 4228112407) (lf 4228112407)) (node (lf 4362584096) (lf 1117015860944126048) (lf 4362584096) (lf 4362584096)) (node (lf 57731139264549) (lf 5903624713299868942348) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 112710479093893) (lf 1008918473160097803) (lf 112710479093893) (lf 112710479093893)) (node (lf 29140078338053) (lf 8855464070661142249516) (lf 29140078338053) (lf 29140078338053)) (node (lf 119860593524939) (lf 1130491477332590612) (lf 119860593524939) (lf 119860593524939)) (node (lf 132507192058031) (lf 7969741119849947774998) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801122323) (lf 1117024657037197323) (lf 46732801122323) (lf 46732801122323)) (node (lf 24741830492172) (lf 1080966172667019322) (lf 24741830492172) (lf 24741830492172)) (node (lf 1744981) (lf 1103473179177041956) (lf 1744981) (lf 1744981)) (node (lf 2105581) (lf 7231979454286396899370) (lf 2105581) (lf 2105581))) (node (node (lf 119309428072601) (lf 9150566928849641881624) (lf 119309428072601) (lf 119309428072601)) (node (lf 12550824099) (lf 8043735291414593568844) (lf 12550824099) (lf 12550824099)) (node (lf 121510733373595) (lf 138002266783818) (lf 121510733373595) (lf 121510733373595)) (lf 3227943))) (node (node (node (lf 2483101701) (lf 1116987273641295879) (lf 2483101701) (lf 2483101701)) (node (lf 35736342749209) (lf 9150666010240467468316) (lf 35736342749209) (lf 35736342749209)) (node (lf 1613893) (lf 1130488177992351752) (lf 1613893) (lf 1613893)) (node (lf 56631493189671) (lf 828747003226963980) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302673) (lf 116557293109332) (lf 1302673) (lf 1302673)) (node (lf 99517413499013) (lf 1008905279020466228) (lf 99517413499013) (lf 99517413499013)) (node (lf 14832738445) (lf 1130491477466808342) (lf 14832738445) (lf 14832738445)) (node (lf 16175177905) (lf 828750302701420570) (lf 16175177905) (lf 16175177905))) (node (node (lf 117110136283283) (lf 8043555118842196099096) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 8486511182484352008250) (lf 4228259887) (lf 4228259887)) (node (lf 14564352151) (lf 134702523793446) (lf 14564352151) (lf 14564352151)) (node (lf 3187075) (lf 104465953243198) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897477251082) (lf 6862963500321660567580) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1098979476296204436) (lf 8855473095452583051340) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832804045) (lf 138001460822078) (lf 14832804045) (lf 14832804045)) (lf 3227973))) (node (node (node (lf 13221798021) (lf 1116991672695062580) (lf 13221798021) (lf 13221798021)) (node (lf 123705863954585) (lf 954857684640202796) (lf 123705863954585) (lf 123705863954585)) (node (lf 15369674949) (lf 137997836664840) (lf 15369674949) (lf 15369674949)) (node (lf 1621357445551800420) (lf 855785093665898508) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 3288604689) (lf 1117012563415990362) (lf 3288604689) (lf 3288604689)) (node (lf 12416589989) (lf 8486457135990288580660) (lf 12416589989) (lf 12416589989)) (node (lf 16040845519) (lf 1130493676758532122) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 101165808025632) (lf 2056419) (lf 2056419))) (node (node (lf 7822230220957885309060) (lf 9150395792063801491480) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452263) (lf 1026932871938015296) (lf 16040452263) (lf 16040452263)) (node (lf 1549304248486494232) (lf 138001058709546) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 3244301) (lf 1071961172301643838) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 8486313007608072929308) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 1026937270387376212) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070879) (lf 1130525565817438282) (lf 14967070879) (lf 14967070879)) (lf 3178857))) (node (node (node (lf 1187977) (lf 119852807749643) (lf 1187977) (lf 1187977)) (node (lf 6644097059) (lf 8412670155297269645356) (lf 6644097059) (lf 6644097059)) (node (lf 1663051) (lf 1130494775330652172) (lf 1663051) (lf 1663051)) (node (lf 1080994217999302828) (lf 828747003763834900) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 5570224147) (lf 125351439925259) (lf 5570224147) (lf 5570224147)) (node (lf 90068884532267569981440010) (lf 1026919678201331764) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1080987069697327248) (lf 1130493677161185312) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 991336) (lf 1071946878650204196) (lf 991336) (lf 991336))) (node (node (lf 48929945329673) (lf 7822338305145354944536) (lf 48929945329673) (lf 48929945329673)) (node (lf 11879686289) (lf 1117012562409111616) (lf 11879686289) (lf 11879686289)) (node (lf 14564368537) (lf 134701986136112) (lf 14564368537) (lf 14564368537)) (lf 3227927)) (node (node (lf 121506840682645) (lf 85769021030428) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362592315) (lf 8855464095949909688410) (lf 4362592315) (lf 4362592315)) (node (lf 17248821409) (lf 7010438362724686807048) (lf 17248821409) (lf 17248821409)) (lf 1026904286984699928)))) (node (node (node (node (lf 1335429) (lf 1035913683047514123) (lf 1335429) (lf 1335429)) (node (lf 10805829783) (lf 1008892085552283676) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 9150621013826612281444) (lf 4765294659) (lf 4765294659)) (node (lf 55531914428452) (lf 6493920523659648335884) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 918820095555379332) (lf 1080976068271767563) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11611185315) (lf 1080958476085968940) (lf 11611185315) (lf 11611185315)) (node (lf 42336231399437) (lf 1130496974890811412) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957436039342) (lf 7969786155846221561878) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 46732801155093) (lf 7526974227183351070744) (lf 46732801155093) (lf 46732801155093)) (node (lf 130303739125901) (lf 9150503897146556252218) (lf 130303739125901) (lf 130303739125901)) (node (lf 48384216547396) (lf 134702523777060) (lf 48384216547396) (lf 48384216547396)) (node (lf 1941725) (lf 8191210146121038413866) (lf 1941725) (lf 1941725))) (node (node (lf 7969822186296669536392) (lf 8855446045267516456984) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 29140480991253) (lf 954875278302806092) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675210) (lf 16443179112) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162411))) (node (node (node (lf 4630618117) (lf 98960341893131) (lf 4630618117) (lf 4630618117)) (node (lf 35736342732817) (lf 8043591158634331406380) (lf 35736342732817) (lf 35736342732817)) (node (lf 11953868503918561476612) (lf 1130493675550572552) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 135805726941351) (lf 8781343810401557757964) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433735) (lf 1117009263874179079) (lf 1433735) (lf 1433735)) (node (lf 8412526040113556504708) (lf 1080962874132135988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695823) (lf 1130500273559961622) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 855785094605422618) (lf 811059) (lf 811059))) (node (node (lf 99516071190661) (lf 8855211858086892765208) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449468971) (lf 1026922976736215098) (lf 7449468971) (lf 7449468971)) (node (lf 122060287918230) (lf 1130511269750145062) (lf 122060287918230) (lf 122060287918230)) (node (lf 3260675) (lf 1071961177267748926) (lf 3260675) (lf 3260675))) (node (node (lf 102814874558611) (lf 8264916049926136627228) (lf 102814874558611) (lf 102814874558611)) (node (lf 4161159206) (lf 8265123246295321624660) (lf 4161159206) (lf 4161159206)) (node (lf 6510338139) (lf 1103503967650562116) (lf 6510338139) (lf 6510338139)) (lf 3227975))) (node (node (node (lf 581639) (lf 981886979388424203) (lf 581639) (lf 581639)) (node (lf 725166411895472272) (lf 1035922479140831276) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 125908377182341) (lf 1130525561388253192) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076604459) (lf 855760899712466956) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187981) (lf 1026943867054456843) (lf 1187981) (lf 1187981)) (node (lf 828759099600830600) (lf 8265123228703135580212) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1974479) (lf 1130500273828397082) (lf 1974479) (lf 1974479)) (node (lf 1859763) (lf 972865486348402720) (lf 1859763) (lf 1859763))) (node (node (lf 10671562903) (lf 837753100688637976) (lf 10671562903) (lf 10671562903)) (node (lf 35737416622125) (lf 981901273039798336) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711885013) (lf 138000118366250) (lf 16711885013) (lf 16711885013)) (node (lf 3162383) (lf 1071975465952673862) (lf 3162383) (lf 3162383))) (node (node (lf 144131132739452940) (lf 837755296893321244) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 34088820228122) (lf 8855473099850629562452) (lf 34088820228122) (lf 34088820228122)) (node (lf 6510329944) (lf 134704670769240) (lf 6510329944) (lf 6510329944)) (lf 3342697))) (node (node (node (lf 352267) (lf 126452897726528) (lf 352267) (lf 352267)) (node (lf 11476967587) (lf 9150539918246993887276) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 134702523580428) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929871) (lf 7969714097152671875092) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10403094675) (lf 1117018059967332363) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 8855473082258443518004) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5704933395) (lf 1130500274231050272) (lf 5704933395) (lf 5704933395)) (node (lf 141303956054201) (lf 882806693175001126) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 101715094462613) (lf 9150503878454858579992) (lf 101715094462613) (lf 101715094462613)) (node (lf 1080961229026328720) (lf 1080987063388209216) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136904298930329) (lf 1103503966308384816) (lf 136904298930329) (lf 136904298930329)) (lf 3195163)) (node (node (lf 990879889489084564) (lf 918820093004709916) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 516155) (lf 9150621008329054142554) (lf 516155) (lf 516155)) (node (lf 7181475939) (lf 828753600028393480) (lf 7181475939) (lf 7181475939)) (lf 83571944275992))))) (node (node (node (node (node (lf 155653) (lf 810733698323546123) (lf 155653) (lf 155653)) (node (lf 2214846491) (lf 8486457122796149047324) (lf 2214846491) (lf 2214846491)) (node (lf 12819316894) (lf 1026943867457142880) (lf 12819316894) (lf 12819316894)) (node (lf 15504023779) (lf 101164197412872) (lf 15504023779) (lf 15504023779))) (node (node (lf 42334217805837) (lf 131950455947328) (lf 42334217805837) (lf 42334217805837)) (node (lf 15235080355) (lf 8855419034664868462636) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 137998105100300) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960551) (lf 1071957876316946452) (lf 7449960551) (lf 7449960551))) (node (node (lf 14161207443) (lf 1117019159478976523) (lf 14161207443) (lf 14161207443)) (node (lf 1417261) (lf 918836583665762362) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 137999447277600) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410180837560) (lf 101166210678822) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 101715094462601) (lf 954846691000483864) (lf 101715094462601) (lf 101715094462601)) (node (lf 3557187603) (lf 1117018059967332416) (lf 3557187603) (lf 3557187603)) (node (lf 50033349713947) (lf 1130534360165761072) (lf 50033349713947) (lf 50033349713947)) (lf 3244321))) (node (node (node (lf 1335443) (lf 810742494416699403) (lf 1335443) (lf 1335443)) (node (lf 14966579355) (lf 8855464061865049227292) (lf 14966579355) (lf 14966579355)) (node (lf 6644392003) (lf 9150666050922397696102) (lf 6644392003) (lf 6644392003)) (node (lf 9003074083391570215076) (lf 7453151215494289850380) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 385041) (lf 1008922871206674439) (lf 385041) (lf 385041)) (node (lf 125906229436579) (lf 8412553066105004310580) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758980293) (lf 134700107087892) (lf 13758980293) (lf 13758980293)) (node (lf 7584202856) (lf 909809593067552790) (lf 7584202856) (lf 7584202856))) (node (node (lf 83418980732527781374738436) (lf 702645111867277336) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1062946280693907620) (lf 8855392020763685584954) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307415701) (lf 1130514568150859812) (lf 119311307415701) (lf 119311307415701)) (node (lf 770110) (lf 855785096081817648) (lf 770110) (lf 770110))) (node (node (lf 32437539397651) (lf 9150611964845915668504) (lf 32437539397651) (lf 32437539397651)) (node (lf 101716973740197) (lf 8486511192379956658252) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101305051) (lf 134702925660222) (lf 15101305051) (lf 15101305051)) (lf 3211569))) (node (node (node (lf 10000343173) (lf 1026919677798285323) (lf 10000343173) (lf 10000343173)) (node (lf 53330676293649) (lf 8855247897879028072492) (lf 53330676293649) (lf 53330676293649)) (node (lf 15369543875) (lf 1130500272620437512) (lf 15369543875) (lf 15369543875)) (node (lf 135255904018598) (lf 828753600296828940) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 927837191354318982) (lf 1026940568519524363) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1035923583015338118) (lf 8486421107193269551156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731143) (lf 137998776188950) (lf 7449731143) (lf 7449731143)) (node (lf 2007267) (lf 828753601639006240) (lf 2007267) (lf 2007267))) (node (node (lf 117110136348821) (lf 7822230218754297856024) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 9150620990736868098106) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 134701315325990) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 1071967774337515594) (lf 3211529) (lf 3211529))) (node (node (lf 120409073868947) (lf 9150359765465805717532) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622837) (lf 9150566961834990714964) (lf 16711622837) (lf 16711622837)) (node (lf 12913153249393756454942) (lf 138003205521478) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178841))) (node (node (node (lf 9739988966106397196292) (lf 1080966172666970123) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1008894837687255184) (lf 8265060173910305767468) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1468229558850871302) (lf 1130484879725854732) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 58830449360938) (lf 972854491232124940) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1319057) (lf 123152416636939) (lf 1319057) (lf 1319057)) (node (lf 101166882259080) (lf 9150566944242804670516) (lf 101166882259080) (lf 101166882259080)) (node (lf 16175079629) (lf 137999044624410) (lf 16175079629) (lf 16175079629)) (node (lf 2007253) (lf 855785095276511268) (lf 2007253) (lf 2007253))) (node (node (lf 13745439023113) (lf 981868287690801176) (lf 13745439023113) (lf 13745439023113)) (node (lf 11215908654132681342992) (lf 1080980466318344256) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 2040025) (lf 1103512761998884906) (lf 2040025) (lf 2040025)) (lf 3326223)) (node (node (lf 88521223397525) (lf 837755299711893532) (lf 88521223397525) (lf 88521223397525)) (node (lf 102816351084699) (lf 8412724223781565628506) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321433) (lf 138004682096744) (lf 15101321433) (lf 15101321433)) (lf 3219847)))) (node (node (node (node (lf 286731) (lf 918820090991050763) (lf 286731) (lf 286731)) (node (lf 2080595991) (lf 8412697168098940895260) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 8855473106447699329120) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 8781623031379431981064) (lf 15504007331) (lf 15504007331))) (node (node (lf 95118293082253) (lf 954875280248963148) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351717) (lf 1008900881645305900) (lf 1351717) (lf 1351717)) (node (lf 120410416439491) (lf 1130534357749841932) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449927727) (lf 738672806958759958) (lf 7449927727) (lf 7449927727))) (node (node (lf 1220629) (lf 136348502524010) (lf 1220629) (lf 1220629)) (node (lf 26941055082509) (lf 1026922976333267002) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728659) (lf 134700912672800) (lf 1728659) (lf 1728659)) (node (lf 2056429) (lf 8781559997477323096102) (lf 2056429) (lf 2056429))) (node (node (lf 101715631349909) (lf 8412697165899917639704) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550840499) (lf 131948912394304) (lf 12550840499) (lf 12550840499)) (node (lf 50033282596890) (lf 16443179078) (lf 50033282596890) (lf 50033282596890)) (lf 3227941))) (node (node (node (lf 1089541) (lf 1008900883591462956) (lf 1089541) (lf 1089541)) (node (lf 8191210140627843104918) (lf 9150620974244193681436) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161633475) (lf 1103463281693196296) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 8781316788803793485836) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647215) (lf 1026937269984591883) (lf 647215) (lf 647215)) (node (lf 12148056197) (lf 918833285130879028) (lf 12148056197) (lf 12148056197)) (node (lf 14832738501) (lf 137998642249748) (lf 14832738501) (lf 14832738501)) (node (lf 16175194349) (lf 1071939182068809750) (lf 16175194349) (lf 16175194349))) (node (node (lf 117108257235091) (lf 774702703086764056) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 981886980462428218) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 1130534359360454692) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248952545) (lf 1071953475719970864) (lf 17248952545) (lf 17248952545))) (node (node (lf 50031738707987) (lf 1116976278525526040) (lf 50031738707987) (lf 50031738707987)) (node (lf 1098979476296319124) (lf 8486529206778466173004) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101305045) (lf 1103503967247908926) (lf 15101305045) (lf 15101305045)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 98963160465419) (lf 13221601413) (lf 13221601413)) (node (lf 87046201075363972919787536) (lf 837764095804915756) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14295867589) (lf 1130507969201946632) (lf 14295867589) (lf 14295867589)) (node (lf 66528037642343) (lf 8781415867995595816972) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288473613) (lf 1080983766396960858) (lf 3288473613) (lf 3288473613)) (node (lf 12416589991) (lf 8043735278220454035508) (lf 12416589991) (lf 12416589991)) (node (lf 1958095) (lf 1130534358420930582) (lf 1958095) (lf 1958095)) (node (lf 2023651) (lf 882806692772347936) (lf 2023651) (lf 2023651))) (node (node (lf 7822230220957885309074) (lf 8486313005409049673752) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819226795) (lf 954875276826345536) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769369) (lf 1103478677137915946) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326217) (lf 909831583300108350) (lf 3326217) (lf 3326217))) (node (node (lf 981886983818403986) (lf 8043591149838238384156) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1531963) (lf 8855446078252865290324) (lf 1531963) (lf 1531963)) (node (lf 15101321423) (lf 134706147213382) (lf 15101321423) (lf 15101321423)) (lf 3318163))) (node (node (node (lf 1188963496839159814) (lf 116557292929088) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 6644080675) (lf 9150503889449974857772) (lf 6644080675) (lf 6644080675)) (node (lf 14564237449) (lf 1103469879031496716) (lf 14564237449) (lf 14564237449)) (node (lf 15906676941) (lf 8781559983183671934988) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 1035953267681312868) (lf 1812111379) (lf 1812111379)) (node (lf 90067113590792198824411146) (lf 8855446060660679245876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1843345) (lf 134700510019610) (lf 1843345) (lf 1843345)) (node (lf 2023655) (lf 7969849213937586257956) (lf 2023655) (lf 2023655))) (node (node (lf 48929945346057) (lf 83569997774872) (lf 48929945346057) (lf 48929945346057)) (node (lf 11879702701) (lf 1035947767908483136) (lf 11879702701) (lf 11879702701)) (node (lf 136904298930389) (lf 1103486374122078256) (lf 136904298930389) (lf 136904298930389)) (lf 3326229)) (node (node (lf 121506572230805) (lf 1008892084880932892) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126002723126591642) (lf 9150593986731289870426) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 141302345490593) (lf 6124994647185017716744) (lf 141302345490593) (lf 141302345490593)) (lf 954846692946640920)))) (node (node (node (node (lf 548899) (lf 1008892084880637963) (lf 548899) (lf 548899)) (node (lf 6375596055) (lf 9150566931048665137180) (lf 6375596055) (lf 6375596055)) (node (lf 35738289045536) (lf 9150666047623862812768) (lf 35738289045536) (lf 35738289045536)) (node (lf 57731139018789) (lf 6051198665889813790732) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112711552835717) (lf 1026932871938015243) (lf 112711552835717) (lf 112711552835717)) (node (lf 55528894341157) (lf 9150611975841031946284) (lf 55528894341157) (lf 55528894341157)) (node (lf 119860459299010) (lf 1130493676355878932) (lf 119860459299010) (lf 119860459299010)) (node (lf 131957436235982) (lf 7010528442413815775254) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 29139004497941) (lf 6346382606463792283672) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390292645) (lf 1116994970222854202) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972369429) (lf 1130494776941264932) (lf 48933972369429) (lf 48933972369429)) (node (lf 2105565) (lf 855777392386883626) (lf 2105565) (lf 2105565))) (node (node (lf 6789122479188201341064) (lf 8412724187497681911832) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824083) (lf 8265096220299510841420) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 134704671424600) (lf 122610245066907) (lf 122610245066907)) (lf 3260711))) (node (node (node (lf 4630585349) (lf 1116987274648551468) (lf 4630585349) (lf 4630585349)) (node (lf 53330676293663) (lf 810742495222071340) (lf 53330676293663) (lf 53330676293663)) (node (lf 46734412128323) (lf 1103469878763061256) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029808136231) (lf 7010456379322219577356) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 116555346771979) (lf 1433745) (lf 1433745)) (node (lf 125906229502117) (lf 1026919677798383668) (lf 125906229502117) (lf 125906229502117)) (node (lf 15906480269) (lf 1130493676490096662) (lf 15906480269) (lf 15906480269)) (node (lf 17248952497) (lf 7010483408616565243930) (lf 17248952497) (lf 17248952497))) (node (node (lf 86321931657349) (lf 8264916047727113371672) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449485359) (lf 1008908578226700346) (lf 7449485359) (lf 7449485359)) (node (lf 14967054487) (lf 138001058676774) (lf 14967054487) (lf 14967054487)) (node (lf 3195139) (lf 909831590682116158) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897410068490) (lf 774704902110019612) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228276263) (lf 9150621000632472748108) (lf 4228276263) (lf 4228276263)) (node (lf 14832803997) (lf 1103512763341062206) (lf 14832803997) (lf 14832803997)) (lf 3342661))) (node (node (node (lf 73735) (lf 1116991671687872523) (lf 73735) (lf 73735)) (node (lf 88521223381137) (lf 981879282807078956) (lf 88521223381137) (lf 88521223381137)) (node (lf 14295801989) (lf 1130514566271811592) (lf 14295801989) (lf 14295801989)) (node (lf 1621361843598311524) (lf 101164465569804) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 9731940489) (lf 1117012562409111563) (lf 9731940489) (lf 9731940489)) (node (lf 11879620745) (lf 954862084163272756) (lf 11879620745) (lf 11879620745)) (node (lf 1695949) (lf 1130494776270176282) (lf 1695949) (lf 1695949)) (node (lf 2056403) (lf 7231979448788838760480) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 837753097870065688) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 1035940071326974016) (lf 16040583343) (lf 16040583343)) (node (lf 1549304248956297240) (lf 1130507971483648042) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3260685) (lf 972888576092618822) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 810733701947621404) (lf 18143888236557) (lf 18143888236557)) (node (lf 32439015923739) (lf 8855464092651374805076) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008928926708908190) (lf 134703731245130) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211625))) (node (node (node (lf 1253513) (lf 123154362794048) (lf 1253513) (lf 1253513)) (node (lf 3422904355) (lf 8486457131592242069548) (lf 3422904355) (lf 3422904355)) (node (lf 58829174317131) (lf 1130496974353940492) (lf 58829174317131) (lf 58829174317131)) (node (lf 1957999) (lf 7010456383720266088468) (lf 1957999) (lf 1957999))) (node (node (lf 3422773267) (lf 1080989263955099748) (lf 3422773267) (lf 3422773267)) (node (lf 102816082665643) (lf 8855464075059188760628) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 1130494776672829472) (lf 1728595) (lf 1728595)) (node (lf 991320) (lf 828755801064947750) (lf 991320) (lf 991320))) (node (node (lf 48930482233353) (lf 8265060162915189489688) (lf 48930482233353) (lf 48930482233353)) (node (lf 16174686381) (lf 1026943867054456896) (lf 16174686381) (lf 16174686381)) (node (lf 136903762026649) (lf 138000521019440) (lf 136903762026649) (lf 136903762026649)) (lf 3277079)) (node (node (lf 121506840682637) (lf 1116978477548437532) (lf 121506840682637) (lf 121506840682637)) (node (lf 532543) (lf 9150612001129799385178) (lf 532543) (lf 532543)) (node (lf 9445746397716005191840) (lf 675614717875765256) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 1026904284635267083)))) (node (node (node (node (lf 1597573) (lf 85770967531548) (lf 1597573) (lf 1597573)) (node (lf 12819112095) (lf 8855446047466539712540) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 1117018059967381604) (lf 5033730115) (lf 5033730115)) (node (lf 57181383196708) (lf 828743704692031500) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 918828891648401540) (lf 1117004866834595916) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12148056227) (lf 1116987273641803820) (lf 12148056227) (lf 12148056227)) (node (lf 5167988804) (lf 1103478675661520916) (lf 5167988804) (lf 5167988804)) (node (lf 1080995317645164718) (lf 855785094336987158) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 29139004465157) (lf 7822122132363240767512) (lf 29139004465157) (lf 29139004465157)) (node (lf 97318390243469) (lf 8265096210403906191418) (lf 97318390243469) (lf 97318390243469)) (node (lf 48384216547348) (lf 138001058660388) (lf 48384216547348) (lf 48384216547348)) (node (lf 1153058959936815324) (lf 8781505956480817807402) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 7969822190145161576584) (lf 9150593950447406153752) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3557179428) (lf 8855392030659290234956) (lf 3557179428) (lf 3557179428)) (node (lf 9224371956933029675162) (lf 134706147819630) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195179))) (node (node (node (lf 2483200005) (lf 954862086109429812) (lf 2483200005) (lf 2483200005)) (node (lf 53328528777233) (lf 8264952087519248678956) (lf 53328528777233) (lf 53328528777233)) (node (lf 11953940561512599404548) (lf 1103473177297993736) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 135255904018658) (lf 828750301761896460) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 1695879) (lf 1117009264881107028) (lf 1695879) (lf 1695879)) (node (lf 1368103) (lf 1116991671687970868) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 134702523662358) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 7453340374375221149722) (lf 679987) (lf 679987))) (node (node (lf 117108257235077) (lf 9150359763266782461976) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228243495) (lf 8855464078357723643962) (lf 4228243495) (lf 4228243495)) (node (lf 1108007568621060246) (lf 134701315047462) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3293443) (lf 111063023042630) (lf 3293443) (lf 3293443))) (node (node (lf 120407060603027) (lf 8412490002516081475612) (lf 120407060603027) (lf 120407060603027)) (node (lf 4161159190) (lf 8412697198885266473044) (lf 4161159190) (lf 4161159190)) (node (lf 6510338127) (lf 1130525565414785092) (lf 6510338127) (lf 6510338127)) (lf 3260743))) (node (node (node (lf 1122439) (lf 1026922976333217803) (lf 1122439) (lf 1122439)) (node (lf 8264866511433774596240) (lf 94565114052652) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8412670172895966150788) (lf 134699302060040) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 58830516477995) (lf 7453340366678639755276) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10805715081) (lf 1035951068658057312) (lf 10805715081) (lf 10805715081)) (node (lf 101166882275492) (lf 8412697181293080428596) (lf 101166882275492) (lf 101166882275492)) (node (lf 16175079631) (lf 134702523695130) (lf 16175079631) (lf 16175079631)) (node (lf 1728691) (lf 1071944679626948640) (lf 1728691) (lf 1728691))) (node (node (lf 10671546515) (lf 8855274908481676066840) (lf 10671546515) (lf 10671546515)) (node (lf 35737416605713) (lf 1008922871206674496) (lf 35737416605713) (lf 35737416605713)) (node (lf 14564368537) (lf 1130514568553513002) (lf 14564368537) (lf 14564368537)) (node (lf 3211535) (lf 1071978764487606342) (lf 3211535) (lf 3211535))) (node (node (lf 17594132414484) (lf 7527109337371195686940) (lf 17594132414484) (lf 17594132414484)) (node (lf 32438948806682) (lf 9150621005030519259220) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332622901280) (lf 134705073422430) (lf 53332622901280) (lf 53332622901280)) (lf 3285391))) (node (node (node (lf 614411) (lf 126450682822667) (lf 614411) (lf 614411)) (node (lf 12013838499) (lf 8265123224305089069100) (lf 12013838499) (lf 12013838499)) (node (lf 58829174300739) (lf 138001058463756) (lf 58829174300739) (lf 58829174300739)) (node (lf 62129856929839) (lf 828753600833699860) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12013707411) (lf 126450951569419) (lf 12013707411) (lf 12013707411)) (node (lf 95669055742114) (lf 9150620987438333214772) (lf 95669055742114) (lf 95669055742114)) (node (lf 6107586627) (lf 134702523744288) (lf 6107586627) (lf 6107586627)) (node (lf 1153058410315284696) (lf 101166210400294) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 119307280507029) (lf 8043735262827291246616) (lf 119307280507029) (lf 119307280507029)) (node (lf 1466419) (lf 1117015860944044096) (lf 1466419) (lf 1466419)) (node (lf 16711884953) (lf 1130525564072607792) (lf 16711884953) (lf 16711884953)) (lf 3244315)) (node (node (lf 990879889489084556) (lf 8855355975473992138780) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 516143) (lf 1080983764853407834) (lf 516143) (lf 516143)) (node (lf 7181492323) (lf 7969741112153366380552) (lf 7181492323) (lf 7181492323)) (lf 1080947482513244184))))) (node (node (node (node (node (lf 286725) (lf 85766202163207) (lf 286725) (lf 286725)) (node (lf 2214846487) (lf 954848890023739420) (lf 2214846487) (lf 2214846487)) (node (lf 105015844126878) (lf 8855464099248444571744) (lf 105015844126878) (lf 105015844126878)) (node (lf 15369789635) (lf 7969849198544423469064) (lf 15369789635) (lf 15369789635))) (node (node (lf 80999653353768227677749252) (lf 131948912050187) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12013887651) (lf 9150566939844758159404) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 1130514566540247052) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960527) (lf 7969849205141493235732) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013756563) (lf 131950455947370) (lf 12013756563) (lf 12013756563)) (node (lf 26941055131685) (lf 954865381221597242) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 1130514567882424352) (lf 14295916691) (lf 14295916691)) (node (lf 2056411) (lf 1071957877524906022) (lf 2056411) (lf 2056411))) (node (node (lf 119307280507017) (lf 8855392002071987912728) (lf 119307280507017) (lf 119307280507017)) (node (lf 483379) (lf 126450951569472) (lf 483379) (lf 483379)) (node (lf 51683154083914) (lf 134702926594110) (lf 51683154083914) (lf 51683154083914)) (lf 3277089))) (node (node (node (lf 1597587) (lf 837764092583575563) (lf 1597587) (lf 1597587)) (node (lf 12819095703) (lf 9150611967044938924060) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 1117024657037197418) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820014244) (lf 7969660049559096819724) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 647185) (lf 1008922873824018516) (lf 647185) (lf 647185)) (node (lf 12148121765) (lf 837768493851426868) (lf 12148121765) (lf 12148121765)) (node (lf 13758980237) (lf 1130514567077117972) (lf 13758980237) (lf 13758980237)) (node (lf 62129789796400) (lf 972859988790263830) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 83418980840614172431630340) (lf 8855139800492854706200) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1062946280693907596) (lf 9150539925943575281722) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510330671253) (lf 1130525563267301412) (lf 121510330671253) (lf 121510330671253)) (node (lf 7382745150) (lf 101166881488944) (lf 7382745150) (lf 7382745150))) (node (node (lf 50029725442067) (lf 8855473066865280729112) (lf 50029725442067) (lf 50029725442067)) (node (lf 99517816152213) (lf 1008918473831350348) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832853205) (lf 138001460543550) (lf 14832853205) (lf 14832853205)) (lf 3244337))) (node (node (node (lf 13221568645) (lf 1035926879402246196) (lf 13221568645) (lf 13221568645)) (node (lf 87045020344130017658339344) (lf 9150395803058917769260) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111747289283) (lf 134702523547656) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720846502) (lf 7010528436916257636364) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1187857) (lf 1035947770123173978) (lf 1187857) (lf 1187857)) (node (lf 11879637157) (lf 918833287144243252) (lf 11879637157) (lf 11879637157)) (node (lf 7449862223) (lf 1130514567211335702) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 7969741125347505913888) (lf 2007251) (lf 2007251))) (node (node (lf 117110136283269) (lf 8043591147639215128600) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819243183) (lf 1080966172667363386) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769429) (lf 137999850209318) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227913) (lf 1071975470918910040) (lf 3227913) (lf 3227913))) (node (node (lf 837756402579759250) (lf 810733699129049116) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136901614280857) (lf 8412724220483030745172) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101321435) (lf 138003608223814) (lf 15101321435) (lf 15101321435)) (lf 3227993))) (node (node (node (lf 9739988966106397196292) (lf 1116994970222804999) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1335331) (lf 8412634126500250615852) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 1130485979237498892) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177957) (lf 1071933684510670860) (lf 16175177957) (lf 16175177957))) (node (node (lf 1450129) (lf 1080987063388209163) (lf 1450129) (lf 1450129)) (node (lf 1400875) (lf 8412724202890844700724) (lf 1400875) (lf 1400875)) (node (lf 15101173905) (lf 1130514567479771162) (lf 15101173905) (lf 15101173905)) (node (lf 2007221) (lf 101166076182564) (lf 2007221) (lf 2007221))) (node (node (lf 48929945346069) (lf 1008889885857677336) (lf 48929945346069) (lf 48929945346069)) (node (lf 11216124826914795126800) (lf 1117009263874179136) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1777817) (lf 1130534359763107882) (lf 1777817) (lf 1777817)) (lf 3178773)) (node (node (lf 88521223397517) (lf 9150422815860589019164) (lf 88521223397517) (lf 88521223397517)) (node (lf 1126004372998078634) (lf 8486511200076538052698) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123710025179297) (lf 5460866824533992112136) (lf 123710025179297) (lf 123710025179297)) (lf 774702701744422923)))) (node (node (node (node (lf 548875) (lf 954848888546885643) (lf 548875) (lf 548875)) (node (lf 4228112411) (lf 8486484144393913319452) (lf 4228112411) (lf 4228112411)) (node (lf 35738289045536) (lf 9150621011627589025888) (lf 35738289045536) (lf 35738289045536)) (node (lf 1035953273856082082) (lf 5534689831825006821388) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 112710479126669) (lf 981896874993221643) (lf 112710479126669) (lf 112710479126669)) (node (lf 29140078338083) (lf 8855446056262632734764) (lf 29140078338083) (lf 29140078338083)) (node (lf 981897982156300482) (lf 1130485979774369812) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 110620845065368920025317422) (lf 828753600967917590) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 29138736029715) (lf 136347495776267) (lf 29138736029715) (lf 29138736029715)) (node (lf 26391299309604) (lf 1035930175722225722) (lf 26391299309604) (lf 26391299309604)) (node (lf 14698569923) (lf 137999447556128) (lf 14698569923) (lf 14698569923)) (node (lf 2056413) (lf 855785095679164458) (lf 2056413) (lf 2056413))) (node (node (lf 119307817394325) (lf 981868288764755992) (lf 119307817394325) (lf 119307817394325)) (node (lf 12148170915) (lf 136347495776320) (lf 12148170915) (lf 12148170915)) (node (lf 122610379350171) (lf 16845832262) (lf 122610379350171) (lf 122610379350171)) (lf 3162407))) (node (node (node (lf 872488965) (lf 1008900880973791243) (lf 872488965) (lf 872488965)) (node (lf 1318945) (lf 1080949679992946716) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 1130484879457419272) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 675616914617319436) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370723245044590002182) (lf 1035944471588290644) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15369412773) (lf 954862082686713908) (lf 15369412773) (lf 15369412773)) (node (lf 15906480325) (lf 1130534358286712852) (lf 15906480325) (lf 15906480325)) (node (lf 17248952559) (lf 8191264178321450680342) (lf 17248952559) (lf 17248952559))) (node (node (lf 99516339626131) (lf 7527046284777389129752) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 9150566947541339553850) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 1130496976098770982) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303889133792) (lf 8781560002974881234992) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 85231410240267290920763402) (lf 9150666008041444212760) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9002839869819446395028) (lf 8855464088253328293964) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101305037) (lf 1130525565012131902) (lf 15101305037) (lf 15101305037)) (lf 3178821))) (node (node (node (lf 11074183301) (lf 1080962874132037643) (lf 11074183301) (lf 11074183301)) (node (lf 88521357631641) (lf 9150422824656682041388) (lf 88521357631641) (lf 88521357631641)) (node (lf 15369609413) (lf 1103489669972656136) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642341) (lf 7010555458514021908492) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2214731785) (lf 1080983764853276683) (lf 2214731785) (lf 2214731785)) (node (lf 11879637129) (lf 8265096207105371308084) (lf 11879637129) (lf 11879637129)) (node (lf 14966972619) (lf 1103469879971020826) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 909828290536620064) (lf 2023635) (lf 2023635))) (node (node (lf 7822230218758660702340) (lf 810731502924365848) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040452267) (lf 981896874993221696) (lf 16040452267) (lf 16040452267)) (node (lf 1549304248956297300) (lf 1130500274902138922) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3178765) (lf 972881979022819390) (lf 3178765) (lf 3178765))) (node (node (lf 981886983952621714) (lf 8264952078723155656732) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638576115755) (lf 9150593983432754987092) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101321375) (lf 138004682096710) (lf 15101321375) (lf 15101321375)) (lf 3342687))) (node (node (node (lf 10268778629) (lf 116553870213131) (lf 10268778629) (lf 10268778629)) (node (lf 2886000675) (lf 8043735273822407524396) (lf 2886000675) (lf 2886000675)) (node (lf 1777801) (lf 1130491476795719692) (lf 1777801) (lf 1777801)) (node (lf 15906676909) (lf 8781623033578455236620) (lf 15906676909) (lf 15906676909))) (node (node (lf 5570207763) (lf 1035953265466703883) (lf 5570207763) (lf 5570207763)) (node (lf 90068884478223274941366282) (lf 9150593965840568942644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1974417) (lf 137999044902938) (lf 1974417) (lf 1974417)) (node (lf 2039929) (lf 8781505953182282924068) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 1080947480969347096) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030849709) (lf 119853881704512) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709622493337) (lf 1130507971886301232) (lf 123709622493337) (lf 123709622493337)) (lf 3162391)) (node (node (lf 121506572230797) (lf 1026906483658850332) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564735) (lf 8486529214475047567450) (lf 1564735) (lf 1564735)) (node (lf 15101304993) (lf 6493929528659879837704) (lf 15101304993) (lf 15101304993)) (lf 1008889888475185176)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026906483658555403) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6375858207) (lf 8412724189696705167388) (lf 6375858207) (lf 6375858207)) (node (lf 4362469408) (lf 1035953265735155812) (lf 4362469408) (lf 4362469408)) (node (lf 57181383442500) (lf 6124985642184786214924) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 112711552966797) (lf 1035940071326973963) (lf 112711552966797) (lf 112711552966797)) (node (lf 10773132750418740527108) (lf 8855473077860397006892) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 119860593516738) (lf 1103473178103300116) (lf 119860593516738) (lf 119860593516738)) (node (lf 131957436235950) (lf 765694404723032086) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 46731190542357) (lf 6641530511643681980440) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318390292621) (lf 8486421110491804434490) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734814781461) (lf 1130496975964553252) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007277) (lf 7453340383171314171946) (lf 2007277) (lf 2007277))) (node (node (lf 7969714099905612644488) (lf 8486511163792654336024) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 837768498751226002) (lf 8412670172889455689804) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610245001371) (lf 134705074077790) (lf 122610245001371) (lf 122610245001371)) (lf 3309863))) (node (node (node (lf 1409392645) (lf 1116987273641295883) (lf 1409392645) (lf 1409392645)) (node (lf 35736342732825) (lf 7527082324569524437036) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042086981) (lf 1130491476527284232) (lf 55531042086981) (lf 55531042086981)) (node (lf 495453140528414790) (lf 7453178237092054122508) (lf 495453140528414790) (lf 495453140528414790))) (node (node (lf 1695889) (lf 1080980467862077524) (lf 1695889) (lf 1695889)) (node (lf 125905692565637) (lf 1035926877187342388) (lf 125905692565637) (lf 125905692565637)) (node (lf 121509793800333) (lf 1130494776001740822) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153054011731837104) (lf 828753601236353050) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 99516339658901) (lf 8486276976612030644248) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 8855446063959214129210) (lf 3154468903) (lf 3154468903)) (node (lf 16577667223) (lf 1103486373450989606) (lf 16577667223) (lf 16577667223)) (node (lf 3227907) (lf 972881985465417790) (lf 3227907) (lf 3227907))) (node (node (lf 102815008792731) (lf 7527046286976412385308) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228276247) (lf 1117004865827848268) (lf 4228276247) (lf 4228276247)) (node (lf 14832738461) (lf 1130534361105285182) (lf 14832738461) (lf 14832738461)) (lf 3162439))) (node (node (node (lf 188423) (lf 102258876825611) (lf 188423) (lf 188423)) (node (lf 123705863938201) (lf 1008900880973955116) (lf 123705863938201) (lf 123705863938201)) (node (lf 15369543813) (lf 1103500665089097736) (lf 15369543813) (lf 15369543813)) (node (lf 1621361844068098148) (lf 909828289194442764) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 10805715085) (lf 1026943867054456839) (lf 10805715085) (lf 10805715085)) (node (lf 12416491657) (lf 8855392017465150701620) (lf 12416491657) (lf 12416491657)) (node (lf 15101190349) (lf 1130496975293464602) (lf 15101190349) (lf 15101190349)) (node (lf 2056371) (lf 7969849211738563002400) (lf 2056371) (lf 2056371))) (node (node (lf 10256524826167014998022) (lf 7822257240352062128152) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8781505959783715651750) (lf 1080976068271767616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101272277) (lf 1130511270018580522) (lf 15101272277) (lf 15101272277)) (node (lf 3293453) (lf 999910174259494982) (lf 3293453) (lf 3293453))) (node (node (lf 15944730714125) (lf 8855247889082935050268) (lf 15944730714125) (lf 15944730714125)) (node (lf 34088820293674) (lf 9150611997831264501844) (lf 34088820293674) (lf 34088820293674)) (node (lf 1843297) (lf 138002266128458) (lf 1843297) (lf 1843297)) (lf 3228009))) (node (node (node (lf 106507) (lf 123151745286155) (lf 106507) (lf 106507)) (node (lf 6644129827) (lf 954857686116761644) (lf 6644129827) (lf 6644129827)) (node (lf 50032947060803) (lf 1103478675124649996) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856929895) (lf 828750302298767380) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5570256915) (lf 1080989262411497483) (lf 5570256915) (lf 5570256915)) (node (lf 102815948431523) (lf 9150611980239078457396) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107603027) (lf 1130496975696117792) (lf 6107603027) (lf 6107603027)) (node (lf 141303956299993) (lf 828759099599880230) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 88520954929301) (lf 8412634115505134338072) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030833297) (lf 1035951066443415616) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711950553) (lf 1130514568956166192) (lf 16711950553) (lf 16711950553)) (lf 3293463)) (node (node (lf 121506572181645) (lf 8412634117704157593628) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592303) (lf 1035947768177016922) (lf 4362592303) (lf 4362592303)) (node (lf 1859683) (lf 828750301493461000) (lf 1859683) (lf 1859683)) (lf 1035911486239457304)))) (node (node (node (node (lf 1204359) (lf 85769020735499) (lf 1204359) (lf 1204359)) (node (lf 14966595743) (lf 9150593952646429409308) (lf 14966595743) (lf 14966595743)) (node (lf 5570601027) (lf 9150666049822886068324) (lf 5570601027) (lf 5570601027)) (node (lf 1099008066820260036) (lf 7010429357724455305228) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 918828892453732493) (lf 981901273039798279) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15369281699) (lf 9150666019036560490540) (lf 15369281699) (lf 15369281699)) (node (lf 5167988748) (lf 134702523645972) (lf 5167988748) (lf 5167988748)) (node (lf 131407076245678) (lf 972878684648833046) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46732801187861) (lf 8043483061248158040088) (lf 46732801187861) (lf 46732801187861)) (node (lf 130304007577741) (lf 8412670162993851039802) (lf 130304007577741) (lf 130304007577741)) (node (lf 46734747664404) (lf 1130507971080994852) (lf 46734747664404) (lf 46734747664404)) (node (lf 7449862207) (lf 972870983906541610) (lf 7449862207) (lf 7449862207))) (node (node (lf 7969822190145161560200) (lf 8486529178191163850776) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3557179412) (lf 9150539935839179931724) (lf 3557179412) (lf 3557179412)) (node (lf 9224371956933029609626) (lf 138004682702958) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244331))) (node (node (node (lf 4630683653) (lf 981883680853491719) (lf 4630683653) (lf 4630683653)) (node (lf 53330676293661) (lf 8412526040109193527340) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953940565910645915652) (lf 1130494775062216712) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1108016365720846502) (lf 7010483400919983849484) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433759) (lf 1117009263874179083) (lf 1433759) (lf 1433759)) (node (lf 10847144907794593103878) (lf 7822338320538517733428) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989323) (lf 138001058545686) (lf 6375989323) (lf 6375989323)) (node (lf 6577340466) (lf 1071941381092065306) (lf 6577340466) (lf 6577340466))) (node (node (lf 117110136316053) (lf 6862999526919656341528) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468967) (lf 9150611983537613340730) (lf 7449468967) (lf 7449468967)) (node (lf 135254427451542) (lf 137999849930790) (lf 135254427451542) (lf 135254427451542)) (node (lf 3318163) (lf 118759604551750) (lf 3318163) (lf 3318163))) (node (node (lf 120409073885339) (lf 8486276978811053899804) (lf 120409073885339) (lf 120409073885339)) (node (lf 3355754518) (lf 8486484175180238897236) (lf 3355754518) (lf 3355754518)) (node (lf 6510338079) (lf 134703328591940) (lf 6510338079) (lf 6510338079)) (lf 3293511))) (node (node (node (lf 1237127) (lf 1035930175722176523) (lf 1237127) (lf 1237127)) (node (lf 1008894837821505688) (lf 1080958476085624876) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1468216364241534982) (lf 1103512759717183496) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 60480320979018) (lf 7969849200743446724620) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 11879456905) (lf 1035951066443415563) (lf 11879456905) (lf 11879456905)) (node (lf 96768164659336) (lf 8486484157588052852788) (lf 96768164659336) (lf 96768164659336)) (node (lf 1843405) (lf 138001058578458) (lf 1843405) (lf 1843405)) (node (lf 9224480056518695862450) (lf 972865487422292000) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 711652314142883974) (lf 9150422813661565763608) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 62126769446957) (lf 1026937269984591936) (lf 62126769446957) (lf 62126769446957)) (node (lf 1843417) (lf 1130525563669954602) (lf 1843417) (lf 1843417)) (lf 3244303)) (node (node (lf 17594132414476) (lf 8043618171436002656284) (lf 17594132414476) (lf 17594132414476)) (node (lf 105015911276715) (lf 1080980466318524500) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510329888) (lf 138003608305758) (lf 6510329888) (lf 6510329888)) (lf 3309935))) (node (node (node (lf 1155085) (lf 9060565056) (lf 1155085) (lf 1155085)) (node (lf 15235063971) (lf 8412697176895033917484) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 1130507969470382092) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211047) (lf 7969741118750436147220) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161191059) (lf 1080990363466727526) (lf 14161191059) (lf 14161191059)) (node (lf 102266259734699) (lf 1080962874132480052) (lf 102266259734699) (lf 102266259734699)) (node (lf 6107586579) (lf 138001058627616) (lf 6107586579) (lf 6107586579)) (node (lf 1153058410315284664) (lf 909828290939273254) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88520954929289) (lf 8265096191712208519192) (lf 88520954929289) (lf 88520954929289)) (node (lf 434227) (lf 1035953265466703936) (lf 434227) (lf 434227)) (node (lf 1794139) (lf 134701986414640) (lf 1794139) (lf 1794139)) (lf 3277083)) (node (node (lf 990878240020267148) (lf 9150503880653881835548) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516127) (lf 1117012562409242714) (lf 516127) (lf 516127)) (node (lf 7181459523) (lf 7969786148149640167432) (lf 7181459523) (lf 7181459523)) (lf 1116976279532273688))))))
set_option maxRecDepth 524288 in
private def p39228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43b4384830505920b5c61980d121ee33540618ce119b60ccc384886310c2335c1ab826f05e61e7c3ce87e10fca1e4c3d2907907ea18a4880c36b0d421a52876c3330e12439c4318861060a0bfc66b830721da334c61982c901a23354677826f05e61e7c3ce87e10fca1e4c3d2907907ea18a4316836b19e21a8434b50ff9b1243f616482cd1a3e0c1c6b750fba16e36a287ccda9098236da87ac70921e943de13d8300a1eb0c0417f8025017e1012879c38707b943c601a8068a1df0e1c1ec50ed85b20b5c66d830719a53fd61108ff4a1d31c1c38490e8a1d71c1c384802f006231fc65190e981f607ac0e644078446101a801c3552005439e1c383fb07b1411606b90448ed31da43f28744a1cb0e041ec50e399ae196c67350e189ee1afa7bfcf7f1865437e3838f7aa1bb1b4c36590d2a1b7133406250d986b20b8a86bc4d30ba9435602b8c4102d201b27f2c0d52115324e0598fe49923324c6488c6503a631aa648c1d903aa3242649cc9319a2075c6374c95992a058c65a50d38c861a7a868c05f044e057a810c0af20421e72864c7e30f3542b686490ad18e9433e3838493216e12640178088a19b1f843c950cb81a2033461550c9861a0c2468b50c78f0a43163f08746a157016485550c38cb63502860c4c51a7d42fe1c0839ca17b039485dc5f104c542e6060840aa16f1c1c24984a7190942d606980d1186d41465c3867f20a142ce3ce90b1a0ae0d9a610c6a30c5a3082857c46f0a7942b61838c70a15700c403250a99a8218d46e150a78fca1d427f6cfed06cd429669f862b1a8d372e31a862d1b95428e66a862d19dd428606d909f8096026284ec07b00b209bc83c82ef0f22426e3f2879ca133016483c4a978cf22a5a84bc20503aa4256057808921271d6c3f1874ea123036c258908f809a0272846c0cd061a0d9a845c043013142263848679168141c63878043008a07fa825c4c920e11d0626084c51b851cfe3e080af0e821d92399c78f0f2e1ccc39f87430f7e412a39cc739210f1d7c0575085815e1d6c3af87330e721d0c3dd904ba09601a2841c7e10f7542063cb87cd0f7d41fe02c805b1a7d41f615f8267060541ee36a86cb08de14e283cc26f057d41de265906300b241c46bb90759aea41ce31a906ea0e31c1c802506f8842119a836c709206541ae31a8460a0d300941815067869a0c0a832d02f19f5418e2628d74a0c3196c2108583090d417e31a8464952f2a5c3428a9aa0bb13146e3504fa09e02ba82dc08706ca41663a890578fca1e9282ac4c90189414e3f08772a0a32e343428b88a09f1d8c1b4904d8e7e1eaa825c00908c1412602d8cc4a08f01e403d8cd6a087410c68e504583e23f92821c3071aa541063f1876ea07f07440e980990092325281ec065207702bc7f4cfe90e8540e636986cb0c7a0b123bfc7dd0efd40de3848281060540d63148466a0670d34205503186a2102a817c1e7203140b63f1878ea0571f943bd50278e1a1c24193832b069a409a814c32b204f09ec18150258fc61eda811c77b20431f943ae501f843a1c2480ec347080d406e0578fe90f01406638487070395405e384821d080d4056057875f20271ce43b98156a023088c202500f81f2057a806c7750fba1e52805c76f0fc61d0a804c783200f1f943b45005894e124a801c7090815400639f87969fff16e47fec6d50d96150a7fdc5fb0cbd3fe611582270a853fde3cb80af0e7e1d8a7fac7090e0e3fc27f9c70908053fc608081ce9fdf0d947f6c0af1fd71e8c7f4c7e30eb53f9e0e881d303aa32bc6468fe5809202627f1c4c31b9d3f8638480b90176102a7efc0b3016a102a7eec70f0daa1b0c2298528880b1c2438381ce8807101405f84029fb71b9422685b30a511c06372855b0e010a1614182850dbd3f6637085710df93f5e35e85889fab13bc0624fd386b210427e8c6e10e521bfa7e7c6e10e521bf27e6c27f00553f1e37085010ab63f1a7e5c4f70b110f1e09b83c69f93090c2094fc7828a14aa1e3c6e1071a0f1c1d64fc58dca14042ae85b5027214aa7e1c23f08253f0637086fc9f7f1c241f483eb07260bf27dec025004e183a7ddc5b7011e09640fe4fb985120d3c17e4fb786960bf27dac6e30c3e1c6c2944fb387ea0eea7d8c27d04f60fb27d7c3e907da09ec7d6c34d05f93eae1d380fd02913ea60bb8fa781f205225d9cfa7176619243278bb497672ee43258bb29f4f2ec45d7864d17591c1639587048003001c0008331057e0d9c3c787e30f450fb638483ec9f4b02cc05b85d49f4702dc060825c9f431ef47cfc7dd0ee93e761c683aa9f37087c2ea4f99817a00aa13fc27d04fe1b7a7cbc6eb0df93e5626980c49f271b3436c853c9f231ba43814f8f81ba086c0bf825c9f1b15fc7bd8f7e9f1703e40a54265816202e4130425f84ca02cc12f4f898aee1c127c3c6e10e093e1605f82609f07038c1bd4f8186921a722a0c5410d9e14ea2f4c5f30bde1c722f1c5e90bc61c727bfcc550b06316a7bec6e7055e189a7bbc4271eed3dee10f85eb1ef3132c2ea4f77894a3dd6264848e9ee70ae4152802a9ee3153437a4f6f8b6e1c727b6c47b0b0d0bee14082fa9ed711ec33145af8b5e1c727b4c47b0b193d9e26c84ed01893d9608481c88cfb1414283802a8cf719ec33e80ae9ec70e1c7b0c3f107ad3d7e140834b0589) (ReplayFast.packedGroup 6 0x33048ab8cb1196e087c65980cf00f20cf410180c1017e1e5c3c787cd0fc61d8c3d18757228a0dac88286a10cf61a6c666475784520fe410f8cb3019e455c6588079196e08ac660833d040601543cb87cd0ec602bc3c987e10f3e1d5c06080bf231e32e413783d305e61a1c8a5518fa2ae08a46588079043e32cc06780bf0e120bfc89d830522ea319a8bcc4c51a090fe68bc83b907f1103e06080bf221d0fe67f983f922f202fc8c8918f081e464c6db9195818202fc86e5193a2ae338403c911102aa080c05f80550e0e0cfc263918d228a464c15f87970f9a1d8c3df80af232e03246d48c7f0b0644ec5b7865b1aa9463619f805501a202bc3ad875f0fc61f843d1879306d60afc35086770c524142207c3f922ae02fc8c69191081e338480b8cd0a323087c1158d00881f02fc0aa83f9231a463c8bc80c10e123fcc2078331066e0cfc8c89144881f444402a9195057e1e5c3e687bf232e36a425f840ea32f030438384971b4e10642618466a32b030405f86290d3e36dc8c9c62d1b65103e03c820300aa1d8c05780d1081d46466aa8db705fe0dd434d518f9b5e405c685518d877245e28c5cceb043e33428c1c1551ffd45fe383870907f62c228bcc3f919ea087c0aa8ffca0271c7c69c43f99fe60fe23aac05522f10fe68ab917f02d2033c10180bf00aa460c66a8d3900f203c41db875518e60fe40e881d31932324c182918b1a5e0ce41e9918d213e345413582ed20261e7a8c6d15719aa34e469783d3193234d43868709064a0ea41cf8aa0a3170c1402a913b063234c468a833300660d940329189a18a1e9a1fcc75518e6455c66a917f02d2033c10180bf00aa1c24123917d0f0e0fe41e987dd1a5e1ea417f913b060a0d946984755a2ae335403c917f02d2033c10180bf00aa1c240ea824722fa1e1c1e987dd1a5e1d5417f8305005e021a8bec0f100f245f28c1d15702d2033c1018055077233840789183230b07448c28246a3070ee48c4517fa30645fa8c4d15719c203c40b480cf040601548c480670e861f8c3b78156a31302cc016802f006a31fc8c38da2a22302fc384826704de44428c3c4b1013546168098784a307455c3848403077233840788169040601540ab876f0fc61d0c0b480cf23030154036517f8e12100c1fa8d38a2fb06bc809877ca2f7137c04d5179806601928bac02f22e945de314869ea2eb075404351739ace44cc69651718d3e36128b7cdc322db1384249516b80aa40f28b4c339065e35ba7f4c0551fd1459e25e8dc6a2cb37848b1c65b1ba5458602a915f806a019a8aec3411acd456e89286a11ab635d46828da7067203448acc40d06d5455e11291559fea3ff28a9c41908c140d606080bf01721c1c6d48497206a369a8a8c41908bd367e69682c91b3d40d60148419206a0b128a7c4c71fc545361fd8856a297443c6665149a276319a8a3c4c3198945166b783b91975450e829877c8f431f343d05141a28233c2899c27b226545061e98d66a27f125c6bb47b38fc21eca89ec0f921a11f063d687c0a2771c2418b82fea127424c05751398eba02ba811c3d3015e408c0d751379a9e0f4c6b75135888a3dca899c709062a0c02898c0550192021c033912fa18a1d4a5f7cbef08f62eb2896c07b05d9445e88b80aea2571a4436986cb0c7944a61f98410a24f0d0c18151258e12448a84fc0d9063a427a891c28106960c0a890c7a1002e44763e6873c9fd33fa4033501ba036092a88bc7dd0ec1443e358869aa21b13dc2a5851ca1fb1d8c05750b199c23fd46605027a03e409a81bc163073d21861c0839e8f371c1c384886121fa3fcc8868ff5221e35bc66080570f3634040698207216202fc06082251b5e445c6aa8303206e00a469c8497066236a403e84bf1fda1a8434d9115a22a36da88bc0d300f60cbc88b8db70d361a847f6911b8986369a88bc4c7222d42c67fa910f19821e6c680820700ae35bc38787070e12073c0e58025003e009c07d820122363554858911d1b6e445c25d84c1223f125c6d45117865e01ec0699116a23b1b2c36a911909a6150a88cc0db018942c66b78d55065e01ec06987070186125c6d4911906a634e484e826f0c520bbc34a879d0d4242c288ccd6f1aaa0cbc03d80d3223236da88dcff51982081c06980570e0e1c2487a8303012e030c196834f092636dc6d4807d2233130488bcfed222b1a8c6d9479ba21e3fd466080571ade1c1c3848219039e072c8178025004e03ec0e88c7f194601dc0668037010e1d443a787e50fc61d743cd91150606030c196834f092e36dc6d484c1015e3dec10a8daea22b31fc03b8d6f1aaa0cbc177826f04d634e468f911385923622888c3031aa9443e1fa9104a21b3fcc67083f51fe64414670510b87020f72882c7092209442638483fb1499441e678871f19d544161fd8b10a207030486e486190c243f687383590e122c445a3c3f50821218687387091fe62d1c4308d6f21db0fd458848618e122c4487683f506ba0d6c18290f51fea1c2443188611982355487e8307061234e468f8c7f04de0b5c87482f3189a328c3cf90eb02ca1f843a38064a1db1c2458883f51b112d1e66f8cdb21ce3fcc6708709060a1c1c87680b5017e030c8818cd3060e0c3466b8c6b06020d3c00d8cf1013a1c7c67585d509ca2d1c1af8b10a207439c7f98ce119b6)) (q (ReplayFast.packedGroup 6 0x454c6e34425a2f2131c21243b7876e1afa81ac21f0f571c7c6af4425898a087c6e34423a24a411c10183d5a32234046708db71aaa36bc10d911b198202bc078875d0fca1dec3e187ab0cb6160c2438423036a10941ea86be8f57080c88d80af0ebe1f843dd90348f4b0fe48928d5522ae411c06080550e0e00cc135801705de106432d911e86d3030405f83690d363fcc3d287ab081a44523d5c36907f2030405f869b1fe61e943d59125219e455c823820300aa1c1c386870921f6413c6788d672282444c5848b11064e3fbc23f904b1bb1413e8ab83f9224a411c1018055209d43ee8ab83f9224a411c10180551b6e413e3408fee8f57030405f869b222a0d7c88280c1017e1a6c1fc91250cf2359c1838d9e8f4b0fe41b48ff3224a1c243d287ab16262e3417583fb1aa91eae892840d21fe35523d2c3f9224a030405f83690d363fcc867822f22ae080c02a870f0e1a1eac20687a519c201fc0ea81fd064e270a3d5d0470e12413c5898b8d0d0e45046db47a5818210346db87a50982131487d47a5a2ae0fe48929047040601547f647418e82373c25e8dd88e8f36bc1148cc086d344448ab83f9224a411c101805506d21e94197830706121eac3a3822b1912460482587431ba61f8c8b3914b8eb602ba3d5c3f90f5608a469382c91b311d1e8c083690f4a0c2419783f90d4208bc8ab9125208e080c02a87430e8e1f8c3f0875b0f4e02bc8ad9159097a31fc86ad04b1b511eae0b48cb5059232fa3d2c3f922221a8489280631abe08ac11490cf1aaa32e48ac918921a90da638683f922221a848ab9125208e080c02a914b064e412c1b48d5f1ab6357411584bd219e3fb21b4c70d07f244948a58327209644443509157208e080c02a832f0f4a08ac3d58369081a339467384bd209d1e961fc9157224a411c10180551b8e374c25e8fec86d30cbc1fc912522221a848ab904700aa1eac20683d306d21e9c3d287e10fca1d1c3ce82ed231f001c034514b87f2444435091250e123fcc86787ab081a0fec52447ab80aa36bc1148cc106ce05a43d5806d0f9a1d2a889c40d07a62922888c0c10e0e444425f84c322dd4446350915707f24494823820300aa3fcc86780af1fd61d6c3f187a322b2444a867d169066635527f5c0af1fda1d6c3f187a322b235541838d1e9fcf411c66b826f1fed34ee06886b119f50fe606080bf21ba0fe233dc0af081a3fac1b543f987f2089c33d87638ec60cfc1a08d388ec7352c19e8db68cf71d8c1fc821b044e19ec8ab8203017e01543848d3b1a9633c46888db71bc23f8c03c80af0eb61f8c3a18fe71ace0c0c13d8d2d20bb00cc0344fe7a2ae33c403c820300aa3f8c057875d0fca1e743bd80c101661c1c1e9826f05da0c147f381af036600142c18dd90926126484b9013a096323269dc76307f2089c33d91571a76350c6d78ceb2026357c1e9905d2026357c137915719d601e410180c100aa1c1c057875d0ebe1f943f0879d0f760bcc32d8dd3092e371c20c906aa027455c67580790406030405f80550e0e1c24181802904f6125c6938dd3006613048a34d3b8ec60fe411390cf1a76452c809918f044e1c7c888518f898e080c02a8079015e1d6c3f187a3044e3fdc38f80bf0e1235546b782ff060a19fc1b3518d8b0635da8a5c3f9044e455c38f8ce09a770fe4113821b219e131c8ab820300f634ec66a8ce119a2336c137840d2319433e263876322ae080c06080550e0e433c3cd914b208e438c05784970ebe428c67284190fc245d63dd8460a297455c10180bf00aa44ec6358077005e451e057875b0fc61d0c03450cf87f2086c11390cf0e3e3402867c4c70ec6080c02a8079015e34ec3ad87e30e9e0fe4113871f00f202fc3848d5505fe44ec182917518fd405e38f8d549a77131c3b1820300aa01e4057875f0fc21e4c3dd875d0fca1f0c3ad87e30e9e0fe410d822701821c1c80b8493092e126420c84272096451c69d914b190a07548674d3b80f234ec639803503aa02228a5c055229318d483c514780aa33d48358d04a02f01e426387070e121c7c6d485830cb62cb424383d523250ed61da86be8eaf1c1c38487571a011d8e1fc821b044e19ec8ab80bf0e0e1c2406780d1019233446808d0b1a2233ec637913b209633dc3abcd0707a6196c2c18b2c87f319ec1fc9157040602fc02a8cb1196e332403c8757228e1d8c65c9017199a0cfc8a58ff701a203248a48cbaa02f0fe48ab8cb10cf633240608709017e1d8c65c8cb705fe451c3ab80790406015434f869b0c52463c7fb833106ea32ea7fbcff7057d1d8e1fc867b1992451c65b875722ae32c403c8203018202fc02a8337202e333434f869b0c520afc3cb87cd0ec602bc8c7c0d10d6232ea80bc3f9196e0cdc33d8cc9228e455c6588079040602fc02a87070e12463c66385830cb62cb438f83d51982405c65980cf015e1d743f287c3090e464e21184250d7d463e3ab9157196201e410180c100aa1c1c2498497198a1264013801d0832109c31a8cc3006a11843db87b90f761f8c3f287e10f5e1cd43af843b002e02bc28980ed019e03246478cb318ce32fc0c681f1029519ee1fc8229045633041fa83f9045232dc3ab822b19820cf406080bf00aa19ec15f86290d3e33348a5c63519891d5e05f870904ce09bc1818cb88cf701541fc82290456) (q (ReplayFast.packedGroup 6 0x1f943e18c9320c236a2649d15707f244948238d9f0406015413b840f1b6e355419d80af01821c1c24b8cc3084e368a0d2c6cb0daa06943d2821b043e150a3d2cff303a209dc6cf840f06d2455c1fc9125208e080c02a8d551b6e340419d81d303aa02bc6518c7f0eba427c64987e51a3e0c1439a879d0f4940d610d8fff843e3ff268bc40f22ae0304383913f092e330c2138ce2996312642494ca982ca019a640c16502ad1eae02a816902ad09de8ab83f9224a411c6cf820300aa103c7f180af0eb61f8c3c082771ace40d467b90850f561d6c3f1874306d20fe4892805503a2427c82e8d1684ef103c640913f22ae0fe489290471b3e080c02a8fe3015e1d743f2879d07a632a4176830504ed32a6207915707f244948238d9f040601547f180af0eb61f8c3a1918e84ef09dc2078c81227e0f4c8ab83f9224a411c6cf820300aa103c7f180af0eba1f943bd875b0fc61d0c1b480b3058e01a4002802f006606bc679903f18e131f602a8cb084ef103c640913f07a6455c1fc9125208e367c10180551fc602bc3ae87e50f861e743bd80b30436087c13b8fff1b7a33246f08dd3083a03c432d81af05e212140e883050932021404f8c8884ef087c10d840f190244fc1e9915707f244948238d9f040601547f180af0eba1f943bd827700a201347ff8cc91952322407881d7035d09de10f821b081e320489f83d322ae0fe489290471b3e080c02a8fe3015e1d743f2879d04ee099c1798fff22c909de10f821b1ffe103c640913f07a6080c8ab83f9224a411c6cf80551fc602bc3ae87e50ef602e413b802b01d206bc0e891110f861e748a08dd3191210848a94277881e320489f915707f244948238d9f040601547f180af0eba1f943e1879d0ef61b4c36a801d083210c482783d321fe450413b821b043e33246e980f10cb609d40da427787a6455c1fc9125208e080c02a80af0eba1f943ce87070e1231f411482771ba531f61e9915707f24494823820300aa02bc3ae87e50f3a1c1c3848c7d04ee331a63ec3d322ae0fe4892904704060154057875d0fca1f0c3ce877b01e206bc0e8911118fa31bc68391538cb60bc4042848498fb0da41fc820300aa05a463e514187a60da41fc820300aa378410f82291a2233340b48c7d22fa074488850ff8d961b542dc90ff0436150a89fc3f9224a455c88fc79b21c633c287fc3ef040643fc0e89111223e07543ab8d10a23f321c6468583222b196c24351118166461a87fc3d30366160c87dc71f1bb1413e3698c810daa10c400e915707f244948238d9f040601542078fe3015e1d6c3f187810166359c81a8cf7210a12c404d81d10f571eac8ab83f9224a335c1018055209d42161fc912519ee455c66b820300aa31d40ea871f1abe413e1148cb902d245f41f882469fc70ce48ae4c819b3e103c8ab83f9224a411c10180c100aa1c1c2498497094a412c24c8c811ace355c1a08cb1998602ba640c419003a009c6cf915707f24494823820300aa0ce40578cb11986338c640802f1ffe425c10d8d0299871d6c3f1874300aa43c2658d15707f244948238d9f0406015419c80af0eb61f8c3a18cb1043e43c46de4cb1a2ae0fe489290471b3e080c02a8339015e1d6c3f187af0e861d3c38781fd1962340c6378035087602240338513192205840a54cb18672367c8ab83f9224a411c02a8cb1045233ac6de904f191132c619c8d9f22ae0fe4892904700aa3f8c6618c671962413e01a90969fc7455c1fc9125208e367c1018055067202bc3ad87e30e860da40b48c7d22be338a63ec3d322fa07541668c7c9b3f103c1fc912522ae080c02a84c509861d046788d671fe637848258db7043e08a464683d31a2233340ea8d8182d245f2207c40f06d1120602a846487ab125c6ae436986d20f547f98d6e87ab0da406080bf0e0e0f548318d850d3635d425e916d1aed0f561b483d51ae909de32d8b2d04eb0bcc2c2827704ea1afa211c33907a6004c00a81b509020bca1ead15707f2449482383691a9e0ce41018055015e1d7c3f087bb01821c1c6c083d508c21064210913e87ab030405f86290c5645c21b4d15707f244948238203018202fc1ea869f0d3618a4350842306660da410d821f1b3e10948ab83f9224a411c199820300aa02bc3ae87e50ef603046728dc71ab633141e980f1036a3fb42c18309216e370a6cfc0c10e0e367c6e384bf22dd367e0608707098612f48b68dd286d3108c19980c1017e0f5434d83f90d3e18a41b49157224a411c10187071a0a109425e916d1a0d109602a908488470f541fc80c1017e1a7c314836922ae4494823820300aa46442128cf71a0a342c1978422884b0da48c883d507f2030405f869f0c52455c89290470406015410e90cf1b4e36bc211c4c30e7e11921eac36922ae0fe48929047040601547f990cf07aa108c1fc91251fe6433c1b49157208e080c02a87091b3e10940578fe30ebe334467b87e107a62c443dd865b209d3f8e10f836907f23fcc89290cf0846367c8ab904704060154057875b0fc61e8c38f8d5f1b320b2487d8d269b3f455c1fc9125208e080c02a8d111ace087c6f08fe3015e1d6c3f187a31b3e43ee1838364884701548ab83f906d23fcc89290cf07ea108a827c42501820154383871f0d0a413c10f8d07092e454c682504f818201543838dd3092e) (ReplayFast.packedGroup 6 0x404c8a0c309099232c6658915ea1ab36f41ea90d52282455c0648d17068e45ba8abc3d51b7a43548a087070186125c20c832d229e084403c8055015e1d7c3f087bb1fe60f546db80551b4e41ac69c51418e0e030c24b8419065a453c108807900aa450405780c90e3e404a8a0c71f0ebe1f843dd914f00aa117c6e750d59b7a069486a903122dd435624083d521aa45048a78079042236dc19d8055015e1d7c3f0879322923fcc69c51419fe6369a818c707206143561ea8dbd0902084403c83d30e3e43540649012a1ab352c13783390e0e453c02a80af0eb61d743f187e50e861e7417690d51b0a43c41848427191a12a424a50d58e0e0694818c4c901ce435424b4d578c5e3792240c1a50e1212046ab9125206235526abc3d5090236dc8a7821100f2355c8a0832d069a0d0c6d38d391ade18d48a3c0d1084945066ab8dbd0e0e1c248b34db79fe636da6abc3d51ace34bc19f915c890336f41ea914f042201e402a87070902030c1968497084e450489283451aae353c01a80d1228d45066de848101860cb48a0834322ae45be8259162a2af0f543838dbd092e109c8a7821100f20154057875b0fc61d0c38f90f180aa43c46e0514187aa359c8ab80c9198512066de83d522da45048928d5b224a453c03c821100aa3f8c057875f0fc21eec6b384810c56358a8b6c1a50e12031c0648cc30606008482a514187aa0fbc3b187071b7a453c108807900aa1c24057875b0fc61d3c8a0915722cf0c0c01491658992125a8afc02f0115455e1ea914f00f208441f7876300aa02bc3af87e10f76356c69786350901450603c87070e12359c17f8303060a00a413d84951a5a12642538033011632326dec5831b7a160c1ea90faa1ff18ac6eb4dbd9fe636a239cc6310d7d0f5603c81a500aa1c1c1ea873921fe134481f84971abe109c6de8035209632240649085065a0d241a98d7d1a860c2413782ed00d243143cf508589a21c1c24b8023210a1a6a87fc73900f201546e990ff065a0d241a98355069e35f46a18daf1abe0344137820f1b8e12f47fb862f1bbd43fe26687391ba601e40d287090d361ac46be904f1abe43fc197869f0c52371c89fc0d1097a109287fc20f21fd118602a84608e7344fc1a7835306920cb40618583042201e438391570926412c24b841922ba458c27080550d2a18a439c91411a7d1ce602a84c30e72457a8b1c0d1019231e28afc05522e94576108807900aa330c6ad80c9005e130c8a3515786a60d241968d771a82375c6e1915381a2130c3178424a28309bc34a86290b823fda89fc583034a1c248a084cd0d363ffc383913ea283160c0d28707099a1a6c890913f892e008c8425121834a133434d86b1209e4484062806121b9413e38483030042413a890cd771aba1c3438480e501b6341c888cc87064e425e1849112a10b1c1c8428492a09f1c3438482ff0606031413d904ea0c3004c22f43d587aa425c05d835520c236ba84bc1a50e12425c87fc40b1b5d425e38483d320c2357c010830287ab06a40d5807900aa0f5484b832d06920d541a78d171aaa446c6b780c9005e0c248498086a12f13340d287070d36425c249849709d2435601180c4a12f0f542c181a50e123ffe2058da887ab160c383870907a63ffc0108023017602f418183d4a0c30694386870907a6357c1a782ff060609ec2669060a10b13a40624fff8b060f4c7ff8d5b207e370a830c69b018a1ac4827c0db065540fe384834f060600a438384d1092d40d63148ff69fff0f4c2c181a9035601e40d280550e0e130c7ff80e5099a367c6ae8cc30926032401780c50932022419690929fff130c2c1807900aa1c1c2668d9f1aba33dc6618493019e00bc24c9097065a0ccc3ab869a9b3f133436986cb224a0d3c86943f9869e0c0a0d2c0bf0182455c0d280d101920fe466d8c6b2096443c89f4d818d361ac46ba43f9a06a0fe269dd04b1911345e6d78c7f0b064352661cd5f18ea160c8258d5c96331ac463c8d7d209646323abc6b11a9d0fe67f981a5019e0324637904b1a0e0fe48928cf71986344432d87070e1234043ab83d3083a2cb4681847709622c623abc1a5019e0324637904b1a0e0fe48928cf71986344432d80d119f602948ab90471a021d5c1e98d0b045232cc0788d17058e33ca68bc055006609ac89082f29987069406780c1017e34ec34d4765999a36dc07883d303691d1e38f916286d31d9405741a5834a0da43a383f899271c7c6e947a587a609d632d82748e8f0b346c747378fc21cda207cfe320c109de02a9146835b1c7c6e741a5a2ae0fe48929047040601542078d9f034a33c466b8d17067602ba0d2c277081e0fe489287070e1206b40d28747165a1e941158d551b6e324c32d8da88e8f06b40d28cc304ee080c02a87470f4a08ac8c88d8119811e960d6904e8e8f06b40d387a4835b330c7ff41a5834a330c13b8d9f081e455c1fc9125208e080c02a81ad0e8e02bc8428ffc8e8f330c13b915707f2449482382030eba1f943bd81b101e23fcc66041ad998609dc6cf840f22ae0fe48929047040601540d68747015e40fc842c22b20c3355419d8db68e8f09dc101875f0fc21dcc82785b9045646443d58746a09f330c81fd1570e12100c1164cc384ee367c207915707f24494823820300aa055411387471aaa36dc19d80af0eba)))) (q (q (ReplayFast.packedGroup 6 0x15438481a322ba0d1486f81ab1b6e1d04887833b22da02bc8448ffea2db1c24102840b1a01443e8928709081635520d5c345221d068e13a81a7076a01e40d28055084636dc262916d20fa1eec3f0875f015e08140d190df1a0e34041a390308347069c13a84231b6e131403c81a522da01541da907d0f761f843af80af034606ac10287b70fc61d3c0d0870f0e0e1c24239917521fe01fc017808908f627947bd81fca0fb131402a907d083210848c390a908c9461e3838496a2db0cb43b180e71fc33f84062507d898a41f2844c75f0fc21eec8b64b438e1242245a15177866a0cfc69841a7876a1c1c0d380cf22ee0ed40d380cf0192461c068915b21fe0f4c06381a504ea46348259174a31b01841a280c4a30f1c1c7bd8c6ea2eb1c1c36986cb0e12108c3238f7b1a0e344467a865b2275456e3838f7b19f543fe3838f7b19ee41b4637506b9ace41b4646427589960ed20d3c275034d37461a9908484eb1c1c83583b4834f0ed413a824d1b86069c13a83d308fe1c248764d818e0e1c246ba8f7b1a0a11862068b1088471b4c3659174849b1c1c0d284bb0baa175c1078055097a1d047bd85e52242341c6e8834902ea35dc206806d218e093213ac1a70672083c03c8055015e1d743f2879d0846118413a8dc288c3108c0d3833900f2083c02a80af0eb61f8c3d183ef076a11846e78d8121fe370a6c0c3530d36360486f915a9b030d141ac8d80a1ff1c1c1da81a508c217540d3833900f2083c02a80af0eba1f943ce83d30e1234fc13782f308f6373c81a869509ca0fd4582503580aa40d2230c4d31b9d108e0d3833900f2083c02a80af0eba1f943ce842304ea01e41078055015e1d7c3f087bb0eb61f8c3a1918721fe11828c3c05522fb0024034427587a60ce403c82749baf012c05044239bae108c6ec83532241375e0d3833900f2083c02a80af0ebe1f843c984231a8241e43178dd6a2eb0d248694423834e0ce403c820f00aa02bc3af87e10f761d743f2879d0ef6108c83e41a7876a069c8b9c70720d7133c0d287398baa120626f8492834f0ed4240874122e60d04107807900aa02bc3af87e10f76069c8928d5d22da356a0d3d1730682083c8ba81a720d6370c1da820f00f234fc2c2834100aa02bc39c80bb0eb61f8c3d18743034a1c246ba917d060a0c04012827b1a460ee43aa8cc502c2057a8bec3410e0e0d9420691779ef6341239cc70905fe0c0c182826704f61d7c3f087930eb61f8c3c4834100aa348c0198297057e0dfc39c506b868201e41078055015e1d7c3f087930f7641ac6a090a9057e0054233506b80f201546dec0af0ebe1f843dd8dbca0bb1d6c3f1874300aa1c24181827b20ba345282fc0af0ebe1f843dd906a98e3099c7fb41a780f201540578709068644cc83682ff06060c1413381a718e2370a68bc0e7018931c63ae87e50e6a1d6c3f1874f00f201546918c850066345a0d3c07900aa02bc3ae87e50e6a1d6c3f1874f18e200cc6928d4118e610840d34d2580aa417a638c75d0fca1cd43ad87e30e9e01e402a8d2518e2108401781a7834e021a8bac34100f2083c02a80af0ebe1f843dd8d5d1a5e356c02a9072a2e70ed42408dd90e82359c89283ef0ec6083c03c8055015e1d7c3f087bb1b9e45b6210907d80aa117a3abc75b0fc61d0c6b391251a960694384917306861d541818161004200941dc815f19991206107807900aa134c240912506a61a6c6ad917122da1eec3f0875f015e0ccc3ab4481890245bc83e91718f4a367c6ad47a5897a1e928b7c333067a34c283ec4d3041e01e402a80af0ebe1f843dd879322da356c83e834f22ed413e1a7904ea0fb01543848d3f1ab60d3c83e516d80aa1e946dec42108bd1e966cf8d5c8903134c1eac349221d0ed61ea8481076a1e9469d8dbca0bf18d47fb4d3b9a7601e4107905e9a77032469d505f9bc20cec3838dc7098a0154057875b0fc61d3c82f8d7d209613246588c88a0bf37846e384c506760154057875f0fc21eec8b78de11b8e131402a905f1a851e961ea84811bc2371c26280791abe44946a1833f0c6a45b43d28daf041e45c28b6c4811abe0ed4068916d068635f28b8c4251b8d0ed61ea84811bc21b4c36587091ba60ed406780d10192342c6be8c89203e36bc8368d5f0cb60f4c6e3863d1bbe457e3158b40a283350c6f086d30d961c246e38647227718d45a0506d868644ea1dac4811ba60ed46decff31b5d1e960d2906c876b0f542408de1098201e402a820f068202bc3ae87e50f3a0ed489287a51abd0ed61ea84811bc2130403c820f00aa0d04057875d0fca1e746a183b51abe196c1e9826f05e50ed62408d4307aa37842608079041e01541a080af0b0a36f46be83b50d46377a86ac6590d7d404e3f087bb20e50ed61a087091fda0c1418082671fee18c41da4dbd8eba1f9439a875b0fc61d3c240807900aa1c241a1913b05fe0c0c644830504ce00bc68bd15f010e11dc0d3c1a7002d12061ea8dbd09024354809914101923fcc68b514189020f546de90d5202636dc19d914f042201e402a8707015e1d6c3f1874f22e23fcc6b791411a2d32c61848cb0a2e336f486a916f834a45761a29030a027084403c915d068a45bc8ae83450e3e404a8aec0610e0e0694264849322af138c0625013a29e0ce402a80af0eb61f8c3a78d850e0e) (q (ReplayFast.packedGroup 6 0x369a3b2c35300c2068c03c81a507a606d400882ed06121334842869f018a448431480db227e32121dac353224a133434f8629084a356a032cd23203e01e402a8dc10ec602bc3ad875d0ebe1f8c3f287e10e861e8c3bd879d0f260ed482e8da703461d5c3b18d2300f21c1c38483d3165a06d400882ed061242dc03290c31a950196691807903460f4c0da800501d21c243838859034a015483c80651a2e05840af8764a0bb0ed46d383b51a7e0ed4691807900aa37043b180af0eb61f8c3d1901f0346418482e8dcf1a2f1c1c38486850cfe345c5965061876a356a82ec0af0eb61f8c3d187091fee099c1fa8301060a0d921dacd2300f201546e08763015e1d7c3f087930eba1f943ce877b0eb61f8c3a1901f076a41741e98d39229236da82ec6cb0da6191c0d180790e0e1c2459681b503662cac00880ed03a21a141768caf21e20c141848051191a34ee06d8098876b1b2c6e086d30c8e1d8c691901f034601e402a87070e120ed469c8d551b6e18d45fb8ff704ce19e418083051fd90ed66e08d2300f201543b180af0ebe1f843dd83b51a9634bc69d907ca06b1c7c6a14d3b818641721dacdc11a4601e402a8763015e1d6c3f187a3203e34ec84f86cb0da6191c0d18707076a18d48308c7c876b01e402a80af0ebe1f843dd83b49a773704691807900aa1d8c057875d0fca1f0c80f87090186132c69d916d05fd34ee6b390171a75370669180f521a637048b48da700f20154057875d0fca1e743bd84cd203e068c1e981b5036600440e882ed060a0c2418390a100aa02bc3ad87e30f4640d41fa91009a47083c102915d1a45434e6e080f522d2407c0d1807900aa02bc3ae87e50ef61e748698d3907a606d40d9801103a20bb41828309060e428663990a11a29434e3af87e10f261d6c3f187a3099a015483c86290c5e1a54350836b07ea36ca6e0d01f099a367c8698d55041e37028b6c30522d9407e7f980f51aea03d46b7820f00f201548c88d85068202bc3af87e10f76465c892901ea32f361482f84cb20f9464607a8d7501ea35bc1078d9f203f407c6a7516d80f2015488ac3f51fdd427e35083f506d5418633c8bf6a0bf35bc6c2871f1af9407e03c805501ea45a4057875f0fc21eec3ae87e50ef60b9c0d1913720c1370603c8055015e1d743f2877b0eb61f8c3d18743034634bc6aa917500d218a40028695036a1a8468bc3f106d531f63838bfd0d0a2fe2319c0690e861f8c3db845e81eb06943198061068a03d425d8d1681eb18cc1a281a501ea083c8b6901f21be348a07ac633068a0694384840b01ea18cc1a28061034a345c3abc4cb081e369c38f8dc6881f13346e740f58c660d140d28709081603d207bc0af22fa1d7207ac633068a03d403081a51a2d03d6319912500f2015407a84cd081e02bc07b84cb1b5d03de3ae87e50f8613343199125099634ea07ac633068a44940d18079034a0154266840f015e1d743f287c301ea35546db90311ffe36a207ac07900aa02bc3ae87e50ef6068c38387090eae0f4c5968c7d036a1c7c6e080f701ea3ddc87d865d0d7d34ee0d180791bc2357c69d8dd31fff108488a47578e3e1d5a691c20f042236ba319c1a50e1240740d181a50c66039c69184bb1ffd348e31980e7034606946918daf09963ffa691c63301ce068c0d282111a463ffe1ea8da71b8b36dc69c87070da61b2c38486350c8e231c5fb8b2b018a19e41a18bf91aaa0dbc1758a809a4718cc69c807900aa13242668da91b4e1d8c6db842120bd18ce31984bb1a46108c240c707097606942ea84810e81348e691914f1bc213140d64d2389760f52319c6330996083c03c8055034a108c3b180af0ebe1f843dd83b520fa1d6c3f187810e861c1c2ea85d71ef617946828dc502ea09243aa81d103aa348c84f8c84876b01541da8dce8c6746441ea8fff041e01e402a919107aa1d8c31980aea3271c7c6af90a981ce45da319c1a3034a1c1c36986cb0e12191c0d686330c6a231c5fb8b2b07a61c7c33c8d5f21522fe2319c75d0fca1dec10781a300f21c1c384875707a606d459580f701ea18cc35f5191899a1d8c0d686d30d96191c7ff81a30e0e1c248c8863507f62caa8c8c20f00f20154057875d0fca1dec0d187070e1237843ab84c921f60f4c59681b50cba03dc07a86bea31f1ee48bec7e50f8545de1a180c4a0c341840da50a9868642a28bac055015e1d6c3f1874300d2001c7fb50a98e120bfc801c37701893ffe6a1871f1a953f86026809a835b06b46e34dab9a5e41b463943b588be119420c8421230e42a46ec41a798fe41b46aa41a3834a0ed40d381a3018e033c068915d22b60d1c2658fe084eb039c8c641a39fe6069c6d383b50e0e069413a85d5034e01e402a81a31ffe400c6db8ff3098a35bc6d5915d066a08140ba910f815e1d6c3af87e30fc21d0c3dd80670012117a801c3b5034a069c03c83530d3e443c31490df210a45b48018d6f22d244fc6d44fff834609d40d383b500f201547ff8db7098a41f48bb87bb0fc21d7c05782051fe6457638381aa9fff09d48698fff097a0ed438381a50baa069c86e8355090236a2869c6d30d960cb48694dab8bca36aa7ffc27500f201547ff9089815e1d6c3af87e30fc21d0c3dd917d08bd3ffe0d383b50e0e081486e835503573dec68041a3876a069413a81a700f2) (ReplayFast.packedGroup 6 0x1943cd8775224a40c47fa8c8f1a2e3f8c3b94c81881a091a3b9d0310e0e1c240d281cf01f603a47fa874100ca1e6c02a8c9900fa02bc3af87e10ee63324692865b190232ba692c0551902326a664ccc91999326602a8d5d198e329c03d816520291ede6bb8d4f0cb636123bac1ad00da1d8c3ba87070e1206940e780250d963fd436a87b7193233ae82585d4993301b40d6876322aa1dd23dbc7090186407a3bac74100ca1c1c6788ce719aa1edc31a807d00ca451c66d406d80ca06943838709099a01b43ba806106a6339480c81cf018a03ec675477580da133481c8ff519d206b4266806d20723fd40d29019191e1c1c38481cf003e03ec692834f01d245bc02a90171a5e32dc64c8d4100f605940ab87750fba1d8405780650f3611fc3b2501780da40e4677cff519dd34960d28ceb018933be1dc8cc499d71c3c675440f8b021afa036c4cd034a1c3c383870900da40640e7801f01f6103c1a980c519d7039406d8200881f13340368ff519d206b464790dd069e103c7ff4ce980ca069438386cb0daa084c10481a3196617542f3853e991f069406780d120ca458a207c421097a01f48b787070e1206940e780fb01d23fd402a80af0eb61d743af87e30fca1f843a187350ee6103c6478cb719023262647c7070e1206940e780fb01d23fd402a826f002e00c41dc8c8e881f1c1c38481a5039e03ec7fa8c9b1972103c697406d899a06b4032870719b6339c199807d00da0d4c34f8629227e1ede10481a31ef63342036c421097a06b40328cdb01a206943838ceb0baa01b42af8ce880db1c1c032805508be1edc3f187431ef601b40ba8cd099d7019466a807d0666068c675915319dd32a68b490cf1a9d103e0b290aa835b01943cd81a50e0e1c241da840f19c236dc0e78027035a196c3a3d1651b5106b620781ad06863552207c3b5034a103c6549125068a1d1c6924ca9881e01940d287070e1232a480b849719ca009c0e7501799520ed420780650f36069481c8ff50e8e0d0c6ab90171aba413e7fa80650f36196c691503980ca3392654c3b50ec6103c03281a500aa1c1c3848ca9092e00a40138419080a33c466a90a3098a119c3df87cd0f2e449c032805520f2335a654c40f0e0e069465485d5076a1d8c36586d520723fd4825c55f0a7d40e63a0806500aa33c466a8ce7206218d4210913308ce334c3df82690f9a1e5c15f4ca98d960ed436a8ca900ca441a3a3c70f0e0e1c243a3503180ca447a207c40f018602f41da91251a4a1c1c38481a5039e009481c4d2580ca1e6c0d28cf12062438a207c0650996030c3cd81a50e0e1c24692840f19ca073c01283031ab6196c8188dc29a4b030c0d2903100ca068c1da87630186069438387091a4a3fd40e78025203f0c0c80f4d258976030c032879b0e1233c466a8ce721c601f4836830318d6099c0648d24a03f01943cd8d231aae405e32d8fff9a8237061dc8cc69aaf333469dc3b91a95348e69783b91971345e1098ccd198e332632d8cb899533fd42a14c7f8c5e33ba3a3d019039e007c07d8747018921660188ca88e8f03640718200890340943a143b5899a0f520d6c065034a1c1c3848ce11aaa41a40e741a38426085c6648ff519d501967f9806501a2033c1da8481035a06940d183b50e0e1b4c3658859068a40c43a38db71b52369c32d8db30c7a18ac5fb4747834a068c0328859068a40c40d680c70e0e1c241e98b2d231a132c3a381a3076a216438487070d861b4c365870b0e1a0b1c16686211bca18f437f8b291656192c5974859835a068c03280c9076a216463f8db7209636a432d88c79a7236dc38386d30d96191c6d3863517ed21663848707034606b41e983b5165a1b4c365864716561a146a58d571b9d1ce66ab8d4a835b019406883b5019e06b4240d15b20bd06b603280c9076a033c83590ff034e06b489290171abd06b603280c91b56033c87f83b520d606940d18481035a1c1c36986cb0c6a191c46391928903068c1da86d30d96191c0d686350e0e2fdc33c84db18f90ed626683d500ca03440d187651add093681587b880cb3fcc03240f5881a2c22032c06510b2369a032c481076a019425d81a50e0e12f426180f51b5e1ce46d440f580ca130c25e80f503460f4c68b91730499345e17387070e1a1c246e9904b064e32241848a4a890303d46ba806501ea12f42618d7722e635f21dac06501ea068c1da914f0f4a32c426284811b8d32c63838db71bc23dec68887c3881a45fa3d2d0631b090ed603280f5034a06cc6ad84c30f4a45cc6af41b38976413a032cff3203e03d40d1807900aa348c0329125219e02bc3ae87e50ef61e741da8d170f8606cc6d3409f81b6027a0d9c757219e348c03c87070e120f4c59681b50366004407681d105da0c141848307216e34ec32d8dc28f87345c1da8d2300f2015480f80f500ca449486780af0eba1f943e1875b0fc61d3c0d187071b8236dc7ff8da9209613246588c7e9b83345c1da8d2300f2015480f80f500ca449486780af0ebe1f843dd875d0fca1e743bd81a30e0e1c241e98b2d036a06cc009801101da0744176830506120c1c69d868508cd34ee6578c8d1a5a013c69d4d1780ca44946aa885983461d961fa917e876b348c03c8055203e03d40329125219e02bc3ae87e50f3a1dec1a983b50eca133434f8629084a))) (q (ReplayFast.packedGroup 6 0x2c2c2af85f48e6f35746bb870d0e124442176c2ed0e6e11bc3838f7b0d961b5429c47378e0e3dec0328f7f0ec90bb6266806d0e0e1c241768d2f1a6233d41e9840d16222c2423d8583160a350c26f85d485db01b426687070346175439b83d30eca0fd438482ec8e6f1c1c26685d50e12353c67b840d0eca0fec176cb1108f6137c582418780b2083c03c870f0e1a1c2419381fd0eae0f4c13781870e6e1d8c6378309019a2934176847f20411d8e3b183d30e6e1c3c3868709081a2c4423d8b0508d612e23b1c0650e1230dc84b8c2a830f0f4c0328709188a33ec63c81d513660c2c0c38d188eaf083c03c87071a9e31d467b81d5019a10343a3c24b13e627ac3c3847f222d18ce3b080ae83470164036916f041e01e438480f5084618cc1e987410eca160c685840d01a62c4423f80af0eba1f943bd879d03460c1c69382d71b311d060d28d7c8c6701fc6a78cf719861f0a211c70f0e1a1c2419381fd08460f4c31987370b06342c84b8c888e6f1c1c3848b09149610341848c6e8c671c1c3848cfb18f235f40ea858313bd108e3838d4f18ea33dc6af81d5081a160c4f540f580ca1c1c3848c41188a30dc7bf83d301e906b63218694830f0b5c6b5406d80ca1b2c38486d500da02fc101818719c2339c6198cd500fa016419e83b5223e33c4899906d05fe13046698c6b060a00e40d6840f0196462c66885b9043642ba0d6c0651866126c2358ce2834f196c8764187830e019406f418780da061c6a08dc10182108c6ec82291925061e03680c108461d8c3a0907f00f2080c05f8709034e06b410f8d57030e0b9c899906d05fe0c0c18282670c6634fc65b8cf51b56345421080f103aa00e406580170e6e021a319c3b9198a32cc633863501963fda0c3c6cb0da6191c38481871a7e34bc6a383d30cb6457a0d6cffd034f01b4060842304521d1c16c81ad0ec9061e1dc875707a632e2036c06d00ca18ca036c06d05ce1dd40d391331a3e00e469c8059076a43e46db8da900f21c241a1830304ce369c2108635030e330407880170e6a1f943dc906e830f0194626806d0e120d0c181802110b2061a3bac70900da0d0c181802110b23ff4384806d06860c0c010877510b3039c3c7c4cb01891dd61da870900da0d0c18181870e8f019463087398e3e316a39bc7370ea5061e01280210d961b540af81870a71103e849808a80db019403680df8e8e3132036c0df1ffe103c036911f01be1ce426587070d961b54675477387ea276a3abc709077233146668cc92275103e06f8d231aa90f461e8858521a90f3e1e7840e80db037c036474785b23622036c6cb0daa01b42a140df8ee60ed488f87570f1e037c38386cb0daa1d1c3ba8f7b0a711d1e36586d30c8e1e3c06f805f0e1e1c1c38488591b5234e46d38db71b8a18d432d8583168236bc06281a90baa28a4838874703f9216636586d30c8e037c02f83d310b235046e18dd90c6a2d0c463c371018921661e986cb0da6191c38387090e72175442c865b1682372c85248598d961b4c32387070e12352c6e78de50c5e2cac5a0847b09be2c5a39cc3d30e72196c38f91408e731b2c36986471b9e37842c187388eaf1dcc1da84cb0eae36a487d8dd28eaf1d5c6d78de107a6196c8a047578d961b4c32385830eae1ce4463865b1b6d1ce6383870907a61c7c39c8b2a8f1f019436986cb0e1230fc6268c5518c20f4c32d86472276314a3bac17f21751dce0328c4105b2354a3a3c4df06da0272319cc3305b2337a0d6c5831b3106ae6a181a58b061d920d1c2ed002209bc0da8d410b06350a036c4d3084501967f98065034a1c1c384806d19c2073c013874700ca01b48588ce10e0e1c240d281cf01f6328c0b281ad191e43ac03e81a31a724494654863322d6085410381ab1b5d18ce25e8da68347019403690b103460854103915d1b5d068e0d6806d00ca42c467087070e1206940e780fb1946059464790ab0e861f8c3b780e900aa055a036c1ad00ca0694383806d0c6644946548dd10ee608240d184cf0baa33a47fa85eb19a11dce3838065034a1b2c38486d50ee61e3c67247738e0e069436587090daa21643ba806500aa1dca42cc06500aa3fd43b9ccdb208e33c406884c5015e1d7c3f087bb099245448c3463380da019402a8773014602ac0d184cf230e33a420c84271fea338c67280350c651dce032877319ca33bc69f4773835a01b438381a50d961c2436a87730f1f3fd43bac1cf004e125c26785428ee745bc3b9806500aa33c466d8cd52146131406891750e66003415f477380ca069402a84d1207e461c0138427080a338c66d8ce519aa335c01a80d100d21d0c3f1878f18fe41e2036c0650f3601b43ba912520623fd468b806d0eea449481887070e1206940e780fb035a323c7fa80650f363f8c3b9805510b2373c6638ca71aba00c40b2807b1fd21a1c057485980da1dd489290310e0e1c240d281cf01f606b46478ff51fc6015403e88590e8202ba42cc0650f36449466480550eb61f8c3a18c990cb6216464d4c998eb61f8c3a1805510b232ba3bac77300ca1c1c81c8ff50eea084c10481a31ef632ca3bac77320723fd47ff806d0ec606b43b9903900ca1e6c3ba8c990f4a12fc260847f1961326687a8c8f1fea326403e8055060a445264cccbb077234c23bacff5209e355a3b9c06d035a) (q (ReplayFast.packedGroup 6 0x6921dbc0651f190bb6036912500ca31041688d52830f01b416781868357086c06241a7805211720c3c065059a3122023c04700da019407acc4d05a23622023c70b030e01b489280650e1a1c240238c551aee341c6ae8737081a0f4c588875701ea376433c86b7162503d602191250e1a0d4c269869b0cf60b2c1924047830e01b4892870d0e1203d402381ab05960c9417681a71a2234b418391128357083c38591251952411c3868d4f1ace33dc26080d3081a0b2c35b8d630d46220c7f5404780da061c07a820f224a32a4823870d06a6133434d86a103560edc1e9804705a20b2c3b2832508c2161433d84230d0233ec0668c6e8d03034c0658c788cf70384270809c8b0b12f423f8d8088c3016c6c74423815e1d6c3f1874f084633ec68c8c7903aa00e41858086884742b47f640478e1e1c1c3868709008a010c8388047192212e44ef89e508f627721e8c15b0a7d0ede6a78cf722e2356c069805b0cf506ae1a984cd0d364494384842300fe1d942c18cc31632342c1e9840d03562c4207ad12500ca1c1c3848c41188a30dc07a83d308c210341a984d316222c2434d81ab88f61384582418780da01940d5806d00ca061c1da806d059e01946308065224a069c62041ab859e31320c3c2cf18a901b6383806d1ef6061c032907b186501b60c38cd500b2339c03e806d19c245bc66d879b0e123344104840d01a606ac88f8cf1098202bc3ad87e30f463fbc8ac83050cee31c418041ab99c233543cd81ab035b11fc3e141ab81a6082403e81ad0d4206aa0d6c0d30412016433d41ab80b2133434d8695069e18a47f3418780da1c1c0c38da903563dec1db822f22ba36bc2c18d8900ca313436186d30e1a0b5c2358da30c4a367c68f8d6f0e0e1c346aa8325060e29fc30a8db28357061c0368da91a0206ac87c8db71ade034c1028d390662016403c86d30d961c2c38686b70c7e36cc0d6862d184216147fb865904e309c435f43b79b5e160c0d6cdb71ade1b4c365870b0e1a1adc31f8db30d4631f20d5cd891a72019462681ad0355092e1a7869e835b134c38386cb0daa06b423785d5045214fa0d5cd01040a01e46d784bf1b3e019462684cd1ade034c02c8331015e1d7c3f087931aaa06ac16b8fea83570cc402c86a10d2a18a483c41878e0e061c7bd81aa834f1c241e981a68367161435f41ab80da06cc0d5903503561b4c365870b0e1a1adc31f871f1bbe18b41fd8b428357019483d8c60834b0c1c52541878366061c0d28d4121f6374c1148dc0834b061c05f806d03661c240d2822903560bfc12583050eca16148b7820f00f20d5c20680d3220a11fc340865907a20edc65b46819a960f4602c8fee86af451469841ab85da06ac125ccf5077232ca0d5c40d220a332469d865b077234ba0d2c06d034a1d020c3c06d036645bc107807900ca1c1c0c38c551a8235dc6ec8d0700b2103406981ab21f6374c1ab83d10baa092c3c387dd0ec21ea4057868122b10f4625d87b686af35dc68380d300f21c3c3838c8703fa068c0ea80c313e6175434385d7203506ae6bb8d07081a019462a805d06ae357439b83d301aa1e3c3ab418780da06cc8b78707030e1d8c0d281ab0ef633d468883d119fe132c2ea874706c6019461b8d1119ea1b0c36986cb0e1a191c682863508d60b5c275861f1a06343c679861518310f466888cf50e0e1b4c36587090c8e341431a8b6d161e0f445c3474780b245e410780790e8d1dee8b7820f00f20194383840d01a61dec6a58c3f2182132c2ea824b0f0e1f743b0907f015d1dee069840d041e01e438380590ef61304057875b0fc61e043d287b7049617523dbc0590e12030c17f83051fdd1e96107807901a6016426080af0ebe1f843dd806520e6314a3bdc05901a61034107807900ca1c1c63084cb0baa092c3c387dd0ec202bc25e8dce8497175c06a8043049607448bd41aba2de083c03c870f0e0e07f40d180c30baa175c0d58cf51a2245e46378059019a1d1e057875f0fc21eec8398d048357083c03c840d01a61d1c63981d5100e06aa3a3c20f00f201640d581d5191a1304057875f202632120d5c7070e8d069603681b30ef606940d5477b9a221c7c68541a58ef6083c03c80d300b245bc26080af0ebe1f843dd81a5098201648398dc68ef737842c187c28ec745bc6988cfb0f4a36140d28d7d0ec61dec6ba863520ee42043ba477b8e12099c1348301063234623bac059057d1d8e02c820f00f231e406580af0ebe1f843dd907483471c34384902905fd061e03681b306ae0bb40d1846100ba061c06a878e830f01b40d982ed0e1e1c34384832703fa1dd43b181a300da45bc38384cb0baa175c0c347758e0e1c246b38cf718ea10340ea89eb13b60f444f9446180ca1c246308c41186e196c1e9846085db1c243db913721d906ce036870d0e120bb41a782ff0606008413d832b0366035c86d81b30d961b5410d821f215e086c0328c3f077230c20d9c06d05da0d3c881870d069e1c2417f830304f60cac0108305036645bc10780790ef61dd40328c3f186e42d402c840d1fdd1dee0328c450eeb035486d42eda32a0bb23b1ccf5212e31ca0d1c1a303550bb6036870705da1d8c7bd806520f631523b1cd5d07a635dc3838d07081a1d5c26985d5035b1b4c36584eb03591d5e383870916121c3c3858dd30b76) (ReplayFast.packedGroup 6 0x1e0c1244c71844205ec0af4c6f8a1216942e3859a98d7057c29a819e98cf03ec10c81e5038d1f36183826b0f99318610d826298b741140f88049063e0c7412f8b090dca17a262ac21d04c5314e2da871c989b0d1c1bd4c4980f60ce48114c45800a01aa620c5010a511f5e18f87d6987f13dc2c34c3b844e102261bc05f044e0312619c5eb04c530c68978088985f013c07c83a9185705ec0a44c198452057a5a1c18104b506ae02f81aa8d6b1ac41bd46b38d6a1acc38e4b2b8bf2186a58cc0c9005e019a58bc5eb04c12c4e1a3822b10b1292e1158a4a9613052c0a980fd07552c162ac85011fb5293620d845e8847089c02f84228f07429c3c147e389a61f8a525c3551f2929262d9852a93bf41043e749dd82ae3e7c38249b387020f5a259c3210e3907de06d81f70966026a441c6150531201e097829d00551f9628c81248fc70d5434e47b584561ed23f0c157228606c23efc74323011f7601980688fb71b9c37083ca8fb303448c04123a17e048a3ebc4b501391f4607c815e8f9f083407881568f9b0cbc85982ee8f93009408183ad05751f1e1f784128f870f3420047bb8e8641043b547b7a0a6055a214c42b08521b7a3dac35508111ec682081568f5b1ca47c347ab852e1d743cf479b819a00e4186879a8f4b181c015479da102119a3cdc07720b51e5e02c8ff68f2701f489f478d8662454a399c05b0e651e2e19991588f0f12fc837477b80ee44c23bcc6e11f2d1dbe3848fae8ed7081c3d54765866e42723b1c6e11f1101a602a806880d70154035406780aa019a0d7c079035d022e03b808a85df01ec17741b180f206c20dac0790369118e02d8462810f01dc043448580fa121222fc05b08bd119e02d846688cb016c232415780ae055a241c07d0905022603b808885e701ec179448780fa121a178c07b05e106b637081ac8ec31f843eb475f8fc21f1a3aec7e10f191d6e3f0876a8eaf1f8c8a547018fc61c023a8c7ad0fb51d1e3d687ce8e831eb43da46038f9a180a39ec7cd0fbd1cee3e687d88e731f743e447378fba1e1a381c7e50e051cd63f287b08e631f943c546038fa2180a00bc73d002d1c1639d80168e071cd400b47018e62005a1dac20507691bfe2da8fc68dfb1bac38046c38dc21c12340c6e11f2119ee0278faa8c431b8c31043af8dce0eba1d8c6e707610b1603082c487d31c241f4452b8dca14aa2cec7070b39167e383859e8b431c1c2d0459b8e0e166a0afc05f02bd187e371861e8c4f1b8c31346238dc6188a312c6e30c4914c637285308a5b1b9429645298dca14a2297c6e50a5d0eb637383ac87671b9c1d943ab8dce0eaa32ec6e10dfd179e370870287d71c241f543e78e120f9a2d1c7070b4516160bd913c88ff1ba47e7447d8dce3e72230c0611ebd108e1aa90da881f05d412443cf80be086c0c0815e876f086c02f8177201d0ed603c80ed03a606ba1abc4b50bd10afe02f821b02fe057a123c671064906b62b28f96834b0ccc069840d06c9068e82b879c830f1f8c3b787aa81eb087c2f3825c815f175428485a080db1f8c3bc4047815e364c02380af1b11011e02386cb1fea01b407a83b70e0e1b540d240f5815e3624023806d015e037c03e81a10f361d9423f80f5224a0b2c6548187195235ac67f821300ae034c20690431fdd061e03e8ff520920ed207ac0471fea061c057c06d008e3fd403280af18aa36a466382d107723502057c6c30dae06b416882d7015e086406e8191203207941d886c30d961c2c13183cb0aee1bf2057cff501ea01f40d080af216234e46808d6f1b66347c103833101a609a40d18405017e03041128daf22363fdc314862d0d3e36da0d1c269066201f40d0879b01d203ec651803d03463fdc15f847d0845068e3178da6815f3fd407a81ad00fa06843cd916f0eca11fc23d83b5079e02fc0598461042645bc7fa80f5034643a41ab80d3081a02bc7f7875b060a1f8c87a908b0f02074412341a38d02068c207840d215a3fba207cc791a32353c1858039081d0f3e7fa80f522de0ed41e78461877233d2211c017223a1e5a1e7c7070e12073c07d901903a2084c8b78ff501ea0d5c069840d015e3fbc3ad83050fc643d43c08247848e058c64a830719350ed67fa8cb3197632d410480d3081a3fbc182830721ea32e20d6c07d03421e6c7fa8065189a311461883b70666015c10990b5186e0ed420690f5060a06b47f743b780fa086480c81e503a240bc7fa80650e0e311461890cb185630bc1998057042600dc1db80870ea21f943ae80af097e3dec62d43b780ca0c1418490f518810ed603e8ff500ca311485a8c31186e015c109840d076a30bc0758163076e089462d84bf20290ede0328ff51862015c8c29018876b01946208c450e0e1c3438490e901f630ac19384050612442452a8225149219741e78c5a85db009c22e41a59ef642ba0c3c187197d037e0328c4880db019406f804700da3fd436586d508de14fa0c3c3b91a6903d602b8059196d01b60d0879b00ca1c2462a83b518c2196c62083430606009420282250e71011e032806d008e30cc1688cde808f01b403280f5008e01b4892870d030e0bb40d282d105960c946c990df07a61c1c3848d6b1b32160c52583071a39069617683d3030e011c036912500ca0edc0d282c9189106960328c450e0e1c343848c3b064a))))) (q (q (q (ReplayFast.packedGroup 6 0x181432150b388be002403350b186621e5a399c7330ee942be13490ad867e1dd2855c14f029216d429450a5884e123a2cac595039d428e2c181b4a143142c21786dea13f07ac0a947e1841a03c40e981630fc142761178412a12f157c7558f66a12708dc209508ba116424c490811b1405424e08a811f1301422e4a589d1022e2b42842c7090e3941fe2b88fdaa0fb17ec30b507b843a36ca83cd06b20ef1ae432f50758e3607f40fd8049013941ce302861ea0e317e430b506f8cf23fea836c39102660ec2835c5bb0b0d41a63388097064d4196222845700550bb600c82eca0c70fd420950618ade33ba82fcef51dfe196c783505d80ea0b9282dc5fd0d7d415e1c3904f87f63f8a825c5f90d7d3e1e2b28f86a09310dc30b5047886e146a822c6670e39410e33a8722a07301d42b38470a06b159c29e4e739cee39cc0ea8e1ca063047c1cf502f8ad614a2814c37f022a0e7a811c37f073d408638d8326a03f1bb429f4ee38b5a155c6814e4f86160c1c7274e439c860c2477146198bf6186273fc5491bc137ae6f5816d077239fa6f5cdeb02da3a1a80dc47b0cc9406627b85490236147280bc5030b4140561e48f86a02700bc654c4bd1951403e2fe8fe985d6198273ac3871fc50f661c383d89c7f38fc73a46038c06005a75ac4f70b763db271fcfe91cf2075c71f4e759cea3ad2801c6e70e390f660d483d89fff16ec2c44ffd8a1216827fbc25703f93fbe1f884129fd7193c3784e759cea076471a4fe983a6075470f4fe78d0a1c8a7f1c2eb07ad0a1e14382890dbd3f1e36f828907d93ebe03d832f21f9121e25e842108ce463c2434fab81ce13ca7cec05904d21c027cbc4c1084218d42334f958c6a11927c8c491092e16a467d4f8d84d20a5a09dc13b07653e2606c831701393dfe0718da29ecb087c0624f5f8c9e18726ecc64d0de5374e6e983cb1bb2087412d82630bd6157c10e84031ebe030c2044f5f9d5608746d983ed03760f3c2a04eab80be1502748c5b10aae32d62808cb49c4f17ec30d4de58db2190a6f0c4f70a39377e1af84109bb30e342014dd3843a098c6e8c6eb0ac1373e646845e9b97389c0b68e0e9b8f3aac756862d1d2137162c184829b87013c0a74d81816a098a2b0c5611b01370627b8f6c9b6f44bc04347e5807e1f926d9c34d018936be28c85508ed314643b480669b5703ac0788e108ed31da409244b5896a027433584f29b53041c0e74da78e061d126d1c21d0189366610e80b50811364e02b90149b1f08343db877d035d3626029802a9b0b09ac185912c9b031cac7e041a3865e0d940d1912c9afb0cbc135830705dd35de262862b08cd35d604284a29adf19841f782e707cd0c7e18f8d6b81b202726b3c5c10d0e1c826adc5b7012e08026a9c5f90c3134b61e283ac920b04dc1d64901854e0eaa47ec3c30759237e2d6871c919316b4294415381f6071a0a6c1530032053243ec6790e451fe669689010ff213ac46f481b889e187a3fcc7f910fa206a3fcc8c911be1fe4482872b1ab6354a464c07d00f223f468388c89ac714a436c861e9ab723f446487f9120a342c2b088de9aaf0d342044cbb8a0614a247ec5ab0e0e01f403d88fd1976349c4804cbb8ff22414370872919761c726aac0db09e521f6661887c9aa71bac3fc8fc11209353e394871c9a9701dc03d82950625351e35d861a9a87036c04e4d419f821b343104d3f86fe0e7269dc5bb0bb933be2d385030a551fe63fc88fc91df10dc25047f98ff223ba668c3f307b522c615a83b090bf06fc0ff47f999d21fe446f885f0dea151c458889788a62126280852c8ff3217c6688ce919b622c444b881b0dea21242a587f899b7114c298484984ae212244bc4df19a233bc3fc889710be336c29888b11a73152c37a4cdb80fa01dc66d4cef99de2122698c72d0e39349603a819e9a4716e4390484990be01d40cf81970786055443e88491a2f0dfc1fa83bc9a071404295485f90be2324086807900fa01dc659858d03c222c435e8d031035217e2848d1711be04342d2807900ee078440d8d2310be34940df87250b721672696c07d00f634b2697c64f0de534b647e8d278cf2198a692c3f510f9348e03c90e69a3f16ac68a4d179a2e22c468ec5470de93466303861e9a2f043403c80771a2e078440d4d1782723dc43fc4d15837e1672688c4531f69343e304802a9a1701e403e8d078b76162a682c07900fa32ca681c145073e21223d2c6090f493406281859a99ff06fc67dc5090b3933de03e807b0cc533d61b7900299e71b0438e4cef845e01e403b81de99d7096412880c499d3151437a4ce3828a0ec2670c35f0621337e08f81e099b710cc2504cd3855e0eaa668c07900fa16942d688b119662322666c34f199309ec17e48ef998a23ba663c07d00ee127a662c07d00f632da661c07900ee330611f81de997f132c278c4f1018932ee03e807b0cce23bc47e8cb78bf6199265ac1450a5532ce27b858c880f0d341f18406801b01643df90832002421c0068774996301f42608756995f16a42d04b1781ca2c5a654c421194f119c651c48100d1326e10f80e50f1d32660ec8086992b00d4649c0d100d132462d88200991f00d42338c8d8902019a644c043013532162e885090b3531fe1108101038d31f633884b898f316547b24c73816e02d434d4783810e) (ReplayFast.packedGroup 6 0x137c1ee44e98d760e7a271ca33023e2f8a1f2c67f0e450f760d082e708e6129c1f284e907ba138c8ef910b0cca2a9c58e43dd88e60b9c5518aeb0cca1aec1ee44e98912122c27488f11082204c45388d9823e408a274c48905ce11cc8b688d923b613a48ee8bcb1436047c8f091e3851a0e8a8eeccb71a4e301a8eccc05182645d66978c10a2db0b9c23991dc98ff32dc3328bc7142e2a9e35d903091b3238c65b88d889c7442c59a43e5894e16648b684a507ca31fc55384e2a1e717dc3324aa78a862a96366861e93c7047c1d144e387ca11cc2714907847e3fba271c1a105ce13848ec81a105ce241c55281a105ce32dc4f1811f05ce06840ee84e2954b06848ba811f034245d40ee91e4920f2a948798aa691e30bdc0e291db0056039c15b832a87cb0f9425288ab8556189a1f2c2f7038a122424582e708e60f9445591e28c1f32dc6938bd489c732dc6938b8287cb138417b83e5094a1664244848b0e0e0b9c23984e323b60174030860f11e232dc69388f491e323c448689070def151c7f5460f8e22479c30786df0dee11c28fcc6f3160147de56b8d2715a947668eb91d9196e442c58f51f5855618824f1d10b13c547ce11c8968a3e3047c29048ab916632dc45551ef823e077611f81dc9087210c65b884aa3cf1ca48b48640a2db45b48f351ed8486245a8f5c34f0d6d479e2cc85a90e0e33cc8f351e980ea065a8f3cc7f0a8547968858b10a2db129c2cc85a90912122c38381c505ee1c748b691e3a3b600ac07382a9065547861b9832aa2db1b048b651dfa21627828eecae7196e2baa8edc2f5038603128ecd10b1645475e5688cb715a947563428afaa3a714748dac6bd073d45d688589e4a2db017c2a15169869e1a6a552c6650d7617ec1ee8aa4a2a7151c2a48952a24b08fc2f0478381961e0a635c22918d5201e15688069893083c62447c981f21f22851c4d11f21393e32586f29c87393c721440f819e103a83cc0e318c140fe0769152811700e4045502f8cf241e27cac211214512d606d84b49f1b00cc7c64f7f898a3e526c7c3471efd354e0788d8e993300dc64c478b81a61e2a3c3c05b0f0d33fe2d6902e9137169c44d4cf1844a45d2673c22522d93396771916899af19246a94cd58b5633fa638c10118e12c5e10f8b168faf036c3eb46cb80f201f46738ce500f6335c8928cd5207e33c436986cb236947463838709039a009c0e580c1092e088c02351cf871a0f9a2cac2250b2938362ad8e0c8ec71cac3b14c79844a31e20fbc04903ed0bee1a582faa37746ec8e5809ca39b124c2488503084e14ba68ac493092200a42168d150601472e00d801d23930bf40618490a38f18d4399458d8d7216328e2c01d2387132424851c1837e46fe2ce91bd8dba0fb2620c559188146ee05a80b705fa00a424851b989a60d3c06251b78bfa19928dac6350c8e1fe2662ccc511ed211636883e6906320c442248f3821a0e8a44dc1bf231520c6663807d00f620c4333866d112b2264693889a906320c444a866911ee23cc6a5c07d00f6349a418cd4b106219c48da4831998a20c28daccc51131443e2fa83b70a7521362ac8528908b443c4278667109a3314422510f80fa01ec693884c9b9f159c2a04003a21e000c0078dcea3671b6c32151b181a21cca8d7c38d07d146b620d8462a3570c1c0d251a989a20d3c34c4733800e1cca8d3c4d3234b08ac2ea51a3809e05428d0c36d0575467e327864d182d467621b8e26a33710dc6ba51998b5a14aa8cbcbdd086e2ed23bdc02f0ef516560848594991303546445195808a03e40bc814aa32726dc4de843713714646544843714e1462e281859ca30b08940a9517f8dbe10a48bdc60d00553ede1408fb6a2f304242cc81cea2eb133c2cb85d48f7716c439687baa2e71bb431e469784f20b1234ac69501861a5a8a1d143036945c61bf86be8fdf1fbc2a390e30ffd42b631a90aca2df079c04d516d8b2e07228b5c6c70d82150a8b1c20722c53ebe89687a11f5d45a602f8541017a02e467785d49bcb379429f516381a6364a8afc20722bb03ac0ab515b842a055a8acc35f082d45562da8d02a2a700dc0eb8124a2a3126c044514f80c2452e376864281170c3404551498cce41ca3a3c3690e8e17128a3c2eb1ec518de33f8636a28b017c8a0c6d90d9a150a89fc67f22770fd439151378dba44ce3688542a263034419880058eae364c3a1800500cd44be1378796a2430a541d15099866e426288fc91106be22223ddc66b0e3909ce3dd875484e309cc138511d8c0a188288dc2450f2d191636c86cd0a7d190632286cd0c81445e2d98d02a20b02e40589104a22b003c23351138d660b8a888cf1106123c9a884c6ed216d441e13490b0a20b064c1314ca7817a008c65344838842120a881c4f70a35440641a8853052a23e2653c6690921001e00a8007194d43fe333861e887b10f439a8744a1f716a480150f98e8643c6812845ea1db19bc38e4c8f8836323a706c6eb21d1382e02e8e0d0c6a382a875d18906cd438e87186eb0aca380e05e80b900be380c2ea50e980be140429f50e380be437e2b28540a1bb19fc3904e038a1214fa6f8ce0302d637c2869c1631be139c6869816902de39c2869ce7702ca3a22867c3f50e49432e2d581bf03f5430e1ac82dea18316ac38e50bb8cde189a85bc061216b)) (q (ReplayFast.packedGroup 6 0x48f61f18cfaa4772bdc65b8b00a46716ac0df859d237e1b1c288842d05ee4214248872d016e03047cc809103fe07f409a8262a41f0aac1925133a41e088c113913307d9483e1f383eb0da208842a1487f87ce088c0e443dd87ba16a48df81c3241e02ec43f923188120f9a8f7c375064d21fe2d491bf00be1664899481d903a21fc8f788e2a41f0f7424485a9237e070c0e2848b19ea0c941938095053600aa903c23f046e26528fbc1bb03fd47ce11c85e0a24f16ec3924fffa3e627ba5a0c0c10811249611f892496531bd460446f781f60522307c0c102bd0f761ee86f70b6e025c3078a111646073c0ff81fd165205dc0c785409653370c0a7832b0036449a591c025004e0c0c0618496942302fc0609206908704344304813804e00740a7460f8dee0f74173847309c22d044098d270c1e46dc9118bda9027210c5a0881305ea2c8c173847314222ca491f8fff1a4e46dc9059223134d3ffe6938d391321284604b8b2308e628446938473196e3ffc9059233134545d60d081fc9fff3ffc603484396820b9c23991751086349c90751759682204c04b85b705ce11cc50886650d7616340d091f696830bd45919231168245d491e8bd2a2eb34bc5ef4b4185ea1c2404b8b2316821b8c91d8b289683204c91882f5012e16dc591847324823ffc8ba92432416491412b8b40a48b34bc4d05243a41648fc4d55175a2ea3012920d23117e234bc5fe523da47a2ca291fc0972467095c919523d8dc61c2404b923b8bd248ce2db8b4096530bdc04b8b28908716dc38482f7012e2c8c91c88429647008c59152318e1216dc919923117c248e45b191db179548c638480970b6e11cc7ff923124722e3c65981a103fa0fd484e52398dc21cac38e523189ee025c2db8473182632cc0d081ff021a1bac28e8545246214e291bc50b005548ce9198bfea46b0d6420b5233a40a48c62859164a4571bb4906c5390db245ca905c11b221947de0ff9167821a0e7a478c3750655210e42188f09683139c0fe81b720a92cb612780c4909709540a7481385ee0bd4173847310262cb442592231a4e46dc57d484b8b6e1c24371809708e6212c90684d709ce17a406281b703f92cb62db87090dc61c7404b872d165323c42248843164702f424b48f18992187c2178496908716dc2248459092e00ac05b80c1037607fc0fe812904c5204e173847323ae23c44218cb7102613947ff8ae6908711cc17388f110860bd404b85b719663ffc0d08aeb03fa132467548f195c232dc56e46f787ba1bdc173847323ee2ca44788b2324562cb259ec6ed0a712cee3768646965b32dc6938bd5144a482c59e4b2385ce11cc9158a11996e349c5f948f18dee47dc1738a11164627941fd88f096470b9c2398b3b16463ffc26f8b3494230f7437b8a1123ed2ca6173847324562cb465b8b2916822c7c59d8a02968348ac596847305ce32dc594922d22462d048db864114412d0623982e7196e482c2398fff09ca2cc2594cbbd141a48bc5944b2d85ce28445968b23140e2cee0d4910a965b48ac508922d22462cb459d8a2314621bcc325864114512cee239920b16922cec379864b0c822d02596c729245a1adc1a1916694232cb45088bc1245f047c430522d89a20d3c903458d8b1a1992915d2210606030c24b9201885e48028f5c34323d54886144827b0c41482e0d48cb2a40f0c0c0148496a2db2b349058ad48def0bd427092070dee0b9c239916d244248ac6938dd924462f62915cd2717c148867f582e708e62f7c8db922717b5484e286802aa3b3158c29c516da3ee0bd427083dd240e1bdc7f582e708e648848ec8d2709be489c90984f722da147408f8a1b145248762dd90dca2db151c8b6521397d22fdc2a3864d0de1476623991d909be488c90e91b71ffe30328ecd21323b23042910c2e708e64884693922991b228c2913c60522e5489636c86cd0a7148862398c27241f46dc9118c24a3ef1384173847323ee11cc17384e107ba488426f920ea447113c839520f9a4e483c576522188e6137c9065209844204040e45201884e187a8eecd1d15a91bde90384e107ba0b9c23984df0ded476657f8bdf17fa4804613910d1356158c2a0815b02b230ec0e483e90dba1b4429c4feb89a21a6a37bd2210dee183c8ee8d27196e482237bc6f717be2f846978bd28def47649098feb14621bdc5114feb823e488c2a38de11fd62fc2911cfff17fd48864098b0115e62bfc57586f715a9487e65b8d1d144d481e2649206a43b46dc5fc521b889e22aa90cc11f242f08fc0f152158bf2192430b52139ffe2ff2908c37d07d1483e7ff8ae2a41b2bac56a8fff15c1482e56b902f159d48267ff8bf2a40f0f7424b842d240b1bac2b28538a4071ba431e5201945e047c5ef51ff8cf21a145ed51fd885a009c37591fb82be150a8f3c67923a94796015839523c3143436f51df823e046c48c51db8b76433a8b6c8d914353ffe27b906a9a9f1b846a74aa389ee3ffa1eec3dd091612242d4809719aa45b40ff81fd0b3a14448ed832b04f6013c55151dba3b60d0c071830322ee006c127814ea2db3354244848b037a06e404b916d0656476c1b99176a3b7008405d8302a2db09ec1548aa2963b02fc13143dd8b520f7467d4aa78cf21c82409ccb710252a8e18180bb005523c64d989e49027198c33c8af487bb) (q (ReplayFast.packedGroup 6 0x27e42179202a32711cc4db9193093944965d69125231b44cc67986630dea496c510513393ee0a5489086f50a32389a892cbad136e492c4de4d1593621eac23989d513922744679c437196e1284185919c975b16ac8e0459387ba164c46c8bac97631ca40d64bad88e61eac563459391b2164a459cbb111662eb240ec4eb023e34741d182951745164e2c987aba402470a331c5fd0d0a197a2c9c59108e6198c3d5859307d60fb41f786d10db633cc925881c99e72bdc7f38af12086480a3d5c6630e1211cc3d58ffb0cea492c56591f50e521ba4320865d059a1ada3d5cd4f15ed198e2c883cd08e6198c2c983eb07da0fbc36886db0f562074041c083196d1eae7f38af10f561c8a331c3dd0cc520768fa8ffb0f5719d431e466388e620741e6866319e6020e21b8ffb067612848ce8085010609ac3d58d8499e7198c2398aad23ea3fec33a8cf30c821adc26480e70922463421681c30b3933ce3968ac10a8e4492331c4730cc5207665b86639586302c51f459187ba44cc40e85910cc633cc66a8a0699e70b9c2398cb72376280c5af85ab1a2a06fc0fe80c3045e104c1f78fbe8cc716441ee9133103a0b9c8eb8cf31f6e0b9c2398662a3af11cc1ee82e7226620742c891d699e729dc5cd8cf317a5198e65b91b70cc62f448f5c6750c81472614a8d3e9817021424f459187ba44cc40e91bb1f6e0b9c23991eb0b22302c8e48a31176e30742d581bf03fe10dc2ce810d09ea147a8e4ccb70cca198c51385f70bfa19d42d581bf2392306a605c59107ba47ac899881d1f6e0b9c23991ef19aa302c51192471c9e496c5144c0b88e60b9c65b91eb2482487c37a85a5181547be23991ef19aa2752914c4f50a3947be3318665196e19d42fb89d1248616ac0df91c98c8e1b3c2ce459187ba1644899881d05ce11cc46c91c8a3d71ca42648491005247ac17e51c9a4762b1c65b86630cca490c33a85f7240533ce14a8c7f810a0c4a2c8c47307ba0b9c899881d1a3a1bbc8e581d102a246ec679811f0dea151460585a50b22164c63f8a8d249a14e46028295010a1b443b78e1498171514173870908e633ec2cc91c90a721b04376871d0e5a30147278c0aa39331fc396871d0d8214e2679c47305ce34747db8709158e32dc57385a5196e198c3328ae7248619d42fb872d19e6191a899c025004e4722563ca4315e62b1c21b8085094120768e59201092248847cc44158096026a1eec70907ba48cc40e84151a9e164c1f5913324ca1022899c0b30182124400e809b23dd21161bf8aa4882b44cc1ee9233103a49949308415108a2f8220ac3dd246644cc40e926524c210544228a0a882b0f749199133103a4994239925f24522d9c20a9245179d48a6919926524c2211642286f4882b08fc20a841706fa0d64914839ca4bf2abc9378acf24be1b0436286e315a23fec33a86850c7a2b4a937c23f20c549ae1ba8324908b1514422513387ba48cc40e9265226649162d2925f237e1b240e19230a26720749224845a26614e42048844a48b49549225265816a030c1b78491064e007404d52618dba16641f6525586ea483a20ac23f07da0f9c0d083ef1982105403f8359064d491640e83dd246611cc92a9245180a286c5d38aeb24b310dc9285245a4b230249228baaa4b3498450b86f50a8a393c92c8a18a4c3498408f83a3073e0a341be832907da01fc0d08cdea4c32b9c9228ac0a4ab0f7423992551a3a30749258bb6a4ab20741ee923308e6347492a8a27248a27fa92ad255170a49145ac5255847e498408f81dd03c6068403f83eb064e0fbc92a526195ee2b2c922c43709424914713525d81b6026a92ac35908294916146923d80fe0ca2914c28d064947d65618ac523a71a147fd48b388fe15148e9481da47a0bdc1ee925507ba0bdc91e91f5103a0b9c38a925d24c248a4459926aa45311cc8db88af24d547d63949254903b48f41ee923323ea491491483dd247a207417b9255a4ca0dd492a526d87de104240ec3dd247a47d440e9244a4d7419430f8627085e0adc0154aa5851a0e7240ec2f70e2a1b8c92f925d246633ec0d08599103a1bd42a29065154a14e2922cb010dc6497c922526985ca499e644832aa4cb498401391c2a4c7068467d52618c0a188430f82b7084e3e64248525f8e5a169484251f5a47a0b9c23986650bee47d292ec511038a167292dc54524b3142459e525780fe0caa92ac6b724a71324125524b886e1272921caf3236e2bc291ec2e708e6142491e9243196e492c9028be0a4971bd437985450c9614e43768bd8a4872f4c8db8bd10cca198c37685f70cea14e490185450dea2f5a91ec509247a0bd417383dd246611cc9218cb72496151429c85410da21b043758c3b07d2164c842872d249a10dc9288a310a8e286a928c11f249f46d428f524d976e151c5d3524ba40a491a924c4370a41491e65b9247086e148408f86f51461491e37a8bb6a487142491e82f505ce0f7491984732486151429c85410da21b0437586ed18760fa42c990850e5a491c60e85471809491e8db8c1b1a3a300a921d20524861bd460e52438cca1ae428e811f09d6490690f8a16a47b1c2491e8d4f0b22481291ec2f52486169491e92410386425a921c47305ce48ec8eb9243248b347457552438cc6199465b86750bee17f48b98af0a483167491fc6dd07d1) (ReplayFast.packedGroup 6 0x1c82988c1af0efe1c12987cbe1258a2e7a986c4f71546440c28e81a10866043497b876f1f5a189400d871b26114c2e5d592f117da3da4609530983f607fc06b809ca60f13dc7b45305a5ee1dbc310530388f61272980c2b10c4d45168a2861ea5ff182430392d2a28b451497b50b7889242da93ed2f70cda187c31084491f624b4a85bd0b724fa4b4a40dc66d25fe4bdc40d52ff8cda06fc97e914510354bf62db866d003a024c22c9164a5f72ffc7f38bfaa43b48745ef52f986fe0eea8a2c1bb036e06fc30486071f32451496952f78db618247d652f587d20fac1c992e0a5e702ec20452f197da13dc5e75221a4424b82977d2cf07cd4b8697092d2a5db0a7c96952eb90824b4a974c07f09454b9e2dd8ae0a5cb190c31e82c30d3545162ea9144a5c72b2457192c515fd3fae321863d08620b0c7f552e181760bf296fc1a10edd4b7656d8ac11ed22baa96dd2cd07d24b6610e81faa5af114c42652d5a59e0fa2969d2cf00564b460dd8faca59f0e4c1ca802a8c1f124c3078542a23f447c41a52cd83f607fc06b8262a2cb459425c52cb86860bf2964cc11151a377c5bc5009824a402412452c7884e1242962c47b20d54b0e37187090726182436f484d8a0216d442652c188f640ba95fc47b219e2d626b7c5fd0d0a35bc39149bd85ce26f295ec5b5027215cc29852bb88f6198a95cc67908f63dac43e865f05ce0fbc35c83eb256f06847b44b51a2762d4295acaa50c45496e30f925b0c4d27ee4fd839ca56711ec69392b185ce0f9c1f7887ca533140494c51e3821a478a957c0bf04563efa911c66d24454aa6371866d158d0e8695483a0a0d716ec683906b03421ae43328725237f0b9c8df52ad821a08bc0fd457d8afa1a0261dc3e907da0d3461d52aba3922a3292fc35f24bd4aa61468622a54f181431152a58cfe4a8e1af86a8a43b2f0490e8bd8a5431c24015839322fd4a7e18683a2a53b109c24a529b8cda187a94cc5710a514a5e3348d4ea52b19ac84252938dda45fa948c50320fd4a3e14a8e26a51b0a54938528b87ea2dca944d1c9150d490e02480d90131020e041924308fd4a1e56e8ab523b62b9a7b7cf6f1f5b0fb47d683e8a50b1af4835528387d60b9c3325271874249c430d5281821a408a93fc60924fb0a7c310527b8c120a8c31052798a5e10cc7135277810a330293ac6ed0dbd020e27080830a06169c2ac85292387109c8e152718866043429752619586021451f5243960a020a919c663181d47f62b9852aa3eb034c88351efa0461bd408685450a55474e8e48a76a38306848dfc3ef07d546361ac92329a8f10b46a35133886e440a39ec73d0f7d3dbe368863c9a8f47f42b48538994f351c1ce4ac78e123dba539c6850e410e6e28c839b1c4d281e2048fbe93f70df41f349d5851a01fc17383289383075c25049bd83420faa48dc71f082122ce36086c50c79020e04184e108fd18761be83ec88ff132424943dd8da21b6c31e408381060f74334866b08e6335423f8b9b140e302c53b447f88fe0f7466a80830c3a199c501866b239226e230ec47f01060f7433486670c3a11cc8e0461d8cd6329c33386690e3618742398ffb24c219d48df461d88e64704539447f87ba19ac3348cd5010628e455f89cb010a19a48c98abe81070f7433486670cd611cc66a808308fe288c4ea89c10c3a27ea23fc6690cce19ac46c8ac6810711cc4de847f19e60f74333866919aa22cc04189bd0e2611cc3318a211236289c374865d06fe0e7c1e4908a923711cc8c648b388fe47bc4de481d8e761efa23fc9bd01060f7466a881d0cce19a44fb8295074627dc239811b123622cc899847f13fd22ce8e989f8903b020c4de83dd0cd2199c921811f08e6198c40e88b2937b26f48fa8473249547d61ee866b0cd2335404188d9136d26f61ee866b19aa020c33388d91379020e1ee866919aa199c239808323ea49c28dfc6411f6e49d40e191bea3eb11cc8fa8ca70e3611cc7fd8cb70cea0b9c8df8641038649d616184c91fa949ce1fa86f51f66104483183c10a960e2c8b1527195862744042849f158547d68fa8cf324e147d6334866723e949c6333866315e1020e66a83dd0cd611cc1e686670cd226c451f8083146d49962a38ae89a1f189c31084591a1d3f4e1f78fd2a4c329cc8e98a748ec31d84843525f847e105a92dc6db0edd493614686208ef315a43bc52478dd63f3a23fc56908fd491605f825a90970fbc392408f811e07f442581fea4870a544f152418a9626821eec4e107b948ee1d1839f0d7a147c30a86f2a46708bc20b521f87de0f9a463c379118d480611f8237129134568e48a7a96570a5459545938a2a0e7a2c8c6750cbd0f762c88bad0b260f744e58d150f56280a68ac473140e198c5028ffb0cea190415e912513d10f761ee85931a2a29dc5cd91ef810a464e239849e9a2b1eac2c983dd08e634548c991c1981647245cb51938cc629cc53a8ffb0cea190452982bd224b0dfc7d94d159472302c55f45938b222eb41ee85931a2a44944fd89c10c3a1eac511461d852a10dc30e8a310c361ae42fc851b1452151423f461d8c3a192c30d8a290d72496c28d51258f560f742c88bad0b2634542399125232611cc8e08cf313de289c33184c914421244374842f0c7a475e33a913aa38311cc4ff89f709923fec33184910cea)))) (q (q (ReplayFast.packedGroup 6 0x124a3b0c3c519a519560dd91348bbb0abc311451ba00e1ee223bcabf159a2b5423d916c854b19b4910838d239e0fb411181bb054a11dc68742a5854a116223bc02108b300ac97080bb0812473a20fc14105720ec20d9c39903650ff69628bc286c301340ff41b389f24b5c1b085ab037e335497b92af21c611645df86dd0da20e542d084cf036612443898655003a109c32e8fc103262d4498443618a3613e496b88a5113e11dc31486050dd2206c37786110bba1d8433c8cf7227629544388aa70e4616fc2de86a50d520ff41b0841e8ec32a144678b9b16e117765a6906b0b76068423d85dd154e2e7223bc89f114a146c27c8761150211dc36e8b6d14e616e49024b6d97f22db45aac67922752a0683585bb08f629cc8678b5488ef11dc6b78bf90c3a2a023b0c66d25fa1d840db844f1a32187c91086db25fe4bcc1f34b9b86fe34fc89d90cf1f66418c14786890d0e16fc88d4b4da0d62a8c2dd847b219e2d32452c51b09f24b5c5d88b9b0dd2181445488a511522a8c5b7891ba3ae45ca452c1a10bba2ff45b788a51505177627b85bb12361c4c38d8fc10a8a147495685dc903713e437486050cda4bf440d4b9b97624b5c90e8bc1173606845fe8b6f15064bdc452c35f11492e6e2dd8b9a8ec319b43b04bc195462ff45fb8b6f254a2a0a454c8a917812efe1f68d5707d12e961af86a69737433c82887209727115c3114b519b86188a452c37f1a7e105c1cf828d045e0434310871b03f5146e28d84f9114a4bdc4228620954b2fac5d492bb1819246e982862106fa2a92470c5b9219d227e5d884f88ec3496c22c8449017202ec20492f48cb3438c22cc66d24b6116493e451b837e068427c92d70a361d8432c889e914b1c4c0d646598cb2230c5b4837f07ea44ec69f90cf20c63ecc7f384110d0e082c8fa465989ee32cc7b4865916a1227e5dd8b9525722ec45e6476196f22ec42c9c3f52591146e0df84f90e1219b42db8d4f0a36164c3b08679113e44ec5b4489f8cf206fc27c866d25fa13dc89d887506fe4bfc375905b0c3e42dc5bb481ba16e41ca3b0c1bf03422fac5bd84f7196644ec32cc65922e1164e38485b70cda353c0df81a117d22a345bc8c1109ee0d7c2c4891b0d51146e27c87090b6e19b46a792d714e22f2c5ae861d179913e6040881b0a36164c3b08b0309f22c023b0c76125ae020440d851b0b2633542dc8d1d113d19569578654913f2b545538ad68ec3206c040851b0b262bb457584f989f2335232ad075016a281a30ec35f0cf21aa228dc1bf0b56146a300c4cf0921164e040881b19aa16e42c945ff816a030c2794593837e16ac39283ef07d60fa436e837d0b42472c1cf810d2611146e97b866721fe4c1422b84450dba0e4c1ca8f990922168227cc5b9154d0ffe1738660810302041ff8ae515b64b5c23acd1d15990ffe04083ff1602206c565847b20d62bba21cc5b90bb510d6219910287ff206c04092d707fe477421a854708721b6c2dd9103086643fc55392e288734b5c40d8081261a10d69628abe87ff4b5c56784f715d62b0423d8f6d0b724b740d085ff0dea2ba42a2827085d32bac4208ac125ba4ae40d08aed04db199c0d9d30524b60e4c1ca90648103206c13681b317424b5c5e280810a8a0dfc2c98bff20b61afc5fd85f70dda190c8b98fb70cea1c8c39083ef0b7222941f3408191a62ffc3718709086a13d404086050dda1b7c961864322e60e5483283532292188c34d82b11fd63e62040cbff150e10d427d84f90d720dfc97d8bfb07fe0ff434286630cc211d417480810a2e0e7a040c8d511a21484090870322720204251443586fe235446886110a36147482d86bf086610e421a811317f618048a4870318021f5433c86550d49107e3b0865485f30b0432141b3883e187417c854509ee06cc96b8bab261611ec7b681a1246616e413842f99826243455185bb03424bdc1bf872507de3efc1f483eb05f20e5483292b48c3b107c88184330c3a227c0d9caa31d6a06ca44fcbab08f64ae491991491829187660984a18b76176a20fd2d7261e2f3a136c81b04da128468e841e8c070b2c23844779ade2db220fd2d709422e4c537889f11462f040e8837f1ee20e7c1ce803d051a0a3c23b80ef024a1d9c380841f08f2127223bc8a11782416c35f8477177d12864608be925ae2eec1bf86f5073e0e7428a828d20b61afc5f384778bee11da136c81b0942347413645ff8bfa46dc35f82e70c3909c697b86ed0c8614e47db91bc84db09b427b860309ee3da40e883cd0dea152c6a98f6900f207441e6837f077e0e741cf805904e200f42ff48a58dba14e2301c89106fe1afc82d839d0bee2e9414684778c461bb445242938cce4472136c4f70c222e9c47288e1151a0dfc37986bf073a0e7c2fb826d051a0a4c08681130c46188422b871b0cce4c2460881a10c9a32cc23b8602973334fc01e837f22e218042ff44ff8cce189a250c4ff09424b5c96288a98b761c941fa8b6289ff128496b84fe914b115c222864305824b4a446c243082d13fe4468b9b0b761c84539867917322e748a4866708ae1114976911c89434b5c0e88611079a22a44528a7117962e5423d837f073e0e74149828f0bfe1ae427e84ff0cca1c0418587af087e12822ffcf6d0d7e3da410885ff01da4c420d9cbb720d616ec1bf81b30cb2) (q (ReplayFast.packedGroup 6 0x104c12183fd13591bfe1c686e714760fb436c8fb70c851956137832f1f5d164e1fe89628b0b1bd42a683fd12f90f1e5b3841304860ff44c44093878e201c0408093178e16d446e8ae706fe0e7c0868a5e81270f1c40380810b0a2e8c60288db11ae07441e6809317ca13dc98381a10caa2b9c1bf8b99073d16161e3880701022dd438485b7252e301c5aa8c04878f201c2c28a8d078e472457543c78b0a201c1e3899916f2164c5d3809317d22a3c37f8bca951f13dc21b91030a3e05c483145938b0a201c38485b7252e164a2c2cb6d0b0a024c403808119ee346453e8a6508f63fec5cd86790e522a3a68cc5b5253210cc5cd87291c4e0a5456d8ac125722bb267bc6eb19ee29f4532919114e24ae48818a8f0a8a3f3a67bccf71a3246745ca829515b534668e48ac099ef2fdc56745858e1216dc94b880719ee2db440387090b6e4a5c2c291c915d916165b687090b6e1bac04988070dc216145fe85fb16aa2d745e08ab299ef295c5aa8a8e99e700949684bfda3922b6a5fbd1c914e1238e2d581bf0916238c9674bf384c611da5f8c7250d7e0fbc9084bc189ee45c2541c5b90e4929fe0d081fa94bf156c68148cd8b6e4a5a403c081012623344038a5f23b629fc5f8861d17622fca52fcb8116a64b145b54807900e476c4668a5f100e2f049628a8297832ec45ab48078126297c5d8880697371bac7ec4b9588f633ca5b7c521233a043414683b0969f090c8314a8397622e3252fc8cd01262db452f91db1505212e2dd884b07cd2a0e04988cd16da297c5cd8a8294bf2d3c52f85bb0dd621c455c82950bbe176c2a28b6f169a25b25b7c17107452d3e5a78b6f1562295414a8e27233a06b42198b5b0e2a4a6252fca5125822972466c09301021c242db9297119a297c5c191db17e5297e46680810126297c8ed8b5517e1297e5c0887116d526f62dd8720919b1c242db92970dd6024c5ca8807119a2f042b48fc523b61c2494b8abb171a297c5b282950bf626f4835865b08e63f041898e270e2601fc21984b89783024c2db8709252e2e5440388cd23b625bc55d8b8d14be0a547138433253240645b248cd8e1216dc94b8093172a201c2dd90cf0e1216dc94b86ff01262e5440385bb16ca0e341e28fcb25be0eaa403ca8517fa201c8e48ae2900f233437586e10e120e341e283ab075a35bc4038bf92142142c214860b08612e565e085bb219e2e525e0cb9501262f04541cb5515052f065b68b9501262e6e5aa91c915c11616280855b2532340c0988e0d0286111c967802b050e14fc1f385850bcd2e563758b5101262e5452a887114b92e565b68093172a16ec5cd8bc1157240644b64bc181262db45ca85bb173617ec33c89bc975315942f349bd8b761c9c551866107de26f25cdcaa7160a2d8a5cac96515620a545828b5b02360e8a5b6c6eb0aca0f142f34b698ad21bac5a64b518ad22d361e485e68d0315943404abf8866186a552c67911a52a060fd92cd017e08747df40938dc206fc2d580930dd6335428485d30ba2168451d8491071a0e5400e8427140e4c2494c80b5029e02742b481fd14ef05dc29f40938b5606fc37086eb19aa14242e98caf21c6122c51d92cf0126281c4718d8103f928ee3848fc71f59238e09a809303fd23761c681451a59234e2fd86609183006c012814e915313548ab48a588f63fea450c2950739227e7e28a76913b3f144a748918b6a06fc80b476192ca196608d90228cab0e343b783c508f913e621990fe88ef07ec0fe82a58092053a040c081037e0a9427c8659054a020427c81bf0b564b5c66a92af177e1b7436883950b42133c248801d2612053c2b4853f02f6179a152c08104e30e340df91af07da0d3466a92af081109b688689668367039413180c109e5020623b82a503661bbc040827104da224446088e308f6198c88488dc84e30a941388be917d62d545b44271854a4b5c0d986ef01020e341388bcb086b1bd42a583fd133109c615281b30dde02041c692d704e22e549598bcc84e30a940d986ef01020e3413883fd071a1bd42a592b312e909c627b8ba91eda1bd42dc9307154a15140d08270854b0a9427082a5255206cc377872e854b06cc96b82a51a3a22a2152d2d703661bbc040838d083e0a94136802100464b848e783ef224e347445042a5a5ae06cc15284350cf2347453792a316b510d668e8bc2854b4b5c15281b287fb0f0c48242a59a3a16ec55383fd173906ce0d982a5086a2bac471826d0b27164c5bc4435854a10d4040890d04da0a9421a890d01020e3420f92ff171e309c54e92a30cea19fc8b98c22886b06cc32a92e703660ba68678ab8854b0a941748081150e234c21a826d180110d633c92a316e50ba60d9865505d22ec457142e98cf228ec9518ab0854b06cc21a82e925fa19b4227861f0c12181c15292ea85d310d41748081175623a4136838d25663052174d2d70366195456784f705d110d621a8477889e4bf43369144886b4b5c21a808108ee2e7c45e847b205e09b45f14477886a02042dd84f70ec211dc1368f6d11391d8621a85bb257e40ba23bc4f71eda2ee221ac1b325ae195421a8bb108ed10d63b086d10db621c49718fcf21fe151421a48718b762a9a3b0c76117624b8a3b0c5bb2566433c5564655871a1d82136c38d083e4bfc333826d21fe1954310481b899e) (ReplayFast.packedGroup 6 0x2045c2808f1aa60c4a0c7c35d04da0e340c792ab15d5063e1ae826d072a0e4c36e818f0b6a11d42a2852b0a52050c21986ff251e20b442046ff831e09b436e85b508ea151429581430a520d741c6839308864baa23ac6f501260d74136838d15de1b740c785b515220df437f418f831e0d7423a91c9173229c223ac18f239216ac13686dd037e168423986d10bf60d7436d865f0cc619d431e8a8a831f17ec1ae826d071a0df4567818f21c22b6a0c7c26d071a063a1aec26d072a0e4c36e809308ea0d742da884b0a8a14ac29481390286226c2a684430ff64b3a44dc90d1081212e37a884b08ea024c54e835d0b6a09b436e8abe909711d4136838d0126186637a8b0086bb11d4136838d011e0d742a391d315a9183e40d860e88eb18641368475072a0e4c36886dd0dea16d42a290e90a5614a40a18841888600aa23ac26d0736186423a884114de16ec37a85471aad210623a826d06fa228223ac26d07360e3430c84750dea151c8ed8aae87370e341cd818e8dff17ec9464619811e3f142da826d06fa1b7404986190dfe0a54530893d04860e7c0868d030a8a178237fc5b50bf649c230cc26d011e0e6c1c6809319ee2b921cdcfc50b6a0e541c986dd113606fc2d085d31502281c0a180bb016a00ac131848b013a07f2136c39b04da16d41bf855922ce340a22cc6ed0dbe10d6305917a873709b442592ab109609b404788d106ba17ec21a845909ee1afc1cd923a88b30e645fe8a7c886b212c5fb826c85f3183417c435d8dea023a136c84b06ba210413685b50dca227c6798709128615142808d030a52050c949893286bb227c136814507621dbc0db85b519e61162136c84b04da2bac5e58435113d0d6e0df83e884db212c1368a3d159e227c5f88adb172a227456084e115d909b64a1889f109633cc384826d0756241414686190dce192c1ae854b0fde0d6c4cb435d8dce229c5e4835b900e164a136c3fd113e212c4a18b6d04da0ec4379864f0c9615fc6798a8f0a9624d44cd84e116dd09b62a2810d026e0ea449c826d0de604dc086857f0bf6192c37f84f7221a1afc3f8838907ea418c2088d67219e082c1ad835d216249ca37fcbc90dda1bfc0db8c710c8a150486b863c96db250c44f884b1776058409b83b10ede06fc5b64bbb97e22eec2a5898a951f229c5e486ed0b260b242c249438dea227a136c26d16b924e649a910d14e124ce7278ae891c716d42a28cb4913f212c0498aef1096024c0478c13028a0ec414685b511c5212e5f98933109634b42a68547151e16ec4a1889f12712a3e5f98d2d0a8e153442589330b76250c2dd8a8f1f8a355e8678a52951f24c458292c5125d250e14a872507de0fa41ce81a11fad227633c8a8e90972fcc1c58d2d0a9a212c44e91dc90972fcc696854d0a8a24cc1c5884b0b6a3f142808529160a10cc981894290972fcc696854712660e2c2dd884b1f6e29cc39091eb15a534b637a8bf292672fcc6968bf114de16d47e289330a022afa537d1c91a3a29ba696cbf307162fc468e8acd1f8a34b25f8c1bf17e23352499cf711265354e44d81bf17e134b67b88946957f0a5455f4cf796024b145828aca97e7023c2808bf30b6a024c1c585bb19ee2afc14a8d19a19e298267bd0cf15792afe1d1839d021a1aec55f852e97e70e2c0498bf3011e1404372809307da2efc51d82e7255e1bb444d8bfb17fe1a144694bf3837e2a325f8c5d3177d0e2e5e0808f1a3a0e2a22ccbf1053a0ab422c4bf18a0a33a42954bc1828a29de2da85be91c7140493c45bf8ab2340a2c9c29d055a00aa2c2c60b0c850e2e468808f0dea15342c983f5224e1612138c40906aa0d44320408f812602041388c0917ae307404786dd06fa1b6c1c9838b17ea13dc83590d513790e2e60e81bf1a3e16e45398721183619d47b7408f84e2024c0408c09170a30746b78c1b011e0c4e8ed8bf4811f33cc47c81bf0b560fa41f68fad003600a466a85090dda4abc2e885a1147636cc24886e7011d09c60498313152209c48e48aee8627024c189838b0b7d0f1e2fd86be8717024c13888dd01260f1c1388313071606845518a8c8717024c1e38271062617ec54684f70b762fc2189c27111a2063e2d581bf0dba1b441ca8d1f0b4217442e98a07017602d45f988e309220074984809d03fa063c53b427181260c4c60985fb15220e341e38b7d04e22fb49788d6f11d60fd4867913b0d7e359c20884130b861a241c4838b06ba42c41e08d9302c605ac28e48d1837e2efc9578cd4900f142c30592748627024c5e083130b7f2a1c8ed8a608627024c1e3838d06262e3c1fa880686272f040e88d19235e473c0d082e71aa60fd465b872519ee2a8c03e85bf0b7a0a34468913b06260c3c713919d0d1234b26a9caa316e534b6066803b212934665e0838d07de33dc3b781a1036e10241aa835115463f9c3208bfa99ef0e341d8810d026e33dc2098725048634562dd899299ef25c473f8b7297830e340df85ab235e0fb45df83ef05ce4abc2cf8473196e201a1e3c093179e0f1c68a8ad8878f2d9c1e391db17890f1e1c681bf235e0fbc1e34ba78776104415e90c2973329f42fd8bc096df2db45ca83fd12e92db61fe898a84db0e341d8810d026e09b2547c64f0d4d2a369448ae491bb472458048d7886e2dba353c6190d4e0c1c4694807971e))) (q (ReplayFast.packedGroup 6 0x34e449752af82b214fa956c13f0ae614b2215c667055e49fc7be8621075e10ac028812b00554aae36c859d0b4210bc300529f87760efc1098156a5331c1c2d58d4e926b1b74368853c8f971f2c49a8547126129c653d8a910a9224f23e5c54d0a9629c22e2c5c5036240ac3e5528f87f62cc2946c67d0a514a2617389b2a50f11ac16f527d8a1a14fa87dc70721f535562538d54a3630cc48d8527b993614e293cc2f5010149ce10c80e520a949c60fa871c8e0b10740208704a02f00c407681d3019e06c480b8066a4b708548ae523f89862932093c771200e049a91dc4bd0842117a919c5d90416103a910c10119cd487e04d801d0921487610d818104b91da60188768a423106c28c843aa3fb036c26484a701360074247518b8b4e462a8facf0107723cda474c1bf247d20e637591fd0a8a21d4474854723ea20e4436928119c948167e287e8a3eb47f42a291ca91d347d447088e8a3fb1bd48fa90cf0dea16e437588e99d56156447451f58dd622228eed1dd1e0147ae26282690f3947862da813923f903ce07980eb0a39477631a8720a3a7431c03350e388a643fa474c853117a159c32c87fe90eb438c4748ce910ea472e4708eaa9b4f369c03451bd86fe0efa8c8c38707e20eea8bdc09b065545b6333916788a641ca8afc16322bd238e04b88e2895f16ac25751578cde22aa045c0cd011532660658c9899f7169467d48d18b5623428a2c66f24f532ee2d38cba996b1c2465a47b782ce1eda6f5c1651bd544d6651845e8f3b18d43ce90ac9b0336040405133a53e105a898c3091ca5446e1ba82a705c94436155911ca213187c93f9064a207039486d510185ea0faa874c56f2331438627b90d5822e1472869c567033542de05f80c10d3542563489172a0eb0d4c35b506b8d9e1b440855051a59e00ac09481bb0a1a3ba206ac0d50139112e303844b0c3d235e2d588d6a08f199c22d9300a033158c3225017a0561d12808c63b0dbd235e46b85a1190a08940624bcba59e2f2a7f5c0e105c53f660ad819c9faf40cc10e822303f92f2e2da867d179600aa7e3d1230c7e3efe3498302963b02d458e4faf8432073a7b7c051029d3d0e01581bb25a93ba60ac810a9cff0ca4195836f060539c610e8bbe99f7171c67d4de99ce237dc8698de89b031c2453e4d67860e26ca6abc6ed23c1354e33386209a6308ac1f448d1837a2342696c38d075933de110810102bd33ce213802a85df196c1774cb58052009438381cf2022030463ed187008d31c6216848e90971b7436d884a98330d5434f4b99973229825f9c5ab17e52ff6286810a97e714440de8bf317ef18042d04bf38b56235c2ce8491037a3e625f8c1b90b392f2e54081310376042c0fd818325b52afe1fa8abe97770d1431f4b99962a415c5c74b958c421b6c303860907622dbe097802a96db0e3c1c8802a965b14dc29986de965301648984adb86a60b12486c90d25992afe1fd8b14952f0fcc3924a8fa0da0ec41c7802a951b2d243428b44950316d433e802b026214aa53ec5b11a6129be09b83b2940f3804741816f1d95000e02d800292870fec583493981fa03fc36f4933816e0304131425584aa2cb2486c21f03f5238e2db8c7c91bb1c540fd48d78b56166a468c5110b3922761fd8aa0908308ac204460f8a7e306429c44f18c96193c57d418f8dea063a257c1bf0b41063e1cd8841095e23440c786e5010216c444e8b051dc614047e2882d028604c429483cb11ae1b441c9860f05763d0c77484f108f62a3246bc433113a1c2446b92891c4e44042788295252611ec54b8ffa91af2c0c57292b3159512be04085b10e1248e4339818f095e4a62468c18f0aae0202453c0b50166102244fca99052a2bf244ec8dd1539226e55e829514c1212e21892ce89e329b414a8aca89bb13742784841831e3a4404046a7886618762af84708b030d1c204418f8dea063a1e3c5930755063e0c7839b89d602020c7c18f07360e34364837d010216c438486ff0ce61c7430e85810d4e4a2427b9103086e0f1c5db46a795962c045238b9515c9187604086dd0b6206fc68f85a10b9617242f6849103fa281c00e80b5013916065f08be3178a17ec35f86791ff61604553439b81021cac368839a831f020437f86a7105a210430e8bff09ee063a30ec6ff0d4e2104040882d09d6212c8998a6d16b218745dc484b950e2e848ce829511ae2b92420c6ff0d4e02045f08b9f105a2f1495984eb17c520b62e38cd48ff72a7c14a8b028dff137c04046a79ba2020233bc1b7255d15de146861a89cf1ba42b0439b8aee3f02189c3f51bbd063e5f09047176d024e32486770d4d023e27384d7018902061898545031e02040478c0501261b741be86d10db60e34573839f021a0e6c5e384758b6a14aa1cdc5450a2a416c60186430a7e0d7615e8155077d024e189818f0102023c0498c0906ba238c57385b5071714048f7435d8626063c040808f180a024c6048bc70a9626541fe8ae71ade300c376837f073e14548b885f70c860af47db921f25f10c4e0c78081011e024c594408f811e063c040835d0dba0e341cd83130b6a11d21aec08f031e02041ae85b51aa614041c58475a3de4a1a1aec08f031e02045f883138dea151c5af91db177909b62a68980811f063c0498081170a023c1fa839b224e2fd2047c18f0126) (q (ReplayFast.packedGroup 6 0x1c4437287170dce13ac1b886b706a60b7c14686578cae34fc56946578a8e34fc5744121a2324a3c03a91190242192438886e10dca1c5c373865715b22c0c1b884e10d6e2b2c1a98d3116020a348ce465780ea446409086490bf24c5c8258c3d0c5a195c62f504b82c200c403587490e72154c28a904aa62f1c4437086e50e2e0d4c1a286b717c614548b8504b86fe01d488c904b0241195e37086e70692211469841218dc61b8437286e717ae2bdc09086570cfe4c5639187518dc61b841fa8b848caf058437186c90e221b8438b8c1f0cae0dc43a886b70e9a0d3c1aa806b07ce312c978c3fb167d4a3e2a280750dc61b04363864b0c9a4bc42a385390b724a3c275872507ea2e0a947c6e30d921c4438b8c0706e21adc1a7835507ce4a3c39252f18dc61b2438886e50e2e1b9c9878ad106e21adc1a7835506a60f9c16f8b1f051a42fa88cc54525ee446497853138c9a193c497530f8dc61b949878bd18c9a193c5e8530f8dc61b9497fcbd50c962f6a88cc54525ee4c1408686c10dca1b1c29f853902b644647c38f6725fe193c9879311943a151c504530f8b721b9c9878547023e2bb2987c6e52617433c5b252ff8b721b8c37292ff26164c368678b5ea6171b8c3738547023e2b9a97fc6e30dca280c2a38a16a5ef1b0436384cb0a714bc603a8545260a043437186e10dca1b9c9788bd715ee047c5138255032e056c88c52f18a8a4bc4982810d0d8a1b0437086c70a7e14e40ad84cb223245cc7c392fea5e3151498292f125ed4c1636086c700be14fa97bc54525ed4bfe97992fb8dc21b9437392fb0c922f8c08f8b02a5f71b8437286e717ba047c57e52f78d821b1c29c84cb0d8e1b047c3869ca5e728b43248a32a5e3151408686c50d821b1c8a7853f099a056c88c92f10dc21b9c97992f593ea047c55e511984aa4462979c6e10dca2d9a978c5450d8e1b044708538a2331c6488c8200a5db1b8437389a902362bf2908c03f24214bae1fd872299cf03ec6734fd3864a3f4c8e752e78bf645c2629c6e518a54b8e8c2859aa5c30bdc1f640a18092028296fc295217d0ad615a911ca5bb0aac96dc66f0c4134c616e82df00ea0f2a5c3c2251a612c3e2848c7094b7296c5c382eb161d4b4e1c1839ea5a30154068832f0c651e6e20683330f350086014802100364bba857d0af0ea94b363278a20a01303ac1039008a51b16d494640d580860352964c04b1a854b162808d030a52014461552c380a214a295fc3fb070e0f5a8dec6790cc14436337910c9d37134c6ff4e33a37a3a6c71952b98cda189a959c0fb01fe1672949c5b50a5d471e1a79102a37b07647194f339e6618bc77c5081a10246b22c2c6ed05f216140154eb387f62c3a71ec4c5238d10f601a841d093610f4667c0c900d131b6395856d1f8131a66368ccf03b231a2636c1d703a631b2719ce3d03a638ca3cec26f098a1e7274dc1d71d6537fe1aa869a9be337c40ba81691d3d37be6f7817502d23a6a6f7cdef02d637fa8c4c0250291021e0178086a2ff03c40d850afa3120d92615c0f9185541b621084bd08cd411e042893c9fab08940e34fa780f601e471841a384d60c1c0d14c6182c638723acc7410eb12ea6337861e94332864491824313e129a606e8c6094cf08a47bc4a65a59a086c0fd4a63808a3e9a51bc045029d26de06e8262925f300c5e885471835003e31690af0f321d44329400d801a119c0078797802a1e5a39ec4270c011a3e39e868e9237015c02c83be90531c4c192465d8cd60c921d0d05322b9069e06890eb00d1041e02981a70575037e48d8a6d01be1b343768a690c9619345338a6b21fe114c8bf40df923629b432e8a37105224bc535864f0c9a299c53486e30c0a0be41bf80df0e1a041c086893920ca0e82083c0df0e36041c2df8a62820f246c536892f14d61934534864f14ce181432181070c460b2c6748470820f037c38d870d123629b44978a6b0c9a29a43278a670c0a197451b837f05f21b8c414845720ca143436f8107261240c44db40df923629b44978a6b0c9a29a43278a670c0a190c37188292212188428682c90596037c36f810319d214fa497c91b14da2994534864b14ce199c5d4927f0cba20a4836892f1faa298c2808453208e14fc29680f921553f5648d8a6d0a963f52836c07508e2419428692ae9fab246c37a8a6c9753246c6748a6c94cb246c536882914ca1b645d486910d2633a47c3c5390a7e08a47ea4ba994ca1b6432e8a370c820af41618ba90a8605548de4ba989de246c536882909b603141148ce90c89299648d8a6d0c7a19d48bf85010ab2348c29c4a5180a60aea48dcdd114ca1a041e4892f169e2942340c6eb1751197648d8a6d078a19745338f870e5229ac324868114d13e1e48d8a6d078a3e1a32ec3c5055e0eac36886db0cba1c4c310491b9052246c534864b0c9a299c53582af0cce3df431084530db6298c37a854b125e10ae1e1842a92374acc533864f14d6246c52882ad23ae1b9c414906d125e01d41e180df0ace45cc23886450db21b6c0ac9292a56b2db4015812b075941b67b892b492372944376891b22fe140495685590c1e04cc424491b92361b6436986db0d9a41b48bfd2b914c541b6373882908aa41b48bf52b98dea151c95ac4eb14c94ace41482af0c0a188c22b844508a62db453183ab0786) (ReplayFast.packedGroup 6 0x4d46233934f8c5e38aa9a6ce1b26970b6470e5349860e0d9a40ec62b264635dc40e8652a38718ac32d8486a25f01ec89750b39c32101c7084f7f88ce374e00a90ac991b38843cfc4a523850b5e16b8e1c8f3b061470e43cf859238720c2c1851c260f3c0c081011c22083c70f88a71ba506161018205041608247088e291c3e33dc0b081851bce388c3ce9083218a42ca3cec4071c321e7c3ce8e1706a20b241668e151c3610041358307079a44b23cec4071c32388c67b81851bce05843ce87b51c591e763ce8f7f001232329a3d0ad1c454d1631a841b098a119a9a1c31d21214d06027814aa67f152c2a68bc6944319ac1ba8a209ce72dd42a38b5e9c6738cc739533d957e3acc7278b0d87ea0fec5864eb387ea3aca99dc69705c937de7688df702da3a2299ccabf1b2b0fd44a1854716170fec5854c69993e31a46ca52f58a8e047c4f64a71a5ea2d9a4dcd023148d24c65298a570a8e29823e5c7cb14e124ae0ad819a922b245449589b9023626c2495c115022e28e248ac931122a047c4954bf18b562fc2976c41b1aed35166f18dc90c6a3512029c05308b9352602686e30dca35220a8c05102a1352621392ec9a7b34f4316862f1b9934f66a4862b1a794cde0878c2ca66b2e1c04149d38026117a491c3ed04460f9a2c9c923140a046c4e941cb844a163c0e543af8b260eba999c50124e94cc62198848a65f16dc0fe532d87e23f8a995c2af0525336e2d6856b19b54ca62298c40a64f00bc2408ccea64b3b2c0b48e9ca223444472a51b38da246ca991ce150c2a388283fc1d5049109363c3824d1f293f5637585e69a1f19b46874d4f854e29ba692c66b1a9d337609681590aba066a657c0270a1e32bc7ea859a889b41fc226850522c9335e66b82f725dd335e01581c525a9332e19480d9013528861538324870b0e14088839e89e3159c692412182422b621b0c64b134d0a462788af10c9a2bd2090c4371595046681287c4821f043c09083610a32046408d86f3052118de035848124750a4637085450dc626945109071135104662a286e30dc21b9c08c8af7144241c457e41198dce1514371854b19ba252a087c1210dc21b94373810f0de62b62087c36102421b84372811902ce05c40b9810f0bae0d840908ccb1a1a29a462e410f8a8a043c37283610dc22f3c5108bc90dc6393c5e3410f86c2048437086e5021e04663798988821f15141b08a2109d64c8c08c810f02421b8c37086e5117e2f5c5f1854f17ba22ec3e286370e020a4466b46378bf2185c2fc841b0c6d4c8e09086f299bb1b9c37089531442393c4a64c698242366a1b0ccdd06c231a298cc48100d54c162eb84f286c301d42a2836103a2425a976c4a908b9425e2388ced81b612c47f0436182c2048403a8c5d006201ac3a487370e8640942a2810d19da4bdc6e4847101b648ec2588dd506c23f82634c07502c2048462e803100d631a43a190251baa48ec6e44ced9bba48cc6864c6988e633740868719040201d42a281970d821b1c63492210a7131a60b0803100d61d1480390a719ba04846348ced01da1f9464580c9093a022266ec075212e05842a2810d0d821b1c97693050a7e060498c8d8d188e00c403587430e8a4094803923b1b224c9463d903f19ba4c8c9105325899e355298cc07502424c640188c5ca633151436386c10a7e060403a9319188d4c8e38c9322a6331514090909725da14640b0806b0e86409498c42db858a0b6a1b0c7190dc61b9421390a508ba165c1b0532399e207fa98ccdbf25ee372407284f3247612946ea530f84264572982c54502421b04363853d0302366a976c5eb2609094e38c871104a6173c2fa5119943e047c5e75097824213bc0b0807518ba00c4035874320824464976930f0a8a425a987c2030436457466552ed8e221c5c1b886b706a60d546a282e31b620ee40c08ccaa2330584090807518ba00c4035874b209a151426d84ef0d4204343888717032e343402f9119018a0dc46bf86b70f160d546d851198a8a04340ad819698bf0fec39241218a8a1b8c37086e7024228841368c5f261e4464976530f8dc61b84372928e98bf317c388871706e21adc33a8d23260b15147c3c6c10d8e14e262fc545144209b462f93190a8a13bc84b93050d821b1c0608f86a5f71b04363821f043614f284bd30509b6031262fc545260a13ac97d8c5f19d609442e6909698bf4c1438c87110bea173c7b3426d8dc609b42a5930f09d6317c4cf93218c9a268a987c54b0a8e4c6c325899484db1b8c372930f09d64c7c325826d178d4c7e5e4854d13050efe0b383bea233446457b864916054c764a9829513494c6e2a3854b132d4c6637186e10dca4a3c37086e72232454c57752fb8dc61b8437286e72116317c97d8929262f282c08d89d898bf4c3c327864b18bd266e2a3854b13354a3e5eb8be30c922f7288cc6e30dc24bb408d89af0c92269262fc54b134d288698286e30d8a1b0437286c70c7a190c29f853906a608a4269815f0032009c062807308e222a422e41218d8a1b0488c81210586190a090d11900ea1b84373812114422bf45c58ba786fe0fd469f828d174d28862a287190dc61c4437086e50dce317c9878547251e24bc578811f1442095c8258b7ea51f4c3c38c87110dce193c2788c0d023e28ac12b8b89209723842fa4c5f80ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4dbc84341a3836a1e4408281a31c360d1470b83431c3209bc9a341b58202384408281a31c360d1c70f83431c320f4c1a28e1704de07e4061810901d2009c84d902b05e606d432d935c8347388c11e8e170346379c02a81011c2204141a88e1f069638649b481f9016a01e408480e90502131487e8c49209a074419b840d1c262d0c70e4337a6d24c8c71541a382023844082823d1c2e0d4470f834b1c320f4c70f80dd1c2610349b481a30596385211ecc6526d207e402c81011c2201e4084879683f3041405a81011c22042400f80a3042208141078e291c26387c52580dd06a238b46f38e171c7a388a082c01f050207e4062935b020a38b463281011c22081419b8e1700b2040470880790212007c14081f9018a031c319877f047a38941b58e1f01d2009c20583cd036a1e562bf8496847b388c0828e2d066e385c31a823c820b07e41b58e1f020a04040138c190c52388c11e8e250f6a1e5211ec01f050207e406280c7066e385c0808e11021212f400682051c2603743998de683f3388c19b8e1703f21e7470c84bb00b204047088079021208f471684d309a238a471282111b7908f613784bb0202384408490ad0c6a1e6489787c10422318c7148421099e38920fcc337020204149a884cb0992168c0fc8de701a2033c70d8e1302b2136483c41f99c22132471284cb1c52160c71680dd03f2190406e8e131c2e388c31a8a0f047a13645f3479d897604243ce84bb066e385c02c81011c2201e4084863321fa421c3bf900121061ea47168e230c6a374c631c4bb08cd1ea6074802509a6134471490111c490dae0808e11020603a401283ef23860dac3bf8c6309a613443d48e2898c70dac3bf91c326a2040470883ef066e385c0818025210218a47118c63041e0424074802707a644bc9b7c1b5097a4d762bf84971c49420634f91c28f5338947ca83d318c51e5624b84910b5216721b5c10323860404708820f00f2042419b8e1700b24d44319801f050212ec06290811c521ea43ca83ef004a039442c8e131c3610341b586a10d3a18a484c8c62a6a3007c14080c721b5470e00f82811c5a4d4406380c50996470a631cc631c314d4671681011c22083c19b8e1700b201e40848c650f2f421c8418e230c6a1e5c23351c38e3e38a2632c4c51c45318e1f48302866f388c6318c65020a040c01282c50c7238b431481011c220cdc26280e9004a13242658e251c5238ac210858308ce470c3dc8e19205640467ca83cd06050cde00f8281018a4d7400f8281018a031c0828103004a0b140808e110212318c63286391c5a131431480790f3a109214cc0e501c2384c6f381692301042619b81091c5a0cd49b54109866e0cb401282c50532388c2688e250842134c7148337015a03a40138019003e3194631862908ce1ee48159011079a4b3c7ca863902123842808c32d004a0a041818e19067236262058e1e85330cdc196801f004a0a040628d89060638641978e1b20220a649ac501186f21a626c4c32d003e0cdc0138019004a319463192cf0a1a0b1431cc63920210cde196801f004a0a0470b833f06620cdc7168e1b1c32362417e8cf50d35362670b833d1c3e0cb4140840b067e38b42688e251c4610842698e29066e386419e8e1f015a03a41e683e31c223e543be908326a1061619f8e2d050213346c440a9815206129b6c34921b54d2e067817500cd402e0c190bc85df0cec17742818502386c805934b1bcd0a06715900b1bce037470982811c2e080c19880d31c4618bc9b7800ca01738ac1408e172016033c709821b1c1e08749af500ba6da0a0470b82031c4618bc006833d1c3e4dd49b9900b23014dd610e82271c2605a47075371850e0c0a9b6d36d210238a29b6c28126da385a9b7c2811c2e130c714936d845208ac9af8e0e8503080c1408e1301ba086410f821d1bce38447148e1f00f2387416682c91c363854068833326d942062618e2285034204140820302d2033c7078e1d044e088411482c9059a387c7088e291c2a386c199807926db00cc71184c304ed0a06140936aa6d3034c0688e1301ba379a140c0bf1c3a0b441648de71c2a4dbc3a5904d26ea387c9b48e0f0436384c8d581a51c320c1414053699c3a0b449ba936d1c524dc482093691c2608646d5915aa6eb4dc482093738406089c1118e0f1b56055a9b8c74326de4202991c33526454dbe3ec936aa6db08ac10f93691c2542068408de6a6d74d9c70d5369a6ce02fc70d90af9bce387c2068333019e0f3c70a90af060a0c1c70c828185020bf29b3c2cd1c394c8e351836aa26b02b4052832d08424c8c31486971c2a00cc89a5323814a32a40199358903b388420d881c81bb0374840c2d11c3903769918e1701ba017426690811c3241ec1a78e1f03564d961dc8e0ea103385c7158e230c5e11ac710908121314c8e2358e2b1c2e38b49b282d726454d9671586a326994c8e70a9323001d4d8e1a2834726c3385c9afc3b91c3d0a6614c935d81c2379a14cc26b051a388c7158629018e02dc019806919521d1471280e70e62386c18382992646109c2528490a25b0cbc18387c322594d6e0728e12a6b338741648e14a6af0b5c70a5355802600540ab900d0ee91efe3de87bf1f3e40040ab80110ee94d4e10483330ead42a60c08e1c9b130cc419b8e1b21523862214c4291b11) (ReplayFast.packedGroup 6 0x26011805f034612f40048e248347015c0548e1706624da414c40098502415402b80a91c2e0cc406e8de726d238f47168e2b069e18bc70c90990f3240b43e0874308c60024649402380ae02a470b833101ba379c9b48e0f1c3a008c31481a31c5a1ccc2618e29001a17ac1dc8e1f1496441410ac645229d068e02b80a91c2e0cc49b481a28047015c0548e1706624da40118e2d034713141b540239c1e015c0548e17066203746f39369050238ac31787f923621e4c3c68e251c5200340118e19213240b43a19181192a372c2348e208047471c8d4802309c21802084d34f0e6504162c781c88203015484440a981520d2c70c83531c5a015c9b480dd1bce38ac35183cf1c2a1f34080865b0f4e3894862879f034502a6030828120aa38947118061050202a43c78e288153018471584bd00ae4da406e8de7050203142668e2d0c560cd43c980a91c3904061979348815302a410a8e0e80af386c715810500ae18bc711405781ba379c080805f00c2015c70b8e231c3a0b4c70a8269006601a43a19025205a1dd40568464820304141338e2d01ba379c140833f021203140808e23098a1cca084c33f01ba379c25d81090e66388a084c0dd1bce042402b42678502007a12dc335210d03769a680e101ba384c02e82811c46096c1338e2d099a03141a9834f06aa385c70c8e1f213243343d391ab26ad099e7118e2b0d460b5c235881c84b70384715805d050218bc3158e171c5a0d4c86d424d8e8643241268e1f059238543a5904d08c2386407291ab1c25093605a82c91c2a0a04162846104ce44b470c423d818e01a20dac2830589061e0c4815e8213033c0848e1280af061c70793691c360a0403181011c46029c05180a500ae38a442c80611c2e18bc9aa87bf08cd015e0c38e0f00c6040471180a7036a015c23280610c5e385a0dac7bd0f823e7c3a68c4522b5061e0678e130502058485e8dca8203379c0678e130202042685480030502057a080ce0f26d24d8c70d40578502031c9b48e1b26da38b40628e23099235dc2108e24803f039c9b6400d803e0a04006834910b1007e03081011c2d00367098e1b0202385c00f8de7001a0cda00fce131bce040470b800d0212015c678801e80af0a040068dab1c221f0c02b410982aa12ec14085e5011e32fc3f1863b1c4612f47128b0f0a7d04061dc87b51c3d015e05591a70afe450c3b5401f9c4a12f4711400d86a60d549b04003804e388c0c38e11000612ec26184bd1c5238942cb848f09be33c2001c003003e385c71181011c1e003402b8e2d0c6a0ee470f834d1c3242643cc87c11f2e4d147128f771c41015e00f826e801b007c70b81011c1e00341268e2c801b061c708800d1c52165c712857f003e385c71181011c1e18d41dc84871c3e196c1a68e18803f000c1a58e1900f604241a28e1b26d20404707805706a2387c109908720a603a400f8e131b261dac63082d11bcd007e06e8de700060d1470d93690202383c1a88e1f04260d2c70c807b016a003471481871c2204240748d9302c2372c07a81bd1ef5000e0068e29036a0404707801f0502326c2658e13018a081c0708de702d2388c0848002836b007c14080c70f1d00360068e170202383c10a8e2302124d9c70d8e1d26d20b441648de71c2a00cc034874d036a09dc3e086292229003612d8e1305e6386c711823d1c5a18d40808e0f0212387400680cf0849003610a800c84b70bcc70d84010202383c140825b07723622200c1011c1e0d1c9af425b847a38b41798e1b030e38440dd825b068e1c7c70f425b85e6386c0718e23047a38b431a81011c1e08540c38e110212007c14092731c4a1e1c12d81610f7d08f61798e1b0202383c10a81871c220424074828106924d4411e8d930c6605841dc8e131c3e038c20081bb04b508f60c38e11004e009403d807d1c3208f4712463385e6386c1a493510202383c10a810901d2364c0b48c61084b0b646f3436b8c6a0032179d3690202383c10a8e2302120a669a7800c847b134418181c5092d061e0c38e1f047a007c14081010342009c00c840b259e2ff20c3c1871c2e04049b2423d847a38b40c3826f9c2e0404707824d86aa4d7a11ec1871c2e0404707820d1c46042431a84c5049a0ee411e8e1e849b388c0c38e170c6a040470780e9003e0a0413780c7018a0ee426584c91c3e38a471287c3049909be71184c5030e385c31a81011c1e083403c8057021243f41b490010f823dfa0c3c025030e09bc9b48e1b068a0b12137c18704de0404707820d00f2388c08482991c5a38741688e2b1bce18ac2124299830e009456d426f9c4600942628adb1c59061e0d0810104de0684179835106d60404707820d01d2007c14084cd22060314709829901c21d0c0c38de686d704049a8826e85e706840808e0f003e0a04137835305e612ec06280e501ce03847098e1b1bce0cde0b490ae85e704040d0826f06a64d4431481011c1e083403c8e230212387416884251bcd09be83583dd0c7a1b64085423d868e0d3470d8e1926d244ba0fcc3b91c2d06d608484611c3201ec13b41a3992a3882082d3671c2d04067118105034638b41a98e17069e3864137810902024d3c3ba4101820a068c71683531c2e01640808e1106aa387c1a78e1907a60d2470d936903f2030c03c810901d2009c3c890cd2056)) (q (ReplayFast.packedGroup 6 0x3f8419142e985d22de450d82371331380e0e98fee9bef0aac27f4df19072380a6f5c3f321c9379e36886c90dae1b749b843d7a1de0f5c3e7900d213118fe36d86d10dae1b74143912307f218fa6e9c12d027a00aa55cc205157132362d38c8c815b0394056473f8dda1cfa458c20511611efe01a87be9b9710bc8514dc58dca4cca657c48b195d36f603d92d09867087c6194af9804a2be20c7c611031d120e25e848295ff15cc57f4dab8ce2486a6d1c67121f515f61e4857c88031bb42004d9981ce002a6c9c21b2015353e1e18d4e94c705e453142538ac6094a667c02f199d29a60bf8a689aab13246aa4d8989a245a2680c16724b5225e2ac8896997f169c680477583e21dd2624c0771f4d08861108ff08f6f03ac3db48d78a12235a5f9c66b1cfd2c060318dea95f300645f94af381a232a23e4c0190f912bae337925481c702d40718ae1a6760b8a06bc0d722dd2b560278fcc9573032c83f4925829205340288cba810f0c2404341ed844636ca082c22501f607b40824619828604c421a42e985d208e412189f285d324944b6426f8c322c0437a826f15d60ba42dd8ae10a1218645808c49157215142a38ad5167a169c57c93290c962bca55cd1f90c332ae430c868098a719ac6294ac7810219c45634c618dc641124a7c27b07f118661378aeb07ea433c30c8fc9129d18661378aeb082617641e48618989316e41744aff827a115429647798e521de2137c26f1891290e221852884df13ac57f86f304de290c1898ab894ff043453f426f95fe09bc3278c60991f1bb428085388d871ba47e046a58cfe1a922bdc57b07921b0a646ccbb0f3e3402632c6712109318e37190ec815b13340564c61a21a2bca624cdd11601311637692e5099a45ca319c6e50c653066500846107cd2ff65fe8c250d0a309a5fec6790cfe308a5f8d3251c012e4e2d4866d0916112425c4b438ba62fc2306c60d06052ca60fb900284e719fc1394b0f8b6614a256dc0e304c52b3629f80f90c1d179e2b485e694df3b1474781691bf5283e77a83d31df128061a882c493d3088c2044983826e13c23acc5d908251cce01d843b0eb2022231dc05b0e6518e631d8639050a0e5a4bac4d30d3525ce2698c1891e3081c12448df82e21f92458c16f202d216608a811b13d1073622792b8838f071c0e682250b35207600d802502951f7e05a92448f9b050409784348b27164c3e68117023e25323e6c983022a2b4a3afc5510f8a1d7c812878508be02ac05382488f87130c2ec845f023215423dfd233218e4d2a3d4c0ed0ed11e9e25f8dc48f3b07f402481fa8f37013c02581fe8f33328c91d479781fe48da1d7c3c30b5a04fc29586dd0a0a141c1d74793849630641f347918c3e181c8b2478fa5c63ff23c6c0fb03911e1e024925c8eeb035c3b5c04901351cfe2b3853e8e674bb4262873e8d6b1ca480a4669878629ba31ac7a50c4516be334872d0b5d18ce39688de8c4b19ac15488f08b1f442493f87a520ca4c02243cb6d0761119631186db076110963028b928803182c31e43cf8ce20caa1b5c55f0a810cfe013801d02910cde19b81170236275a19bca09022a2b5a197c32f14020454566432f822e046c4e642f38992401216bd31b263d0a662678f64850725cc4ba854712f50a0623d858a84e71924352426f95f2193457f42679be237da12dc55d1a0509361c8812f116108f6229852d0db243fa109c66f0c4907e61e1911a83471b343678d10830b16d42958469252504261598147076103763388080818f1c2462940ad86aa368a054c4a92539008e069825a802b0fd41fd8954801b07643cd400b86921ad2004c4a7238a350a001c00d1c2e4d9c0068e17002a383c06e8de70016384c0b48003015a00240638e1b065e38647118461226a18a47128c8f19190036001800901620612005c0e50011000e0018e23002a383c00480dd098a130c0728e2d001a38a2001c00b002a383c00480dd1bce000c0b48d991c2500161c683b08007002400180a90e86432400a8e0f041a384400580231c2e04240028e1b016a0a042038e1926b209ac89640038016008c70b8109000a386c00480c701ba379c02a903d005a00d401980031c41042603d80791c3238441f1912280470054707800901ba379c011816926b5015e03c81e08047002c00a8e0f0012008c02b820726b502a600480c701ba46046f3405780ae386c00a8e0f01ba2ca46f3405780160014011c07b00f242ca002c0151c1e00240718e13040e031c06e8de700aa0012005c0151c1e387c0fc936b002a383c70f81f9002a383c70f821301ba379c02a8009018e002c3ab874300ae3884011802d0066000e70a8279001202d405880dd1bce000c162862919e638943c98e22804700547078e1f042603746f380550012031c00587570e86008a02bc0dd1bce00d4011400b9c3e0054707800b1c2a0ee41e78e16801700249ad80dd1bce002c00a8e0f0012031c0b48272804703746f3823d0011005600480e71c46386c0118e170662015c3a19025205a4d3c3ba801508c5015e06e8de70012031c001828102be05848c0402380060a040af8e2302c2002406380dd1bce1f7c0b08e1b0012031c06e8de7204a3874164923b1c2a38943aa824d0c5246b464640099c46008c0558008804703746f3805726d202a470b83310211) (q (ReplayFast.packedGroup 6 0x17493d4a8f80ba4ad22c7c05d0b1d2a0602e8f4294970174828425580ba0952425c05d1095235e02e88d6922301745ca490380ba2f2a47fc05d19e523e602e8a8091eb01745b6408f80ba023a26ec05d09b923b602e8a8e9153017445448e980ba4b3a45ec05d25a922de02e92a0915f0174687487580ba4192436c05d20f5214e02e9176908f01746d9483d80ba363a41cc05d19e920d602e8cea9033017464d47ff80ba292a3fec05d16251fde02e8f72818b017406247f380ba3d9a015c05d005519f602e867c8fdf1eec0c747ed871a0f0c48047e98ce2400a355cd3f20460a3408683cf231a356a34ec1a105ce442a341c671012e0ca21ebc38707e2464437a83bd0a960f5a2bbc3870d7d157647484ae81b303641bd45118aba33ba223c12b078f01741e3426580ba2eb468f82f70a2108567d78200817b111c58740bb8eea07c40a4814d01fe3f6a05cc05d02822dba058c41b23d5018603083b080bb02c4674805c816301742b287ed00ba3a7c3f487ff0486157c43a40618dba14ba02fc2a719c5017610a805d00c2190405e80bb0d35017610a80b100ba23fc238857700be1bd4481405f8162085447f805d04ca11c42bb80bb017a1a7474f87f70fd202e4030805f078a211c204902907ea20647a88f091d463d3c703868302d22c0471e8ed703e2397a2bbce9f0fee15dc457854b0a92240c6e888748aef10cc22988ed0aee3834481457780c201747af864f051a430c355421584ca15dc27588750162017c10a8e9f0fee3dc4481457789d61fca058c0b1248e20d43f48577227e23d22bbc5770fdb418c3f44577817618a405e869d00c2017c02e87ed0aee22f46e381751bea18bc6f647ed817602e42048629017a1a7474f87e90ffa192433f83f51ea515de0b5816910a502c641a87ed1d3e1fa405d80b100be01743ff88f90fde15dc121887509d60dec88f8dee8fdf017413286291d3e01843f782df054e0f2a3f7c35906ea244441e86aa8aef23e42fc805d0fd201843f788f900ba11c42198576906b1fb43f480bd0162017c02e8471089e20e4279886d116e191496e92a5106922f6030805f1d263a9c3178eb0916f20e402e8471089e02c405e8dd109e521b66e889109073017423884530fda099427587f301723a7c058826310ea1fa403087ff117a090c2a48df08fe73f3c1e288388fdb393c3f68dd9116d1fb67278e9f00ba1bd4238886d09d621d42a687f308a61fb26f8cec71db618bc76f48b79d3e01743fe88f508e2114c69c88b699cb046c927485380c201747058dfc907b193c32489028fdf48d416f43cf812e0f3a1dcc0a300cd09961dc82650fde1fb43f4855923951fbe3f7885304ca02e4058856719ca41e4130810d026e408c41e4853817202c402f805d0ae641e40ce813904c11fbe02e805f0af2067412b805f162e373a132c3b90d021fa402f805d1be21ffc1fa82650af242740ce42658d0237c43f7885307721ffc02f805d04ca04dc86942658d0237c41dc87ff04ca33926f8c3b91a3a3a7c43a805f0abe19148a786f30dea37c43fb4e9f80be373c47087e899cb017c02e856703391fbe1dc868100be0174811810d19ca434c3ff87ef0de93396086855f00be41e43ff8eab0c8a16e48a787f719ca1bcc6f8c64d10da1ff2672c06123ba3cfa444d1f51d3d0ee6444805f00ba018453787e9017602e4672887504863a2420483b917e1339602f805d1112157c1334889817202c40b082630abe30cc7554885828a4a4c43dc6dd075921b62a384eb10e920263338f7c8fd31fa440485450aca1bd4444480980be3aac32285b9229e437443d47e9910a13ac3f4888510ea2ec444488091a3a21b2404c6f50a9a48123f4c88510122ec444484eb10ea41fc7558df10dea151c2a6886d0fd204fc672507f8a8a159c8f987e8a0f3017402f819a9ac70d346f3457188a615c47e087130e2a358a82cc5b50a61344636686cf0ae23442291c6e51272148c56a5045a2460c8a81ec7170e221ada816d1230649405e5fa85bb181138de03b807d1c6d40562b58eaf8b5a14c2754c43709453a967578ea5097e3aa2757c4c3097a3aba808c5190f85402e6e9852c887f146401f843e8a231444805500d8e7e142c909500b8a1e00aa802c0370f0512de25b8fe0a00301a466780310005134626884909f2714440854b3b9f262cea000c33101a200040d34ff181a243ac64a4e3d819238f27e6c083197d3e9e1f28a989f2f100c9678bbe9eff2a6454f864915293dee01880cf02de019a7b2ca4d006a4c62241c483231e48ea711c66f1c46451483241cb8b2a46140e5852a991b08942678405004e461a19fcc8d197e15cc248833f239939fe28381489c5b15248704e2b9562271c0d48aa09c53022c82c908c842717dc21982128eef10cc146821286cf0fc41c383bb077a104c20886f302ce457c06983310eee41341b3864d07ad3896155837509fe33b419545cd8b9a17d2711c61f0f4a0adc3134e1f9c3e1e12638cc710a7d1dce1fd87729c430a6c154802a9c3f414c3e7432f865e25f408f89469c3b14044644e1b8dea254a70cce19262e045c08a8ad89c332624494811f12a5385e8738aa09c2b2cdc3268b3296432c943268b209c270fc48774e11982a15245f14e0f96c21a145b1433d8e4a439c2dc926286730cf419c8ef496f3) (ReplayFast.packedGroup 6 0x3eb467b901f18f21502141c87905061bd42a284fc850721e408886f508062d1c35090cf07ea1d643919063098e0cd4069823109c2027c141882f10563fb2141c2370dde17d41e1828312fe466c90345f58bea44c47874879822221e408e89950dea1c942a289c8823b0f0c08e4995802a3dc458548798dde1bd42a287f5a6721c9439185b90cea48aa3eac6530d260b0c320473b80ea04fc2b9819f0336086c1304653871a11f432989e90edd194e1c6847d19920f9a2fac6e721ee42322c3c2c31ea1148e1c7852284d31bb46f2411184d204444e386f520c61d641fa8545045e17d44e74111822209a427591490866488c8b686f521b6151c56042698222211414941119362044427586f504d228d43ac8a3c84d309bc37a854504d22acc27ec9c9219d09a637a8f710a8a1b9482b87591542250437685010a7e2bfc81c8159088622da08ec0750dda140466e8aff20720be47844111822226c41bf811d13de1bd41cf810d1dc61d6450b411da39226d437a87590a8a26ec39685ad1c1504464d884e106fe18a435080df0ca61f5439d86f5073e15140868115022204741ce8cef1dc613f4134828f25f20fd452c44fd86fe246c3fa8075174e2e0443c8b5316d62dd4381847b0b7613f42c340dfa392037c8e4837f0dea0e7c2a2810d073a33bc30a86130d7e13d48cc852d132a11ac5d3499594ae297452a847b1382341a3fac977134226543fa898d0b76005c27e8f6c939316e464749b19362272437a84eb21b5274636e859a939326c41bf8d3f21a6438487349b1a1d23dcc4e884e1139209bc8ce89d1139210dc4d889c707ea1044875c30d09453dce87584e121d21bd42a384eb1ee543ae87486f50a8e43ac2758ae6a1d7138430a84eb158328f46ba8ac0a1d334fc46c837f21a601d48748295174e27ba874cba71369439e529829516bd438603a8ba6a1b72abc3ac8acea1a73d9c1cf50b58dda42d2866d2b707d9430e1bf905b09ea47ba712c66b1c49105620a8324a1670dfc99650af97b6347460650ad8f1e33ba3acd0cf07ea1d62854c2af0cd1096e675825a9c170fd47054a89942e2a246ba8ba2a147095c8488c90a133473c3b7822304e1423631f83aa82570f0c3738709071a11f4696829d055a04ac21a8eaa96770dfc59d508b87ea2cea844d26705bd2b7e224929a8c07180c85a4ac584de40343268ac508f62b7a840c2d70c9a266a457c66d115d141e2298506a0ff0abc232429f8c460a7c294507b851a188a83cc559112e478c31145078ad633fc311829f8a0a141c14f4edb82523b6a0cec155033941564a882af20a9419682a854b17be07343318b9d08e64aec6378bc2a0ab26ac33181cd08e625e463792bb13212aa636d85f70cc20bac6b78aa8a0a32b149608ade9337266c5e6854d130d4036564826f08f62b8a5fccafb17b62fe490589a6853f0ac414f802aa017447493f82b10055402633e8fbc9d4f142425746238c46189c36c8ea688cb188c23286070c12051a7decceb21d114be00c845b1f7a112c371861f0db21b4c366852ea00704c49494dd38ab214fa687c4532579286622985731a1d06ae277846b08d2067c0cd8dd30355265e50c8237047e265a7e7c6010105105620a83269a1f112c30f86d90c12343a7dec6270c42116c3d248af8c4e112445740b7816e030413049399f7a24e27d7cb7f16a62dac95d8b808fdf1c243f74c17a4c227425f7cbef182d3b7e2b98cef1dbe32ea7cbc9950a8e260247cc44311f13e4e2d2871c8b27164c325908a9f0b462c267878e968714245a14f7384de2b3c573919d15811e3e28185a70f1d3d9e845829512293d7e7dc86409ea70134100406f8ae601bc22a84708c331b6430c81849ea3136c27780c49e9f0bdc1924eed892a114404a9164937b2dd44de8b6a828f051c7764f49a58614aa56ac71b0e2a1ada297cad50a5d3d0e34980c49e7f08ac0624f09888600aa776c13300553b7e2218cea9db706f47c94a8185ee2a0276bcf7112953b1e08685be9d6334745ea4eab8f2e49d2753c71b0a51116628584589d471dbc6968e9f81f6052a749c23720c5397e0b190089c7b4a047714e2387f6449a710c5b91c41155e2ab8e1c9c4316b42808ee30aae443a705c413045e382a2fac72d08221c941ac85b9227617d433a871b0d6d3836335926a9c172a0c2fa4e07812e4cba6fec2eb15490cf61fd833c96771c942dc83bb077a1c8c15e81550cea2cea6fac5b104ae07ec110819881633d447a48f091dda02c47a74df19d46381c0b48ed6924b0a1c180456f98a602021d7c56f075d0ace1ca860e85434acc49241a983523da2030c52f00c2141c28282b3054200aa6f7c36d06e603126f6c76b0645374e05a8f849b8f16d4677852b0a0e085610a81fe9b6733dc5324d8f84464b62291c81d0761017602e85229a3f01748dc4d0f80ba402a67ac05d20192b5602e8ad499e701747104ceb80ba374a671c05d1c45335e02e8f968c33017430c40ad80ba02b20f6c05d03d9231e02e88c6875f01741d7463580ba18d2243c05d090d0a6602e82988f2f01743cb443580ba10d222cc05d08b11f3602e87cc9937017482a442980ba10a200fc05d003d2f2e02e8cd68f4b01743d24b9580ba47925b7c05d2519161602e858496db01748e34b1380ba4bba587c05d220510ae02e842a9603)))) (q (q (ReplayFast.packedGroup 6 0x1ba058c573148633aa02fc0df09de0dd400c866b01620a9c1c681090656017c04d40b181be1c2426d84ef09d6006403789bb0c3215bc2c386af01620bdc14d82c107260a2a058c9030cfa110c21883dd266901be00c80df0cd613bc1ba81c100de0aa420a867d0dea151432b406f86ea19ac377926906560f2c037809a8033138426d84ef09d622ac00c80df02a219ac1ba82a71a9e26ec51082d708c227b416f846f08d62684230824b0806263405849a188de235c1e88846922306ec01548d7a35e473c0db9279018922ae00c80df115618fe3358375054e0cac51086e7224618fc32083b11b3e1abc59448ab81be054400c82a7144226ec3738709071a001417b87cd8f9a3aaa00cc0df072e13bc00c439786ea19ac88682ab11562bac2309286803313ac00c86f5072e212e4f2864b15ce151c568439781be0064377866b06ea2114116cd3103571184192401989b6037c0a889bb09d60dd433586ef0dea151437688d713b60be42c386af09260f44023801913e226841168a6719ea14fc28681aa845b0f4459e86c70459006637681b712220062116c71d24e207bc116815d00560e5c22c401987d2006436e884b08d2183a2c3c0c50d26161a4ddc0910c49054627784db01be38940a8450b86ea19ac4dd8a2082a30544270850a93e340b4698450b89d6142c4f849bb88c20a9c844450b81be0dd433586f50a8a1bb40e084150cae1b1c36a86d90a163f1c5ca8071212e189232bc6ed167a14fc1148d1f0b0d06ae4dd8cf282a3037c27586ef06ea19ac03a81f9035613840e0841505ea05441628d31051a1bd450d864b0cad286e3778a59125d05460a880de8387070c50d859f0dba2e1a50dc1c30b41286681682de93430dd4335832b064e0a6c7df41ab81be01d40fc84eb134205462b3807503f213ac1ba866b09c240e484b82ed02a2189419581ab059216120e0c01b053645ea00cc02700322c4c45e82f5038203124bbc0830b3d24c61ca850d02ba070408549118ace0a0c36e866982b62e1c6e74111825209542b3815923d1037e06f8669022214be33385b521c6114c29786d920061e92088c4eb0cd2037c333811112ee107c16bc2af1221044649884e10cd21b8c06f86671b02044437786f50f960b5c277858f24fe0064180809d08060f2c6ca87231ca63c3c316830906163be479282c71dc924c633480df215224c24bbc6db071e0e4449bc87521fd24c633486e301be199c6c081110dea365403a89768cd313ac06f86690b6a044404086f50a8a13847e284ef143224dc43c8ec7126128660a28a1a926324c45738861166124de3258a19126e15345454a19a3922ba47b8894c8cd313ac334811113e31bd44f6c2d70c961fd2334c0df03a204440b084eb010227b4201898d09de01d433483c3055a43dc270809d1306093c7008f0f1ca61dec18484db118e3c924f6c0df09d6020408880751343263437a89778e462a844bb8a3c932f1e7c238498d961a10ae3258eb281bf13ac06f423d96c2152c4b540df822210ac37786f50a8a037c33390e30b1e49fc229823d14321b6c83f84ff197603ec1468fad06020f2c4c68ac11a7e38ac70b498d8806097c7598f0f1d96265c52d40df8dea0444277842b01be1cec4c6864b14ae198c539868508e616e489d8cbf137926364f6896b0a9a2dda39dc3c30e75037e088842b160a1bd44d0898d00ea037c4f6c3f5132e104a4d0c64b1582295c55a8faf0b4e430a4c6c11108561bd44bb80df81be2dfa4bbc759174e2ba206fc111160a2adc06f89f09263153476b897713424aec86185a7131921e6601854d133d10ae43c89310cce163c93f842b072a2972215c1110dea24c421588790cce163c1ca8ac113da35bc5b149ed8a8e27b2560c3f522762a86342862d25f209ba4f6cab311b227b2215c6670b1e0b5c03a842b13ca0dfc5d3839f25ea2d82498c6f510f20444498864b14b3295c34285fd14e61c8c33083ef05ce473c52c8a17178e23645734a598a8e17648318b5e92631bbc16b892f00ea24c44f283c314b124c637791c9174e24c252ec2af1f5a03ec0024a59871a34b4329847d009e02fc1b8829d0ede30643c681c505c601d40a549e5a4ca2b4a43cc6f50dde044499c872310f2192c342862d14ae199c2c792f9077609bc1c3842b1622256c84989e494af30143ac8b8090f31bbc99c8723147a21e47e18bc907ae2cca215c391085528f65bb85471c1d1fd699f8f9682231fd40888a358b6a3f144f44a1ba0b2423c6e34885828a22141d689f388aa110c47a49e98dda156428089e1959a16fa4edc4db09de2d0c7a188d6932b16e44e4482b932a0ab414e882a93932d0c28488d123f51fd627587f49383009c4ddc50b0c1d260e1e18982936b19a44d883b102821e5c56649b18dba0e4430747f582221fd437a48d78dda1004906863d0c82124432282c311ae299a3fac54501021bbc3fa499587560ecc0a088f48beb1bb417c85f50c820b2420083dd01720ec2415c0b911ea0eb22fac40107ba02e41d645878b0e19021e8c22b044e1502141c6ed07a10446088932b09d620ac14181110dea15142fa88798ee6104c39285d91376286c82b89e090570a0c08889f3136a27b47b890571232276c1e187d48beb0e343ea83c309f90a0e275811105060e343ea83c30dea151427ec6ed05f2) (q (ReplayFast.packedGroup 6 0x6147b8836186c2268a285c559191d13f637a856f0a1600642a2805f0aee152c53c8bdf17aa451c3258b2509fa2f6a2bbc05f003224ec4d589a3228e192c4ae89a709fb0e3427e456f80321354285805f054e148c37a856f14123a4c4c3456f8a8a152c4d1864b134e0f5c376895d000a2b343cb804500a21872285c01912de34e45b244d58032111e4cd86f48563017c158805f050610a600c83c3084b01d42bc861d0dda092c17684d925ca10d480c922500a217ac635435d8786111c696428380be0ac414142b985721092158c605078607342ee8cd3088a23d2141c22d0c9e0a0c50b8d1d14050a0e02f822d0c9e18a409586f51ce609d45e38907163d09d62a383d7166101be0379172845b01d402f83c3003208b45ea8bdf0bf6159c0959039164a10cc2bb8e2709ea0a3459e828320ba0b842658274845b017c314812b00321bd42a38b7b07ae2cda04fc09f0c9a4b320e6c2b108490616603864b1819027e515864b1449017e04f8185089e4a6c0e6828d0032488c02f822d0c9a34fc1378a4123ce4a8c55b422d851a34fc522826f15f6479c5544185813e0614214835d0c9a114c00c822d04de15641548e1d20a22ba21aec019013e0614214805f06ba291456489d7201a302a214c5a726510d762299078845b1bd41bf854520f60e720c2c1850c9a006404f822d04de0aa48f3913b156d08b60c2864d00be006404f82a90dea408c69f822d145227e450289bf0cf2146487586a8845b0dfc46c8bd923fe44ec11642a9a44e42d4147c35300dd08b68188b60830b006402f8185045a291456489d7010a127c2398c6f201908b62eb86f506fe408c69f891b066e08b450489fd145e146424e847308f631bc509422d91b20e1453c88b9173a15441478d75010a1ce4382849e830b061456b8d1d15d9061637a93110dea23645e6875916c9027e04f8b05013e017c154864f045a09bc5618c17154e127c2dc847b030a2b72116c09f045a16b41c5422d813e0aa42ac9023021a2124235850123de169c37a864f174e295c33c89bc813f0aa404f84df0c9e193437784290de9027e02f82a90c9e027c116826f1586305c24f847308f631bc56e422d813e017c154864f0dea34fc8118f6700ea157c4cb8c6f045a236428c89f714464c0c506422d8d4e08b204fc01900be0aa4327809f0bfe01bc1ae826f15ce2b4460b8f710cf2151c4a585671cdd0d7600c85ff00de0aa4327864d0dde1bd41bf8545125e1bb431e864106ba1912154c4d5160a0aa226ac2a90032017c26a8a4504de2b2457a89d71aea021430a849f18fe403432d8d230309135600c805f05521bd48118545021a33bc99884ad23922a6c5359303150912b65d7850b14490aa600c805f095a137c15486f4895b12b45228ac915ea135456b44ad86fe34fc25682950c2a270c9288a788a1735d454944d5a336275a256cbd520622892214c7f5049624ba154c0190552266c32590af04971bb481c82f908821144015815919e908b65e98b9726062ef2039caed0a8e2b5a02fc05f00e6137c5828dab0dde006437a9313038342bc32582a880e708b4039845322ad01ce116805f0ab201cc0e08e1d132e10cc637824a80e708b400c84290ab201cc23584f31092132c5318540885300642ff822d0a0215644cb84290b4e32fc6778cbb1ffa3d242e99185088610245e5442980be08b42ac824b067f10cc238424b80321bbc5d9849d0032092c5628bef0c9e2e9c5c4422d80be0064377833f0dc60aac8ab92dd0cde11a43699225045a132c2f18faa867f1bbc00c8bb30dea15142148075132e092c0a884ad0a8e0cfc637884b174e2dda125c64b0c9a092c57a44ad82a2146421b902315e10cfe00c842900ea1bbc5d9833f093a2b14256864b0c9a092a256c019158a10a403a815117de047c3278a2a885300643778695029a0f2c2c98e85204610568f3826e867f00643778bb3093a408c56242a99d62301a02fc01900be0a6e2ac85010dda323c29f82f909964b94305829b14ce16b47de89e88537169c76f89e885171b3c36c92e484972e9c5c141c180ea01c42358cff1cfe40520c2c5a7197e132419f405f80320c14377805f0bae1364376855f25ca1b4c36d86c50c1648943228b170bc6173c2e392090fe609c45df836d058634c41908cf302b203e41e58e330ee63aec79b8e531d063b2c10281712009054606f864f16ca2e9c56b40df95a22e9c5af405fa21a0064377872f00be135433886ed25ca1b4c362871d095a40e437a899b0c9e1fd202fd10d003217fc37682f900de22cc8b983dd0db217dc36986f50a8a2cf42dc84cb1f5613cc02f80db01c20b9c238832305da10a2037c4cd0d35017e00c805f261a193c985405f8032151c02f864f143a2364576405f980a46f4603401981be0064037805f0b6a0514030845508860a9c476405f81be017c03784e10a1504262ac88488163114c27f406f81be0dd402f80190cd60c1435086ef00de14bc4dd822d053619f40c291e102620f2c679844316de11bc17184610d2e2804193832d03d60fac4c68f251e623fc4700406f81be19ac02f837509c201bc27784db04961052037c0df09c2017c2778375003219ac3778ad5045a070420a82a90cfa118403783cb05c611ac620405f80322c1402f406f8ae602c4295405f81be017c31f8019146a) (ReplayFast.packedGroup 6 0xf7c6b142d780aa369a15cc5b308990ac610885c4855300d43cc429f82e61ea2141c0d326a509d603e8704849705cc3b4423d8dd6351a11dc9ef1242090c50b4231a3da273a116c72d252907360288b08838319ac319419f888240e20cec92324610616195832906da0c0a0a9c78f092203040a98f8482a3014422e413b906a07ea092c6ed0a021564307411d855a04ea088c3f51285042e36d8c4481c70f0c47a823a81bf1bb42808acd109101ce00786f280bf018c170403d8586006685b897523f5003e00780731f8a140402f8aff255a04fc22188f511f9003e039800f00be16d401e8019146a038a007c0df00e600f4007864d0c9e2f0458285010ab21bd443c8c8f0dda16e44d88acd0762212421982a7151215342ef8921047e25a206fc07301be0ebc7e2805e81bf0064039803d0b5a037c4f480e387160a4206fc00f003201cc01e85ad0c9a193c4f48e91133e027c7498b7e80e71bd401e80e3001e193c3fa864d0dde24bc81c8433049601d42a2899700e6017c06f8547180a2e8c24e847b17ca39cc28484af04e9038e071807300be00f40078019021601d412b85b10dda092c30e84d905da4b9421a80511ea5042e326864f00320a4403a8ba716fd01ce01e800f0c9e0064039810b0dea15143fa8283026e0f0c03a85f5049613c449585ff161d042e039803d0852038e37a803d001e193c071924117a5038e32780e30a9619e489d8b5e81c719e489d896880e7003c01e919f0c9a193c33c913b16fd00f601e80e322ce1c6c2298110807b006403980e30216017c08e9223216a489c2ff84cd058200f481c411d8dea01cc071910d0216017c04086ef0f9642d415e811d024a3dc44ab905713090496567897f06fe0efc811411d8a8e152c4cc905712b1042e0718593055e44741d8870d039a181437190b505823aaa071c10b00be038c22985b5022333a414f40e381c60064007864d00e6042c02f86f513ca0dfc69f9023051a04445b08125023a2f62092c305228a4b748ab83670c0e115c5258b20823b193400c808114ea42cc5904111801e006432680730216017c2a3851516ee1afc1eb85f71c2a4b6c04040e3803201cc071410b803201cc15c856f01c7420437a407380320aa4039800f0c9a038c2bc805f04ae042c811810d23d205642c7866f214640e2085c26f16aa2ada071c507001e193407186f480e7042c03982af0b260ec4097841f0c6a21d416b87130572182c2d8800f0c9a1bd42a28e0b0479042e0398593055e0ae437186f5021618140e6911d0e1a13f2085c00f0c9a038e11e8b470d4644ea039c45319b633fc23281330a0a1fda007c0e3030a3f1400c8185033a003c08580750dea01cc81181110a8e0542088cc11180e2f3428a92e68217003c071819d030a006409b83c307fa1b74368810b07ba46cc1a986f500ea1514580819e82170f0c44281c0801f038c0c2800f216a489c16082c32072133401ec11110e9003e0c280e30dea1514007844f0cda16dc94d858f0db21b6c094815923d23b6c08581e70f21003e00c819d06c206140718d0f0dea01cc1bf861103a205848118d3f007a04745ef88b9173a2f6c2fe905b01de04943b39041253e3e7400784790cbd04762a385151822416c60640e3833a061402f823101c6047411640e380be06740c2807507860ac42b9813f0e76038c0cf42b1846200640ce81c084772a3c01283c68463061415c805e833b137c0c280750462067402f82571f8a006411d86ed084a187426c82ed05164b9439f843502f60134648423b8032061403a823b0b0d08c60c2819d0af20064154807509be265c637823104772e9c30c913a84632e345ab8b7125762e220cec185075e06140ce82571305067600c818505620d8404f85870786061400c80750af2173c1fa9063168e44ec11d8231071208bc0ce4389877a0f0461086850d0e0e248584361830a0ae6157859307860eaa0c2c4d5088e0ae41b085b5003227a40c244d585724b5c1b0444780320d8422382b91d2216d477189e9021a408c148444785720d842b585b508a60a7a1b0c4d5088e0ae400c836117aa192c5ed855f16ca0fd431f8b3b15ad18fe37682f917be17d44d889b50cea42dc15388d304e229e417382eb07ce2c921b0c4470032157c31f8d3906c225441bf908b12dd18fe00c82b9088e34e44b7836123ae17d22e7ccc51211111e00c844700320aa42e782b9003218fc389858f0d2e2fe426f865717be2e7495d8bc28d2f06f467d46578c7e1c4c2c780270b9e0ae400c8af91a722fe44c889ab257625e231fc2b9003216c42af863f1c162d9231fc2b9003216c42af8d391c1625ba30cd1d504dd173e15c82af0b26107c1d8812f0c6a21d42e7860b858242d22e7c2af0732006437a86190032173a2c9c6db071e0e4443a85dc895b0c746b542b985720064256805f055e15bc2c9860b0dea18662a5906517b5182e15c8019095a017c2c983990b9f41544d342b9895a017c2b782b88b27017c25684d50adf114c83f42b980be12b415786e70c0a0ae4953911d088a1c3447a84fd8a463aac1d844ad89fa0064256809f0aee00642b744ad895a00641b08e930b0f2e0c3258b888aef16b44f444ad89fa017c00c85010ab22c144f486ed0e1e26c45668dc510920ec42fb8433051a0a9c30d84ac8adf249c7b88a1c830b))) (q (ReplayFast.packedGroup 6 0x171c8ec89c8825704dc2b18df4807300e41c6806b1202020205ec0c3168100e6035882b02d200e415383751442448c16e403982d202f43408038817b11144044039880602f40b480290602067c200807309de04ac01c8433084e11048478723151a07e42fc86170c3618ac7a68f151cb6196c1858a9c807301ac05e816900e622140cf8029060210042778419003a1384201812b013a1c8c54681cd03f217e414b84370c2e3c4c30d8e59051a00e214bcb5914da451c5db41f99532415c61141cd97c21a145ee4169833e05a403986810d35067e0398681157d05a605e840081c30384279412b967e0b6c54a40bd8d0202f208ec34906f502f633a807306e501ae08e806b017a067c1ae411d817a04ac035811d0af201d41ae802700520e3433481c918de23fc238412b825602f403a806b06ba00a43f6838d09b61f5460c82e30cd2231a095c06b017a0d74014838d025630643f685ff00ea0b8c073837a825702f4095806a8217433c5b3406b817a073448086d10bce01ac26f810a81c7332c192406b839a02f40fc80bd023a073408580e312020e3c36d86d70dba0a9c182840302c20e6439787e900ea11040398169157e0f745fe8eef1e963824020806a82d319c41fc8329095610c2085c0bd039a0a9c480838f060a100c08e8161073201cc1bb8abf00ea042c5fe86951dde3824019806b80d61d1439882971f1a09ac78584611e39042e05e81cd054e24041c7811d06ee042a01cc07300ee2afc201839907563bac1be861300720c2c135816910660a5c3c486bf09f61c021d3cbfd06e72afc391433fa5fe2f8a0e6c1cd1faa07342b480bc839b02f41d3828d053a0abc156807506e601cc55f81cd075e0f647138567067d0dce1d382af017a0dcc0398abf039a01d414684710866389c54e8a311aea2eda1c3c07317fa44ec5c541cd967e30741c381cc875f0ebc54743a7817a0e9c1d5838f00ea0b841728371058a1b6c36886b10c790e9e05e83b30856100c0398abf074e173a215d24320b90e9e1d5838f06021b6c6228bfd0d2a3bbc78e8e6106163e9a1b9c56701790b6e82b8c1c839b2cfc7f18a9482d31e4453d40bd817a05a41c6847d1a5a2404156837282d305a43b181cd0d7224020e6c16909d602f40e682af080605a42af86190a3e4cf403986950e7d07360e68015017a0eac2b98071076605a42af873b150624d20e6c0bd02d215cc03885230766157c39d851f04ce1f7c7c182da82d31a040e682ad054e02f40b4838d1d450dce74f876e82d30734153870d02d2073420182af017a097c21583a70cae100c12f80bd039a0abc0b4842b08de0dca1d3c37308de18621b9cbf10a8e0e9c5034169839a0a9c38680bd0c1611bc0e682a7080605a405e825f06e60eb46f4837d236633dc15e84e100e6375c55f8e3f1f6627d20b4c1cd055a0a9c05e81690fe602fc329454b847208dc5be42cb8c9226ba0b4c1cd054e1c340e68403055e02f40b482cb0c4a11bc30c842b1e722224840863f07ca18d2215cabf0222152c55f842b0de1189605e846f0c17186428f41698806073415782a704be182c3d487c902d210ac5f846198782151a305c1cd04be02f43768373075a14b636e83910c1646ca1b9c403074e151c3c78bf0839b02f41d983ab0a4607342b986d70db60124038852d0c4a0b94170836d058a1a04238872f05ca0dcc1ac854522e619d426684f30fd216a437a86a90c3114b603886db05ca0b841a282c51b3245ca215cb0d08562afa05ec5590fea0ab414e852d075a051c33e8443197602f456686cd08fe10c2296c3a713e614b23fbc99d047e25c23fac3ab0ab20f022fac0730be91fce1c68d2d1d3e2efa3e4c7c902bd1ea605f870515c11e465f08fe3164d1e3e0398abe8ee71c1c7c94769957e1cfe5fe8f3a8e77151c3e883a70e0a0b92386c07312be0e1c0398015127a257c7f189ac8e0b02fc059837a839307245df46ef99ee44f41f446d38cf23072367c35105c51ae62af83c08d4f1b4436e8ff88d372ff439146978ab2110c238465795061502326cbfd0e4100f63cb85850dda00f4200463f93522f742a48c0e8c6b38444d74633a28216ca0b4ce051da605a4750461994662f8c60089af1c5a3052307c6ed0c8225d42a1460b858600622facc5f1691173e54f8c2720ae2d2a00cc01907b917162668faa8a73150c0be85388b67355c22c802a824f03ac093915c8a5b21ec29645939e0205b474745878b0e18b43178f408b0f3bf43158f0687b328c45a483d917fd15ce58483b2800700c401780028adf030c85c454787560eb40278f8a8a3f1bb44d8853f07560eb42869340878f2ff41e341cd839a0eca23cc50308f2109c2d04515879e1a0c1a193708a0b37ac701886086ef0ddc04d8bf289fb0fec1f244f18d72147a26cc359241d04e609c84d919d507e603a81f889b30e4c17b84d587da248c3c644af80520dd4679866b1e9d11e62818bf72315113617b8b12888f0b9c95f442991ce10966618820883f477c42c896287fb050c09887a486ef19ac05a83771bce0c921ebd0371a2d0f1e34a8f4687831b444d8424d849a338a118d201046108ee11d92071ffe2dd215cd29105710d761c6835c877f1c2486040878192021a1dec5ab10bd0ebe2d48cae871703946194389804e2be21b3c60715bd0d8603c8e3685db) (q (ReplayFast.packedGroup 6 0xec40a1845525250f16581864915f900e6219828d00710f0e14380e28783013c15d402185ee00821d9c0bf01821a7a1d8c8f916dd0ebe7ed8e7f222d0eae0dd83ec874b33dc29e439190263dbc8b2438fa16e007a1c3c0f908ed0dde4308a7f21c90dce4f4894c86bb0a54187432f89ea2922145c28b03090ca62d3847882570f2409542e99a2215c2172c5011ba50b6e002863885870014698413b8b6204ea160c01d1dd902ee02480ba8543169c1508cee857b0dd450c428b80920a2a157c32f123d0ab636c83fd25250a9e342900e82a742b46778cbb084e054a14ec22501890a5e1868e548517038c3b580b50605091e396877284772c6c23d8b2e83f3264c23d897a832f322406b8196839b2d645c7847b16e5067e3cd930882d3012c25641478f4a24da070c471099203820a0c2f5115104ce1ac9256825f114c31140938866042201cc61b1c4e17e461140198cfe2e92002c00509d60062002c12f00720f140028073157e00640498c13167239d40a08a90812704bc00c80930266050651082e71ec504ce0978039078a00140398abf1f9200e41e283c300e6024c4d690571279024e0978039078a00140398abf0786024a097c039078a00140398019171e2c540978a61088e2882097cabf1cea2c5208ec3f51615024e7e4895e80e3152c0498243143d001609780710032288423082a70cd60dd4195800500720f0c1c6810b023a07ac5df8b8705be11bc2a0412f80320e6c08ec01900e20e3401c83c3078a13ac039812f023a35bc1749062812725c42a589f480e30e3438480190dce01c404982a7137605043e68004812701c400c86e71b021ab40494071803201c415383750cd6001419584ef09c21daa038c019071a1c2401c83c305b6024c3498691033a33247dc8dc500e1024e1c682db0c8101c6002838d0a463eb40388e9f118e0eba038c0bf05fa248a00cc039078a00640398071184e2e4404981cd1696443482b8a9e812704cc01c83c500e601c40e68b9080e300e41e28093028e006401c83c500e6024c55f910d00e21c8c33c8ddf1539051e0398abf033d024e0398039078a051c0498169039b2ff489d416980320abc126838e81270064157809308a61192049c09300320abc002838d00720f0c1e28523039a306422b816882830bdc0a0411d823a26a20e6ce9f07d20fbc0cfc3e5070d05a601c83c300320abc2918005071a1b9c2ee8f7d0db21b3433781f91475051e0398039078a2e3c0998b8b0bfa19e41c6872307de0f9c17391bc82670064157910d05c9024e01c8019221a0e3416d82af254e00141e184530651006601c83c5003201cc5fe8373003201cc01c83c517fa024c0a082e70266309c4698c1e826700e41e2801901260504173838d00e62ff40998147227e234c611414796aa30720a0c2a7000a0e340ce83ed016a0db4123832303d61daa099c073025f2e3c6b78b8a812701cc5fe809322762e42049c19f00e604bc89f8b8f01262982097cb8b184a0c4c54c411d9d2628b2085ccf71875041621b84f1209100f65c38105177d006600c82a70dda0be408e83b1007a042a08ec6ed00720f0c296410b80320a9c085811d0abe00e409782cd224641141238786825f00e41e2872f0dda0be415383c30c86190436c90b718e60fe43e885430c1e435c1b68da31bd9047637682f900720f0c14589c107820ec41d581472329042e37682f900320a9c0398039078a0f0c373838d000a0434377803d051615142ac855f0e5e047409991410b722e1c5df878d025e042c6d19249039904ce38486ed22e6355c0b486de825f1bbc12f8073228216e45c3835d177e09c474f8051025e152c7618ed90c2a3b52097c9ad154e26ba08ec0730476418c5c2407180e62e6200cc03900e20064164807300720f1455f90430c8101c601c8019074a0b24156829d0e121b9c2d98f5f21310066038811d05820b0c01c83c30dda00f41d886dd0722006201ec03907860504097803d0171047603891b306ee0ec2038c039078a0b941e1813300e2156415e854500e62afc3868297023a435451889c513ea451c4f3411d8d7a0eea038d1b3076204cc01c83c505ca0f0c08e807105b23f943208675216e1f442ac819f029603fc0398abf08061bb42a185b90bea234c7218d18823b0b7c08e8640826700e41e183c102650ebe03882de826700e41e183b102660b0416883ab8dda2b3423880510f2d04ce1d8803907860eac1d7813302490ebe8ca828a87570ec401c83c305be1c143e8828a85cb0e3c172419f80e6067c89d8b84871f0e3416d800506ef04bc0a0858486bb28c45538a3285cb0e3416d803907860014194855905c90ca640e8fad03f33a7c03882df259607e41f3416d82da05d40b58df282db37e40b68e8a85cb00e41e1838d000a1bbc14542db85863edc0ce428ba03e1504322917309a60a2a14bca0b16ce3a4c4c441f9914e31320e6c3f516b107266f782de833f1b4c60f41698a1242dc0e441378fee24a2095c5750f5901ae7d582e4807300e4275813700d600e43b1812b071a34b448286ef0abe15042dc80730c9904de01c876302561a5403984030ed10476639811c825701ac373812b0e120e3423e8d2d10560ab40978458825701ac09583ab120a0eb414e82ad025e00f4415412b8dda00e403586dd026e04ac35c8038826f) (ReplayFast.packedGroup 6 0x11a477e844508823bea07fc1d102de3b142f880071c8a03dc6fd802f019234cc69a80ff03e611a477d9113199e3c141718efd0e861d1420d9025214e35dc0448f070932171207fc16f1d8a03dc6fd8e7d02ca364c74740f788de0584235816f1d8a03dc2f78171033e14c4022800501fd067e0b8816f1d8a03dc2f58f031e0211ac77d84eb0ec63c1477e841b247e1ee439a800502c2053473e8337087e193c70c41719e0211ac77d81711cfa146407b816f1d8a17ac78185d71e0a3bf491f87bd0e72003c2a7417183a205bc76280f70bd63c0c2f7816108d63bec0f284df000a3adc77e8211247e21343dc8a37102640ac07492b31eea05c40d840f782c211ac0b78ec501ee39f40228005033e03fc4268a3701f2084c0b78ec50a82132c7cd40ff829a052407f8528833f07cc12f40f79e0205bc762816714d23a3a003c16f1d8a03dc0f88e7d000e126425384b11dfe3bec20e819f1bf611bc7808efd097a484487887ae833f05bc76280f703e239f40b281731d1e364c7804007833e001c0b482e0800f05bc76280f703e239f40cf8dfb02e63c0477e84691df6106c78281651d1e14d422281e71d6e0efc10d803100f203b477b80d105ae09dc003832d161e161a0cfc19f02de3b1407b81e703e239f40fa816108de3c040b38a651d1d067e0b78ec501ee07c473e81f503ce34cc69a85f10be60d5c2f48f01033e05cc6fd8043063e0b7207bc16f1d8a05841f883af1bf603dc12e85f11e0205cc73e84df0ee903de1d78dfb00aa33b477d816f1d8a058469a82030432087c10e821b1d6e3c0c77c8e8f00f2059473e8c5b0eea3bdc24c84a701a20ccc77f841d097e03dc3d343af82de3b140b08043191211bc00284df1e020ebc0a68f8f1cfa059c74743bf842214d478141718b063bfa0b7c16f1bf605c4747816b08a105c60b78dfb077e39f40b8845188de3c021dfc16f1bf611ac07c816102de37ec02280050292213451b4175800a05320b7c063045e05d478083bf088a3bf40b78e7d14de03e40678161000a15c477d803519462932227c005029d110620d932708bd10b60788e8e880b0edc73e43f98bb23c0a1f8c0e71fd50efe29a8a6e871f082c1038f0306cf14d4747435d995a32ac38e42b78d3a07fa155c3f10c1d08561c783cf129e41a2099c3f310f904a60948e071ab603ec15588ae825304cc10a80970b6e19bc155914507f2061409491f6842b11243038ba88267025c2db866f0dc604cc00282b7004e00742248b9311c617a42f8842d0e1242ac10a42b78266025c33786e309ae17a48138c7c826704cc1b383f91266125c109c38b11a105163848a11080904ce22788e280c308fc20b8133242d00e630c8c0f171600e49378a2c8073182c5a28145171600e46128a9906be018460d800515fa227c1ae841105ce0fbc4fd414580c2306c3058b451716001457e81450426308c2fd84330c2e186c1f7828d08a2110454086828427308c5da81450866001457e860b04262d120a2c00515fa182c5a285e7176a051461182138946127403f847b0c722fec5ee83bd021a493a0a2c061183621348cb40618c3200e40308bb5056e182c5a28081028a0b9c3378c230dc6084c5fd872f077d084e23d93030426199215bc60b168a186415b41458c162d1430c8081000a2bf40a2835b908a1a0a0a2c35b171649b40a2435b8c162d1430c80810cde13620a2c619176a182c5a280811846473c1f383eb15fa1b6c0df8bfb1a7e11ec3bb849c80c3182c5a280390c321cbc95440398c162d1430c80811846303c31a8bb500722f740308c1b19c60e2431240618c32308c31a8bb500722f743058b450102467403082e7196e11cc23d8ea717f501861468e0c8073308c31a8bb50c32182c5a280810cd62e2c1fe8c1b0c7232dc173835b1fa6051401c806086b7308c5da86390c162d1431f8bfb06b63f341f78a828c7f1864607860b168a449c8e08d068c73182c5a2847308f622445fd46358c162d1430c80810bcf179c3558b8a8c4b3ad45fd462385ee1bfa30cc61907ea2e2a30cc61909d6309230cc87d1845185e2098411045e0d646ad91e3079d184e85f828d082226cc1ac82e70cb9183e421909d1ab5182e2f390bf17160fcc4d9828d0c260d6417383071532182c191868300fe0c945da866f1836183c7548bdc8c2744a45c5460f97160fcc30585b506ef3fbc117837686b716ac5c5835b037e1b74470859c8c1728b42828b8a8beb0bd419344e989d219822f3c00515f917760398e188b9f00141374585a47e1ef439c85548aeb010c3eb85e28ae7132c79f45718a4a3dba2a5c94b04e625421e2c3c515ed151e00d91888a5b11b417045238456211a15bc2ab01010a8e15b82a30055147e33387aa8007000c03344fb80b601f425e908689e314fc2a085091f4912ce04082fe895b13ac04090f689571b241f6448f8806011a187d24d061d0bae49e82eb12bd11f63768acc86434b2419085e288f300c465443e187c236a2232d041204a130c4e9915a833f12cc0cf416d82da37c21f2c20107ca07fa030c5b500c1116673883e888af42842474447a63a24f2222cefd09863c0a218d033203a0c9a215c4cf0ba90ff622982ad0c3d0fe68a2802b056e22ba1f2c21915b50f766128c0117724aec61343d9956a090c4a543b194f6047c4e241438ab2))))) (q (q (q (ReplayFast.packedGroup 6 0x11bc6fd80cf007639f40188eb703a6001c23480671df61d0c8629025208207c43e78a4d1d1e08a4222419f807639f40e980ed000e3c040cf87e500be37ea0f8c3f11936132401d8e7d0efa0ed40f88ef710a60d1c50741f1840a0fc464d81ed1e0e3bf4102807900b6131401141ed800e0d241aa8ef702963be20cfc03b1cfa033c14f8efb1eee15fc4584175840a00ec73e80ed1d1e05d46fd80cf0f6e0a7c3be8efb036205f62bf8f7682eb00ec7478e7d01da001c2358efb0fca277c3b3414b81a6320207bc03b1cfa03b42618007056215fc7bb8efb01e348fc28d87e4807700ec77e4045806a4d2a01dc045007603dc2ab403b8076137c022403b80763bfc25e80f080770fc401d876b1c8a01142eb800702963a3c07884450bd63b140ba8ce71d6d05d670f8ab8829703dc77d803b000e46546fd8b190e86409491f8f032442052a078c0f11e0203dc77d80450bae001c52687bd0e7201cc2aa417184463be20abc00701e903de01d80071dfa33b4722879f1dfe11ac07b40f1808a15ac01d857902e900ee0788efb007639140f88ec503d63adc102804503a2175c00381711bf6033c0ab4171808a3bf426f80f11df6106c2378f0100b600ec72281f11d8a07ac75b820500f201240e88045000e0fc46998d35013a05c43eb831d1f12178c7708ef51e060104135923f0f861ee42898703059610b20b8c3050bae001c6998d351dee034c124878521061d7491f8f030642178c770831b00823bd4782826b110503c601d8e4503e23b140f58eb7040a074402280f101ff11ac6fd40f18bae001c06782490f0a1cdc86280f10eaa3b82078d091096234cc69a934306320c8477b8ef5088a36f201dc1711d6e03c476280ff1bf600ec77d804502fa062e2348f0082fb03240e885d7000e0fc458c87450e92429c39b8249246608247818ef9099607b43fe80879dea021c77b417181e201fc02285b122e903c607f81e51d6e0b5c078820d000e1ec46fd80070e862c6207fc03b00bf11ac77d403b808a175c003803b0192032c6fd8ec508de17ac7808f031dfa01cc2c2403b808a00ec780805f1d1e11bc0e885d7000e37ec2f88ec501fe23c202fc03b1e0201140e885d7000e14d4781805f1bf617c4762820b02af092407fc2130f09017e2b582ca807710cc022805f1d1e00ec0a580ff1bf5052e75b80450bae001c58c87490e6e2ae40cf403b80be3a3c21981d1008a07947628efd083600ec24c849b1dfe03fc6fd87bf1e06165c23f40ff8aae0b2a01dc03b000e05f43998dfb0a260b2a02fc04503a203fc3de805f1df903fe0e880450bae001c7cf87370f9e23c475b81e51d89017e20d803b0bae001c91f846308be48ec78186290156131477f85eb1e0e3b143c183051b323bdc18492531de90116003817102ae3bec022805f03a2052c24c84a71c8a00ec0be8dfb05963bf474780ff01121d4c3a7905308ca1f3c7818cf11d6d03fe003805f03a2052c24c8045094e39140ab8efb007605f46fd8efd02e20b2c74780a70196293476287bd03ca3e7c07f417d96320324618414b808a132402f817102963b140f9817d03160014409849082fb13241f884f31a6a34cc889414b9e0a011426483f109e6052c722805f03a2055c77d80071dfa106c0be8f0108de37ec58c877b0e860c148128d771e0e1ac477b830d06123b842568ef482fb055c0b8804500be0744003854508e20b2c74782070a8233c475b87cf0ee240ac8bf857f1035052e02f80450992055c77d8d331a6a01240fb81f103d612d4762871d0d663adc1028f050d5e3bdc03c8f0701a60cd431d8efc80bf01141f8805f094e1daa02fc17100be37ec03a817480bf39140038b190e86410402f80f901f6086202fc17100be00148d1404582ae3bec0b88eff008a03e41658dfb05ba3c040be8f05063e052c024804f06ae391218fc1571df605c402282cb1bf600d477f800703a20c7c7228b190192126c618431f808a0b7478080f902fa05c400282a485bb05c402282cb05b9011677f81571df63c1419b8f01063e0124022804f1c8a37ec1abcee10c2a10f219bc1571df6001c2378dfb1dfa12f47b2431f9d1e3bfc0ab8efb000e0b7477e923b0f721ef48538f9f0f9e3adc18f81d103ca07ac7628e450076032c8a8431f800e3bf491d87bd1f3e1f3c75b81571df605c474f818b1d8a0c7c24c849b1912391218fd23b0f7a1ce400384830afe01cc3c68555044a0fe216ec54508e2055e003846b1bf63bf40ab8e8f0f3e3bfc07a923b1c8a1ef46768f9f03d603fa0abc79f1dfe11ac6fd817102ae3b140678efd1bf6001c91d87c10e9a46020abc0f900a205dc2274013a04a410422f801302ad0b5e1db8e8e859703e40228179089d086607f8e8e842743148b04203888a29320cfc3b71d8905ce0b99321134905ce32582ca82e305c40b98eff1df610742898c4103ee391401d849b08761ebc812923b1df905ce0b985591e0105ce58281710a8a32ec23f41718f3e11ac6fd8b0507e23bf42928f010a4e144c77f81711e06132c27980071a6634d491d87c10e9a1f643598ef682e3108400387c301ea3b143ba8e44823304642a9416f801e00e207fc7cf1d6d03de6fd80f5884212f487c8b18800f05bc76280f71bf6001c780859302e61012003c0071c8a03dc6fd816f1d8a05841f880ff01ea) (q (ReplayFast.packedGroup 6 0x34d467681e71d6e08340088ef708d637ec01880d100ce004c3a1401199da07d402693430fae1acc2f481b30a5a11ac0cd400b8016082c0018eff007639f400380111df600fc01b804508de37ec77e80cf00ce431427d40459e02000c77f80111df6002c01d8e7d0a32107400387c31df900de05280371bf600ec73e80111df600fc0018eff001612fc00380670e8640945268efc806f000c77f80111df61074005803b1cfa001c2378efd20223c02008c18b0022002c105803b1cfa176407f80312696431c2074011807639f40e881d919da3912005c0031dfe002c25e8efc80170044783800b1df2082401b8f011e06000c77f807d007639f41f880451bf600c4067934b00be1d143a483330672429c39b8ef71a3e021c1128e451d6e0c5c0e9829f21223bea022c0111e0e002c77c80371e023c0c0018eff007639f41f8809900da011419983391dee347c16a82251dc23adc07681d308d63c1477d8615083a237c21f87410ed9026678184d3006e3c04117803b1cfa001c6998d350196034c7228ef70086007c35887d704523c1416a819908d615d477086271df63eac30a91170a322602022cf0300223c1c269800b1df2082401b8f0100063bfc03e803b1cfa0fc489c90fd0eae429c8268781010e3914021804503a2074c04c8eb7060a08940628349034a3bda022c20900063bfc03e9139214e1d5c3c080871c8a421c3d9800702963bdc2358f05008a3bea043c209007639f400381d91932052c1828d991ded017e02a805e8023002c77c8341041200dc78080031dfe01f401d8e7d002237ec02a8031019e017e81d934a8023017c008806d80b63bf2008c0371e02002c77c80110196034c7228ef71e0a01143d7902525da3bf2022c0031dfe107401d8e7d0a3200fc21f843b0c2a12640b48ee08023000c77f807d04120d040228dfb083a00ec73e8519007e001c843913919621d6c3d9909b0f0210ec24c849b1c8a010c64480d503a20c140a587e51dee00447c482ef1de9011602a80cf20760112005cf0307e2002c3ff8f068017002c781822b07e2132c42387fd1dee3bd419d80031dfe196c77d8f050d463bf4976862b0d1d002e07f803b1cfa00c478180371e024d2c0368e4503b2002c782406d8e8a401c3a190c9007639f4018822b07e2132c4238ef500063bfc003909119da1ffc2b987fd060a0744783905f065a3bdc17782f11afa004409140638f160a0c3d140379e063bf40018eff007639f429a923b00c63a3a001c0370006391201bc4a7006d018e7d0915e806f018c7628171006d018e01d8e7d00c63bec01f803707e234cc69a80031c8a132425385f109e63bf42378f05010e3c1c03692ec810f129c26486af0d5a49c490f406d9bf6001c98c4003806e11bc03f8dfb019237ec0318efb006e00ec73e80071dfa000c3a1902520822934055844522ba0d9a031c469006f00dc722808700860fc403184a70135018e0368f031e023bf401d8e7d00c63adc07680371c8a001c0e880f101523bea043c06d1e06018c75b80371c8a3c0423983f11a6634d46fd81ed01a2033c77b8ec50992129c77e808703a207d407b86b32609021e01d8e7d000e33b40398efb0a32046491f406d806e3914253806d003a1802036c0871df6133c01d8e7d00c63adc07680371c8a3c0400383f1013607443f2876700da049c7628493071215fc0d880a3041a092c74782bf1bf5049e01d8e7d1e02018c75b80ed000e1f943ad8127045205d2043c03701523912031c0371c8a0fc426484a700c6074490f406387e200dc72284a70992487c01b8e4500c63c0c25384c91e02079c76284910bb200ec73e80070832109c77d8efd0a321d7a031c59705e500de780803b1cfa01fc01b80871d8a032c0ec80631e0605f475b85971eee3bec28c819f1d1e397c2eb8cf0833f48846488cf082fb021c76280631e0600ec73e81d91e0205d411481270eb6067a093c78503e1021e780803b1cfa001c0938dfb01922c640f98eb703ae0a7c043817d1df507ce0938dfb000e3c0477e8b190e921ce43a287350e86409423981f31e0600ec73e85971eee3bec28c841b235a154c727843e824f3bf4780803b1cfa001c2358efb1e0a14640938e8f02fe080c781923f0f72401c81f8cf71d6d080e0bf838a824f3bf420d803b1cfa146402d822f006e01dc00383f101d6080c781821f040a29348d680ab0b0e049c4ee8d1f07063bd4135839c840b14643de87390bbe1542101cd011f4248fa031c47303e600ec73e8f01000e032c10581d90bb2092423587851df6420c03141f39bf603240f6ceff007639f46fd8031000e019c3a190250f3e3bec031d23f1df9002e07f800707e2018c58c877b0e860c1481290d91dee002c783879f1dfe3bf42108d76815311a425483f11fc200ec8aa83f1009a12a4213845d1fc2423c0f680a90cde234415187a50c4107b6254873c810f00ec73e81d701da1d0c3a2806d214e06c401d8e7d03ae0fc4108820f1e063be4267886d107a021a0b8c17108de37ea0b8c1f31dfa00ec73e80cf040a1d0c3a490250e6e05c40e881d91c8a47f4676859704063bea0b8c4c9000e0fc42348efb042613cc78292ed1e0e1ac41c781ed1dee326c0a581708427001c2eb85e50492082c781420580763dec73e41f3807639f4003846f1bf600c406791d31dfa) (ReplayFast.packedGroup 6 0xdfc1cf810d022a11d451340b7816e301c6ec8c02816f1bd42a681730de500f601585590a021bac0d6871513c1002e00281090a0200ac2ac80b7009e42ac07c884d18821c540d680e30cf6037c0fb902108c205fc2a0803d080601cc00540e3909a04242ac8cbb005602dc33d831509aa0b54027828d18821c54280855704be06b40bf8005215603e4133820c816f310438a81ad0056037c42680b70aae097c039807102fe3b048ab837504be05fc0388ecd1da605cc30a81b1000a40a457b40b798821c6c08481f7065500ae81c802b0446110c2808aff016e04b422680e2825b04fc24340e3960a3f142ac8153005601cc22984330a0204b409c901f01c61bac01c823b242a01d41ee866b0579038e2ac85010272407c7e28153160a02dc015807315fe0864372853d050e16e407187130cd62e6c01c90dd07b904e67e2855902a62c1409680b70056114c219850115fe08643728139050e0a14071871b0b7e4b140bc82e0827301cc37586ed007208ec90a807507ba425c1ba81d6825b02dc09c81590dda04b20accee31f8a1564582802b0a022bfc7d4817902b616b410c86e504220a1438985cd039104e62ac8501203e14fc096c0730dd62afc275869a816f110c2808fbd0886096c01582230886140457f8fc50ab22c1438d852701c6084c0ac8139025a02dc8f441398e36061418180b5096d04b60ac850115fe3f145828559117a24c40cb8def065500ae11184430a022bfc7e28559005622f45898bcb241209ec09c81ed201224c47bc853a80570864221850115fe1564372812d04fe4abc015412d9f8a15641248159025a41ac0e58dce8493110c679423b98122fd47118b3e846300ac47492e084473f142ac8b0507a208c411d856f044508ee221855907a208c411d855907a2110c7e28b0519d60bdc453858116f108ee2808aff1f8a2c142df871b01c6101c176834d08160bdc774802a83db07b40154231888608c411d8dcf02b233ca11dc5111dc615641e88f788463110c0968cf284473f7c80e8fe1108e0c8a10ccb050e121c1c3878c41253a123a109c10908aa00aa108c28b00360f0a107c039073e0122106c175217e010a09bc46d24f901c60388136840b1b741594203993e328438e41f98dda27020f9d02301e107c603989b883db09f413d887f1f61076663c8f490dee14aa0ebc32322460b7a0e9c433021a3aba0d9c0050285067e209871f0bbd027e0b980050076046c0cf8115021a06cc53b809e836729dc0d8d2f3144d067e19f8bd1251d05ce0b989a7133e066e327803883331404566418b8e12349404185ab1035060e33386e31b0105d60be817512b62d544aa417f800a0f2a0bec95f001e1bcc4af4175976225720a9c5031fb6054a0b8c411217e0d641469289064903de1fa8b4708260d8c07b416994be1c5437e415789c23f3a0a2c7070289052e01284ae828701cc581412784460f8206fc55901bd048e30192a6823b18c41dd411994be1c545cd4061851a018207fc9111f5903de1bf913b219e34fc7d984c70416441a078cab301e22bb407acb5504dd03c60398bb115dd03ae280814281d30dbc2fa40d7966a035c59b8679023a1c8a06bc07317622ce206ac8610085032e0648db7200102ae20f89c681532b948148a14814b1ba463640438152010c055895105d202944a5404381521bac2b0804281572ec4054c07312a5010e4a4894100860fd47e189170e4a16e42dd8cd5128d02960398953014a37444a440a5814a251c280855b0b7643744a680a908ea04c409240a9814a251c2dd89410bae08c42ef40a58c221a842d3854b06e5028e05184bf098e3d62051cf5709823d7204dc1f913590266342826e812b08ec5a4404995960124572408792f6411c494406d8ffe1ada033c32b1052025417b802a80bf1bb4092855924f90136376854322d644dc36a86d90b65012695d826e808b012407d81eb0291010e4a0893f128a25240218bb112a2011489f8f6323222d543b2404586262542021d1531c3500fe2db8097056e1a0a01dc2910789004e048832680232d740028acf06fe004401d801317920fd42be841307ae25fa01dc1ad0021004e0088729227e2f32008c073179d002e01c8abf1e663ce2003cabf1d95000e0058ec500063bfc01d8e7d000e3bf425e80110026074401f846b1df611bc7808a4d0f72401c3f280e9057d00fe6fd803b1cfa00c40018eff1dfa001c31b401380223bf40058ec500063bfc01d8e7d000e004c2eb85f10bd617bc7808f03007e05fc6fd80f51c8a48ec67687bd1df61ce46d7403f80163b1410d80031dfe00ec73e800702be33dc6818c6f02063adc1d68583055d004e0058ec50022086c0018eff1dfa00ec73e800707e23e3c12e8dfb03063c0407a8e45247633b43de8efb0e72146403985528023004474780031dfe3bf4009923a806f0f8c8334013807639f407580031dfe108425e800707e21ee43de917d1f3e12148ad87cf261e3c0c75b8ef90ffe101c82f4011807639f474780031dfe3bf425e80070932004477d849b1c8a004c6fd803f149a1ef43e08f9f0e9a0ee48ae4013807639f407580031dfe12f40058ec5000e010c64480d708de074475b8f01041a1f94009876680233bf40088e4501fe000c0ab8efe80233a3c24c80031dfe3bf425e800b1d8a00ec73e80071a66))) (q (ReplayFast.packedGroup 6 0xda02fc0211046222c03c807711aa330c47581e1021a341477188be806f22fc66f809480430084487802101aa008404a8021006e20dc010807900fa01ec4878cb711f604a42c688d500930e246714037804201e403d804900bd00866e880208057046c00840218042020401b802100f201f403b807b0056100c0a980b9104e0fd475e8f171cba07bc059886506be3ca41a180d8816701f403d872918c2217465b8862806f01e40a488e100f602cc01b80c310ae100c1fa8f1a818701ec01b80b308060fec78d40b9817201e403d83da806f02e401b80c303d602cc0f3807900f6100c7648e8101ba33dc74a81630fd633440ba40dd80f615a478c85d90271030e059807700f602e42018e4681730fd48a640b3806e008437090f501d616643758924806f008401b84b30602030c0148f90808f129c6a140378042002462440218172008402380b306c2088401b90de816700dc01080b9008e02cc06e807700f631d407d88cd042903ee03d8077189231d409640dd8042100c0238037024902ce01080b9245a02cc81980eb006e011c03c80771c7238ec38f8e348167008405c8a10806f02e402386eb006e0304112821f04520d84703856518e100de05c8021008e10ac37586e100fa01dc64383611b52165436f85d500ee01f403d8e490186134c3068e6d1cc61fe43158e6a804302e4023803701f602cc2158020816703ec2db80dd00f201dc03d80b3018206dc7188e0703fe21b41278497235e0ae44094021808e00dc2db80211c0e07fc5df83b7226d008601b802107c6160483440218042011c05c803701f604a42db80dd01fa02d4061927911ae1a0c83482c1234103f6454803681f701f403b807b1c920d8417a81b7115100de02380fb06c206dc05c8f7901f601f403b80471cd201ec72482f706c200dc72e811701f9049603b807b1c9a392c38f8e46822f01f403b871f099a39b207ec04700ee01f41b0807b1c920f8c72e81b70e1202e42ea80fd1cd2349441c81e91ca2390420688730b7621da07ec07700fa01ec72491690baa39b438f8e6881f702e424980c1099e049205cc04700f201dc03d85ab01f606fc1de836103fa38c417b82f501720e2408b8933000e06fc1b0807900f601dc71882f705ea02e400283bd037e0d842d581fd00f201ec03b8e3105ee0bd41c481171062204c30080fc822f095409a848d1f3102e62d581bf03fa0ef406e84890916095405c8007103203f62d581bf03fa0ef4468859d1b861b74195883d07d103ee00280fb008e19c438385ab1a4a045c0dc843100fa01dc10a81450262397407e8e6c82631c1c2d58d2501f6011c08b8599091604c20a2c07900f6218c885826e82631c1c2d58d25022e06f437086eb19e6145208bc5ab00f201dc03d83611c6236247eb8e3b1c6a1c7c08b80fd8cf203f4443411790c62a5c44040fd87e6219207dc7070b56349407e4047808e1b2c04b807900fa03ec394866b18a64a6408b81590262224c683888e8263051409841598e5219ac04b807900fa01ec126818b1d720c646a084692175051603c807d028a230c6598010828b01f403b8d0b11de228a098c07911b6231455188ac822f03ec3359299026204e207dc0fb022e025c03e807b028a01f4663888f205e226208bc07900fa239c68388ce81f703ec443807900f6045c02380970b5603ec048807d04ca0e2495589090462198c28787f90b421ba426792e481f7025c07d415380f2052603d88572216001441d40fb80fa01ec66380fa828b349c472413990ee01e403d8cd101ad04c603c807b1a1621cc668885a808f011c394809701f904b611086e10dd644dc2a18457018245e2092c23d092903f666380fc822f334443240fd80fa01ec44a40fb9a4e2262023c1ef0dc2011c04f871c81d7284459181ce808f01f403b807b0e121c1c365804718ea03ac64340478d9632d43838709012e03ec01b8303008e030c24940fb8d963fd403e807b197235748c18c8d1abd03ae591814481c7474436540df822e010a06ac4eb1a96244a05bc07700f60c4204fc00510610256002885480bf442c4344049860a0202022ccc3100900ae384848e801727fc5ac823f1755001e003802b13d21c540d6812500be040c005845502ba33dc2ac850108fa33bc2858577146a110c2ea8fa302fe01cc03880d4807b01cc01c40078432001c0e0803d005605fc0058559160a144c2eb8073078e2ff434a854f0f8a4094022929d1e8a48ec7a040458f3e31ba003c00b000a027c335803d005605fc22a84430ab22c142808073016e001c23a80eb0262043494e804911d20bdc118819d008a03a2024c03908062afc10780491e6a0e0404a4007807a01cc05b800b005605fc22a84430ab2097c0388ed101be149c73b800700e2097c474817f02163a240b389710eb2267206fc02b02fe0014039800b08aa110c58285bf029203f407d80d5018242947678007117a1f1c0e640078806001a05bc07300160014015817f08aa110c2ac85a719de02dc150825f029201c40ec85d301fa035666b8bbf000d02de2ac8cef021a01cc0058005005605fc58281311686057c19481bf18ce100c55f8ecb1d3a3cdc0b580d502f9027e03980b7007a00140058453086600ac01c80df20e2027c81140dfa42a050a05bc03d0056002c22980050ab2140405b8af7134a) (q (ReplayFast.packedGroup 6 0x10442098d3f1f66034c1058086816702cc05b910d25ba2d8470786db16c64bac6b78b06816f0014557837f00e62d9c5298b63016e3744040839f16d2107a05bcaaf06fe2c1c0888fe281672d7c05b8b67016634bc5b240b7816e2d8427380110dd200145578565169a02e405f8b071c4621843928b5b132a107a05fc6e9040a042c80f86450a8214249018b8721ad02e637483ef0222081408583e907ce19142a084f1044a347c90140b781662d941398b5e81672ec40398b66814f3744008405d889633ac304861f00ba1882051cd3f15c9027e376903905f2294204dc005108a2b62010c02101ed018e010806280470084011409580420402049c0210e8d02260108276810f008488340858042458a03ec02106d101ee0109086802f008400b407780423fb2038cde9032a0122032c7ef0101012e85f80d6808f021490c4027800e009a014c0071789009e8188bc4801312ec025802707aa021c29b84c30b7212fc0388305008e00a4004807b0312019403e835300ee372c2998b2d020606d416d90d107d501f603284c3097e01c402383050052002403d807d0c862cb408183b3030d01f626185b9097e01c403e804680f7320c6ac83091ae500a67dc834f05fa3edc01484d109c2452c8d44047860a3c9c0238ccd00120a5c77340479e4e0c147889111060e011c773407180f63cf2017c21b16d9009e0258027060a16e426384c3014600247a08e671e420c2418580931e59009e26384c31b9a16e426384c301460c147a08f5b005e00a401382fd017e061a017c4c709860024733802f014e01a43a290a700ca3d040c480710976124424c84df0112074490e8edd03aa33dc75f404b8986131c75685b91d4a130c182804b1b323a62049c2d31de5012e182804b1d2e33340048e8d061a38ba025c30506120c1c7178e8d008f012c0234087898612fc1828f551e56021c732830d06123bc46668f1e810f0c14004407d80ee372a03dc1890aca05fa03bc18919ed01c605a82fd05fe0e4c1448b2c80bf0d14230819c80af132c14e404992e20014021807b00fa017c02486ab00ad012603b89af009213944bd4049935a01f44d2807b0092264c23d80072496262202fc07d134a01ec00280431252017c4bd9259000e262202fc077135e139403d8007000a010c03e892900be01c420b833300ae12644ce8077131238644f18e29242d01f603d807d1b5625ea03ec049132601dc4d784eb133a01ec33589ad08f601f41fe89891a2a30fa03ec07b00ee38944d7407b809201f44bd809b00f6021c24f407b80f601dc1cd89ae80f7012403e809b135a01dc4d78005008605d4175807b217e46dc4d2828d052600e203ec07709c226ba03dc93d000a010c96f817480f34ac48de403f821a00fa024c049135e01de5aa89ac809301dc0be800509c225ec03c84eb133a012449e81831252021c038927703c6068470c85a70a06147c2d0404989c201e40248e2480f301dc0be84e112f61c1c0028043134a01e449e807b125249644c481c100ad01ee2708707000a010c2d581bf0712015c4bb822d03821724255847705ea20d203cc9a5000a47240214077800a010c03b8505125101de1f980770b4e00141bb804280ef001402180770b560dda03bc989000a010c1c090311251017e4b880710825015e4bd89a5135a0e6402b898924b210dc8ce8929249e0a34223810d093a3aa404d807f0b562d0c1f28201077a26dc0eb4057934a26b41cc85fb000e111c1d1861b021a024a022cacb13b202145234037875230bc0278037029a151c33e8fb50d9a0b9201bc3a908a60532010c073004200dc3f58005107601dc03e811500ad00de0028021012a01f401b807900ee0f240f0810d02d1008602f8021008a0014412404580fa017c0108045198620ba022c02100fa017c03c8077008a1f9c11b80b2808b15ec01b402180ee01ec6708021000a00dc0228779109d011601b80210792027c03e804511ce04ac35a8fd1239200442a286cd23e213e446d4045998601f2010c09f00fa008466187f08043027c0028021016e011407840b780fa08dc03c8077016704540ed409f9ba200da03ec021000a2014405805f1006027c69f835f104201f403d828d052a205c6a990f3103d027e010805f016e200a04ac02100f201dc40580951075017e04f80b900be02cc0618011006e01e403b81e1021a0462061cd05118502e601b872b00be01e403e807b0172349c8db87f909d61b0c467856d196622e205cc07900fa232c659858b1c4222d2059c05f0042204403c807d1966001c407409f80be008403c807d013e341c408409f9986017c03c807d1a0e21ca04accdf10dd017e01b802101c60254059805f0172352c47285a5013e48e205cccc71986203202fc0b3006e008407180b9103e242469285a500bd02e605c803701860084071807900fa01dc03d80d51a4a19ac2d285a7102a004466f8cb7236e03c446d82b50ff10356071807d00f6239c2d28cb718c623da061c7290e56239a05cc037004202e43948424817306b401b40b3812a331c4354095806e0084071807d00f616a494b80951102349c44340958b5200840718037252e19c491c8095004210a204ac5a9006e008407186712472352c40f805f9986239201bc05f11160084411807900ee07840ef8cc3021a08dc475880120c2) (ReplayFast.packedGroup 6 0x427c01a81a70062325c1ae80e3000100d600180e71af100ce004822508e2003427580090ace14d42a285b90fb601cc85e8070805b0034001903c803f003427780090996000c36087110e2e1b1c00f853f045241d4062401f801a13bc00484cb0b72000c38887170ace1adc1a9802d018a1f6c00f402f8dc21e3a016c3551e7d0026019802d001a1a8400187110e2e13bc7c384690d6e00246bd8dbb192a1d2c826916b000635ec2118dad0f16364c684400980061c5c38886b708d2151427084eb09de1a848b58155084600246b88d731ada00d420d84c3042e117c3dc87c120561d3403480cf019233e490e802f0eea07440f38d4d193a33641e980ed035d002600484c3007636845268481192900ee26180d1042e0ccc04a400981a201546dc8da5192a085c19990c51fe2002403d4033805a00348b58d97006633f427780031ad2015435087110e2e1adc6c684c30846018c6c34033801a45ac6c9821b01ca13ac131817718d100b68b58c590006310c00687110e2e00b40198c5718a2016c26184ef08d21adc6278a4d08461f046258333042e01f40698d93186900ce0018c43001a1b8437287170dce043c61680f9054a370c614832b18720c3427587ca805b311c0c4817b266e315a007c64903350036019828f006600b400186c50d821c5c31e81ab005a003401986c10d8a18f400186e30dc2003c7db8f7f0196360c69583071ac900ce01680da801b00b4001800d006611a401d8dbf18ba35fc6e48c930e8640948d68a4d0c52130c2628ddd0fc6378a019cddb18ba00b400187190e221c5c6bf8d2908e237240688033021e1e641ae8dd500a2014a038c6e10dce01c42ed810d03e5003662e800d011618a400186c50d82022423486431b9222cc6df8d7f06a6106c06887dd0e861d2c812904d08ce130c6ee8819019a3432044c02d1a5100360168d2918ba3724019808b0c52000c36286c108e235fc6d8864311660344199800d06a601a404480e50e863774812829920da3752044c217011102ee0c680ba8113130c04440e7821e3272045c08b0d2a00b40018c5d1afe34a46d88ddd1bc603440198333042e131c04440c9800603440648c7681b7000c16f408b899600b400180e7007636fc62e8d7f1a52034406d80e50bd613cc24c80690e8a429c0458c8b1aaa37541548dc881b7000c6bf8c5d005a34a406880e700763434034874b209a0b7c066c0031afe36c420683330d9246ac0d280cd1ac20c14645834b05f6036c02b83e8807700ec62780411871039e016800318ba35fc6948db11b920344019800d103217ac2ff8069093212c43a28c8b214e022a006cc5d0066000c6bf83330e321b8c38886e50e2e343410480e7097a37546a48427094a322c0a8800d06b9039e62e80031afe0344044402d805a0b2437086c10d8a190c03980390d2a34f46a240e3994a18bc64b405f80e60122029c6e30dca109c252845c805b00b462380e31b36363402986290c56367426683530d31014e6c58d8d000635a406887190dc61c4437287170dce017c02984271b2211e483682030f82204c3a681610fb1017e0018d6901a2362c252805f20263642071c00305c5032e3708bfc805b00b40018d69188e36746cd8c950e8640949768d8c80df01cc5f1402d80060b8c2668353005a032c0378698819710cc30e8d54805b0d4c13c843300061c6437187110dca1c5c37380e301ce0aec66683c1005a35a46238c7b1aa2080c18480cb03a240e448a40e780061c5c6c4832681c70b14037c629000635a46238d8d1b2200d4579405f9b1612c463d403b806a00cc690401f8d921b846c38d97170e1e3a001c0030d8a017c0398003003e0dd41bc83710d8a425401d8d1b1b361a8431483590dc61b84373806f15ee19443a887d31b0e410461b883d197a33f48af902280df1b843738b47113500ee00186c5058e452a00fc03b00061c1436286c101ce007c5dd837a80bf0b348a5403b80060db4362806e800701cc001803b0dc21a545fe8de28077038c37080730072000c36086c90d8e017c16682d30fb6159c97b8f81007637bc0ad9035170e174c8d28abf1a6e18b46da403b8dc200e437186e700763dfc075862d0cfe344c14a8c1e81d734ac14a931480bf1b8401c86c901d616046c38abf00be03ea075c6e1018203aa071c0e30abe1b0437086c702fe2b3463440eb9f022ff46ce40e38dc201cc001855f0d92094c27692f70b02214c1f383a6804b18bc0b7400381c60b640018d9b00ea09b437a4003804a038c16c86e100720dd40018d9b0c5a36646ce40e3804a1b8407180ef007203ac07b87db01f7000c3178d8c81df03bc00780f79a520b4c6cd40ef81c60094075c28d0fb60b82071c3710dc21b0436486c71ea2056c81a85b9170e01cc55f8724804b0b3c0718567059a0b3c1a287190d921c4437086e50e2e1b9c62382c5003600940a782030bba03ac65e816500be100c00a8d8681d71c640af8cf71b66030409d40e3868a0b3416280eb01c64bdc46340eb804a006c37286e7029e31a2071d2fb1fb103761f9912681b30fcc0b8406180c20e8a06ac5f922e244ec81183f51a2e104c5a380ef0d1a1a2c0b180848033192400c4021a27e0082066c0cd061a0d92061c0f11366035a05fc68d010902e62f080f0816f1b6c96e4087a276433c26383f506fe)))) (q (q (ReplayFast.packedGroup 6 0x19ac0bf81910302064c20480bd069a03a40fa81e707da265c0578934815b022c10e80e504c101d6056821d01ca098c03a86cf043a1022045c709011502b6396866b015a1ada045c66b0065019e3388cf31bde019a000c001000e034a000c0f502160004083835f08220fd408540018216000408b84eb24de040a000c0f50116034c297806501ea0204000854501de3a4413740ef852a0e8c0e98ca681a704240698169022d034e06980f50202022e04580ee8203034c040810b07ea034c0b7408b82160fcc2088005011609ba069c30502160404002826f07ea05ac081841108261c943918021010e034c11a85bd0d1a01da0b5c16b0012001413787070216015c010810682df042c07a8ddf09d6041a08ec3f5023905ae08484f702160fd4002826f023b45c4043837f023a1c8a0b4c8d90b9d059e886803c80e701cc88c406580e6019204dc073013501160398044801701cc005416580e61fea0b1c0730761057e03984e2824301cc090415d80e607320adc07317f905660398a7082ab01cc428415380e62c520a8c07316f905260398b90828b01cc5cf414180e629b209dc073159504e60398b58826b01cc5dc413180e62eaa096c07313fd04ae0398a32824b01cc4e2411780e628c208ac073157904460398aaa821f01cc56c410b80e62e3a084c07317c1041e0398c26820701cc609410180e6242a07fc07314f503f60398a9e81f701cc54840f780e6298207ac073153903ce0398c1481df01cc5a440ed80e62c6a075c073149d039e0398b4a81c701cc59340db80e6219a06ac07313e9034603989e6819f01cc52340cd80e62762065c0731415032603988ba818b440406240298052050a054c8d100110296281800880b7016c80540a38cf211ec83b8f68812b16dc0dd81bf0721024e0db814120d101fe2cd800880fb462c0044065970a019403e807f202e433a03fc4eb00fd0216899921680fb024c0028af72046021403e409387ea02146048fc3144d02162d58b85000a2bdc0428b3f25e20dda042cb85105a0212045cd67217d021600283f51812449c1fa8009219e16ac28485b9010a1672044d0cb001102166048b8515ee06848938009037e37ac59f407f8042307a03eca27021a045408f89a520c22f5a032c00515ed00fe85f8861051a00fa000c00100c901ee000893880e30004123406d800218ca034c0010b65018e000880680b700046ab405780021eea02ac001158d014e0008c6480a300042d740498002360201dc00114f900e600088b6806b00048424033800217a2017c0010e3900962d48008803f44a41838f60801b001c008400980121594006801f000e02cc3758005169a1d84558401f801a2954006801f16d600148e48ab0803f002400682e916d20092006c005003e003407a8ae2805319e4137400d803e00a40178033003e0fd4002883f08261c945a38723048208cc19a800c806700a401a402f800a010a014c7790011007e00f8033169e00a40178e3d00122f9c5d8913f17d500be0148009005e2ec45f58b5517d100be0528008805300a40174035969e00ce4c7800917622d544c8403187e6184a017c37f07ea00bc5a7897d1a2e3ecc2088413219e0cc42de85d901e60212017c0110cb2262a014cdd10011007e5b48008801b131c049400980e600345fa802f005218541468031003e30043358375065601fc00484a3174100a60188009174200345fa8033086e00a2019c00d17ea41f45ff4031800a2b940048ba1001a2fd45438295073a0e8c35d810d0c3610cc21b8109178900b614a8ca6801b00145b9800d072e30040108ae4801b0034600801fa51621f45ff400d800200343338d8100650026006802d165e00245fa812924462ffc54382a7007100260168b2f001a2dcc0048a870556007a004c02d00122cba016c00d005a300437f800506ea0f3c14680a2805b00340168bf5025219b497e8031089200cc474927f01fd00ce5ff8a87165e00145728381209d00c65ff8679001a00b45fa92fd02522a1c01885f70db6181c30480ff1fd22cba018c02d25362fd2017cd3f003d00b60168a87005e2cbc6fe8bfe805f00b437f800c805b0014572800d06b60b9c5528bfe803f0014572400d80e6007c018800d18020084017400d800a00b400680730af62b92018c4eb001900be016800d00e615ec5b9402d805a01cc0068dd1009100b6039801f000a02a200fcdd1001b00345d8801e804f03540434025800a2ac43b080b2803f007c012807317d900960398a1525163f0a00fc07316e50036012800d000a03c400f902916d2262a012c01f001a0014012926f156100961bf926f204640c40868115016625941e48168801b001400f807315ca3004006837f004e2a1a00fc005139a27ac0108a12801b2dcc92f8bec8013001496f8ae480070ab4303860908b603fa000c0030fb60004237800100ea000436086e50dce1b1c6348a3701f214fa001c07500030004004800d00061c4438b84ef00d9000636286c1003e190c37080011b4a34dc0128db080031b2400083e9005d00060008009001a000c38887170d6e13bc1a7805680031b14360801f0c861b840008c51187a009462e40018d92003436286c1003e190c0048717005a25cc1f382250d42000c38c86e30e221b94373803309de138402b8469065a0b7c0838305064e) (q (ReplayFast.packedGroup 6 0x1b7404d83ed1f5a188c248403380f203d40964011810200360008011001a00cc20380a3036e06843848057017a10242c08dff06a241a408b8055000e0c141e680350cf211ec1408cb31e5e3c8c78685c30b8202cc06483630ca90156006870900ae049c0328149004e0552019c00700660f9c17382f5024e0194384800d00ae00440518055000206dc0d08f6911a6023c0414055800213dc552806e80670044051800d0e12015c1c6803b006613dc059802100dd00d6041913b027100ce093838d007601949738000802300343848057024e0194008803507d60b9c00085fb0066023201ac709001a015c01a822b1d360fbc5df84090da21b6c1a8864702b61c8a01ac007006900ce3388032806b0034042825700aa00d45df86d1072a47ea046c6612036020a042c00d0b6207ec3ce8055006a2efc368838d072a14e40a74055801a089c1b54035801a16c436e83ed05ee00d41288d8f0f3a1e5a01ac6dd177d004600685b1025a00342d8803503fa015412c801080ab16c41f583e905ea1b7441a80f5001100d600685b10122023401a80f500aa03bc0624055801a16c40488035011a004201ac0a90012026c1184011801a03d42918084801b01540938065000217ec0068079014600d400883e90dba041c2399282806b003403c80a30e5e00d407983eb235e0fa417a831b0dba0e540fe81ff020e002430084cf003a0954003814e81e7003403c80a3010a0c6c1ef845903f90216000807901460fb436e86d10db6041c004847302961ed433183510c8e00f2006c055001a049c0328001010a00448d7803b01e611ec013813881e717ec94140858002015404280f3026a11ec09380650bf64a140ab405580aa138439740858d4202143978054810b049c03280010cf202144528130801b05540068127024a0192006c12700ca0034002803b000217ec00085bb06fe2a9c0abc6bf09ee001c037400d8342138400681310b76001c7e58144801b000423d8d07260e00320aac0050075052e42083ea824f059c8ab83970c52056c00085fd228a21d41ff80ae8213028c03c8108824b009c0a840338066381a05bc1a1016d030607e9121028502de98380a2810719e409a4039816e00e2026c0010bf6186c981804c80ff00ec067807f0626050a03fc4eb019a03c411f81250222030409381dd021a052c0d9807f0b7634ec55185890a8a0cbc087407f804a020c03a807e829703c4066803b24be033a093c0cd01e200ec0679277027503060d0812701820094096c0750011049e01d80f1034204ec02291db00ea464c0814125819a241c07841218afe175208bc57f0925042e2bf84948013167400441098b3e0022083c5a10011040e2d180088203122c00440f58b920022077c5cb001103a62e8800881cb174c00440dd8b8e002205bc1c50011028e0df80088137143c00440798b56002203bc5a7001101d6284800880e32ec404d40519ffa175201dc079028601d403c8143022203a43358001013200f401d800900e201e407486890d0e04541f9830502aa03c47f78411048a08d403b403b822a0374074867500f2050c3358007021e13dc051803b00a203340d4813a814710048958ff318f901e63508029014601940008ffb08e617ec0728aa725d616e408880b700f216a44e840e58002028c07280f10012019433c8ffb08f6137c09d40e5810a002205bc0070d4200a409d80a300ca043c0908001016e1c6c051806511a63fec8ce82e708e60a340e18c851bde4ba419140b78276043c00080a300ca0484350802911a646744ea84a2814744340518001007a02dc6b740a38222028c27580ee8147044407880a301ca0332077c143221a13f401e40e5920e0452051c0a30b560cf408840a38012044405184eb022a037606e80f08147039409d80090222050c000802910fa028c1e98f6a81cb039401480e9a2760452072c129019a13ac03a811501e2241c08840d386be19842fb830e810b21c4000407580021c241cb811500ca17ec042807505ce034c004901b0276014406040d3810a0e5c032800100ea0b9c46980cd022a19ac03880f1047e067a03ac065019a17ec08a866b00220fac1f381a106fa0fd486786bf0b72020c0698009197e1384038807501e20a3491e8cc081a71c2489384f701e207040874085802202142ae8009022a1c24335803b0183476c078408580221c24335803b00020e5c03285fb08e6055c041842f19e2198c1f4803d0da2164431e400b827604c4096813900160212056c0050275022e092823f01ed013609d829502810046003804d0cd649ac1f78011002700f47f3800080230fbc27584e1051a00041cb8075009a00445d6822b04e1004602683ef09d613841468001072e01d4057866b001202b40d081270116004c1ac8011260e104409c4011a24e0042056c04d015a0fb2057c395075501d6032806d233a01d2056c6a704e1022e3848435029601a2026c375009901d600880b31f86032a036c00b082604e2026c00509c200041cb80650bf60f8c1a682e709d6013400083ef0cc2199433a8ad509de15cc4bb800902ba11ec0058412809b0f7c17b83e3069a13ac03a89bb00da0c640fe85ab15aa3d448d380c1044e01343c9406d93760f7c17b87090116089c11582c300da3062045c34d1ea101d61ba840300ea02b40458709043a) (ReplayFast.packedGroup 6 0x1e3c005801300220522009c78f003e004c0178376803f004c00580e70042054a00dc0050221004e041800b000a016c0a140118e4619e4000400b800a0044275800b01e2004c017801b0222388c86780550069004e02880f08017002c85f800b079a1e3c009801109d643944d988610826104418380fb1c461f8468b400b802213ac005801f005e006c07180d719ca00c200fc0130006002c01d80e280270044275800b006e004c672801f0062035a01dd25101a100c63c790cf2276408c68b8087168e104c2de8113017d007e00880370cd61e3c0b84013806e004401880e2802313ac008815302a2002c1fd8e2321de317c03a81a10b72040c0048473004a01e424e806c802300dc001400b8016004407b80b309c200f409c40118016001408a8433002200bc00d8153003e42fa008c0050016045418280b301aa48bc0018152801710cc002800b005e006c00880e3021e00c407f80e300c6199c03886268023002c017801b000a10cc008811107e600ec21b80652292004a01dc005009d0046005802f0036004433584e1007600f621984371bee019201dc0d901d900460058011005e006c01d84eb009500ee005801108660a3427f8065086e0a540a084e501f500462eb8011007603ac4308517023900ee2198d3f003f0a3414a84ff00c9002e01d804909d6002c00180448017001402680510006138400f811f008e002a00fc0d1007a0e0400f4051819a01fc11f85b90bbd013e270813a809b0014078807310c2000c06b404980760014065810f0a0a000c071403b806e001401d866b009a013c024806101a1013e00280310075013601b8005007619ac06c84eb01ad00d62dc812c80371c2401a801b0e263182022c0eb01ee03ec0458fee807b42fc02483a2806f001401b80650002003401d8007007a17ec8da9170807b009c0ac4037872e003e002800f0002001c0378b550165003e006803b11b200dc0954003801e0204001871b008a00f4026801b000600043368051015a13dc7b481a1009d014600d80030cce06ca027c47b10fa46fc693404d807a001c002810e808b01d406e80a3001100f6007801b0006199c1bf866d0e361c4c0408007007a02cc09c839f0cb2043402f825700f900f60008007007a017c5aa865900dd00f62b182572095003e01e800f0732001c1bf804502c605641fa88a100ca21141498012808b408c007403d807a001c007815f204500f60078399000e008401cc159204500de01080d4801f001402240078ab2003c003889721c602c40d18609009e0b9407c8146800f003c2ac8501006e407c2858229000e3b8c681807709b60482003c005006e142c2808559203e08a400786ed146a02140328b05000e11f407c8a6315fe13ac34b847109b61e7c2198527009a014401c81c6806f021401e8037001e02140028065008a13ac092805700ee16ec539800080af02140038065188216fc219810d165607c2022c11500ae2a0c03f4037810a001c0028065007a17e42ac8501003611d408690230002033c08880991fd1003e0038085001e155c283843300ca0a6c01e80050135003e2ac800f0dda00dc2298122806f023c2ac8501001e11f409f8a35203e298c09e8c2b0a16001c582809f099601aa007c08f0ab2001c5828085000a003c22992d726523f7409780a10e3601dc0d1828d0002038404e813b008a017423d80371cad0276479808e801f0014042800700ca023c08680c1007a019400786a4811f02140038559112e21240328433000a023c01e809b8bf2186c90a8164811f156468180770a023b8c80f850b0452132c0904085810a0462046c21f024102163758b510dd6156c0cc407d800202dc0fd4063a5be019202dcb55000101560d080a31c260442024c0d1023e038a017c079005e012402a8dc1000101562da802f0e36000c0718a97016501262db800502761c6c00180ed027242fc1c0871b1ec244a406c8307028100be00285b100f216ec38d800301ae05441f980f1018610440b890bf060e03ea00ec10b0c0201e40044003805e000c0248709000213dc00d8055007a181400e806300b500760178003009200d4000800d010213dc00e8055007a1bb40a48aa70b721b741c681150cb2476402f40559ade0df482d401d803600d4000807d003a19e406982e7015e163a00ed13b0d0a021c0d9400380360074146800d0c421b6c001401d800a031c00d852f0e5e01f4771810d0746007200dc01100aa006a00ec01d0285015e1fa8114803b0c4c08a401b8b620194006818f0a8a0214051802f00ae19cc00d86dd071a00240838601003a4c246a18ff71025006e05185b107d20fb47d6834d0036350c0fe825109b9021604280ad00fa0034032818f010a16c414a85450746329c08685191a060512042c065000201f423d8085052a32dc1ce82e70d7a0df48664085800211ec03284eb20de06ca041c005022901f60068005019e03dc00884eb004203f202bc0a500fa041c46480f5258d015600686fe8093003407f8005021e01248e480648093012401e8005021e211488e4049806a01bc89f80b2806b0034024402f814600ba019c1a11546028a017c011005e0374084402f802200cc3848079005e003401a80090cee17b40fe879d00aa0fb40a588e9016a040404e4055a3763eec0808847117900d60088033001a))) (q (ReplayFast.packedGroup 5 0x6400bc03d1cf5000e01e8005004a408c0118001000e00140b0802b0e261c2c00b800319ee013a001c007006a00140b0816d009628dc001807b026e455a00bc007000a230458e801703ca0edc01c8185060600ec1934039803a0fa40288934804b408c00280f1004a00f47434025800e152402280388047001c0788161029a097c73c8019848608e44e3400980461c8a000c05d000a001c031902302c2009400480b314720d7c000888d01e100060038a39016600640004025956a28fc1af8025227e0002012cab501e20f6420b4009a0460024324800101e2016c0b080f10a922adc0158715004a08e44e3922900c300f423e8db3203d0096017803d1a7639ec03a847c800300040308ab68013003c81180f10a9205846f0851d020a13d45a78aad007a10e4012800880c7001402e9023001e03c4031805b800e090c0b091591472433c2a4805a80c7001c0b0802b0e26408c00780f1016615242908de10866016483985b9082a1c82030cb4706be44fc520405f801e020202ec005001e408c0788b4f1575016e69d85b900b10076003802b0e2a01d402c80a301d203944868107177e204c1ca80670039016603a803d00561c540044057814601e40fe4009806a0e940044011800e0042011c00500ae008c33f80411575015e01180050026010c0078b4f01e1008e011867f000e02cc02080130cb225ba011c3f508221a2c89280591a2e0dfc81183f50826081c81b83a10045015603d8f6e802f02ec00b404b85a2005a01bc037002d0126166801680770b4c00b4039882602ca017c017007200bc0154039806200ec01c80131266012c01c825f0e2a0122028c9330119013e38a838711b901361fa841f0156037c059404b806a14fc2a0808d00e901261db8db2808f229c62a404584861524059400189ce0002020cbb1000100f62b2800080773f0400040398e56000201bc6f9000100d6375800080631ba4000402f8df60002015c1ad00010046008891c80530fd444e401f87ea02ca00dc0111395005e340800080272da400040118002029c93780b2801f3744000400d805603c2005c0a307d1000e000856504d10006003800b000206cc001800d001600040af8861001e039a001c00b001a00040d9815f10c2000c0734001801a0004002803902290006005800d0022004c0008017000a00a200bc01b001a0fcc39385b9000a01fa000c001003e19e408f83a30e460fcc1fb80db206249441c292d309d21aec020865f083a09d400b877f0f42361466f8f950e41007e000813301a10046005801101c60014059800d019614140874013801600460078002801b004400680028023) (q (ReplayFast.packedGroup 4 0x2cc4b7800d00120dfc818896d1232003c094896712c24b0400e4009802a4434004896a801b00040028043000e24b405988d9123225b482b805f02e9002e0008005008600344b4800b239224b2005c0010022002c0028043002e00fc0ba4017800e002c00885b7000a19c404b800f0e12014c01b801703fa07fc01789331026015400e87950971005e0038671012e16dc04a83e50125003600680038002000a008c0050002010c005800d0042001c02180b312d2258421b800f04e625ac008802d1259004601882f9007a07e401587150e161c4c03086d90dba14348a5806919e60124048832a801b000400280431346009c4b7400b80020014005801111b2010a005c001124e2464001c0050042010a000c005000e002c0018001023602cc0078fc90019002e00380030002046c00f4003800e000c005802902c2000402683ef001e03c40868161007a00ac38a8db300660fa448689348007003c07881610e4a16e42dd80588003003c0039023000a03c4000800b0a92000c00c816104be053400b4003800a03c400585490005002e003801e800700141f780290172001c0788161045e0114001808900ae002c1ca82a4800712840784001a0460014078800102c2000c201801b224e007200dc00702c2000c0239023000a03c40a6801b0a92) (ReplayFast.packedGroup 1 0x2080130002000c003800500860fd44d58fe7010d000e0018007800e002c00080050086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39228 : (runProg 6 (evenMask 217) (s39228,get4 s39228 0) p39228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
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
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h54 h58 h61 h63 h64 h69 h84 h91 h94 h96 h99 h100 h104 h107 h116 h117 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s39228 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4043,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z704 u94 94),Z5013,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5835,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u57 Z2525 57),(R Z6839 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z263,(R (R Z4455 u96 96) u117 117),Z263,Z263⟩,⟨(R u65 Z849 65),Z5287,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,Z6072,Z1888,Z1888⟩,⟨(R u63 Z2833 63),Z7109,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4699,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5413 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6316,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3120,(R Z7593 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z578,Z4862,Z578,Z578⟩,⟨(R u57 Z1242 57),(R (R Z5639 u96 96) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2306,(R Z6528 u116 116),Z2306,Z2306⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4111,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z742 71),Z5042,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),(R Z5863 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2608 u116 116),Z6893,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R Z298 u69 69),Z4558,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z895,(R Z5327 u96 96),Z895,Z895⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6132 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2878,(R (R Z7255 u28 28) u116 116),Z2878,Z2878⟩⟩,⟨⟨Z460,Z4745,Z460,Z460⟩,⟨Z1121,Z5546,Z1121,Z1121⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6370,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z7672 u99 99),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z599,(R Z4890 u117 117),Z599,Z599⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5730,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2346,Z6570,Z2346,Z2346⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4286,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z775,Z5203,Z775,Z775⟩,⟨(R u100 Z1739 100),Z5984,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6940,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4622,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z947 84),Z5366,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1993 7),Z6200,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),(R Z7401 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z483,(R Z4786 u96 96),Z483,Z483⟩,⟨(R u7 Z1149 7),(R Z5577 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 (R Z2240 u99 99) 107),Z6428,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3328,(R (R Z7753 u28 28) u99 99),Z3328,Z3328⟩⟩,⟨⟨Z637,(R Z4933 u117 117),Z637,Z637⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z5764 u117 117),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩,⟨(R u63 Z2415 63),Z6628,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4405 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z808 u96 96),(R Z5245 u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1788 u36 36),Z6028,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7008,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4657 u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5393 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6260,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7491 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z546,(R Z4827 u96 96),Z546,Z546⟩,⟨Z1198,(R Z5612 u96 96),Z1198,Z1198⟩,⟨(R u107 Z2274 107),(R Z6486 u116 116),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3386⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4972,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1485,(R Z5784 u117 117),Z1485,Z1485⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6708,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4070 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z713 7),Z5018,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),Z5841,(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R u121 Z2542 121),Z6855,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z269,(R Z4462 u96 96),Z269,Z269⟩,⟨(R u65 Z856 65),Z5292,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,Z6092,Z1899,Z1899⟩,⟨(R u63 Z2840 63),(R Z7192 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4711 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1079,(R Z5513 u96 96),Z1079,Z1079⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6338,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7601,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z582,Z4866,Z582,Z582⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5644 u96 96),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6536 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4210,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z749 71),(R Z5047 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z5954,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z6898,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z314 7),Z4563,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z902 84),Z5337,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1957,Z6160,Z1957,Z1957⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z7275 u99 99),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z467,Z4749,Z467,Z467⟩,⟨(R Z1127 u94 94),Z5560,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2183,(R Z6394 u116 116),Z2183,Z2183⟩,⟨(R u126 Z3301 126),Z7699,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z609,Z4896,Z609,Z609⟩,⟨Z1328,Z5735,Z1328,Z1328⟩,⟨(R u126 Z2382 126),Z6580,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4295,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z780,(R Z5222 u96 96),Z780,Z780⟩,⟨Z1744,(R Z5992 u28 28),Z1744,Z1744⟩,⟨Z2667,Z6976,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z335 7),Z4631,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z998 84),Z5370,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6224,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2953 121),Z7425,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z487,Z4792,Z487,Z487⟩,⟨(R u71 Z1165 71),(R Z5582 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2255,Z6446,Z2255,Z2255⟩,⟨Z3355,Z7772,Z3355,Z3355⟩⟩,⟨⟨(R Z647 u69 69),Z4941,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u84 Z1440 84),Z5769,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2429,(R (R Z6646 u99 99) u116 116),Z2429,Z2429⟩,Z3729⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4415,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u1 Z814 1),Z5263,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6038,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u126 Z2812 126),Z7024,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z387,Z4666,Z387,Z387⟩,⟨Z1030,Z5398,Z1030,Z1030⟩,⟨(R u104 Z2072 104),Z6280,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z3046 121),(R Z7527 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z551,(R Z4832 u96 96),Z551,Z551⟩,⟨Z1206,(R Z5625 u96 96),Z1206,Z1206⟩,⟨(R u107 Z2278 107),(R Z6494 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3413⟩,⟨⟨Z682,(R Z4981 u96 96),Z682,Z682⟩,⟨(R Z1496 u94 94),(R Z5819 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u104 Z2488 104),(R Z6738 u28 28),(R u104 Z2488 104),(R u104 Z2488 104)⟩,(R Z3998 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4091,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z720 7),(R Z5032 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5847 u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2560,Z6885,Z2560,Z2560⟩⟩,⟨⟨Z290,Z4526,Z290,Z290⟩,⟨Z873,Z5296,Z873,Z873⟩,⟨(R (R Z1920 u69 69) u117 117),Z6108,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2857,(R Z7220 u99 99),Z2857,Z2857⟩⟩,⟨⟨Z446,Z4722,Z446,Z446⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5517 u96 96) u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2128 121),Z6348,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3200 126),(R (R Z7645 u28 28) u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z589,Z4880,Z589,Z589⟩,⟨(R u121 Z1271 121),(R Z5650 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2326,(R Z6546 u28 28),Z2326,Z2326⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4239 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z761,(R Z5052 u117 117),Z761,Z761⟩,⟨(R Z1706 u99 99),Z5964,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2626,Z6920,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z319 71),Z4571,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z906 84),(R Z5344 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z1963 104),Z6172,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u104 Z2914 104),(R Z7288 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z473,Z4774,Z473,Z473⟩,⟨(R u7 Z1135 7),Z5566,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2188,Z6408,Z2188,Z2188⟩,⟨Z3317,(R Z7733 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z621,Z4921,Z621,Z621⟩,⟨(R Z1339 u94 94),Z5741,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2390 126),(R Z6594 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4305,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z788,(R Z5236 u96 96),Z788,Z788⟩,⟨(R u100 Z1751 100),(R Z6002 u99 99),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2688 u20 20),Z6986,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u7 Z340 7),Z4641,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1004 84),Z5376,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2019 71),Z6236,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R Z7449 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z491,Z4796,Z491,Z491⟩,⟨(R u71 Z1172 71),(R Z5601 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2264 u36 36) u43 43),(R Z6454 u28 28),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3373,Z7793,Z3373,Z3373⟩⟩,⟨⟨Z652,Z4946,Z652,Z652⟩,⟨Z1459,Z5774,Z1459,Z1459⟩,⟨(R u107 Z2438 107),Z6660,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3773⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4437 u96 96),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u1 Z825 1),Z5270,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u100 (R Z1868 u99 99) 100) u116 116),Z6048,(R (R u100 (R Z1868 u99 99) 100) u116 116),(R (R u100 (R Z1868 u99 99) 100) u116 116)⟩,⟨(R u126 Z2818 126),(R Z7043 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4678 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1047,Z5403,Z1047,Z1047⟩,⟨(R u104 Z2076 104),Z6292,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R Z7548 u99 99),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨Z559,(R Z4836 u96 96),Z559,Z559⟩,⟨(R u84 Z1215 84),(R Z5629 u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u100 Z2282 100),Z6502,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3424⟩,⟨⟨Z689,(R Z4986 u96 96),Z689,Z689⟩,⟨(R u27 Z1554 27),(R Z5824 u117 117),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u104 Z2498 104),(R Z6754 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4102,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z733 71),Z5037,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,Z5854,Z1659,Z1659⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6889,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4539 u117 117),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z887 u20 20),Z5305,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1924,Z6120,Z1924,Z1924⟩,⟨(R Z2874 u117 117),(R Z7241 u99 99),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z454,(R Z4738 u96 96),Z454,Z454⟩,⟨Z1108,(R Z5538 u117 117),Z1108,Z1108⟩,⟨Z2151,Z6360,Z2151,Z2151⟩,⟨(R u126 Z3205 126),Z7656,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z595,(R Z4885 u117 117),Z595,Z595⟩,⟨Z1288,Z5712,Z1288,Z1288⟩,⟨Z2339,(R Z6560 u28 28),Z2339,Z2339⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4262 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z771,Z5198,Z771,Z771⟩,⟨Z1730,Z5974,Z1730,Z1730⟩,⟨Z2652,Z6929,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z327 71),Z4579,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z910,(R (R Z5348 u96 96) u117 117),Z910,Z910⟩,⟨Z1975,Z6188,Z1975,Z1975⟩,⟨(R u57 Z2945 57),Z7337,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z479,(R Z4780 u117 117),Z479,Z479⟩,⟨(R u7 Z1143 7),Z5570,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 (R Z2236 u99 99) 107),Z6416,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3322,(R (R Z7739 u28 28) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z629,Z4927,Z629,Z629⟩,⟨(R u27 Z1358 27),Z5750,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2401,(R Z6602 u99 99),Z2401,Z2401⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4390,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z799,(R Z5241 u96 96),Z799,Z799⟩,⟨Z1757,Z6018,Z1757,Z1757⟩,⟨Z2731,Z7001,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z363 71),Z4650,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1013 84),Z5380,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6250,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u121 Z2961 121),(R Z7459 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u107 Z523 107),Z4819,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1182,(R Z5606 u96 96),Z1182,Z1182⟩,⟨(R u107 (R u100 Z2270 100) 107),(R Z6466 u99 99),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨Z3380,(R Z7822 u99 99),Z3380,Z3380⟩⟩,⟨⟨Z663,Z4950,Z663,Z663⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5779 u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2461,Z6672,Z2461,Z2461⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4447 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z840 65),Z5274,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1877,Z6060,Z1877,Z1877⟩,⟨(R u63 Z2827 63),Z7073,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4686,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1060,(R Z5408 u117 117),Z1060,Z1060⟩,⟨(R u57 Z2091 57),Z6306,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3104,(R Z7588 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z574,Z4856,Z574,Z574⟩,⟨(R u84 Z1227 84),(R (R Z5634 u96 96) u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u100 Z2286 100),Z6518,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3441⟩,⟨⟨(R Z699 u94 94),Z5007,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u27 Z1564 27),Z5829,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2509 57),Z6784,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4055,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z705,Z5015,Z705,Z705⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),Z5838,(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨Z2530,(R Z6844 u28 28),Z2530,Z2530⟩⟩,⟨⟨Z265,(R Z4457 u96 96),Z265,Z265⟩,⟨(R u65 Z851 65),(R Z5288 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R Z6074 u99 99),Z1893,Z1893⟩,⟨(R u63 Z2834 63),(R Z7128 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4702,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5415,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u121 Z2115 121),Z6320,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3121 u116 116),(R Z7594 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z579,Z4863,Z579,Z579⟩,⟨(R u57 Z1244 57),(R Z5640 u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2310,Z6530,Z2310,Z2310⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4115,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z745 71),(R Z5043 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1677 1),(R Z5864 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2610 u116 116),(R Z6894 u99 99),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4559,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z897,Z5333,Z897,Z897⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6136,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z2885,Z7261,Z2885,Z2885⟩⟩,⟨⟨Z461,Z4746,Z461,Z461⟩,⟨(R Z1123 u94 94),(R Z5547 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2171,(R Z6376 u99 99),Z2171,Z2171⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z7677,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z603,Z4891,Z603,Z603⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5732,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2347,Z6572,Z2347,Z2347⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4290,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z777,(R Z5204 u117 117),Z777,Z777⟩,⟨(R u100 Z1740 100),Z5986,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6950,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4623,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z950 84),Z5367,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1995 7),Z6204,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2950 121),Z7402,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z484,Z4788,Z484,Z484⟩,⟨(R u71 Z1158 71),Z5578,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6440,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3351,(R Z7755 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z641,Z4934,Z641,Z641⟩,⟨(R u84 Z1434 84),Z5765,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u63 Z2417 63),(R Z6632 u99 99),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3663⟩⟩,⟨⟨⟨Z141,(R Z4407 u117 117),Z141,Z141⟩,⟨(R Z809 u96 96),Z5258,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1789 u36 36) u43 43),Z6030,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7016 u99 99),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4658 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5394,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6264,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7513,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z547,(R Z4828 u96 96),Z547,Z547⟩,⟨Z1202,(R (R Z5613 u96 96) u117 117),Z1202,Z1202⟩,⟨(R u107 Z2275 107),(R Z6488 u116 116),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3388⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4973,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1487,Z5786,Z1487,Z1487⟩,⟨(R u104 Z2482 104),(R Z6710 u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4071 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z714 7),Z5019,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5843 u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u121 Z2547 121),(R Z6865 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z270,(R Z4463 u96 96),Z270,Z270⟩,⟨Z859,Z5293,Z859,Z859⟩,⟨Z1902,(R Z6094 u116 116),Z1902,Z1902⟩,⟨(R u63 Z2842 63),Z7193,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z436,(R Z4713 u117 117),Z436,Z436⟩,⟨Z1082,(R Z5514 u96 96),Z1082,Z1082⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6340,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3195 126),Z7604,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z583,Z4876,Z583,Z583⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z5645 u96 96),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6538 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3489⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4225,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z751 71),Z5048,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),Z5956,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2619,(R Z6899 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z315 7),Z4566,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z903 84),Z5338,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1959,(R Z6162 u116 116),Z1959,Z1959⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R Z7276 u99 99) u116 116),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z469,Z4768,Z469,Z469⟩,⟨(R Z1128 u94 94),Z5561,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2185,Z6398,Z2185,Z2185⟩,⟨(R u126 Z3302 126),(R Z7714 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z615,(R Z4898 u117 117),Z615,Z615⟩,⟨(R Z1336 u94 94),Z5736,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u126 Z2384 126),Z6588,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4298 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z782,Z5227,Z782,Z782⟩,⟨Z1746,Z5994,Z1746,Z1746⟩,⟨Z2668,Z6979,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z336 7),(R Z4635 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z999 84),Z5371,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6226 u116 116),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2954 121),(R Z7444 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z488,Z4793,Z488,Z488⟩,⟨(R u71 Z1167 71),Z5584,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2258,Z6448,Z2258,Z2258⟩,⟨Z3357,Z7775,Z3357,Z3357⟩⟩,⟨⟨(R Z649 u69 69),Z4942,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5770 u117 117),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2431,(R (R Z6648 u99 99) u116 116),Z2431,Z2431⟩,Z3752⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4427 u96 96),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u1 Z817 1),Z5265,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6040,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u126 Z2813 126),(R Z7025 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4667,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1032,(R Z5399 u117 117),Z1032,Z1032⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6284,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7531,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z553,(R Z4833 u96 96),Z553,Z553⟩,⟨(R Z1207 u20 20),(R Z5626 u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u100 Z2279 100),(R Z6496 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3415⟩,⟨⟨Z683,(R Z4983 u96 96),Z683,Z683⟩,⟨(R Z1497 u94 94),Z5820,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u104 Z2489 104),Z6739,(R u104 Z2489 104),(R u104 Z2489 104)⟩,(R Z3999 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4094,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z722 7),Z5033,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5848 u117 117),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2564,Z6886,Z2564,Z2564⟩⟩,⟨⟨Z291,Z4527,Z291,Z291⟩,⟨Z881,Z5300,Z881,Z881⟩,⟨(R (R Z1921 u69 69) u117 117),Z6112,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2858,Z7223,Z2858,Z2858⟩⟩,⟨⟨Z450,Z4723,Z450,Z450⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5518 u96 96),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2136,Z6350,Z2136,Z2136⟩,⟨(R u126 Z3201 126),Z7652,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z591,Z4881,Z591,Z591⟩,⟨(R u121 Z1279 121),Z5709,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2330,(R Z6548 u28 28),Z2330,Z2330⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4245,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z764,Z5054,Z764,Z764⟩,⟨Z1712,Z5968,Z1712,Z1712⟩,⟨Z2629,(R Z6922 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z320 71),(R Z4574 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z907,(R Z5345 u96 96),Z907,Z907⟩,⟨(R u104 Z1965 104),Z6176,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u104 Z2920 104),(R Z7297 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z476,Z4776,Z476,Z476⟩,⟨(R u7 Z1137 7),Z5567,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2219 107),(R Z6410 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3318,(R (R Z7734 u28 28) u99 99),Z3318,Z3318⟩⟩,⟨⟨Z623,Z4923,Z623,Z623⟩,⟨(R Z1340 u94 94),Z5744,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2391 126),(R Z6596 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4306,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z791,(R Z5237 u96 96),Z791,Z791⟩,⟨(R u100 Z1752 100),(R Z6004 u99 99),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6992 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z342 7),Z4642,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1007 84),Z5377,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2023 71),Z6240,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),(R (R Z7451 u28 28) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z492,Z4797,Z492,Z492⟩,⟨(R u71 Z1174 71),(R Z5602 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2266 u36 36) u43 43),(R Z6456 u28 28),(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨Z3375,(R Z7796 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z653,Z4947,Z653,Z653⟩,⟨Z1461,(R Z5775 u117 117),Z1461,Z1461⟩,⟨(R u107 Z2440 107),Z6664,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3793⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4439 u96 96),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u1 Z827 1),Z5271,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1871,Z6052,Z1871,Z1871⟩,⟨(R Z2821 u117 117),(R Z7058 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4679 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1049,(R Z5404 u117 117),Z1049,Z1049⟩,⟨(R u104 Z2080 104),Z6296,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R Z7551 u99 99),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨Z561,Z4849,Z561,Z561⟩,⟨(R u84 Z1220 84),(R Z5630 u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u100 Z2283 100),(R Z6506 u99 99),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3425⟩,⟨⟨Z691,(R (R Z4987 u96 96) u117 117),Z691,Z691⟩,⟨(R u63 Z1557 63),Z5825,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u104 Z2500 104),Z6755,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4103,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z736 71),(R Z5038 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),Z5855,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6890,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z295 u69 69),Z4543,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z891 84),(R Z5307 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1931,Z6124,Z1931,Z1931⟩,⟨(R (R Z2875 u117 117) u127 127),Z7244,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z456,Z4740,Z456,Z456⟩,⟨Z1112,Z5540,Z1112,Z1112⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6362 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3207 126),Z7657,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z596,Z4886,Z596,Z596⟩,⟨Z1296,(R Z5713 u117 117),Z1296,Z1296⟩,⟨Z2342,(R (R Z6562 u28 28) u116 116),Z2342,Z2342⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4263 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z772,Z5200,Z772,Z772⟩,⟨(R Z1734 u36 36),Z5976,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2657,Z6931,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z328 71),Z4581,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z915,(R Z5349 u96 96),Z915,Z915⟩,⟨Z1977,Z6192,Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R Z7353 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z480,Z4781,Z480,Z480⟩,⟨(R u7 Z1145 7),(R Z5573 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z6420,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3323,(R Z7740 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z631,Z4930,Z631,Z631⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z5761,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,⟨(R u63 Z2404 63),Z6618,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4391,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z805 u96 96),(R Z5242 u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1758,Z6020,Z1758,Z1758⟩,⟨Z2735,(R Z7002 u99 99),Z2735,Z2735⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4651,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u84 Z1017 84),Z5390,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6252,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u121 Z2962 121),(R Z7470 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4822 u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1184,(R Z5609 u96 96),Z1184,Z1184⟩,⟨(R u107 Z2271 107),(R Z6468 u99 99),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3382,(R Z7829 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z4966 u96 96),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5780,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6694 u116 116),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4450 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z843 65),Z5275,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,(R Z6062 u28 28),Z1879,Z1879⟩,⟨Z2828,Z7078,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z418 65),Z4687,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1070 u69 69),Z5409,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u57 Z2093 57),Z6308,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3116,(R Z7589 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z575,Z4857,Z575,Z575⟩,⟨(R Z1232 u96 96),(R Z5635 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2287,Z6522,Z2287,Z2287⟩,Z3443⟩,⟨⟨(R Z701 u94 94),(R Z5008 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z5830,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u57 Z2512 57),(R Z6808 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4034 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4059,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z707 7),Z5016,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R Z5839 u117 117),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R u121 Z2535 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z267,(R Z4458 u96 96),Z267,Z267⟩,⟨(R u65 Z853 65),Z5289,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,(R Z6076 u99 99),Z1894,Z1894⟩,⟨(R u63 Z2836 63),(R Z7136 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4703,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1076,(R Z5510 u96 96),Z1076,Z1076⟩,⟨(R u121 Z2117 121),(R Z6324 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3123 u116 116),(R (R Z7595 u28 28) u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z580,(R Z4864 u117 117),Z580,Z580⟩,⟨(R u57 Z1245 57),(R Z5641 u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2313,Z6532,Z2313,Z2313⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4191,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z746 71),Z5044,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1678 1),Z5866,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2611,Z6895,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z305 7),Z4561,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z899,Z5334,Z899,Z899⟩,⟨(R u104 Z1951 104),(R Z6142 u99 99),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z7272 u99 99),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z462,(R Z4747 u117 117),Z462,Z462⟩,⟨(R Z1124 u94 94),Z5548,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2177,Z6380,Z2177,Z2177⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R Z7688 u28 28),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z605,Z4892,Z605,Z605⟩,⟨Z1316,Z5733,Z1316,Z1316⟩,⟨(R u126 Z2377 126),(R Z6574 u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4291,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z778,Z5205,Z778,Z778⟩,⟨(R u100 Z1741 100),Z5988,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6961 u28 28),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4627,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z969 u91 91),Z5368,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1996 7),(R Z6208 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2951 121),(R Z7413 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z485,Z4789,Z485,Z485⟩,⟨(R u71 Z1161 71),Z5579,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,(R Z6442 u116 116),Z2242,Z2242⟩,⟨Z3352,(R Z7758 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z644,Z4935,Z644,Z644⟩,⟨(R u84 Z1435 84),Z5766,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2423 u43 43),(R Z6640 u99 99),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3725⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4411,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z810 u96 96),Z5261,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R Z1790 u36 36) u43 43),Z6032,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7018 u99 99),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4659 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5395,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z2070 104),(R Z6268 u99 99),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7522 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z548,(R Z4830 u96 96),Z548,Z548⟩,⟨(R Z1203 u20 20),(R Z5614 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 (R u100 Z2276 100) 107),Z6490,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,Z3390⟩,⟨⟨Z679,(R Z4975 u117 117),Z679,Z679⟩,⟨Z1490,Z5817,Z1490,Z1490⟩,⟨(R u104 Z2485 104),(R Z6712 u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4079,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z716 7),Z5030,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,Z5844,Z1614,Z1614⟩,⟨(R u121 Z2548 121),Z6880,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z287,Z4514,Z287,Z287⟩,⟨Z864,(R Z5294 u117 117),Z864,Z864⟩,⟨Z1908,Z6100,Z1908,Z1908⟩,⟨(R u63 Z2843 63),(R Z7208 u99 99),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z440,(R Z4714 u117 117),Z440,Z440⟩,⟨Z1088,(R Z5515 u96 96),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6342 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3197 126),Z7622,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z584,Z4877,Z584,Z584⟩,⟨(R u121 Z1268 121),(R (R Z5647 u96 96) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z6542 u28 28) u99 99),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3491⟩⟩,⟨⟨⟨Z35,Z4226,Z35,Z35⟩,⟨Z754,Z5049,Z754,Z754⟩,⟨(R u65 Z1703 65),Z5958,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,Z6900,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z316 7),Z4567,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z904 84),(R Z5341 u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 Z1961 104),(R Z6164 u116 116),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u104 Z2907 104),(R Z7277 u99 99),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z470,(R Z4771 u96 96),Z470,Z470⟩,⟨Z1129,(R Z5562 u117 117),Z1129,Z1129⟩,⟨Z2186,Z6400,Z2186,Z2186⟩,⟨(R u126 Z3304 126),(R Z7717 u99 99),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z618,(R Z4899 u117 117),Z618,Z618⟩,⟨(R Z1337 u94 94),Z5738,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u126 Z2386 126),Z6590,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4299 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z783,(R Z5231 u117 117),Z783,Z783⟩,⟨(R u100 Z1749 100),Z5996,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2671,Z6981,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z337 7),Z4638,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1001 84),Z5374,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6232,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2955 121),(R Z7445 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z489,Z4794,Z489,Z489⟩,⟨(R u71 Z1169 71),(R Z5598 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2261,Z6450,Z2261,Z2261⟩,⟨Z3359,(R Z7776 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R Z650 u69 69),Z4944,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1447,Z5771,Z1447,Z1447⟩,⟨(R u107 Z2432 107),(R Z6650 u99 99),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4430 u96 96),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u1 Z821 1),Z5266,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u100 Z1859 100),Z6042,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 Z2815 126),Z7026,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4674,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1044,Z5400,Z1044,Z1044⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6286 u116 116),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7535,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z555,(R (R Z4834 u96 96) u117 117),Z555,Z555⟩,⟨(R u84 Z1209 84),(R Z5627 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2280,Z6498,Z2280,Z2280⟩,Z3420⟩,⟨⟨Z685,(R Z4984 u96 96),Z685,Z685⟩,⟨(R Z1498 u94 94),Z5821,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2490,Z6751,Z2490,Z2490⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4095,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z723 7),Z5034,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5850,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2576,Z6887,Z2576,Z2576⟩⟩,⟨⟨Z292,Z4531,Z292,Z292⟩,⟨Z882,Z5301,Z882,Z882⟩,⟨(R (R Z1922 u69 69) u117 117),Z6116,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7229,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z452,Z4734,Z452,Z452⟩,⟨Z1103,(R Z5519 u96 96),Z1103,Z1103⟩,⟨Z2140,Z6352,Z2140,Z2140⟩,⟨(R u126 Z3202 126),(R Z7653 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z593,Z4883,Z593,Z593⟩,⟨(R u121 Z1280 121),Z5710,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,(R Z6554 u28 28),Z2334,Z2334⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4246,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z768,(R Z5195 u96 96),Z768,Z768⟩,⟨Z1717,Z5970,Z1717,Z1717⟩,⟨Z2632,Z6923,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),(R Z4575 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z908,(R Z5346 u96 96),Z908,Z908⟩,⟨(R u104 Z1966 104),Z6180,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u104 Z2924 104),Z7298,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z477,Z4777,Z477,Z477⟩,⟨(R u7 Z1139 7),(R Z5568 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2222 107),(R Z6412 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3319,(R Z7735 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z625,(R Z4924 u96 96),Z625,Z625⟩,⟨(R u27 Z1352 27),Z5745,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u126 Z2393 126),Z6598,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4307,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z795,(R Z5239 u96 96),Z795,Z795⟩,⟨(R u100 Z1753 100),Z6008,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2690 u20 20) u36 36),(R (R Z6994 u28 28) u99 99),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z361 71),Z4643,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1008 84),(R Z5378 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6244,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u121 Z2959 121),Z7453,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z493,(R Z4813 u96 96),Z493,Z493⟩,⟨(R u71 Z1175 71),(R Z5603 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2267 u36 36) u43 43),Z6460,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3376,(R Z7819 u99 99),Z3376,Z3376⟩⟩,⟨⟨Z654,(R Z4948 u117 117),Z654,Z654⟩,⟨Z1464,Z5776,Z1464,Z1464⟩,⟨(R Z2451 u127 127),(R Z6666 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3794⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4442 u96 96),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u1 Z828 1),Z5272,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1874,Z6056,Z1874,Z1874⟩,⟨Z2825,Z7059,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z404 1),Z4682,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1051,Z5405,Z1051,Z1051⟩,⟨Z2083,Z6300,Z2083,Z2083⟩,⟨(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R Z7568 u28 28),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨Z564,Z4852,Z564,Z564⟩,⟨(R u84 Z1221 84),(R Z5632 u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2284,(R Z6508 u99 99),Z2284,Z2284⟩,Z3427⟩,⟨⟨Z693,(R Z4989 u96 96),Z693,Z693⟩,⟨(R u63 (R u27 Z1560 27) 63),Z5826,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨Z2503,(R Z6762 u116 116),Z2503,Z2503⟩,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4106 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z739 71),Z5039,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),(R Z5858 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6891 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z296 u69 69),Z4546,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z892 84),(R Z5308 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6126,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R Z2876 u127 127),(R Z7248 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z457,Z4741,Z457,Z457⟩,⟨Z1114,Z5544,Z1114,Z1114⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6364 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7659,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z597,Z4887,Z597,Z597⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5714,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2344,(R Z6566 u28 28),Z2344,Z2344⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4274,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z773,Z5201,Z773,Z773⟩,⟨(R Z1735 u36 36),Z5978,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6936 u28 28),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4582,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z917,(R Z5350 u96 96),Z917,Z917⟩,⟨(R u7 Z1990 7),(R Z6194 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),Z7364,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z481,Z4782,Z481,Z481⟩,⟨(R u7 Z1146 7),Z5574,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2238 107),(R Z6422 u99 99),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3325,(R (R Z7748 u28 28) u99 99),Z3325,Z3325⟩⟩,⟨⟨Z632,Z4931,Z632,Z632⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z5762,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,⟨(R u63 Z2409 63),Z6620,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4399,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z806,(R (R Z5243 u96 96) u117 117),Z806,Z806⟩,⟨Z1763,(R Z6022 u116 116),Z1763,Z1763⟩,⟨Z2738,Z7003,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z365 71),Z4654,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5391,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z2064 104),(R Z6254 u28 28),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u121 Z2963 121),(R Z7473 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u107 Z532 107),Z4823,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1196,(R Z5610 u96 96),Z1196,Z1196⟩,⟨(R u107 Z2272 107),Z6472,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3384,(R Z7831 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4968,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5781,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6702 u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4451 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z845 65),Z5285,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1883,(R Z6064 u28 28),Z1883,Z1883⟩,⟨Z2829,(R Z7097 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z421 65),(R Z4695 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5410,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u57 Z2100 57),(R Z6310 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3118 u116 116),(R (R Z7590 u28 28) u99 99),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z576,Z4860,Z576,Z576⟩,⟨Z1235,(R Z5636 u96 96),Z1235,Z1235⟩,⟨(R u100 Z2288 100),Z6524,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3445⟩,⟨⟨(R Z702 u94 94),Z5009,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u63 (R u27 Z1571 27) 63),(R Z5832 u117 117),(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨(R u57 Z2518 57),Z6814,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4069 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z710 7),(R Z5017 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5840,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 Z2541 121),Z6852,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z268,(R Z4459 u96 96),Z268,Z268⟩,⟨(R u65 Z854 65),Z5290,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,Z6080,Z1897,Z1897⟩,⟨(R u63 Z2839 63),Z7141,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4710 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1077,(R Z5511 u96 96),Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z6328,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7596 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z581,Z4865,Z581,Z581⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5643 u96 96) u117 117),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6534 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4199,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z748 71),Z5045,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R Z5869 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2612 u116 116),Z6897,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4562,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z901 84),(R Z5336 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u104 Z1954 104),Z6148,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7274 u99 99),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z464,Z4748,Z464,Z464⟩,⟨(R Z1126 u94 94),Z5549,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2180,Z6392,Z2180,Z2180⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R Z7690 u28 28) u99 99),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z606,Z4895,Z606,Z606⟩,⟨Z1322,(R Z5734 u117 117),Z1322,Z1322⟩,⟨(R u126 Z2380 126),(R Z6576 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4294,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z779,Z5206,Z779,Z779⟩,⟨Z1743,(R Z5990 u28 28),Z1743,Z1743⟩,⟨(R Z2665 u99 99),Z6973,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z334,Z4630,Z334,Z334⟩,⟨(R u84 Z997 84),(R Z5369 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1997 7),Z6212,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2952 121),Z7419,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z486,Z4791,Z486,Z486⟩,⟨(R u71 Z1163 71),(R Z5581 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2254,(R Z6444 u116 116),Z2254,Z2254⟩,⟨Z3353,(R Z7765 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z646 u69 69),(R Z4939 u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1436,Z5768,Z1436,Z1436⟩,⟨(R u107 Z2428 107),(R Z6644 u99 99),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3727⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4413,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z811,Z5262,Z811,Z811⟩,⟨(R Z1791 u43 43),Z6036,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 Z2809 126),(R Z7021 u99 99),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4663,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1023,Z5397,Z1023,Z1023⟩,⟨(R u104 Z2071 104),Z6272,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7524 u28 28) u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z550,(R Z4831 u96 96),Z550,Z550⟩,⟨(R Z1205 u20 20),(R Z5615 u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 (R u100 Z2277 100) 107),Z6492,(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,Z3412⟩,⟨⟨Z680,Z4977,Z680,Z680⟩,⟨(R Z1495 u94 94),Z5818,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2487,Z6713,Z2487,Z2487⟩,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4083,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z719 7),Z5031,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z5845,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R Z2556 u117 117),Z6884,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z288,Z4523,Z288,Z288⟩,⟨Z869,Z5295,Z869,Z869⟩,⟨(R Z1919 u69 69),Z6104,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2848,(R Z7217 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z443,(R Z4715 u117 117),Z443,Z443⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5516 u96 96),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2126 121),(R Z6344 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3198 126),(R Z7643 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z585,(R Z4879 u117 117),Z585,Z585⟩,⟨(R u121 Z1270 121),(R (R Z5648 u96 96) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2325,(R (R Z6544 u28 28) u99 99),Z2325,Z2325⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4227,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z758,(R Z5051 u117 117),Z758,Z758⟩,⟨(R u65 Z1704 65),Z5960,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,(R Z6910 u99 99),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z317 7),Z4570,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z905 84),(R Z5342 u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 Z1962 104),Z6168,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u104 Z2912 104),Z7280,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z472,Z4773,Z472,Z472⟩,⟨(R u7 Z1132 7),Z5564,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,Z6404,Z2187,Z2187⟩,⟨(R (R Z3315 u96 96) u127 127),Z7722,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨Z620,Z4901,Z620,Z620⟩,⟨Z1338,Z5740,Z1338,Z1338⟩,⟨(R u126 Z2388 126),Z6592,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4303,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z785,Z5233,Z785,Z785⟩,⟨(R u100 Z1750 100),Z5998,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2677,Z6983,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z339 7),Z4639,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1002 84),Z5375,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2018 71),Z6234,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),(R Z7447 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z490,(R Z4795 u117 117),Z490,Z490⟩,⟨(R u71 Z1171 71),(R Z5600 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2263 u36 36) u43 43),Z6452,(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,⟨Z3372,(R Z7778 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R Z651 u69 69),Z4945,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1458,Z5772,Z1458,Z1458⟩,⟨(R u107 Z2434 107),(R Z6652 u99 99),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3757⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4431 u96 96),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u1 Z823 1),Z5269,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6044,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u126 Z2816 126),Z7033,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4675,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1046,Z5401,Z1046,Z1046⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6288 u116 116),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z3071,Z7538,Z3071,Z3071⟩⟩,⟨⟨Z557,(R Z4835 u96 96),Z557,Z557⟩,⟨Z1212,(R (R Z5628 u96 96) u117 117),Z1212,Z1212⟩,⟨Z2281,Z6500,Z2281,Z2281⟩,Z3422⟩,⟨⟨Z687,(R Z4985 u96 96),Z687,Z687⟩,⟨Z1553,Z5823,Z1553,Z1553⟩,⟨(R u104 Z2495 104),Z6753,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4099,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z725 7),Z5036,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5853 u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6888,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z293,Z4535,Z293,Z293⟩,⟨(R Z885 u20 20),Z5304,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6118,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7231 u99 99),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z453,Z4735,Z453,Z453⟩,⟨Z1105,Z5537,Z1105,Z1105⟩,⟨Z2145,Z6356,Z2145,Z2145⟩,⟨(R u126 Z3204 126),Z7654,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z594,Z4884,Z594,Z594⟩,⟨(R Z1282 u91 91),Z5711,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2336,(R Z6558 u28 28),Z2336,Z2336⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4247,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z770,Z5197,Z770,Z770⟩,⟨Z1729,Z5972,Z1729,Z1729⟩,⟨(R (R Z2634 u59 59) u179 179),Z6926,(R (R Z2634 u59 59) u179 179),(R (R Z2634 u59 59) u179 179)⟩⟩,⟨⟨(R u71 Z322 71),Z4578,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z909,(R Z5347 u96 96),Z909,Z909⟩,⟨Z1968,Z6184,Z1968,Z1968⟩,⟨(R Z2926 u116 116),(R Z7322 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z478,Z4779,Z478,Z478⟩,⟨(R u7 Z1141 7),Z5569,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2225 107),Z6414,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3321,(R Z7737 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z628,Z4926,Z628,Z628⟩,⟨(R u27 Z1353 27),(R Z5748 u117 117),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u126 Z2394 126),Z6600,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4371 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z797,(R Z5240 u96 96),Z797,Z797⟩,⟨(R u100 Z1754 100),Z6014,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z6995 u28 28),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z362 71),Z4649,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1010 84),Z5379,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z2058 104),Z6248,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2960 121),Z7457,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4816,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1177,(R Z5605 u96 96),Z1177,Z1177⟩,⟨(R u107 Z2269 107),Z6464,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3378,(R Z7820 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z657,Z4949,Z657,Z657⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5777,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2454,(R Z6668 u116 116),Z2454,Z2454⟩,Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4443 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u1 Z830 1),(R Z5273 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1876,Z6058,Z1876,Z1876⟩,⟨Z2826,(R Z7072 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u1 Z405 1),Z4683,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1054,Z5406,Z1054,Z1054⟩,⟨(R u57 Z2089 57),Z6304,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3103,(R Z7578 u28 28),Z3103,Z3103⟩⟩,⟨⟨Z573,Z4853,Z573,Z573⟩,⟨Z1224,(R Z5633 u96 96),Z1224,Z1224⟩,⟨(R u100 Z2285 100),Z6512,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3428⟩,⟨⟨Z696,Z5006,Z696,Z696⟩,⟨(R u63 Z1562 63),(R Z5828 u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2507,(R Z6783 u28 28),Z2507,Z2507⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4107 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z740 71),Z5040,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1668 1),Z5860,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2607 u116 116),Z6892,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R Z297 u69 69),Z4557,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z894 84),Z5310,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6130 u28 28),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7253 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z459,Z4743,Z459,Z459⟩,⟨Z1118,Z5545,Z1118,Z1118⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6368,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u63 Z3231 63),(R Z7669 u99 99),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z598,Z4889,Z598,Z598⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5715,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2345,(R Z6568 u28 28),Z2345,Z2345⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4281,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z774,Z5202,Z774,Z774⟩,⟨(R Z1736 u36 36),Z5980,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2661 u116 116),Z6937,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4583,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z940 u20 20),Z5363,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1992 7),(R Z6196 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R Z7382 u99 99),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨Z482,Z4785,Z482,Z482⟩,⟨(R u7 Z1148 7),Z5575,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z6424 u99 99),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3326,(R (R Z7750 u28 28) u99 99),Z3326,Z3326⟩⟩,⟨⟨Z635,Z4932,Z635,Z635⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z5763,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,⟨(R u63 Z2411 63),(R Z6622 u116 116),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4403,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z807 u96 96),(R Z5244 u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R Z1787 u36 36) u43 43),Z6026,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7005,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z366 71),Z4655,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5392,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z6256 u28 28),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u121 Z2964 121),(R Z7484 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4824,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1197,(R Z5611 u96 96),Z1197,Z1197⟩,⟨(R u107 (R u100 Z2273 100) 107),Z6484,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3385⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4971,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1484,(R Z5783 u117 117),Z1484,Z1484⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z6704 u116 116),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z3824⟩⟩,⟨⟨⟨Z247,(R (R Z4454 u96 96) u117 117),Z247,Z247⟩,⟨(R u65 Z847 65),Z5286,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,Z6068,Z1885,Z1885⟩,⟨(R u63 Z2830 63),Z7103,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4698,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5412 u117 117),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u57 Z2102 57),(R Z6312 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3119 u116 116),(R Z7591 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z577,Z4861,Z577,Z577⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5638 u96 96),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2295,(R Z6526 u116 116),Z2295,Z2295⟩,Z3446⟩,⟨⟨(R Z703 u94 94),Z5010,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u63 (R u27 Z1572 27) 63),(R Z5833 u117 117),(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨(R u57 Z2524 57),Z6835,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4042⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39228 ok39228)
