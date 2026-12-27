import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s24013 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026930672914726952) (lf 155653) (lf 155653)) (node (lf 8707709976289488486540) (lf 8456585306) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564368585) (lf 828753600296828940) (lf 14564368585) (lf 14564368585)) (lf 3440961)) (node (node (lf 647215) (lf 1116987273641672748) (lf 647215) (lf 647215)) (node (lf 100617327796375) (lf 1103489670241091596) (lf 100617327796375) (lf 100617327796375)) (node (lf 2040009) (lf 999913479236878398) (lf 2040009) (lf 2040009)) (lf 3375485)) (node (node (lf 10134659209) (lf 1116998268757737530) (lf 10134659209) (lf 10134659209)) (node (lf 5704851525) (lf 1103486372645683226) (lf 5704851525) (lf 5704851525)) (lf 9224480056518695862450) (lf 116555346771979)) (node (node (lf 87046201075363972919820304) (lf 1026930672914841672) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1695823) (lf 1130517867491098672) (lf 1695823) (lf 1695823)) (lf 3326217) (lf 1026906483659030556))) (node (node (node (lf 1597587) (lf 126450683002920) (lf 1597587) (lf 1597587)) (node (lf 12819243183) (lf 1117019159881777254) (lf 12819243183) (lf 12819243183)) (node (lf 15034212510) (lf 7453367393773962166294) (lf 15034212510) (lf 15034212510)) (lf 3359063)) (node (node (lf 3288473613) (lf 1026920777309962294) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957909018) (lf 1130500273425743892) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 893035) (lf 85771235835932)) (node (node (lf 50029725442067) (lf 136347495645242) (lf 50029725442067) (lf 50029725442067)) (node (lf 15436726466) (lf 16443179040) (lf 15436726466) (lf 15436726466)) (lf 2039929) (lf 125352782102535)) (node (node (lf 368645) (lf 1117002667207360584) (lf 368645) (lf 368645)) (node (lf 6510223433) (lf 138004682702958) (lf 6510223433) (lf 6510223433)) (lf 3277079) (lf 1116978477548781596))) (node (node (node (lf 13221601413) (lf 125352782102568) (lf 13221601413) (lf 13221601413)) (node (lf 11879702701) (lf 1103478674856214536) (lf 11879702701) (lf 11879702701)) (node (lf 1859683) (lf 114361557975072) (lf 1859683) (lf 1859683)) (lf 3391845)) (node (node (lf 1812111379) (lf 9150485880549023481910) (lf 1812111379) (lf 1812111379)) (node (lf 69823216672799) (lf 134700240994326) (lf 69823216672799) (lf 69823216672799)) (lf 1958097) (lf 94567328596012)) (node (node (lf 15944730714125) (lf 9150485886046581620800) (lf 15944730714125) (lf 15944730714125)) (node (lf 14564270217) (lf 1103478676869480486) (lf 14564270217) (lf 14564270217)) (lf 2056429) (lf 1116978477548240924)) (node (node (lf 3288670247) (lf 1026937271729553492) (lf 3288670247) (lf 3288670247)) (node (lf 1744981) (lf 1130534361507938372) (lf 1744981) (lf 1744981)) (lf 3309863) (lf 100059450884136))) (node (node (node (lf 1269899) (lf 7822320301741961707564) (lf 1269899) (lf 1269899)) (node (lf 1499191) (lf 1103512759717183496) (lf 1499191) (lf 1499191)) (node (lf 65428391780391) (lf 936849888971980842) (lf 65428391780391) (lf 65428391780391)) (lf 3309935)) (node (node (lf 10182981046450943836164) (lf 100064014581814) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 869299194305118384) (lf 1130517865746268182) (lf 869299194305118384) (lf 869299194305118384)) (lf 13651140118577370775602) (lf 9328869434)) (node (node (lf 2214846487) (lf 8412724209487914467392) (lf 2214846487) (lf 2214846487)) (node (lf 99740291233317385788735498) (lf 1130500274902138922) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3195139) (lf 1116978477548388380)) (node (node (lf 95669055742090) (lf 125352782102614) (lf 95669055742090) (lf 95669055742090)) (node (lf 1540295949653041234) (lf 1130534362850115672) (lf 1540295949653041234) (lf 1540295949653041234)) (lf 3522869) (lf 136347495383080)))) (node (node (node (node (lf 286731) (lf 109959619084328) (lf 286731) (lf 286731)) (node (lf 3288719403) (lf 9150612004428334268512) (lf 3288719403) (lf 3288719403)) (node (lf 16711885001) (lf 909828289194442764) (lf 16711885001) (lf 16711885001)) (lf 3490121)) (node (node (lf 1433745) (lf 1026915280154820652) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651925142) (lf 1103500665357533196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 59930564976683) (lf 999917878491414608) (lf 59930564976683) (lf 59930564976683)) (lf 3473789)) (node (node (lf 14564139159) (lf 109958276907066) (lf 14564139159) (lf 14564139159)) (node (lf 125908377215173) (lf 1130514567479771162) (lf 125908377215173) (lf 125908377215173)) (lf 8523817079) (lf 7114244107)) (node (node (lf 352291) (lf 109958277054536) (lf 352291) (lf 352291)) (node (lf 14027448523) (lf 1130534360165761072) (lf 14027448523) (lf 14027448523)) (lf 3260685) (lf 1026906483659063324))) (node (node (node (lf 872488965) (lf 125351037190184) (lf 872488965) (lf 872488965)) (node (lf 16040452267) (lf 1130480481410842632) (lf 16040452267) (lf 16040452267)) (node (lf 53332287299617) (lf 828753601236353050) (lf 53332287299617) (lf 53332287299617)) (lf 3391835)) (node (node (lf 5435957257) (lf 7822284278442500816950) (lf 5435957257) (lf 5435957257)) (node (lf 12953559197) (lf 1130507970007253012) (lf 12953559197) (lf 12953559197)) (lf 892973) (lf 94560953106439)) (node (node (lf 85231410240267290920763402) (lf 1117015860944044090) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 48933166948361) (lf 134703328296992) (lf 48933166948361) (lf 48933166948361)) (lf 25233924184) (lf 8456585227)) (node (node (lf 56628540153895) (lf 1117009263874195540) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027448521) (lf 1130517868430622782) (lf 14027448521) (lf 14027448521)) (lf 3375389) (lf 94561892663336))) (node (node (node (lf 319495) (lf 136347495776296) (lf 319495) (lf 319495)) (node (lf 11879686289) (lf 1103486371437723656) (lf 11879686289) (lf 11879686289)) (node (lf 7181492323) (lf 828759099599880230) (lf 7181492323) (lf 7181492323)) (lf 3539301)) (node (node (lf 5570256915) (lf 8412670160794827784246) (lf 5570256915) (lf 5570256915)) (node (lf 864796144030826654) (lf 1103475377260806166) (lf 864796144030826654) (lf 864796144030826654)) (lf 1712305) (lf 94564040146955)) (node (node (lf 86322065875085) (lf 954868681233039424) (lf 86322065875085) (lf 86322065875085)) (node (lf 119310502109321) (lf 1130507971215212582) (lf 119310502109321) (lf 119310502109321)) (lf 2007261) (lf 9150359765465805717532)) (node (node (lf 1400875) (lf 116556689129556) (lf 1400875) (lf 1400875)) (node (lf 1531270608053633044) (lf 1130522267282505802) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260715) (lf 100061598367784))) (node (node (node (lf 3020136461) (lf 900814491930394668) (lf 3020136461) (lf 3020136461)) (node (lf 34638307581975) (lf 1103464381473275916) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504007335) (lf 909828291610361904) (lf 15504007335) (lf 15504007335)) (lf 3424627)) (node (node (lf 14295408773) (lf 8486529194683838267446) (lf 14295408773) (lf 14295408773)) (node (lf 106115490054320) (lf 138003608682518) (lf 106115490054320) (lf 106115490054320)) (lf 2007251) (lf 9329000506)) (node (node (lf 4228112407) (lf 1026926275271098432) (lf 4228112407) (lf 4228112407)) (node (lf 113263322349706) (lf 1130511270018580522) (lf 113263322349706) (lf 113263322349706)) (lf 3260675) (lf 8486367050803601473564)) (node (node (lf 3288703019) (lf 136347495776342) (lf 3288703019) (lf 3288703019)) (node (lf 48934106603593) (lf 7969759126551875895304) (lf 48934106603593) (lf 48934106603593)) (lf 3522871) (lf 105558888153128)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026937269984591912) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154468903) (lf 1117015860944126048) (lf 3154468903) (lf 3154468903)) (node (lf 1558312547387064346) (lf 999910177346502668) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3178833)) (node (node (lf 1695883) (lf 1035922480751755308) (lf 1695883) (lf 1695883)) (node (lf 12953526455) (lf 1130485979774369812) (lf 12953526455) (lf 12953526455)) (lf 58830516477995) (lf 3383707)) (node (node (lf 14564139145) (lf 1117009263874179130) (lf 14564139145) (lf 14564139145)) (node (lf 1026930679425286276) (lf 1130522264061280282) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8523800679) (lf 126450683035659)) (node (node (lf 11476983971) (lf 9150593976835685220424) (lf 11476983971) (lf 11476983971)) (node (lf 1695947) (lf 134703731900490) (lf 1695947) (lf 1695947)) (lf 3244303) (lf 8412724189696705167388))) (node (node (node (lf 1409392645) (lf 1026943867054456872) (lf 1409392645) (lf 1409392645)) (node (lf 8781505959783715651750) (lf 1103466580228128776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1585320401054597152) (lf 999892586099720218) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3539291)) (node (node (lf 9731940489) (lf 8486367065097252634678) (lf 9731940489) (lf 9731940489)) (node (lf 35738356244527) (lf 1103496267847827476) (lf 35738356244527) (lf 35738356244527)) (lf 1957999) (lf 105557411561483)) (node (node (lf 711654513434574986) (lf 1117019159478976570) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14027399365) (lf 138002668584992) (lf 14027399365) (lf 14027399365)) (lf 1121531563521802424) (lf 819740897712603164)) (node (node (lf 88859811120682653817520134) (lf 116555346821204) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1008921229322158224) (lf 1103512763341062206) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3244321) (lf 94563771711528))) (node (node (node (lf 79791760605864921497911300) (lf 819749697295401004) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 450611) (lf 1103492968507588616) (lf 450611) (lf 450611)) (node (lf 15369789603) (lf 936849888703545382) (lf 15369789603) (lf 15369789603)) (lf 3457383)) (node (node (lf 12013723795) (lf 1008906378532274230) (lf 12013723795) (lf 12013723795)) (node (lf 864796144030826654) (lf 134702523662358) (lf 864796144030826654) (lf 864796144030826654)) (lf 974931) (lf 1026920777309929483)) (node (node (lf 846763051944411276) (lf 105560230510656) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14564270217) (lf 1103496269055787046) (lf 14564270217) (lf 14564270217)) (lf 1810621) (lf 819740899860201500)) (node (node (lf 58827831861283) (lf 7114276950) (lf 58827831861283) (lf 58827831861283)) (node (lf 119311307415701) (lf 1103500669920936016) (lf 119311307415701) (lf 119311307415701)) (lf 3178801) (lf 100064014286888))) (node (node (node (lf 702640716170477700) (lf 8412670155297269645356) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11437512784544503578662) (lf 134699569905676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1892519) (lf 909834889216999492) (lf 1892519) (lf 1892519)) (lf 3408249)) (node (node (lf 10256777031044682629126) (lf 1035927978309894198) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13624713411) (lf 137999044313114) (lf 13624713411) (lf 13624713411)) (lf 2023635) (lf 105560230330375)) (node (node (lf 12819095703) (lf 105561572851776) (lf 12819095703) (lf 12819095703)) (node (lf 7315480645) (lf 1103500667370799146) (lf 7315480645) (lf 7315480645)) (lf 3449251) (lf 900805694495195164)) (node (node (lf 3288702989) (lf 123152416637018) (lf 3288702989) (lf 3288702989)) (node (lf 66526426882121) (lf 972878683709308936) (lf 66526426882121) (lf 66526426882121)) (lf 3473723) (lf 1035933474257109032)))) (node (node (node (node (lf 1597573) (lf 116556688949288) (lf 1597573) (lf 1597573)) (node (lf 7449468967) (lf 1035953267077333092) (lf 7449468967) (lf 7449468967)) (node (lf 15101304989) (lf 6272586621870053474326) (lf 15101304989) (lf 15101304989)) (lf 3391829)) (node (node (lf 927837191354318986) (lf 864791188308705334) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 136352328261814) (lf 1103473178103300116) (lf 136352328261814) (lf 136352328261814)) (lf 109412288167125515646877738) (lf 3539327)) (node (node (lf 972878684649324680) (lf 8456421434) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 13826064578) (lf 137999849668640) (lf 13826064578) (lf 13826064578)) (lf 7986798647) (lf 8456454155)) (node (node (lf 15235113123) (lf 9150611991234194735176) (lf 15235113123) (lf 15235113123)) (node (lf 1958095) (lf 134704671424600) (lf 1958095) (lf 1958095)) (lf 3227925) (lf 9150611967044938924060))) (node (node (node (lf 9463472261) (lf 123153758814248) (lf 9463472261) (lf 9463472261)) (node (lf 91880723694654925561987088) (lf 1103473177297993736) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709958095064) (lf 101166210138144) (lf 123709958095064) (lf 123709958095064)) (lf 3490145)) (node (node (lf 14026940553) (lf 900819986804178998) (lf 14026940553) (lf 14026940553)) (node (lf 69823350956079) (lf 1103512760522489876) (lf 69823350956079) (lf 69823350956079)) (lf 69826438291535) (lf 126450682626055)) (node (node (lf 86871821664394) (lf 7822320312737077985344) (lf 86871821664394) (lf 86871821664394)) (node (lf 14564335817) (lf 134706147213344) (lf 14564335817) (lf 14564335817)) (lf 1007707) (lf 85767678656540)) (node (node (lf 126455515504802) (lf 9150593983432754987092) (lf 126455515504802) (lf 126455515504802)) (node (lf 6107619411) (lf 1103496271069052996) (lf 6107619411) (lf 6107619411)) (lf 3309861) (lf 1035922479140667432))) (node (node (node (lf 221195) (lf 1116987273641410604) (lf 221195) (lf 221195)) (node (lf 12282388627) (lf 1103500665089097736) (lf 12282388627) (lf 12282388627)) (node (lf 15369789637) (lf 7674728331454972461094) (lf 15369789637) (lf 15369789637)) (lf 3441003)) (node (node (lf 1220629) (lf 1008906378532306998) (lf 1220629) (lf 1220629)) (node (lf 175926223028272) (lf 1103489670912180246) (lf 175926223028272) (lf 175926223028272)) (lf 1007667) (lf 109955995090955)) (node (node (lf 8117414155484147122316) (lf 1035933474257322048) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6107521091) (lf 134705073930278) (lf 6107521091) (lf 6107521091)) (lf 14093884496544902529086) (lf 819740902544556060)) (node (node (lf 90068884532267569981440010) (lf 123153758814294) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9002984002601856041108) (lf 1130534362313244752) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3375413) (lf 6040272936))) (node (node (node (lf 385041) (lf 1116987273641639980) (lf 385041) (lf 385041)) (node (lf 105015777091735) (lf 1130496974353940492) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040039) (lf 936859785516154954) (lf 2040039) (lf 2040039)) (lf 3506553)) (node (node (lf 10671546515) (lf 105559156588602) (lf 10671546515) (lf 10671546515)) (node (lf 1728707) (lf 1130496975293464602) (lf 1728707) (lf 1728707)) (lf 2056371) (lf 109957203165195)) (node (node (lf 53330676293661) (lf 954873079279550536) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436383245) (lf 138001058758704) (lf 5436383245) (lf 5436383245)) (lf 3211529) (lf 9150539909450900865052)) (node (node (lf 97318390292621) (lf 125351439925338) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769417) (lf 7453160222693544607756) (lf 66526963769417) (lf 66526963769417)) (lf 3277119) (lf 954873077803057192))))) (node (node (node (node (node (lf 286725) (lf 1035937872303685672) (lf 286725) (lf 286725)) (node (lf 1062952877763674252) (lf 136347898544218) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16711885013) (lf 999892585160196108) (lf 16711885013) (lf 16711885013)) (lf 3522881)) (node (node (lf 81605370723245044590002182) (lf 8412724198492798189612) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642742935) (lf 1130514566540247052) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354878750920) (lf 999917877283455038) (lf 136354878750920) (lf 136354878750920)) (lf 3391869)) (node (node (lf 12416376981) (lf 105561572507706) (lf 12416376981) (lf 12416376981)) (node (lf 6778593349) (lf 1130507970409906202) (lf 6778593349) (lf 6778593349)) (lf 2040053) (lf 116556688949259)) (node (node (lf 10625756967207516225552) (lf 1035937872303800392) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5436465227) (lf 1103500667773452336) (lf 5436465227) (lf 5436465227)) (lf 3178765) (lf 85769021210652))) (node (node (node (lf 1597603) (lf 7114244136) (lf 1597603) (lf 1597603)) (node (lf 16040468655) (lf 136347898544234) (lf 16040468655) (lf 16040468655)) (node (lf 123160269275294) (lf 7674728322658879438870) (lf 123160269275294) (lf 123160269275294)) (lf 3424599)) (node (node (lf 5435957261) (lf 1035927976698921014) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957843482) (lf 134702523645972) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 7315742765) (lf 85769020735499)) (node (node (lf 50031738724379) (lf 8456454202) (lf 50031738724379) (lf 50031738724379)) (node (lf 1646665) (lf 16845832224) (lf 1646665) (lf 1646665)) (lf 206716307161176) (lf 125352782102539)) (node (node (lf 827437) (lf 1008922871206690900) (lf 827437) (lf 827437)) (node (lf 6510223377) (lf 1130511271360757822) (lf 6510223377) (lf 6510223377)) (lf 3293463) (lf 85770363551772))) (node (node (node (lf 13221666949) (lf 126450951569448) (lf 13221666949) (lf 13221666949)) (node (lf 12953460911) (lf 1130500272620437512) (lf 12953460911) (lf 12953460911)) (node (lf 6913040483) (lf 122058541875232) (lf 6913040483) (lf 6913040483)) (lf 3424613)) (node (node (lf 1812127763) (lf 954863182332723254) (lf 1812127763) (lf 1812127763)) (node (lf 96111964126363120197550110) (lf 137998775877654) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1958065) (lf 864785690750451723)) (node (node (lf 18143888187405) (lf 8265096213702441074752) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646729) (lf 1130500274633703462) (lf 1646729) (lf 1646729)) (lf 2056413) (lf 85770363011100)) (node (node (lf 2751782921) (lf 1035944469642133588) (lf 2751782921) (lf 2751782921)) (node (lf 48933972254741) (lf 1103496271471706186) (lf 48933972254741) (lf 48933972254741)) (lf 3162411) (lf 864791188308672552))) (node (node (node (lf 1400971) (lf 900814489246040108) (lf 1400971) (lf 1400971)) (node (lf 34638307680295) (lf 1130534357481406472) (lf 34638307680295) (lf 34638307680295)) (node (lf 1612353545167495266) (lf 122058140106794) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3482023)) (node (node (lf 10537312403) (lf 8412724203990356328502) (lf 10537312403) (lf 10537312403)) (node (lf 106115624304824) (lf 1103500666028621846) (lf 106115624304824) (lf 106115624304824)) (lf 2023669) (lf 125351036928011)) (node (node (lf 4228128799) (lf 1008911876761583680) (lf 4228128799) (lf 4228128799)) (node (lf 113263322349706) (lf 134702523826218) (lf 113263322349706) (lf 113263322349706)) (lf 3219847) (lf 85770363158556)) (node (node (lf 94569476931722) (lf 126450951569494) (lf 94569476931722) (lf 94569476931722)) (node (lf 12618104419557713788950) (lf 134706148130926) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3359031) (lf 8456192040)))) (node (node (node (node (lf 286739) (lf 116554004594728) (lf 286739) (lf 286739)) (node (lf 3288719399) (lf 1026943868799320160) (lf 3288719399) (lf 3288719399)) (node (lf 1117015867454554312) (lf 936849886958714892) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3195211)) (node (node (lf 1695889) (lf 9150611975841031946284) (lf 1695889) (lf 1695889)) (node (lf 9076626847213796245654) (lf 138003608600588) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 61030076801099) (lf 1071978771601277016) (lf 61030076801099) (lf 61030076801099)) (lf 3506557)) (node (node (lf 12416360585) (lf 1117002666804314170) (lf 12416360585) (lf 12416360585)) (node (lf 117111478853765) (lf 1103496268250480666) (lf 117111478853765) (lf 117111478853765)) (lf 8121147495) (lf 8456421387)) (node (node (lf 2886000675) (lf 1117002666804461640) (lf 2886000675) (lf 2886000675)) (node (lf 1712335) (lf 134702926594110) (lf 1712335) (lf 1712335)) (lf 3293453) (lf 1035913683048022044))) (node (node (node (lf 1409359877) (lf 7114276904) (lf 1409359877) (lf 1409359877)) (node (lf 12819226791) (lf 1103463281693196296) (lf 12819226791) (lf 12819226791)) (node (lf 193520556769360) (lf 828755800259641370) (lf 193520556769360) (lf 193520556769360)) (lf 3440987)) (node (node (lf 3288604689) (lf 864791189785149494) (lf 3288604689) (lf 3288604689)) (node (lf 12684992669) (lf 1103489670777962516) (lf 12684992669) (lf 12684992669)) (lf 1941733) (lf 94560953106443)) (node (node (lf 85232590831888008332066826) (lf 125351439925306) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 48933703852041) (lf 134703730999328) (lf 48933703852041) (lf 48933703852041)) (lf 16712130777) (lf 136347898544135)) (node (node (lf 56628540137507) (lf 116556688965716) (lf 56628540137507) (lf 56628540137507)) (node (lf 15101206735) (lf 1103500668712976446) (lf 15101206735) (lf 15101206735)) (lf 3522845) (lf 864785690750451752))) (node (node (node (lf 1122313) (lf 8456585256) (lf 1122313) (lf 1122313)) (node (lf 12953460881) (lf 1130507969201946632) (lf 12953460881) (lf 12953460881)) (node (lf 6913024067) (lf 855785095410728998) (lf 6913024067) (lf 6913024067)) (lf 3359079)) (node (node (lf 10134659219) (lf 8486457137089800208438) (lf 10134659219) (lf 10134659219)) (node (lf 105565935550638) (lf 1130496975025029142) (lf 105565935550638) (lf 105565935550638)) (lf 130857723101360) (lf 94566456066059)) (node (node (lf 103914386186381) (lf 9150539929242110165056) (lf 103914386186381) (lf 103914386186381)) (node (lf 13490495625) (lf 1103489671985922086) (lf 13490495625) (lf 13490495625)) (lf 2007229) (lf 774704906270769180)) (node (node (lf 58827026571307) (lf 1117009264277127252) (lf 58827026571307) (lf 58827026571307)) (node (lf 1531272257522401300) (lf 134705074225226) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3309867) (lf 1026920777309929512))) (node (node (node (lf 80999653353768227677749252) (lf 954857684774584364) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 65425170161703) (lf 1130485979237498892) (lf 65425170161703) (lf 65425170161703)) (node (lf 1958119) (lf 936849889374634032) (lf 1958119) (lf 1958119)) (lf 3506547)) (node (node (lf 954848892909928580) (lf 1026920777712959542) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1597507) (lf 1103512760656707606) (lf 1597507) (lf 1597507)) (lf 2007219) (lf 8456192011)) (node (node (lf 10671579287) (lf 1026926276613275712) (lf 10671579287) (lf 10671579287)) (node (lf 5436432453) (lf 1130514568553513002) (lf 5436432453) (lf 5436432453)) (lf 3285391) (lf 864776897476165660)) (node (node (lf 26941055131661) (lf 8456585302) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426882133) (lf 828759097586614280) (lf 66526426882133) (lf 66526426882133)) (lf 3359035) (lf 105559156588584)))) (node (node (node (node (lf 1138821) (lf 1035944469373550632) (lf 1138821) (lf 1138821)) (node (lf 4228243499) (lf 123153758896224) (lf 4228243499) (lf 4228243499)) (node (lf 1558312547386998810) (lf 828753600833699860) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3244369)) (node (node (lf 1433759) (lf 1116987273641803820) (lf 1433759) (lf 1433759)) (node (lf 136902151184567) (lf 1130488178797658132) (lf 136902151184567) (lf 136902151184567)) (lf 109412288176133265261609034) (lf 3408255)) (node (node (lf 101165137297544) (lf 116556688949306) (lf 101165137297544) (lf 101165137297544)) (node (lf 8412670170696942895236) (lf 138003608715290) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8523800663) (lf 7114276875)) (node (node (lf 12013854883) (lf 1008916276150272072) (lf 12013854883) (lf 12013854883)) (node (lf 14966972619) (lf 138002266783818) (lf 14966972619) (lf 14966972619)) (lf 3260687) (lf 1008892085552283676))) (node (node (node (lf 172037) (lf 1035951066443415592) (lf 172037) (lf 172037)) (node (lf 1450033) (lf 1130488177992351752) (lf 1450033) (lf 1450033)) (node (lf 123710025212113) (lf 909828290133966874) (lf 123710025212113) (lf 123710025212113)) (lf 3318163)) (node (node (lf 11879456909) (lf 864791191127326774) (lf 11879456909) (lf 11879456909)) (node (lf 35738356244511) (lf 1130517865612050452) (lf 35738356244511) (lf 35738356244511)) (lf 69826438324327) (lf 5771689995)) (node (node (lf 711654513434574986) (lf 136347495776314) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14564270277) (lf 134704670638112) (lf 14564270277) (lf 14564270277)) (lf 2056315) (lf 864776894657396764)) (node (node (lf 88859811120685952419553286) (lf 1117009263874228308) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1728595) (lf 1130534361105285182) (lf 1728595) (lf 1728595)) (lf 3277089) (lf 94564040146984))) (node (node (node (lf 109960827576452) (lf 864785690750566444) (lf 109960827576452) (lf 109960827576452)) (node (lf 483379) (lf 1130514566271811592) (lf 483379) (lf 483379)) (node (lf 7315693667) (lf 972878685722574886) (lf 7315693667) (lf 7315693667)) (lf 3539303)) (node (node (lf 14161207443) (lf 1026920777310191670) (lf 14161207443) (lf 14161207443)) (node (lf 105015575691422) (lf 138001058545686) (lf 105015575691422) (lf 105015575691422)) (lf 974899) (lf 100062672109579)) (node (node (lf 990878240020267148) (lf 1116998268757917760) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663051) (lf 1130517866820010022) (lf 1663051) (lf 1663051)) (lf 1126034063100707004) (lf 819740900128636956)) (node (node (lf 90067113590792198824411146) (lf 136347495645270) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510330671253) (lf 134705074274384) (lf 121510330671253) (lf 121510330671253)) (lf 3244337) (lf 105557411708968))) (node (node (node (lf 774698310208405636) (lf 954857686116761644) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11437512784544503578646) (lf 137998104789004) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1892581) (lf 936856486981271620) (lf 1892581) (lf 1892581)) (lf 3424633)) (node (node (lf 10256777044238822162438) (lf 1116992771199942710) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 14161584323) (lf 1103473178505953306) (lf 14161584323) (lf 14161584323)) (lf 2023603) (lf 105560230330379)) (node (node (lf 14966579351) (lf 954873077937373256) (lf 14966579351) (lf 14966579351)) (node (lf 5033730061) (lf 138003608846378) (lf 5033730061) (lf 5033730061)) (lf 3547567) (lf 954848888681562140)) (node (node (lf 7315267629) (lf 1117015860944044122) (lf 7315267629) (lf 7315267629)) (node (lf 53332287332425) (lf 122058139828232) (lf 53332287332425) (lf 53332287332425)) (lf 3506491) (lf 105560230330408)))) (node (node (node (node (lf 1204363) (lf 6040502312) (lf 1204363) (lf 1204363)) (node (lf 7449600047) (lf 1117018059967381604) (lf 7449600047) (lf 7449600047)) (node (lf 14832803997) (lf 828753600967917590) (lf 14832803997) (lf 14832803997)) (lf 3424597)) (node (node (lf 1187857) (lf 100061329965110) (lf 1187857) (lf 1187857)) (node (lf 34638576115739) (lf 1130494775867523092) (lf 34638576115739) (lf 34638576115739)) (lf 109412288176132714901618730) (lf 774704907143184412)) (node (node (lf 118759605059720) (lf 125351037190202) (lf 118759605059720) (lf 118759605059720)) (node (lf 126457663258818) (lf 134701583253536) (lf 126457663258818) (lf 126457663258818)) (lf 7986667575) (lf 9329164378)) (node (node (lf 335907) (lf 1026930674659786824) (lf 335907) (lf 335907)) (node (lf 16040845519) (lf 16443490488) (lf 16040845519) (lf 16040845519)) (lf 3162391) (lf 1026906485403975708))) (node (node (node (lf 10000343173) (lf 1035953265466703912) (lf 10000343173) (lf 10000343173)) (node (lf 11215841098488869093392) (lf 1130494775062216712) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709958095056) (lf 972870983906312224) (lf 123709958095056) (lf 123709958095056)) (lf 3514795)) (node (node (lf 14027202705) (lf 8265042165009354391606) (lf 14027202705) (lf 14027202705)) (node (lf 34638576148527) (lf 1130534358286712852) (lf 34638576148527) (lf 34638576148527)) (lf 69826438291503) (lf 8456044555)) (node (node (lf 1286173) (lf 8265042170506912530496) (lf 1286173) (lf 1286173)) (node (lf 1712329) (lf 138004682096672) (lf 1712329) (lf 1712329)) (lf 1007675) (lf 85767947091996)) (node (node (lf 126456052375714) (lf 1008922873220038740) (lf 126456052375714) (lf 126456052375714)) (node (lf 5839151171) (lf 1103500669115629636) (lf 5839151171) (lf 5839151171)) (lf 3162407) (lf 94565113888808))) (node (node (node (lf 352267) (lf 8412580083304722071596) (lf 352267) (lf 352267)) (node (lf 100067571941522) (lf 1130522262853320712) (lf 100067571941522) (lf 100067571941522)) (node (lf 1099008066820260036) (lf 999917875672842278) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3457387)) (node (node (lf 5704425491) (lf 1026920777310224438) (lf 5704425491) (lf 5704425491)) (node (lf 175926223028256) (lf 1130511268676403222) (lf 175926223028256) (lf 175926223028256)) (lf 811091) (lf 116553870163979)) (node (node (lf 990895282651824268) (lf 105560230543424) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 7181393995) (lf 138003608813606) (lf 7181393995) (lf 7181393995)) (lf 1720444884832141374) (lf 864776894657544220)) (node (node (lf 96218878664867) (lf 1035953265466703958) (lf 96218878664867) (lf 96218878664867)) (node (lf 9003002017000365523092) (lf 134705074339928) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3391797) (lf 123151745237032))) (node (node (node (lf 253963) (lf 94566456410156) (lf 253963) (lf 253963)) (node (lf 101717107859607) (lf 1130500272888872972) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892553) (lf 972891881070067792) (lf 1892553) (lf 1892553)) (lf 3539321)) (node (node (lf 12282159251) (lf 1026926274868150330) (lf 12282159251) (lf 12282159251)) (node (lf 1859779) (lf 1130500273828397082) (lf 1859779) (lf 1859779)) (lf 1859795) (lf 116554004594699)) (node (node (lf 53330676293649) (lf 9150539933640156676168) (lf 53330676293649) (lf 53330676293649)) (node (lf 7315431437) (lf 1130507971886301232) (lf 7315431437) (lf 7315431437)) (lf 3227913) (lf 954848891365916700)) (node (node (lf 846773498580123788) (lf 1117018059967332442) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 123709622493385) (lf 7674521151578461880332) (lf 123709622493385) (lf 123709622493385)) (lf 3350935) (lf 109956934729768))))) (node (node (node (node (node (lf 548869) (lf 109958276907048) (lf 548869) (lf 548869)) (node (lf 1062952877965025420) (lf 8486529217773582450784) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15101272265) (lf 828759097855049740) (lf 15101272265) (lf 15101272265)) (lf 3547567)) (node (node (lf 1187979) (lf 1008900881645305900) (lf 1187979) (lf 1187979)) (node (lf 7010591510958326464662) (lf 1103496267310956556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 61030211084363) (lf 7969930296323065118788) (lf 61030211084363) (lf 61030211084363)) (lf 3416479)) (node (node (lf 12416376969) (lf 954873077803057210) (lf 12416376969) (lf 12416376969)) (node (lf 55531042054213) (lf 1103489671180615706) (lf 55531042054213) (lf 55531042054213)) (lf 2007269) (lf 6040502283)) (node (node (lf 1335331) (lf 109958277021768) (lf 1335331) (lf 1335331)) (node (lf 7449747535) (lf 134705074012208) (lf 7449747535) (lf 7449747535)) (lf 3195149) (lf 1116978477548617756))) (node (node (node (lf 873787397950750852) (lf 136347495612456) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11745452199) (lf 16443179131) (lf 11745452199) (lf 11745452199)) (node (lf 14966964382) (lf 7674755344256643710998) (lf 14966964382) (lf 14966964382)) (lf 3490135)) (node (node (lf 2214731785) (lf 100062672142390) (lf 2214731785) (lf 2214731785)) (node (lf 11585104749883086422042) (lf 138001058529300) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 893029) (lf 85771235967004)) (node (node (lf 50031738740763) (lf 1026943867054456890) (lf 50031738740763) (lf 50031738740763)) (node (lf 48933703852101) (lf 134702925594656) (lf 48933703852101) (lf 48933703852101)) (lf 25233924214) (lf 126450951569419)) (node (node (lf 10773348923201055637508) (lf 1026937269984608340) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 12396644407632502259728) (lf 1130514569895690302) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3195163) (lf 1116978477951549468))) (node (node (node (lf 73735) (lf 1117019159478976552) (lf 73735) (lf 73735)) (node (lf 106114751766673) (lf 134702523547656) (lf 106114751766673) (lf 106114751766673)) (node (lf 7181475939) (lf 828755801064947750) (lf 7181475939) (lf 7181475939)) (lf 3457381)) (node (node (lf 5570224147) (lf 954863182601158710) (lf 5570224147) (lf 5570224147)) (node (lf 96114251527134608856825886) (lf 1103473178237517846) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 16040730801) (lf 954857684640038923)) (node (node (lf 1279039888305635340) (lf 8412670166292385923136) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 114912455598217) (lf 134702523793446) (lf 114912455598217) (lf 114912455598217)) (lf 2056381) (lf 8412490002516081475612)) (node (node (lf 26940786663433) (lf 1035944470984310868) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531272257522516036) (lf 1130517869235929162) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195179) (lf 900819985864507432))) (node (node (node (lf 1663115) (lf 8412616112101741101100) (lf 1663115) (lf 1663115)) (node (lf 34638307680279) (lf 1103463281961631756) (lf 34638307680279) (lf 34638307680279)) (node (lf 13208400242012121219110) (lf 999903582289903658) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359091)) (node (node (lf 14295408787) (lf 1008906379203444790) (lf 14295408787) (lf 14295408787)) (node (lf 106115624304816) (lf 1130522263792844822) (lf 106115624304816) (lf 106115624304816)) (lf 2056437) (lf 7114014727)) (node (node (lf 2080595991) (lf 9150593972437638709312) (lf 2080595991) (lf 2080595991)) (node (lf 13826089098) (lf 138001058709546) (lf 13826089098) (lf 13826089098)) (lf 3227907) (lf 864776896402423836)) (node (node (lf 95668988559498) (lf 1117019159478976598) (lf 95668988559498) (lf 95668988559498)) (node (lf 1777753) (lf 138004683014254) (lf 1777753) (lf 1777753)) (lf 3408183) (lf 900825483422728232)))) (node (node (node (node (lf 548883) (lf 116554273030184) (lf 548883) (lf 548883)) (node (lf 4228259887) (lf 1035951066711900256) (lf 4228259887) (lf 4228259887)) (node (lf 50033349713947) (lf 7453340366678639755276) (lf 50033349713947) (lf 50033349713947)) (lf 3457357)) (node (node (lf 1302667) (lf 1026915281496997932) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651826838) (lf 1103512759985618956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 61030076801067) (lf 3539325)) (node (node (lf 14563844233) (lf 1026937269984591930) (lf 14563844233) (lf 14563844233)) (node (lf 1026937276696404162) (lf 1130517866014703642) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 8121147479) (lf 123151745499147)) (node (node (lf 3422904355) (lf 109959619231816) (lf 3422904355) (lf 3422904355)) (node (lf 14966989007) (lf 138001461477438) (lf 14966989007) (lf 14966989007)) (lf 3162383) (lf 85769021243420))) (node (node (node (lf 73733) (lf 136347495645224) (lf 73733) (lf 73733)) (node (lf 16040452263) (lf 1103464381204840456) (lf 16040452263) (lf 16040452263)) (node (lf 193520556769312) (lf 7010528444612839030810) (lf 193520556769312) (lf 193520556769312)) (lf 3473755)) (node (node (lf 5436088337) (lf 864791190053584950) (lf 5436088337) (lf 5436088337)) (node (lf 1564735) (lf 1103492969312894996) (lf 1564735) (lf 1564735)) (lf 1941677) (lf 94567328481320)) (node (node (lf 85232590957989897477251082) (lf 125352782102586) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1477229061658452036) (lf 138002265882656) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 16712130745) (lf 136348771008632)) (node (node (lf 88858040197222780681601030) (lf 1026937269984641108) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15101206729) (lf 1130522266477199422) (lf 15101206729) (lf 15101206729)) (lf 3178785) (lf 900814488306286632))) (node (node (node (lf 9740061023700435124228) (lf 136347898544168) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 864788446912544912) (lf 1103489669972656136) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6913024035) (lf 882806693175001126) (lf 6913024035) (lf 6913024035)) (lf 3408231)) (node (node (lf 10403094675) (lf 954863183674900534) (lf 10403094675) (lf 10403094675)) (node (lf 105565935550622) (lf 1103478675795738646) (lf 105565935550622) (lf 105565935550622)) (lf 1007735) (lf 100059450884107)) (node (node (lf 121506572230797) (lf 954868682575216704) (lf 121506572230797) (lf 121506572230797)) (node (lf 14564335817) (lf 1103492970520854566) (lf 14564335817) (lf 14564335817)) (lf 1941725) (lf 819740897981153308)) (node (node (lf 58827831877675) (lf 123151745499222) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311307530437) (lf 138003609108554) (lf 119311307530437) (lf 119311307530437)) (lf 3326251) (lf 1035927976698888232))) (node (node (node (lf 95118293082253) (lf 954857685043019820) (lf 95118293082253) (lf 95118293082253)) (node (lf 65425170161687) (lf 1103466580496564236) (lf 65425170161687) (lf 65425170161687)) (node (lf 16040911015) (lf 882809992917844030) (lf 16040911015) (lf 16040911015)) (lf 3252619)) (node (node (lf 1237015) (lf 1026920779055136822) (lf 1237015) (lf 1237015)) (node (lf 5033730115) (lf 1130534358420930582) (lf 5033730115) (lf 5033730115)) (lf 2056439) (lf 105558888153099)) (node (node (lf 12819095707) (lf 9150620994035402981440) (lf 12819095707) (lf 12819095707)) (node (lf 7315529803) (lf 1103496269324222506) (lf 7315529803) (lf 7315529803)) (lf 3293443) (lf 864776898818342940)) (node (node (lf 59926672416811) (lf 136347898544214) (lf 59926672416811) (lf 59926672416811)) (node (lf 53332287348809) (lf 882806691161735176) (lf 53332287348809) (lf 53332287348809)) (lf 3391803) (lf 1008911876090232872)))) (node (node (node (node (lf 1204357) (lf 116555346772008) (lf 1204357) (lf 1204357)) (node (lf 7449468971) (lf 1117015861346893920) (lf 7449468971) (lf 7449468971)) (node (lf 12765696388194831515674) (lf 7969759133148945661972) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3342673)) (node (node (lf 1695903) (lf 94566456573996) (lf 1695903) (lf 1695903)) (node (lf 16711622839) (lf 134700106776596) (lf 16711622839) (lf 16711622839)) (lf 109412288176133265261609002) (lf 3441023)) (node (node (lf 118757323341960) (lf 7114244154) (lf 118757323341960) (lf 118757323341960)) (node (lf 1026937276495052932) (lf 1130534358689366042) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8523800631) (lf 9329000538)) (node (node (lf 15235080355) (lf 8486529204579442917448) (lf 15235080355) (lf 15235080355)) (node (lf 16040714443) (lf 134704134553680) (lf 16040714443) (lf 16040714443)) (lf 3293455) (lf 8486529180390187106332))) (node (node (node (lf 4630683653) (lf 123152416636968) (lf 4630683653) (lf 4630683653)) (node (lf 35737416622121) (lf 134699301470216) (lf 35737416622121) (lf 35737416622121)) (node (lf 123710025179345) (lf 7453340374375221149722) (lf 123710025179345) (lf 123710025179345)) (lf 3408225)) (node (node (lf 14026940557) (lf 864791192469504054) (lf 14026940557) (lf 14026940557)) (node (lf 69823350956091) (lf 1103500665894404116) (lf 69823350956091) (lf 69823350956091)) (lf 61030076833871) (lf 125351036780551)) (node (node (lf 86871888846986) (lf 8456585274) (lf 86871888846986) (lf 86871888846986)) (node (lf 1646789) (lf 16443490336) (lf 1646789) (lf 1646789)) (lf 1040507) (lf 900805692213231644)) (node (node (lf 88859811120685952352403462) (lf 8412724220483030745172) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839167571) (lf 1103492972534120516) (lf 5839167571) (lf 5839167571)) (lf 3293473) (lf 1008900880973791272))) (node (node (node (lf 1138699) (lf 1026915279751823404) (lf 1138699) (lf 1138699)) (node (lf 3959873587) (lf 1103496267042521096) (lf 3959873587) (lf 3959873587)) (node (lf 7315693637) (lf 122058140074022) (lf 7315693637) (lf 7315693637)) (lf 3359083)) (node (node (lf 14161240211) (lf 100062672371766) (lf 14161240211) (lf 14161240211)) (node (lf 1581121) (lf 1103486372377247766) (lf 1581121) (lf 1581121)) (lf 1007715) (lf 100064014286859)) (node (node (lf 990895282651873428) (lf 105561572687936) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 6107553867) (lf 1103500667102363686) (lf 6107553867) (lf 6107553867)) (lf 69826975227967) (lf 8412535038512355262492)) (node (node (lf 90068884478223274941366282) (lf 1026943867054456918) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9003002018649834406084) (lf 138003609157712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260721) (lf 109955995090984))) (node (node (node (lf 774704907479523466) (lf 9150539918246993887276) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11437512780695877238806) (lf 1103473177566429196) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711999717) (lf 972885284000301124) (lf 16711999717) (lf 16711999717)) (lf 3449251)) (node (node (lf 10256777044239291965446) (lf 100064014712886) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 15235326147) (lf 1130494776270176282) (lf 15235326147) (lf 15235326147)) (lf 2056419) (lf 105561572507659)) (node (node (lf 14966841503) (lf 8265096218100487585864) (lf 14966841503) (lf 14966841503)) (node (lf 7315480589) (lf 1103512761998884906) (lf 7315480589) (lf 7315480589)) (lf 3383707) (lf 8265096193911231774748)) (node (node (lf 7315234829) (lf 123153758814298) (lf 7315234829) (lf 7315234829)) (node (lf 66526963769429) (lf 999917873659576328) (lf 66526963769429) (lf 66526963769429)) (lf 3522875) (lf 1116998268757737512)))) (node (node (node (node (lf 1597579) (lf 123151745466408) (lf 1597579) (lf 1597579)) (node (lf 11879702699) (lf 125352782151780) (lf 11879702699) (lf 11879702699)) (node (lf 15034212558) (lf 882806692101259286) (lf 15034212558) (lf 15034212558)) (lf 3490133)) (node (node (lf 1140957193) (lf 100061598400566) (lf 1140957193) (lf 1140957193)) (node (lf 34638576050203) (lf 1103475377126588436) (lf 34638576050203) (lf 34638576050203)) (lf 1941613) (lf 85771235573788)) (node (node (lf 118759605043336) (lf 126450683035706) (lf 118759605043336) (lf 118759605043336)) (node (lf 15436677314) (lf 138000118136864) (lf 15436677314) (lf 15436677314)) (lf 16712130791) (lf 123153758814219)) (node (node (lf 368681) (lf 1035937873914544200) (lf 368681) (lf 368681)) (node (lf 1712209) (lf 16846143672) (lf 1712209) (lf 1712209)) (lf 3211543) (lf 9150620974244193681436))) (node (node (node (lf 13221568645) (lf 125351439925288) (lf 13221568645) (lf 13221568645)) (node (lf 11215908654132681342992) (lf 1103475376321282056) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709958062288) (lf 107764488110112) (lf 123709958062288) (lf 123709958062288)) (lf 3539297)) (node (node (lf 1204243) (lf 8412616117599299239990) (lf 1204243) (lf 1204243)) (node (lf 69823216705591) (lf 1103466581167652886) (lf 69823216705591) (lf 69823216705591)) (lf 13503584176538181550126) (lf 819749693805658123)) (node (node (lf 18143888236565) (lf 8412616123096857378880) (lf 18143888236565) (lf 18143888236565)) (node (lf 14027399305) (lf 1103475378334548006) (lf 14027399305) (lf 14027399305)) (lf 1007725) (lf 1008892084880736284)) (node (node (lf 126456052433063) (lf 1026937270387376212) (lf 126456052433063) (lf 126456052433063)) (node (lf 14295916739) (lf 134705074176068) (lf 14295916739) (lf 14295916739)) (lf 3227943) (lf 1116987273641295912))) (node (node (node (lf 614411) (lf 864785693569187884) (lf 614411) (lf 614411)) (node (lf 417813) (lf 134705073684488) (lf 417813) (lf 417813)) (node (lf 1892455) (lf 7453277332776530870314) (lf 1892455) (lf 1892455)) (lf 3506539)) (node (node (lf 5704491029) (lf 100062672404534) (lf 5704491029) (lf 5704491029)) (node (lf 175926222913568) (lf 1130514567211335702) (lf 175926222913568) (lf 175926222913568)) (lf 811059) (lf 5771837451)) (node (node (lf 1302559) (lf 1116998268757950528) (lf 1302559) (lf 1302559)) (node (lf 58829979639883) (lf 1103512761730449446) (lf 58829979639883) (lf 58829979639883)) (lf 1720444884832075838) (lf 85767947239452)) (node (node (lf 783720904639398026) (lf 125351439925334) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9003002018649834291348) (lf 138003609223256) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3424565) (lf 125351036928040))) (node (node (node (lf 385035) (lf 1026915279752085548) (lf 385035) (lf 385035)) (node (lf 105015642841255) (lf 134702523580428) (lf 105015642841255) (lf 105015642841255)) (node (lf 2040037) (lf 122060287705176) (lf 2040037) (lf 2040037)) (lf 3187075)) (node (node (lf 12282224791) (lf 1035933474257109050) (lf 12282224791) (lf 12282224791)) (node (lf 15235375299) (lf 134702523695130) (lf 15235375299) (lf 15235375299)) (lf 1859763) (lf 116554273030155)) (node (node (lf 10625612834976808796176) (lf 954873080621727816) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1495254455284219972) (lf 1103489672657010736) (lf 1495254455284219972) (lf 1495254455284219972)) (lf 3260681) (lf 85767947468828)) (node (node (lf 1062952877965025450) (lf 125352782102618) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 136904298930389) (lf 7453178237092054122508) (lf 136904298930389) (lf 136904298930389)) (lf 3375425) (lf 109957203165224))))) (node (node (node (node (node (lf 155659) (lf 1117002666804314152) (lf 155659) (lf 155659)) (node (lf 1433647) (lf 1026943867457142880) (lf 1433647) (lf 1433647)) (node (lf 16711950553) (lf 882806691430170636) (lf 16711950553) (lf 16711950553)) (lf 3457353)) (node (node (lf 1302673) (lf 9150593961442522431532) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925158) (lf 1130517865075179532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 61030211084331) (lf 999917877686108228) (lf 61030211084331) (lf 61030211084331)) (lf 3441021)) (node (node (lf 14563860617) (lf 1026930672914726970) (lf 14563860617) (lf 14563860617)) (node (lf 6778691653) (lf 1130511268944838682) (lf 6778691653) (lf 6778691653)) (lf 2007253) (lf 123151745466379)) (node (node (lf 319523) (lf 1117002666804428872) (lf 319523) (lf 319523)) (node (lf 7449731147) (lf 138003608895536) (lf 7449731147) (lf 7449731147)) (lf 3244301) (lf 1008892084881145884))) (node (node (node (lf 1089541) (lf 8456421416) (lf 1089541) (lf 1089541)) (node (lf 12819226795) (lf 1103458883646619656) (lf 12819226795) (lf 12819226795)) (node (lf 1843297) (lf 6272640667264605274138) (lf 1843297) (lf 1843297)) (lf 3359067)) (node (node (lf 3288473609) (lf 100064014319670) (lf 3288473609) (lf 3288473609)) (node (lf 12953559213) (lf 1103486372243030036) (lf 12953559213) (lf 12953559213)) (lf 7315693613) (lf 85770362912779)) (node (node (lf 50031738707987) (lf 123152416636986) (lf 50031738707987) (lf 50031738707987)) (node (lf 44535120437257) (lf 138001460477984) (lf 44535120437257) (lf 44535120437257)) (lf 206716307161176) (lf 136347495776267)) (node (node (lf 1368103) (lf 116555346788436) (lf 1368103) (lf 1368103)) (node (lf 123709085573321) (lf 1103496270666399806) (lf 123709085573321) (lf 123709085573321)) (lf 3244315) (lf 819749693805658152))) (node (node (node (lf 188423) (lf 126452293746728) (lf 188423) (lf 188423)) (node (lf 12953460909) (lf 138001058430984) (lf 12953460909) (lf 12953460909)) (node (lf 6778806339) (lf 7969759143044550311974) (lf 6778806339) (lf 6778806339)) (lf 3506533)) (node (node (lf 3422773267) (lf 8265096208204882935862) (lf 3422773267) (lf 3422773267)) (node (lf 106115691372703) (lf 1130494776001740822) (lf 106115691372703) (lf 106115691372703)) (lf 1941681) (lf 94563771711499)) (node (node (lf 1279038238836817932) (lf 8486457142587358347328) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14564270277) (lf 138001058676774) (lf 14564270277) (lf 14564270277)) (lf 2007277) (lf 774704904928591900)) (node (node (lf 3288670217) (lf 1117009263874359380) (lf 3288670217) (lf 3288670217)) (node (lf 1531272257522515988) (lf 1103500669518282826) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3244331) (lf 954863182198259752))) (node (node (node (lf 1155085) (lf 9150485875051465343020) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 1130484879725854732) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892579) (lf 882806693846089776) (lf 1892579) (lf 1892579)) (lf 3391859)) (node (node (lf 14295474325) (lf 9150593966940080570422) (lf 14295474325) (lf 14295474325)) (node (lf 106115624272048) (lf 134705073799190) (lf 106115624272048) (lf 106115624272048)) (lf 2007267) (lf 7114014731)) (node (node (lf 4228112411) (lf 8486529200181396406336) (lf 4228112411) (lf 4228112411)) (node (lf 13624688778) (lf 1130507971483648042) (lf 13624688778) (lf 13624688778)) (lf 3252619) (lf 8412580074508629049372)) (node (node (lf 1417261) (lf 126452293746774) (lf 1417261) (lf 1417261)) (node (lf 53332287348821) (lf 828753600028393480) (lf 53332287348821) (lf 53332287348821)) (lf 3424567) (lf 954868679756480552)))) (node (node (node (node (lf 548899) (lf 1008922871206674472) (lf 548899) (lf 548899)) (node (lf 7449485359) (lf 9150621011627589025888) (lf 7449485359) (lf 7449485359)) (node (lf 1558312547387064394) (lf 7674755338759085572108) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3490125)) (node (node (lf 1433739) (lf 9150620983040286703660) (lf 1433739) (lf 1433739)) (node (lf 9076653868811560468630) (lf 1130534357749841932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 61030076604459) (lf 3359103)) (node (node (lf 14564139157) (lf 116555346772026) (lf 14564139157) (lf 14564139157)) (node (lf 954873085387358340) (lf 1103500666297057306) (lf 954873085387358340) (lf 954873085387358340)) (lf 8121147447) (lf 125351037190155)) (node (node (lf 6644129827) (lf 8412724213885960978504) (lf 6644129827) (lf 6644129827)) (node (lf 16040730831) (lf 134703329247300) (lf 16040730831) (lf 16040730831)) (lf 3211535) (lf 1116978477548650524))) (node (node (node (lf 4630585349) (lf 8456454184) (lf 4630585349) (lf 4630585349)) (node (lf 16040583343) (lf 1130485978969063432) (lf 16040583343) (lf 16040583343)) (node (lf 193520556703776) (lf 7969759136447480545306) (lf 193520556703776) (lf 193520556703776)) (lf 3490139)) (node (node (lf 5436219409) (lf 8412580088802280210486) (lf 5436219409) (lf 5436219409)) (node (lf 35738356244535) (lf 1130514567077117972) (lf 35738356244535) (lf 35738356244535)) (lf 15906676909) (lf 3892641803)) (node (node (lf 85232590957989897410068490) (lf 126450951569466) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1477229061188648968) (lf 134704133701664) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 16711884985) (lf 774704900767809564)) (node (node (lf 88859811084653856798556166) (lf 1035944469373599828) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 123709085524113) (lf 138003609010238) (lf 123709085524113) (lf 123709085524113)) (lf 3211553) (lf 954857684640038952))) (node (node (node (lf 9740205138888510980100) (lf 8412535047308448284716) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1466419) (lf 1130511267736879112) (lf 1466419) (lf 1466419)) (node (lf 15369789635) (lf 909828290939273254) (lf 15369789635) (lf 15369789635)) (lf 3424615)) (node (node (lf 10403111059) (lf 9150539923744552026166) (lf 10403111059) (lf 10403111059)) (node (lf 105565935485086) (lf 1130500273559961622) (lf 105565935485086) (lf 105565935485086)) (lf 974947) (lf 864791188308672523)) (node (node (lf 121506572181645) (lf 1026926274868330560) (lf 121506572181645) (lf 121506572181645)) (node (lf 14027399305) (lf 1130514568285077542) (lf 14027399305) (lf 14027399305)) (lf 1941693) (lf 7822239228152575868956)) (node (node (lf 58827831894059) (lf 125351037190230) (lf 58827831894059) (lf 58827831894059)) (node (lf 117112149942421) (lf 1130534361910591562) (lf 117112149942421) (lf 117112149942421)) (lf 3391789) (lf 100062672109608))) (node (node (node (lf 6346382602072256233604) (lf 8265096202707324796972) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 65424633159703) (lf 1130488178260787212) (lf 65424633159703) (lf 65424633159703)) (node (lf 2023655) (lf 909831590682116158) (lf 2023655) (lf 2023655)) (lf 3375481)) (node (node (lf 10256632915856606773254) (lf 9150620988537844842550) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1614019) (lf 134700509429786) (lf 1614019) (lf 1614019)) (lf 2023651) (lf 105559156588555)) (node (node (lf 14966579355) (lf 1116998268758081600) (lf 14966579355) (lf 14966579355)) (node (lf 5436432397) (lf 1130517867088445482) (lf 5436432397) (lf 5436432397)) (lf 3318163) (lf 8412616103305648078876)) (node (node (lf 3020251149) (lf 1026943867054456922) (lf 3020251149) (lf 3020251149)) (node (lf 66526963769431) (lf 936849886690279432) (lf 66526963769431) (lf 66526963769431)) (lf 3440955) (lf 1026926274868150312)))) (node (node (node (node (lf 1335429) (lf 1117009263874179112) (lf 1335429) (lf 1335429)) (node (lf 4228243495) (lf 1035953265735155812) (lf 4228243495) (lf 4228243495)) (node (lf 15101305045) (lf 936849887495585812) (lf 15101305045) (lf 15101305045)) (lf 3375445)) (node (node (lf 1695919) (lf 1116987274044571692) (lf 1695919) (lf 1695919)) (node (lf 16711688377) (lf 137998641659924) (lf 16711688377) (lf 16711688377)) (lf 109412288176133265261412394) (lf 3473791)) (node (node (lf 118759605059732) (lf 136347495612474) (lf 118759605059732) (lf 118759605059732)) (node (lf 1026937276696404100) (lf 134701314785312) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7986798679) (lf 136347495645195)) (node (node (lf 12013887651) (lf 1026930673317609544) (lf 12013887651) (lf 12013887651)) (node (lf 1827023) (lf 114361558327376) (lf 1827023) (lf 1827023)) (lf 3195157) (lf 1026906484061798428))) (node (node (node (lf 565253) (lf 1117015860944044072) (lf 565253) (lf 565253)) (node (lf 35737416605737) (lf 137997836353544) (lf 35737416605737) (lf 35737416605737)) (node (lf 1013431976714764496) (lf 999903581216161818) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3440993)) (node (node (lf 11879456905) (lf 7822320307239519846454) (lf 11879456905) (lf 11879456905)) (node (lf 69823350956087) (lf 138003608666132) (lf 69823350956087) (lf 69823350956087)) (lf 69826438324303) (lf 125351036780555)) (node (node (lf 85772310036618) (lf 136347898544186) (lf 85772310036618) (lf 85772310036618)) (node (lf 13490495625) (lf 16846143520) (lf 13490495625) (lf 13490495625)) (lf 1007723) (lf 954848888546983964)) (node (node (lf 100067236438178) (lf 1008922871877861460) (lf 100067236438178) (lf 100067236438178)) (node (lf 6107603027) (lf 1130514570298343492) (lf 6107603027) (lf 6107603027)) (lf 3326241) (lf 1026915279751708712))) (node (node (node (lf 106507) (lf 94565114003500) (lf 106507) (lf 106507)) (node (lf 3959840787) (lf 1130517864806744072) (lf 3959840787) (lf 3959840787)) (node (lf 1603340847750594628) (lf 1071957877524906022) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3391851)) (node (node (lf 7748434236364146507923) (lf 100064014549046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356162593) (lf 1130507970141470742) (lf 35738356162593) (lf 35738356162593)) (lf 1007699) (lf 105557411708939)) (node (node (lf 990895282651873420) (lf 1026926274868363328) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7181295691) (lf 1130522264866586662) (lf 7181295691) (lf 7181295691)) (lf 1720444884832141422) (lf 819740901202378780)) (node (node (lf 90068884532267570048622602) (lf 1117015860944044118) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9003002018649834406036) (lf 1103512764549021776) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3309873) (lf 5771837480))) (node (node (node (lf 253969) (lf 1026915279752052780) (lf 253969) (lf 253969)) (node (lf 105015777091751) (lf 1130494775330652172) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504023753) (lf 122058945527876) (lf 15504023753) (lf 15504023753)) (lf 3473785)) (node (node (lf 84023517546408279781031942) (lf 105558888153146) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1663171) (lf 1103475377529241626) (lf 1663171) (lf 1663171)) (lf 2056403) (lf 954873077803057159)) (node (node (lf 999903581552459926) (lf 8412670170690432434248) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7315529797) (lf 1130534359763107882) (lf 7315529797) (lf 7315529797)) (lf 3178761) (lf 954848890023739420)) (node (node (lf 11068532859376786292748) (lf 1035953265466703962) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 66526426865737) (lf 7231799293808627335180) (lf 66526426865737) (lf 66526426865737)) (lf 3244351) (lf 105561572507688)))) (node (node (node (node (lf 1335443) (lf 125351037157416) (lf 1335443) (lf 1335443)) (node (lf 11879702695) (lf 1117019159479009382) (lf 11879702695) (lf 11879702695)) (node (lf 123160269275294) (lf 936849887629803542) (lf 123160269275294) (lf 123160269275294)) (lf 3539285)) (node (node (lf 2214731789) (lf 1008906378532044854) (lf 2214731789) (lf 2214731789)) (node (lf 11585104751532957909034) (lf 1130496974890811412) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 7315742821) (lf 85767946993675)) (node (node (lf 1269787) (lf 7114276922) (lf 1269787) (lf 1269787)) (node (lf 15436726472) (lf 138000520839200) (lf 15436726472) (lf 15436726472)) (lf 16712130743) (lf 125351439925259)) (node (node (lf 827433) (lf 1117002666804592712) (lf 827433) (lf 827433)) (node (lf 53331750412361) (lf 134706147819630) (lf 53331750412361) (lf 53331750412361)) (lf 3227927) (lf 1035913684658733084))) (node (node (node (lf 10000375941) (lf 1117018059967332392) (lf 10000375941) (lf 10000375941)) (node (lf 11215908654132681310224) (lf 1130496974085505032) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 123709823844560) (lf 111063023042592) (lf 123709823844560) (lf 123709823844560)) (lf 3375461)) (node (node (lf 1543675923) (lf 900819988146356278) (lf 1543675923) (lf 1543675923)) (node (lf 69823216672815) (lf 1130488178931875862) (lf 69823216672815) (lf 69823216672815)) (lf 131407076245678) (lf 94561892663307)) (node (node (lf 18143888236557) (lf 900825485704495168) (lf 18143888236557) (lf 18143888236557)) (node (lf 1777865) (lf 1130496976098770982) (lf 1777865) (lf 1777865)) (lf 25502367852) (lf 1026906483658653724)) (node (node (lf 1035927981531652258) (lf 9150611997831264501844) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14295916691) (lf 1103512763743715396) (lf 14295916691) (lf 14295916691)) (lf 3260711) (lf 94566456066088))) (node (node (node (lf 1155211) (lf 9150449846254446313516) (lf 1155211) (lf 1155211)) (node (lf 20669939732) (lf 138003608567816) (lf 20669939732) (lf 20669939732)) (node (lf 61029808365607) (lf 909828291207708714) (lf 61029808365607) (lf 61029808365607)) (lf 3285391)) (node (node (lf 5704425477) (lf 1116992771199811638) (lf 5704425477) (lf 5704425477)) (node (lf 106115691389105) (lf 1103496267982045206) (lf 106115691389105) (lf 106115691389105)) (lf 679987) (lf 6040272907)) (node (node (lf 2214846491) (lf 105561572720704) (lf 2214846491) (lf 2214846491)) (node (lf 58829979607107) (lf 1130534359494672422) (lf 58829979607107) (lf 58829979607107)) (lf 3187075) (lf 85769020981276)) (node (node (lf 783720904639398026) (lf 1117018059967332438) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48934106587159) (lf 1103512765085892696) (lf 48934106587159) (lf 48934106587159)) (lf 3506485) (lf 7114014760))) (node (node (node (lf 385055) (lf 94565114265644) (lf 385055) (lf 385055)) (node (lf 105015642841239) (lf 1130507969470382092) (lf 105015642841239) (lf 105015642841239)) (node (lf 1876169) (lf 7674728344649111994430) (lf 1876169) (lf 1876169)) (lf 3219847)) (node (node (lf 100066162565266) (lf 105560230330426) (lf 100066162565266) (lf 100066162565266)) (node (lf 1613893) (lf 138001058578458) (lf 1613893) (lf 1613893)) (lf 1728691) (lf 1026937269984591883)) (node (node (lf 10625756950164884652048) (lf 1008916274136924232) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1495254454881517580) (lf 1130514568956166192) (lf 1495254454881517580) (lf 1495254454881517580)) (lf 3293449) (lf 1008892084881113116)) (node (node (lf 1062946280693907596) (lf 136347495776346) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15101272277) (lf 999883789067042828) (lf 15101272277) (lf 15101272277)) (lf 3408193) (lf 1008916274136809512))))))
set_option maxRecDepth 524288 in
private def p24013 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35fe336859e9afb167c33685908ad715ac2c94d7b8456151432545d78106165411e856f8ade175a6bccb1302ca2ba26bbc48f15b935d602c805b15f1352e11585451a960b3c169827705d135ce57c8165159535c633e859a9adf00e46b6c47b00a535ae01c80729ad3013468dc0831a3615da6a5c22b1a9605d45ce8277036d359e10a805b070e123c0ea85c50ac6163c04180ab166d35960ba817115d1352e2a285410456017c6af81fd1a95358e2a280870c95352e00b805f0a82132c05a80729a8f1eec3df84b30f7107462a2854103a2351c02f85750456352c0fe8d5f8322079269bc19f13a9346616f8277059515d66a38d1916be15d40e18a631a5300e4356c34300a515d669485748caf098416a8d528aeb2d7c0c380491a8e017c68c81d10cae2e2411081f916ee016c10886ad0aea0b4c13081ad0b7a19b42c880990702020a356cb5f03a2351c32b8b8903f22ddc1088b3b030e017c68c80ad17b2357c0b8816d15da2c540618d370d5a0b2a69bc04904c234da6b0c5bf0ad715ac2d080ee9abf08846aec38b0131195e5af81871a8e017c0e881e70a8a150411981fd044e079400f8d3b162a01646ae86571ab535761138d4700be34641c085750131356e10580490106347c2c882d50ace0b2c2de82610359356616a82610595355e02f80709a5f34bc2dd4d5582ca03ba6a9c239198606b26a8c67d0b75353e2a282d3059e353614882e89a9708842ba86ad059d352633f85a49a8f074469382211a8e15d41674d4783a21ab4693c5450a82081268cc1d10a8a15040438089059e091410281d1010e0224167824517120b542b8808b010a079c2a280b501620d945ec8b3b05d2298c5e78d2704ee011402e8b5f0416071468c4ba18cfe163a0e8c1d1174135162af88918b5a05fa352c54511211a762a2854300be01840ab86a5039a1a726a1c2cf01320b541c08d4182fa020c68d85ac9a7f018409a4d179a2e04fc02f8a8e9a73151416582d304420ba20e8cd3903a22e2416f82cf1a7b021c12641d18aba2ddc0f481d09a7705b45f04d3983a215745bb822103d22e2269bc0ef035a34d62d0865f0b7d34ce077804d1a63166c697c67d0aed34ae2d78cbb8cfe165a0e8cd2b17420b7c5c4857503a207045af8cbb04ee0b4a695c575059e32ee0e8822b04422d7c0e08b888d5b0b7c5d0455d80c634aa23bc06519750b362b785c083a315d43dd87a90d5a34ac5bb81cf03a211dc166849f088a1aa435587b30f7e34a41568d2f05960b3c130822b04422d7c5c481ad0b7a159c2c8855d0106195e0558b3a8abb14cc1ae855d09261a4c34286569a5f2e8416a87bb0f521ab46958b77039e1aa435587b31a520b7c59d8b890156347c1c0835d06ca2f3a696c5c1010615bc2ca4d2b844e0782694cb3b1a4f05740af8161162a2bb4690c0611a4134960c581ac9a4710945f24d21819e04e268fc2391a3b020c2e88d1b8cfa163268cc0af047217442af858d01060e0c6894d17827604f409f8abb151e345601f806e9a27331c5e7457582ea2f922b8c08701120b4a23bc57108ee14bc5d045718aea225c2b8889290f71514689457588ee0f9429982ad1a1a15d4286887a9a27014c08880871123022405b864b85d20b3a2bac2ad0a6611dc1f28d0d112a148c33785750c9611cc448844908c534362848cf90ab111de23b847d1a1a224a688c2ef0639343623b88970ae311cc44785110892343434a85710c9e118a687c03d1965343644b8533055a1562685c5591a131a3c2ba86818d0214fa5f0c061027111de156847690d30e5c21244778a66326c44a8be110d211dc44884490a16149433785750c96118a5f0cbe107e221ea64dc50919350b3643e8889198e0d6c5e742cb859a024c16545e9812a0b3a2b9c5730bd1341e15081958bd615d433785248327064c0ca85009a0b100c28182970a6133e667c868e9a0714246704cd999b217aa680c67119ff1a142ed4cfd8ce2149a67dc6730ae2180416c4cf98aea19bc2934cf78a2e0f82673c503052a14c2217c53f085e339c3414cf58a3e140c14985308bfb15d42fe4cf3885a0ed431b8cf18c360f1a677c5150ab533b62fe8ceb8d22178a674c42b0c32339e342863499cb05e416d4ce381ce0552670c5350ab5337e2ee82db0ae2180265fc25f0a7e32fc2ee4cdd874210aa334c66909c1186e33a861a8c4f189c34885a899b71a443134cd98d2219ba66bc3e10c2e18863488620849719d42ee42438496090c04c4cd58a46334e2158cd18ce619d431b4ccf8a2a0adc1384ccd87d2332e1da83c499930054010830e998f01941c882f706d1331611d8cc38b7619f42e84cc182e6107a237c65f0b41119e233846f0a0132fe33a8686997b0e4418c4cbb87260da265cc39b013132de1a78052996b02dc02944338696014a210c4330aa50d8e03282f106c510762108095083932ce05c8cb1868a014a657c38b067a0c6a1b1c38906c532b629f82d90d061a142ff4cab8a720d6c2508ca9881e329e29f8627194b1a443404ca3845207820eec19103b9328633886418d0a190264fc53906b6105264ec3a7075e026264dc5250ab219bc64cc6910d1d04ce06a8132992f143c2934c95877a0efc0124c938a760954157829e992314e41dc840e991f0fb41d0832c991b323445c83f911a132361f783f11175) (ReplayFast.packedGroup 6 0x34e62038d39053138160668e0197c237960b78bae8c5318a40ca82cb1a7324d414b8b791265341e16f82ca96f31b4c325c64b0cdd23ce0ba8b12832b06542998253054217d4302869911ea14cc6f088d48da7142429246299a7205b457f405580aa2d0a2adc4710379095e34982358d0a18a20cac1950a2a095429982a10bea181434c855a832b095429981951446143c6834195832a25c43528297171a2bfc0b682d3045608845a381c116f106563528533032a095415085eb0bea1a44302866f0d3208d412b86d3033e11f450e46d38a66095415085ef0cea179c3528de50382333a12bc53319de288a11ac50f0a49065647a86d30d4a0b541658dfb0a663804479819505420a8c0c68257046a180c30286991a0508d602382d905b608dc11a81611c0707540778d7f0b8d065647a850903293806352819f08fa23aa6ffc6750ce537f62ca80829bf72c0c6908ad68d4b1f7c42585450d4a0ab415a82bd0fe61f3c14882e29bf30eb421f4df795a637d66908afe8d4b1f7c42585331046144c2ad86930d0a17b435246198d0a18626f9c25304bd37a60f28b669bc70b546f48de3126937c642b8895056a21726f7cde911fd37b657a8b0309f213b455f828f04d237a44524deb85be2bfa6f4cde9055e0af44b84de991ea0ad44594de78bfa0a826f2c6a90bfb0b642fe85ea9bc70adc4524de18a26156a6e3cba5070e2eca6a3c0611a8d360e0b682d29a8f078c0f0801f01262f82690c16b1a411aae03080cd029204da354c255057a0a82352c2530541192e348868f1a05165e2cb867f0af1069e1568533034e192c0e8820f1b061efc3d487b30f761aac3548d471b8e12dc3de850908f611cc3db849f088a1a946f082531a0d37860928db51a39376e57c848f16111a963d987a90a86139429984f70d4a014c01d803d07b6094c3d783b71949360e119864b1a96069c0e08b468d4b021c352464b834e08cc2a2822f1b06192a6ecc1251625360e0d38d829b670e3c04c4d5b8412082c59f4d1582e209e41694749819a34ea0d3c233034e015411782ad0a8a150c6c68dd5012a05b40ba84bf0e920554073810f087234543d787bd0f6a0fd45ee4d15821608cc02a822f1baa025425f81c708da28ea533c46d097d1d2625885330e92021c0468a67193634546ad813f08da2c626adc46d15e934562368a769937021c0468d1494cf01d43a5c74b1936299c09e8a6e9937050c09f8a928e972a5c578814114e5069e15685450a86139427b8db3096208bc6ec81a70222042c1eb8d8d1baa021c0b681551b2e1d2c64d80a1015629ca64dc1c10aba1aac3d78d5b01ba2a7a3a5c5330e931d2c64d87489b1b0a5c14a82ca834f15746d98dd9045e069c69d8d751baa36d40ba8d8d038a297a6c6c1750aba2dcc6adc22f041601240c58d5b070212fc22e8cc51b19069e6d9822f1b6a376410581a70092157400d80211bb602540ba84bf06d211740b68d7503822dcc3d987bb1a3a0d746cc4ddb8042006c6d9822f1b6a376410581a70092157416782d503821ecc3dd86ab1a3e0e041ae84bf06d211746cc8b6a9bb336cc117815d1bab0b4c14882ce9b6708cc6d98dd51bb605745f0802100c234846ec81d10aba15046eb848f1bba0da46efc38909953776596816115b9376e0828dae9bab37546ecc1c10f7537566d981d10416069c024855d1bae123c0e08dd49b5f36bc55f815f1585375e0ae8b1d02be058457c8d21159537566a3845d1ba7331c6cc4db3838236ca6e6c0ef018602fc5494db39b9a074410580490f761aac25b8cc71a3a36cc055848f165937460ea8dcf81062e842e245c38cfa170a6e6c1c10f7d37160f881e914f1159e6638b6a8abf012410780830b22159c2de858d0abe17446e24dcb80c6089c0f081e503ce06146ad4dc59b8a34926e4c0ef1595371e23c8d469b7716c46d6c66d0af5362602481c51b5901560e8820f1a96370c6e380551b1205c4690827915ea0b2c58c82d502be04140818a3b1536011409e8d409b13352c02a8dc7158e36ec0b08b1880ab015402c805b15ea2cfc0b68d889b8f02ac58c4dbb9a962b1c02381d11b86083c041858d0b22157c2b385ad0b3e2c646dd804701de098416582d50306109c20e8b5a9b8b098416582d5047d370e1c38cc7169d370602380831afa03da6ddc0bd018636ea6dfc0af010536f634885ea9b7734ec57a4db9812a0b4a6dbc06506c936d605580a7146d340668085249b67157404d80a7014228fc53c80391b63017c0394daf82c205945784dad805601322c2c67f0b09347668e823a9b5709846924ca589c214fc65286649b5334242ad4da79a12340a6d2c86917a9368e0b88da190d22dca6cfcd951b2d158e0f3805d0092163c2c885630ace16942de81b3035e0984005857105a604ac047813b00d201d453c4d9d8cfe17126cdc0491b1936665a78a531b1a029c6624d9780be00e40374d958a8a150c6c9c10102a905662a28543007200ec0ac4d8b8712362a6c8c5910105363e0c281e49b1b062c0d74d8b80be0d926c4cbe1044e361e00f81e49b0b089c0f24d7b870e35966638b7e9a9707446a58d651af5359e026800101dd3596693855d045609dc16981b7011a02540ae8175004606141b48d65170e011c5b98bcd03d2359a6bdcd7b1b0705d45ce4d819afa020a2b5c56b0105)) (q (ReplayFast.packedGroup 6 0x359e022857f0b46359a6b0c1c31742085c1fe815d01260114052809d14e61aac3478a97163a02fc6b08d2491c3238415a889c9b77331c5964d5f82ba023402280ef02fa02f46af43fd9b760ff26f8c0830b1a19f42e8823e9bab2b842628aec9b9b079c12643fd9a420ff26ddc2691741357e09d8136974305b46f24b1196f609a45674a238422062c02d85930b7e020c0da845d096a12fc5f249338442360a497cde311fd2426008808317421582352c2791a0d19ce103868f167e0854339468f80be07e40f046779b8619ce2618b5e8c6f163c04146079b9a03bc03080bd026d17f65b0829d16f517b603186e88bd736ec0be45dd808a0274035804f1b5a161a2edc0c301dd0e7e14e81d2868f0ee420842b982da0884167413580c215142a1821f049a021c059813517c203340ad419b83360ae2196c2b505b10b7610e81e4857317740ca85c90096340c14a82910d4a14cc4b78933056a17f20cdc6a5033e06740cd81c7032a17240258d03052217740228d2100c2151427c84ed0a821424369832d0cde19cc129825d0d2219d447f885712561a3c30082dd05b20294156816305720a3c374892f04061aac54f432d8d4a06542e4804b1a06177436986730cea18dc300866f0d221a3c33b86630c0e19c434285ed0bb614240cf819d0336071c14880451a42018413084e509f213d427685330a82097c06c811507ca17ac052839f05b20ab40b182b9056a0a3c373892b08b60bfc1a38909125e0cb404185910cda167c3748acb017e3722196c557070a0cb2497c6e70a6607542e2867f0b1e11cc041892f0972155a1cfc3e509ca13d429985410de623fc4b482a50542116c10981d502c60d1c2e2893f0cfe163c2d7808303060e7c21545eb8b9234840ca82610a662b0c16e80bf0de623fc15282a11622084c70145dd832a17240258d03052a0a4469086a5126a25c451182531abe177412f80d9038e045416e83e50c0614a4302867a8bbb357c29986a5032a17240258d03126a0a444b88295144617f41298d210a8a15042f085d90bba181434886750cf617ac30082a505ba072411982370a5237c41f282010d5604526afc5330d4a06542e4804b1a0624d41488971052a288c2fe8163014a0ac469084f909da357c14782530e5201142a28541033606740cf8df1143a375434885eb054a07240ea81fd0b8a087c33f858f08e611fc04181b90702008c18d4dd58bb219bc12f852901b20f9408a45fd84a60a840e385fc9abf09dc0b68dd5038e070c1108b429a07348427c84ed02261d241444b1182d2340c1508a938d2623ce34285ec8c270114052816102fa03bc6bf85b08b931724549861311e628ca309c6a50b922a4c3098afb038a2bfc57a810f1abd23ce0858afe8c271724549819509f213b4309803b016e014c085810d02020a2447982c716260e9e2a1841d084a0e9c21f46139466184c2e48a93021e2bfa309cb110c260c8c1958329161a2c1c6f6c38b1bcf0bbc18c48f3844223cc16746138c262c4269cc5cb0c66162a309c045005a34e4027857b0cda184c26484c3161a2c541c283a508522bc26afc543162610741cb8471087e0cec18f4d398152132458645c995fe065457885c902c636bc13c8b028b9334e457d85450a8603640aa8aff032a0a446f3874b0166017c1308df7160637b413d821f157e357c12680471b9a2be46ba81e70b42084c0c4865f0b9137b60ca8aff05221a9457a8ded038604145194df79a722bec2a2854301b2055457f81950522379c3a580b304c209dc13c822115ea2afc1268049030e37340f381f90b422be46ba865f042217262e481d49bcf14cc3b587a30ebe094c15a8de69a7315142a180d902aa2bc40ca8aff05221a9469c876b05ae2c0c0e0827715e934e657885450a8603640aa819515fe0a4427284f70e96017c6fb83d71a720b5c5818279022a00e405880709bef2bfc3528111038e28ca69cc0dd12911ba60c8822503c90d16213841c832b1a940ca83450dd215146f18def055a0b940ce824710a134062e580110c6615b2374c5451bc637bc15686e895cb087c0db49278a4a245629f86710d0a1a0a374c2bd05ca067412388948c53005401c815b026d178e680825e8a4f151408582e2868b06546f18def055a18a41a28abf0a4e151408182e28a4f0d145498b13083a150c27284f70a4e243c1ff83d68a4f15142a1815501ba1d7a1a2cd210c520d140668be107fb05bc57443458c52348445289350a2a150c27284f7068a0f5c1fe891512650ff61fe841d15d10d166908629152206546f18def0d4a150c48785271bee0a5c49985e307ca0fd41fb83c3022a249c4848adb068a10fa2f1cae50222070c5174527921e18a445289350a2a06546f18def04a209d46fb85e3052e1a44499866f0dd2149a314c8a5126a145448f81951bc637bc15685330c5234e414b8933122a243c1db86e91c0a149a48ac91f0a86139429984f707ae0f9448a8527077238163388235082134e62a282e28c5306546f18def055a1514314893319630a5c1714629832a229413289350c521784302867b0da51ba61f589148c53036412f4195832a18a46fd8b030dd203b47028aa91bca04e400a81350a8a150c27284f71a722eb41eb890f07862e8c703892702b6045421f80b11961381e1f389149a732e3469c841d175d) (q (ReplayFast.packedGroup 6 0x2c4c02c815d008a020c2c7867f0b8a0764696c48f1c212e861fe8b1300b2057404a8093011a01140f28023030a0da45e681c3005a0e1c162808308ba163433e85771c4109ae135826319492afe11c85f7814a2cda15dc23905762ba2162cd2d035d08e615d8173158e070c15d8173158e05d456b8ac309f213b414782391bc6238416283fd157e016410b80a502ba025402285f70b8218cc2ca808306ba36dc56e45f7842e06b415782b70fc508e615d8173158e0b141fe8abf00b205d456b82171586029427c84ed051e057404a8093008a08e40d7845d0bee12fc5678aed198e2b741c380830b1a163c33e867f0b0617145d08acb053a123c0ec45f7858a0ff455f80591586029456b815d008a151411982e51bde388c57684b51be10b16049808d030a062c0f28aca8473011415d817302ea2b5c1fe8abf158e2b0c0528239042e16ec33e85d1058a08fc58842c582e60aec56180a507fa2afc02c8ac702ea2b5c10b815d008a17043198595010616f433685f70b8e162c5d08acb03160a7416281d9096e130c5764ba187fa05cc55f805915860294049808d03c21a3c0f38d8f14d508e602c821702ba0254049808d174217042dd85bd0c6619f433685950ba217dc04182c3053a2b2c0f281e10046079c1b4823915ba2b3c1c383831ba938ae1c38dba9c53079c0f041b3812a024c25f845d198606ca713c48f16cd37c610c8045014e37c2711c20b012a024c25f845d035e330e661823e8b7f091c2ae42bb857616fc7118e2582ea2c9a711c2bb166d388618d832300a1387e34286678cce1382683c4c506de2cc22dfcd0705760ff42df8af09bef1f443e0c2b50f8116fe134821702ba01142ed85a10cbe16fc0e18df69c2f079c0e94d67884e0e92683c2bb16312386470895f855e0adc4914345915a257c15e88f885770aec0ba834516b6341c05283fd02ba024c04681c30d5615ec33685b10ba605f46b38afb041608e40f381e903c22be26b3c13b02ea04f409f8b8715162adc105823903ce326a683cd6704c22a6e0ba8d0717391aae02286aa857702941fe815d008a0aec54d8b030bb6166c33e8de70aee385a54dc15d05762a6c0528217038634ca5abc24705c92a6e15d80ed07fa05dc1a280a502ba024c0228af51692030c2ed8e1f0c26167c53b813b027a19b454d85f71936388459f82130ce70a7416142bb81da0ff40bb8345014a057404980450ce62bd45a4805901862d1c70f8a77057604ec09e8a9b1936079c7108b3f04260a74087802d03122d5c0e985c70b8a19b433f857b0b3e16bc02780f107da060a710c1e7008a1a3c5a1820d038e00b411c804d1b5a174a15dce1f14ee0ff457a8345014a0574049808d02fa38542d982bb053a197c59f85d503c21a3c0f38b43038e08e270fc3fd15ea01641a280a502ba024c046813f02fa38542d9829d0cbe2cfc2c481e103ce00a40354e158186016470a81288ce70ff4052815d012a01141348b031bd201640618673027605f42d8866d0aca15ec0168e1b809e00443b1c32305d60c62339c2691c350d1616a867304c20b2c3b18269068a386e6f383fd01da05dc70f841d084e386a70fc087011a009c014807114fd386e1fe8b03014a0574022804f0af619b42d88e1b02fd37a6049808d030a062c6f44de781da0ff40bb83231c3e2ea46f38ba306522eb470ec4350839386e043808d1c1b04f409f8aa91c1a29fa6f3c0951bcd0d161fe8261059609a40768177014a057404a813b068a05fc2d8866d0af6386c191841d1c3e2ea421a8bad0652387270fc323012a0c9c70ecde717450d161fe8261059603b41a281769c37029470cc0451c2f00b40274e158b4a19fc2d78913868a05fa3b1c2d50ce6098416580a507fa057402285450a862bd45a4805901860abc15b8b470ec604ec0aa812901ce043c2d385a512262d5c336867f0b3e16bc07883e702fd1d8e1fe8af5010e02343b1813d027e2a6c53b8e0d807e01c2339c2d5014a0ff40ae8087012601146b38af500b2176c2cd85a10cfa197c2c185770b2619dc041802d009a071c5a1824d0ce6079c7068a769b1f00a4706467796b605d45a482d70cee2d0a6b3cd8f014a0ff40ae8095012601140e181871a66359c10c8633162a170470a4d8f808a05746c746ab83861aaa70ac1b108ba12fa706c13f00d5363e2ed859b0cfa15dc0e180a5008a1aae016804c87fb05bc1fe86ab16b5357e109820916f51aae2f68e0d1b1e05bc0b6815d010e024c0468045175e2cdc5b980a500b6084c70a80830b1a164433e866d0b0616b42cf8d5f01de0b5416b80bd000202fc5c38137156e093409d86ab03ce01ac5454e1582de384e7078e11998e2f32707c09501260e1c5338be49c1b05bc13083fd16b617b45b9811f03360254049808d036e008c6b083691c172f94704c48f1799381e014802b14ee1aac54d4e0584362dda701c2d7047d363e69083fd158e17b4565811f033602540468d6115da123c1b28adc9ac302540498a6687fb05bc69083fd15d12e86049808d1a4a06b46c78aca87fb012c6b083fd014a36d458f43fd9ac205bc1fe81c5170d0ff61fe815d1742085c6994df78126023469281ad1b1e2c72699c0451ace18cc2e081ad0016000c6994d6187fa05bc0ae8093011a01140e18ba1042e35846b386330b8234940d68d8f16e5) (ReplayFast.packedGroup 6 0x2cda0d3c1e9034d15ee09283fd175e08bc68a8b9c8ab70dbc54543fd80b201e42a28541053a2dcc03186e9045207841fe81e516b62f340c28217038615ec5ea838f0ab515ee02280a907060b1422e8399097d156e04c84c5090f02d410243fd80c608a40f28023072a0da21afc065072a0d920c7c2170106070c01685911b5a014203cc3fd031e029c04e80a900f22bec5378b0d1b161314719423988e20c7a03cc18f014e029411c8b1f00f234645914079831e029404e8a7301522cc46c58b2d047217b458e8abf1676123c5938079053a0d6448f4079831e029404e8a7301522cc46c58b2d047217b458e8abf1676123c03c83fd1aea2c9c14e8b3702e62b0c0618045005a062468081d8831f08e404a8093031e331c5338e32831f121c1fe82390bda35d40ae8095012601140c7817502e62a8455f835f198e156c2bd85a50cfe163c0418d591b8e0a74491891f1c2a12dc59d457b825604b4061829d15ad156e0498095047205d455083fd0bda35d40ae8045152215ec041435f957e063c0ba84870ab60d7c6638dc7053a248c48f84b706ae344a1afc55b157e024c04a8239031e05d45508173090e0ff42f68d7502ba021c02280830b1a163c33e867f0aee16942e2860b0b8e331c1af80c3025e0a745d28de706c20016002804e86bf2b5c56e835f06c1156e55f8093012a08e40c78175154205cc2f68a910ab5063e11c85ed126a2afc04980951542074410a818f1a322d9249acabf0472063c709848707fa17b46ba815d008a020c49a8d1903a2326c66383fd047217b46ba815d008a020c2c7867f0c16163433e8577090e345c1b08b929a2f025402282eb000a0c64191804e993708e42f68b64926b163c33f860b0b8a16946ba815d126a04b4095800d16e60a745d98cc706c22e9255bc339076124d60ae8087011a04ec5b985c7122638345934913853a34b448f45c796762ecc68b829d03ce04bc00581d283af0a740c6c533091e103449a81d703b215540c644878472057404a8093156e05d40b984871542244c64d8cc714ce371c14e8d591c2a171a6accaed070e2b7264dc5ed14ce2a42550caa1042608545338bb2954317b45b38a6714f5244e2438ab702e60ff411c85ed1aea057404a8093008a020c2c7867f0b4a17146638a670af6244c094800b018607646bb8aec92272adc243857b0b1a19f42d6817502ba0a744898b268af71644336859f0b1a19f42d68175047217b45b38aa11639121e2438abf0af6171e7158b3a8af708e42f68a9101020484091813b07fa35d404a8045027a04fc6ac83871b6e2abc5418c9b03ce00b40c481d30b8e19b42b2857b1c3535661aa8d129523159c1c38b76890f2adc0ba82390bda2afc243848d94f638f2243cab702e62afc091813b07fa08e42f68d7502ba021c0468045010616342c785910cfa19fc33685770b5a17142cf855b198e121c59d8b2d091e075c03481e700ea29ca243c121024604ec0b9817507fa08e42f68d7502ba0114299813d027e2a4471c85db0772098420e84270306356470b8487091a123c1328ba49c2f0ff411c85ed1aea01140ec8de30006379c0274d5984c214cc5d98d131bc6124424482649523385c548455b87fa08e42f68d7502ba011404185910cda167c0498acb0bb609842ad4ab787fa08e42f68d7502ba01145b98e131c7e05dc55f81d1042a020c2c685910cfa19b42d6859f156e2ba46ac8b36956f0ff411c85ed1aea384c0ae804516e638fc0bb8abf03a20854041858f0cfe171409d8123156d38fe11c8e130bda2dcc1fe8d7502ba01140b88baf053a084c0418e3f0b1e19fc2d285c5157e04a400581d91a5a2f9271fc13b047217b45b98171175e084c14e83fd1aea057402280830b1e19fc2e28abf17ca2ade59b8cc7027a04fc5e68ab71516123c64d81e703ad38f65b38215176535660be8d590bb538ee0618ae89c2f2b2c5358c9b0312385a71cc04501e138de043808d00e22a2a71ac1bd049a098416a82c29c6708e42f683fd1c63066c702cddb16290d8624783609b77021c04680709ac30a6c6524aa187fa08e42f68af902ba01140b98acb0bb63854157817c94f7084c70245d384c206da136cd191739063e11c826d0ba62dec6b08d4a831b063c0c684a919490d7e109829d001a003c097835f03b1174e1fe826d15f608e42f68b61053a05742a28541163e2e1c0b98acf1c2a04ec09e813f154229ec0fe8c9a84db08e46b085d30472352c5938dbb047217b46a585d307fa151459d8af1163a0b9414e826d11fd38be0168e2d838e01326ddc5d3167601141fe82390ba6352c2f682bb164e38b458e826d891e36ea132c26d04ca3292716cd750b922c740ae829d1c5a171433f858f1c56020a716c1d7046e1f7a2e9c2390bda2afc6a582bb0ba538865d7817315ad174e11c85ed008a00b40e3804d0af619b42e9823b1c0607a45b34df18b1a020a429c2d7053a214a55fcd6104710aee6af820d16cd08e611c8b5b01262afc11c808d008a0aec59b80a51c42130c5c382d71c4606140c58df09c432afc11c81c509862e1a6f8c1e516e5363e2618afa85770aec0b88239175d2afe15d8171157e2e865d0821904362d225d0cb5f042e2eca55fc23917ca2afc15d817104720ff45ad8baf16262e845b9829d1b1e37561c38e109b1f2e845b9818b07fa)))) (q (q (ReplayFast.packedGroup 6 0x3260e2861080030e7400285410002132a02ac1c500a9031e0f08b6680a3016402280830b2219b42de8121038a347c4af81ac800300041cc8ad680030004001c3991bb1000603c839915a6000c1cc8059008a00045a4855f038a082c5b381e91a39000600184b1024201640228533041a020c2c7867f0b4a000414e891f124604bc06480c708d62474224851108c6387c3264001800608341cc855f000211ac191832706360bbc5b44003896200140908059008a14cc5bd8167198e0e642af8b7f1bb22d842fe85f7123e248c2358083092224742c785110cfe118c2d2864d025e1a1406480c70ccd000602c80450106164433685bd0b1e19fc2d2858d0cfa17442bb8121167e2d9c0e280510002000c09781ad055e08fa38dcba11c3615d238acd5b04222d0a308c29d0fb100160908079000a17b410f861107021a845338a8317660e1c48980bb01321c6c25b87149507048403c88690ec5244e6db8bc48d430e041c283831bb2344a308c005043e01e45918611000a087c2f6812100b2047c03c80450a8a150c48982cf05a60b5413082831c12299c0e88e27042a020c2c8866d0b3e2a8405d8d150132017c38a8157091e1a84596813f1505389e03c8b6f163a2b2c05d80c30132184c02f813f14f1382602c80451a3234b410a80830b2219b42cf838b154301142ed8ae092271844002821f0bda048403c8dd514ce244c5d48bb30176345455080989bab0e5c1cc876307162ea2696c39907162f6268cc38b16dd2f061cd838f17a92d96245848519492c8e0b38e2e95a71094131461195a600143088d191b162e72569c611000a01e46ec891310d22eba550c0691749244e2f6812100f210943b1cb7312262f92308c005043e17b403c8611055a0b4c68c8e2f04c20a0c1cc81d100b201145b2821501061644336859f0bb62b4a370c24700e51846308839704c518463088397175d184600285ed0986123402c8045010604845e08611053a247c49184b308e22472308c39716e5098e0b38bae800b001403c886904c5075e0eb8b72825b01e411082cf05be2c8a034c0631c4e1c52002c00500d213245d4406980f201a41c08425098637545f240699a5a2d6c002861109862e840908cc700d204b414e8e09123d04b603c8bd516e602ec2bd406982ce016402280830b1e19fc2e285a502422f6455080bb053a062c370812d03a601a409d81e700ea2a3a308c00507162f5225ec611074900160028079097a10922bdc063043a026225ec397000b063c0028bae831f0e0c7084005800a130c5d08cc700b2059c02280830b1e19fc30581210af61d8c0c784bd17c915ee2c7867f0b4a163433e857702ce048402c80451c7e0a742bd812e9c7f331c0c74e3d84920262002c005175d19861b78a7e800b0e040908059008a059c1cc8ba10106163c33f860b198e2f04002818f097b0d845e6418f979a2dcc0f6855a800b01140908399070201640b38ba101062f042c7867f0b4a2d6c00283230b2a18cc33085910cda16f4175800d001e04bc18e845d036a0af425e4005998e163c33f860b000a063c5e0c58f0cfe16940b3808b0122048402c8d1315420a741b5836f025a2f04547813b008201c20c7c167070202440908059031e2f341b08b72800b163433e8577000938e6010836694ef0dbc53b4e33871a02626a7cbb3045e01e46a74ad7845e2b5a717c11f02be36bc593828305a538ae03283689c37083c10c8b429c2f09a470ac48f1149384e54381ed16dd06362e2818c84db059c02c826c800b0114002418d853a084c02c818c9c1b15546524de7873637661168a669b830e341cd8bd886cb01941c983649b1701e42124d778b1a19f42bb8d33808a38ba090c1211a5b01e44344d25808a00b40284aa18b1a19f42bb8b7700c61ba43558b5e8d1f09a469945f7841a085c5a1455f84522b5a230c07906b30e6c212426d818609a46e04121998e17dc09041ed843a1a3a090c1ed17ca2f341c38121175e075c5b9848f06b22d6c1368d4a86b307b45f281d716e6016408f8263170e07142af8dd90fbd098e03c822115420b3a0ebc05900f2011403186e9044e2d6c0f282d30432061413081c3035a170431985951936020a090c1ed17ca0e1c02c804502ce086c041858f0cfe171409085ed03ae2dca090c1ed17ca0e1c02c8167008a086c041858f0cfe17145ad812116e6123c14e818b03b104865ad81ed17ca0e1c02c8167008a086c041840d02422e1c0e280630436020c2c8866d0b7a14cc68e81e703c6061416281ad08c2117c13181f319490486031858f0cfe15842c6867d0b060164022821d0d1e07840f28a8b03ce0614014806b06b20484008405580aa2d1a68ac0651a29345e1c48db69a2b0e2405d8098976707445d94d0180ca025c1b24cc38a82132a1fec0a5165909ae0e2855e83db0d7c2608bcd081a0ff402c80450a662f5405483831986081c111822d045e08a45c38b5b175e2dcc0e2818b02ce020c2c785910cfe19b42e285bd1a3a076469281ed092209aa661c39915ad326e0af8b36957f071455f4ad788d612fa55fccc31a492a8616f8b9c831f0114374818f16b524d6541820110a707ac42944878a8a150403181e1090e02622bdc001009d0ff60928123024e15ec49a822f07fa2eba49acae900f20ff45d782d3059e098416a85c78c26) (q (ReplayFast.packedGroup 6 0xb3c16982df1bea0a2a002c00100f200145818061027200841b48001000a066c02a8b490bda2d9c2478bb30137379c5d74081808a1644336859f0ba603ba02ac001000a37ec02a8161164d0156040800516f60004581806100f204e40668aa9001a36242bb867d0b1a082c02e804501060e041a2400581020014028c35f00ca01e40288e3902710146000807900a2109458940518a82377a002c0010336014400285ed0abe34842308051000a17b42af806100f204e406680bd0042007c040800d1a4229ec022805515ba2abc5b5802b00b6026c0418381084a2f3204dc0450b1a164433e866d0aee167c02780ef0646098404d405580a200142f6855f00c201e409c80cd017a008400f8081001a348453d804500ba01540418381070e348a02ac001033617b4022858d0b2219f433685770b3e01542478a9f1b9200ac130804f0646026e0db8097063101562c6867d0aee011455d802b009e0c8c238831c800b000403c8005010201445d088e1001a348402a864d1ac901560288ba1010223840308d21001a01e409c801f017a026c000819b0c26072411f8055070e0d740c7423f9a8e01740308079027202f40068d21008a020c2c685910cfa19b42bb859f047e199c7038e2c8ccf0174333423f808a2b3c11f8b428c27184c6c58be491c3000403c8b1515f62c2457a805d070e2384002c8690009238605380450106163433e8577014e1aaa415c2d702f91ba65b9848f17c90d861b08aec8d1f2dfc5b0848f1711199e0f381c5008a347204dc09703ca026a028c051025f04bc0308079027200842358320825f01e4212812e8c9b2d3c56e81c50d1d18460308079027203345b08a9f1b122cfa028c097012201e43268139003e014423681b88577357c15d8b6080a302043268d2109f213b4147854500a21842326c001090f0e6c58940818002066c03c84c3090e2c0c5d9806102720084040848f06d32e941b48393175d02062438081043a2d9a309c06100f204e405e8d210002066c022805d070e123c59f8acb04d203bc2d0865f0b26020c0528b1c890f121c03c8425090e000403c861300ca0da40108be11625184e26184870002066c03c812f019208747058b72819315142a180c88abf000471844878002066c243855f0bda34b468c848f198e0e2c5e2460b9596184c58e455f8002121c2af8005012e024426180791742182c6908139003e02f40f28cc701360e2c090460b87162c322afc097012200040cd8079071a37041c98b0d178a04e4247801f03ca2dba243c0970122130c03c855f090e04e400f856388e206e22afc001072e00142618ba10152025c0488079090e348409c801f017a0794663809b870200040cd80450136016c04185910cda167c2af848f169e08fc56e455f808a2bb411f8b5e81370e0404b8091008a026c59f8acb00ba09a40418d7d1b91121e000819b162a331c6ed8b0903da0dbc537446182d22bb456e8361891e2b2a11fc26901dd04be0008b12825b085c59f40c980c234fc09c80cd01920262090c0a501522cc2028c39b072a01445e640c98166056a040c00100f22c0c5b380610101026e000807916122dac040cd8702710146000835b033500160b48ae91a422c4a000c001014a029c58f80050002029409640058002029c0528b1f02420004053809d015200142648b8117522f64709829d123e2f542478bc50726244a002c005098a0004006c0a7014a2c7a002c00101520274053809b00f22e04543822300be2f0404c4001824201e4002800d07020204028800103a2352c02a812f1b8608fc54881c501910146006800502421514028800100aa0d8414e891f124612dc1728b3b05ae23e21b0c00d0002331c6e34001898200021a2c425175d000600080791b490cee470834480a30034002812100f2014402a818f070e21a470841d785ae0d120c7c54517662ddc03186e916be0b9459d81c505ae1faa097c00d00022f641c38cc7178901566bd8b8880a30034007846116e5003e1c0855e801b0014090818f001a01440e88d4b0e36003c02a80c9808a012c3ec882f105612cc0e6848f1ba5003e002800d00a2352c38d81d1031e00040908059023e01e4022800f019208fc59f81c5105e20ac25985671b4635cc04185631a390326000818f001a003c02881d1071a075a007cb6f044e003a028c00100a213045a98bc11bb101460c78051041201e40068069845e0b4c13082cf05aa011455f4051801a08bc0c780010982003e03c82d304c20b3c16a804516de018c374855d03ca2d4c0f38185038a082c6a9400d831e0004002812100b2011406480510bda0aec041858f0cfe16942e2860b090e0cec0978ba91766331c5d28069091e0d84006800f0256075409d81e703d629fc05a8074825f0aec064812e8677000402885ed02422dbc6ea8239867608e2308c8e105ca0d12243c00101920164022818f000a01442f682bb0106163c33f85c50b4a08b4308864d090e2ea2326c121025f016414e812f001607a40e94611845a17b45b78487871e299a028c051019201640228ba1010635dc0c740c982ce057c593405180a213040c7800102422d4c0648ba880a313040c7800116a62dbc5d4821700c608a40f281e102ce06140f38050847f089c243418f800a00045c08b87071a362a000c001070a0e0c0c784611a25) (ReplayFast.packedGroup 6 0xd162608344839f13e427680c9010e025404984bf06b205cc14784c1039d0d662a2805105ca090c6b7823e819303241ac8bcc83972dac5bf85450a8224d2064c0510a8a0b940648b3f16862c64096c29d05ae23fc1ad88f8819304b41c78425019101ce0fe807282ef164c04140c98092151402882e50bee059c02c824316e60a745c38177166e0b5c05588ff06ba020c2c9865f0bf219cc06481ca82ef151417284f909da05dc19d83fd820a0a3a11fc5450a8208045b98b87166e214c545412d825a0d645ad41d3870636fa0bbc54509f213b414382e1067504b6028812d0bee05dc1ac80b10092059c02c8b73053a062c1fe858f0cfe16942e281d303ce365c11f813b1c7604a21fecbd50706020c05780ad163d08fe0588d9e82ef0d6411f412d86b2090a028c051011a024c0968b0902ee04bc0f681e514de005c0f7c00114660dcc1b78b0719662c320bbc2331b1d04b60288093011a00040968a4b02ee15545b34177825a130c6e38bb3174201445a48de9174a0004525815d010e123c1fe81771c4a12d419e818f0092016453f809f0106163c33f85c503de075225ac051025a2d245d284c31766123c6e38ba11bd201240008a4b00b20574043808d00f2020c2c7867f0b8a07540f38d6b0241066e01c8dba825b0144049808d000213e427684c31742066c5298b4f025a0a3c56e8269096a15545b544b5969e01245e7805902ba0a740c588a7114a12dc25981b50b82132431980811bf904b60cd8001025a294a0cdc051012602342a2854309f213b425a828f033607b40f2815706be000451d8a2f146e28a4134813f0eae0d6c3a9419b80a213e427684b5051e130c043819b0ab60cf40c784f909da0a3c0cd85450a86055c2af829d0ace123c6f1875f11fe149c3a5456796be2cec5478aed04d204fc3a6455f8a662ddc59f8a7915962c74134813f0ea61d343ab81390eb1156e0cd80871a52073a25ac4c300a2024c0468173096a090c19e8d950abe005c01c81e50ab5157e04380528ab72dcc14e8be5166e2a2c247813f0ebd12d6028817309862e840ae8093011a090c25a855586be079225ac05916e60a745f28763166e2f541c3848f031a02b433f858f0dca020a1a2c0870002150c51f8039083a014c0e8c405087d073e243829d068a074413481ce890f2dbc1b78a7888c3042c0aa43fd81da38821b4c29d1c29066e0008a3f053a066a1a2c8a506b622720e7ca7716a501460288063043a07940f68345039e0d7e05b80170d590d1605d8d5c85370ee4655428385363832135c0bb1c65090e0008a5e847f156c5ea41d195c20dbc53541cf8002294c0008a5706de28a2028c051098604bc434826283972ba41348b5a8337000451d8a2f1c2e298a0c7c03900a504e614d840d0aaa2d92090cba50cc22ea2028cda1098621a4090800d175e21a40978d750272384414e8869070e123c372891f031a2cdc33f858f0106027c0568a8b1b4a0cf4028413990d22f92097ce050b9104b60828b92824300044348a5e819304145ce4081978a02b45964079975202b45934069800228dc0568a5680ab364c0384051807232d2006c00d042608445a4400d825a2d9a002c35b0675000603c8005001a015411582cf05a60b541308283000201446d7806907260322028c0510003001402a807904560b4c13b82cf0a8a0ba4040800500aa01e411582d30506098416782d50bda0324000806907360742040c00500aa01e411582d3050617b40068d791bce157a02accc7000a01e402a80610272007c6c280551a42001404081d100030034000819b1bae123c6ee4081800a01e411782cf05a60b54130835900d3018403c8139017a34fc09d8d210b8e2ba202ac055001a01dc03f8005000201e40228af515f6071403480630aba089c0f281e7059e0b4c0c2865680d30004006807700fe001403c855f00d22be2006ccc7000a00040cd8079025e17b411582cf05a60b541308283010204841fe818f00c234fc09c800d027602f4262860b091e0742040c005025e01e411582d304ee17b404081cb00f20014169804b1a05072e0028079059e00040cd855f15f208240e781cb15f6121c12182470d810206002812f00f208ac1698277059e151411f82e900c201e409c80bd003e34fc09d800504560b4c1418261059e0b542f680450192182c045838100b6350c0418081158508fe002812f00f208ac169827700022bfa097c00509f213b4097818f1a420034103c2b912660b7c145418f814a0004578412f800a01e427c84ed025e081c16782d305aa09840c780611a4234fc09c828b0276007c05e82df03ca1c54305418f800a01e410382cf00022bd41058deb15f504be0028079031e018409c801f1b0a08fc02a80050002066c022804b025e074434783871b8612d425b8567038a1f8c0e68d98825f08fc1c0812e847f063c002823f044e09ac02d805d16d509ae000819b00aa00140c7823f044e08bc34781d1008a020c2c6867d0aee1844247826b169d08fe0308079027202f400f8d3f027634840028045059e0b4c0f282d504c2182c02d80830b1a164433e866d0b5a167c0be80ef1585063e02a8005055a000457d8b0915ea063c1c38d4e831f07140008b0900ba001403c80450106372c2c8855f15f219b411785bd1b560b4a02ac005000201e427c84ed0442))) (q (ReplayFast.packedGroup 6 0x44402982610bda34842a1843f098612340c58d6d069606e40968185083a011c0b481590c66172c37481d516e504e6010831481230244007409b80c205bc13540918002297c0b7886880d30004523400d801e01a45d28001149601842a28543001a07b410e81e5003e04dc0ad810b1719003602e8b27023e37ec0b08b491a4201cc27c84ed051e06540068b67091e12242488bb3098a2ea403c838301061644336859f171a05840008a4b0a66042c0888aa9175a02fc07780f104ce09bc1ef8ca480d3003c69084f909da0a3c034811f032a01842a28543012207b410e81388123003c69084f909da0a3c2618ba10a8a0244171809a818f00ec063409b823e026c0ca409180d202dc0858091196e031e03085450a8618a2048c069021602dc063803900a6024405b803900c21b82063c5450a86056c69f816f02ba047c0ca8d2100c215142a180c702b604dc05e8bcd00e601741b0818b01061644336859f01de09a459f848f16bd05662ca85a3010603bc05f8a97015a2aca09cc1e5003e04dc0ad85270216026a096cae106d62b6a04dc00517250246240829880e7011c0248ac680d3047c0ca80610002294c2618a63091e28fc10e81e5003e2f84009c16f14bd003e00785ed0026000c0974013801e17b400085450a82004c0348a4b174a2dec5b3809b1766123c03980b90122014c01d803902b207f46e2874b0e8d0246000834f149501ce034800f0026026c66140698a8a004c172800f0bda00040348a5316fe2cb45b581cb05ae0a7401c80b1120623fc5e68de7179e12cc6b688fc80d3003c009854505ca01a4039812d027201a414e8091031b02e465b41398172151417285ed16c22ddc58e82d7067a063c58e85450a8614cc0ab813914f1062e1c1838717b104b6009807319850486043808b0849024601d803902b21d2c3ae835b0ebd01ce00780130a8a0b9403485ed0a823764048808b073608fc01c807280d317b40008a3f148604b451b40138992004c5d28001149602dc5d481210072014c1a5836b1745004e264801300d2062c0008a53001e130c5e785ed16d6059c2468d75178a02041c28083031a06ca0c5c04703162b720d9c0b7043e163c2c9867f0cbe17142fc839f036637320c6c5ed03122daa034c00f0bda35d4261818d00d106ce14e80b702ce087c16a82470ce638d41308d6d002e2b920c6c21f06be158a034c1670bda12340008a63147e0e1c247829d123e1b940c6867f0b1e020c2648068818f014459880a314e50146056809f150d004e5d78bcd001e130c13185ed1aea13245ea8b37015a0e0c53d8be516e60a7424781890dca373c0ec400f801e2bd40248b0900ba014458185f715f615141728af102c602ac00980c7162a0e1c041858d0cfa17441a2418b82e621a2063c0ab16060b5c57a80490b92031c1ae81d7038209840d98868818f017405581630092020c2c9865f0bf2163433e85d105ae380c2eb81e7018e2be40318ca2818f000451985c9039a07ac1618a6f035202c46b788fc80272c4c007c00f00a22e9402c8b2702be031c6e38b8d16f62c9c0558b490092082c041858f0cfe17145d980011496330c05c834f0316014c5b38013039d062e1058001149615142a1818b091e07540f381eb14fe11846cb41cf817215142a0834f00a6005c01c820503c5031e5bd8b2701562d241058049175e0e6c0e08187084a023404984bf08ba06bc2dd867d0ba208ec0f381e9018d032611484be801f003c02885f702ce01642a284f909da0b94064808d0126073c5a78b7f179e2cb402482d701562f340b9828f15ba37bc1348899116a0a7425b8b6b1c52175a0e7c0c9012602342a2805105ca003c27c84ed039e05cc147823103c2099458c8b1f16762b0c13481c11bee09b2132c1e709f213b4147833b081a17dc0b380590a660a0c16b80ab1bde0d741b4848b090a0d64563826504d90da65af8359809212d2141c4f909da0a3c19d840d16862e24588826d1956378a136c33b081a14cc1418dee846313e4276828f0a8a0b942fb823104da2c6458e8b3b158609a41b4426d867610340b380590a660b5c0558def06ba0d8402380830b26197c2fc8359091e122c2428b3f04d209b444c88b50a2635821acc16716be2ddc134867284631a3c2fe892e839f01441c78b868193014400785f702ce01640648b4f16fe2cb416b80ab039e2f3421283810aa9073e596800114a6151417285410462072c02f80b106b22f32064c051001e03240e7838e8507122c2428899050622d20e7c4250a82073a2aac04900c6025c0f081e7096b070468f438f80a2003c1c78243016200e465b8cc2871f1514172854302ae2cdc29982d717ca2a2c09cc13f0eca1d6c3b681390ed50d6604c81cf871a132a064c869170d003e02880c900c608a40f28185002e003c0438095097e073c6b68001147628dc6da81c100920b5c71141cf802e00046b68a42801f15042a280630452078410281e70bee059c02c8001001e0d641cd80990162073c52143598bee059c02c8b87039e02c41cc8098868b070470141cf800228ec51b8db50382012416b8d1e8193014406481cf0002294c04a8093097e021c2a282e5165a35bc0e541cf8192025404984bf010e01442a284f909da0b941ac8173051e073c1a2829d1ade000451d8a43146e28bc16b82691131) (q (ReplayFast.packedGroup 6 0x3ba1edc5350aad0a7e29d829e87b314e420a43d78a721042152c53b05490a8e29d82a2854314ec15043d58a6a15621d3c6750cd10e3e33a864e86eb19d431143698cea179a1b3c6750c8507b634281ec86c31a142e741d98cda07621afc66d0b310d6633e8df086a7181430143478c0a17d21a2c6050bc10cee30285aa85ef18ec31c42dd8c7618ba161c63b0c490aee31d861c850718ec307426f8c761822136c6630cb5099e331865084cb198c30642638cc619120efc69103bd08fe3488654847317ec30a42318c6616e2116c65f0b65075e33f81d6840f1a3429f41ef8d1614fa0f6c6830a7d0796344853e83c71a1c29f41e18cd613820efc66509c100462b6801083bb15a400841d98aca00420ebc561002101ce052804500e5074e06180471aa901c60af8070839f0e2c11c41cb8a720d1a0d9c5351bc1019603283668337018c0f2419580c6077a0c7c06303c1062e03181dc8307018c0f1417d8a0e0f5a037c05f00dd01d602f807482cf141422d41598a0e0f720a9c50707b1054628383d4827f141c1ed41378a0614c2099c061026504c60308130800b0d4c002413585ee32f2000c00114b504be0008a52825b000452741298002290a063c001147d026e0008a3a8123000451b408d800228ba041c001146502060008a4a80e717ac026407180b2030409e812880ab0a9c0fe405182a615440a84013838208ea007c167009209a42ed400d85ae08f2002c00309f213b40028d21040d0016002800304422a6c16940058006088427c84ed000a0a2c0b882cf0b7e003c001822109da13e4002828b02e20b3c1568013001a15142a181570a6604043a587a3048e1d1c2548da70f42041c67a401389da13e414580b700be00e42a2854300a9003600184ed09f20014145817110d200340978a6f098a0dbc586400d8006088427684f9000a0a2c0b882cf00262cdc2a2854302ae2dcc0068a8a8027000c0098b1d14e6123c68385748027000c00784ed09f200141458171044202dc64d805d16b62dcc5458049042204fc04f8d42801f0014034400d827e091c34e869a800b09840018221055a15142a1853305be0b3c0468175000a00340f682dd02ae005c1218d8d02161d2c3d187a11c6e0dd46d3400d8006088416f82cf010e02342a28543001a003c01c810b02aa01c2007c00304420b7c1678087049a15142a08202801b000c11082df059e05d41214005800a000c11082df059e05d404686a51b5e01cc2a28543001a07b416e8157002e090c08586070e96167c33685a7001e07bc537400f80ba030c1ad812a801b000c11082df059e05d4006800f002608445ad401380062cfc10c8575098a004c243400f8006088416f82cf0d4a0034002817500ba2dcc2478575098a004c0078b3106de29ca009c00304420b7c16785450a8611840cd400f812a36bc03985450a86055c028810b0c0e1d2c2cd85a10cfa197c2d68593144605f433b8082801b000404840058006088416f82cf02ea1a94574400380062e4c007800d0006047c27c84ed1a420a240ca854505c200145c64003801e000404d80031496042c0888bad1bca003c08f8dfb164e00345bd8ba50002292c0638161008e17b415d85450a8604b469f4003801e00040018a5302160444009816f1799004e0008a53018e15142a18d3f02b602c402983a71799000e006809b0bda0aec0078013021604440018081012605bc7078b3702d22e1c05582d7008e01740308135026e04ec6a04135808e017400f80bd036e098407785a10cbe164c04180ab170d0206007800d0a8a17b415d8013018e01842a18d3f02b602c4029813501020e9c59b413587020264116833d031502060078d3f027600342f682bb0026000c0b4804700ba020405582d71a81020600780c70a8a150c69f815b0162014c00683a7170d000e02e800d0bda0aec2a282e5001e34845618acf05ae04d404080031ab104d62f686f100060d82009cd210002290c6da8a2f146e05a416b801300023484517804700ba34fc09d817d0b66197c2c980830702109452f409b801a003c690811f0002026c6fd8a4b174a2dec063810b022204d46f28d3e826b150c5d68b271692082c0008a4b02c201cc2a2812d8276056c0588053025a0d3c5d4412d815601740e984291a8a163204dc00f1a4201cc27c84ed051e151400682e50002150c27284f70136294c5a78b7f1bba2cb456e80c7021609a405582d7155e01e4088859b07ae2f2433e88a90b5a0f0c0c18bb7085232cc5e2409b801e003469084f909da0a3c2a282e50676047c1ad8194810334845618acf02c602ac16b80830b1a19f42d6817d02762ba40b78d3e80f302fc077400d801a003c0408ba5171a087c03c809b175d01e608f8dfb0002292c06380b702162aa405f8111175a014c1918b2702c22ea403c8383085204b4572801f1c0104b6023826101de166c33e84bc810300340078d2109f213b4040828915ca007c5f0816f17390206007800d01022b9400f8be102de047c0ca8bcd0bda130c3744091947e130c2478a62810300342f6800f1a42098404880b7018e014c085812d1bba2dac56e8aaf0426011c05f80ef0b42197c2c9834f1a422b7402385ed16d6016c6ee8081178a1a84041412d812202dc00780c700a60d3c02e800d043e024405b800f018e0a4409a81e70216) (ReplayFast.packedGroup 6 0x91410248a999a214a2434c8690829192e3258522882b11242598414914f03742f34899860a3332448c61f068a1932434c3a70cb1214e0f686710da517d602385f48b7b14dc2de47a387e60fd44cc476d80a6044a3b2c3f307ea0f9c4c3475d8a6e127c3ae4763878e137e26f825e854b14ec152475d888a16f23adc5350a1216523acc9150a511d3614c8b988e970fbc2ca4555813e15523a3c17301fd157e054855e82cb02940b2406b815601aa33ac5470ce919a6052817e801f085c00741eb841207aa2a7c05f0a9d17ee24f86688b0b02d42fd4487806216121cfc213073d00a60148486884705bc2114745856e116a306c0b50c1901e602380788d5b02dc356442581661092273c05900ba331c58440d582de0352234c46909cd19ae01c866a826705bc099418b844a062a397c0971c55136e26d83d88e4b008c7154715873608a404c4333872e0cca388c5350a721c62384c05d0e12324438943618a260f6a0fbc36103ed1ba610f81bc8dcb155c08e46e1816a01d2360c41702f91aa628b850d0a262882352c0bb08790136014804c81ab03545f0454f8162153a2afc32b08520e9225ac0b109690b3628482cc863711ac18d404d813a01320b2c1650abe074a211c39308451a86350819d033e1d12350c72f03461cfa2e4c4190b9113be15482e289cf13bc27384f509f6064c10f81b88d3b129422b469b84a23292035c14300d51a461db83c4859b33e41ed41a7830e069a118ccfb0a5106be16681ae83e3141c281840a834b08c40d2406b83e201aa344c2b516f10cbe2918689065d1a3e0c381ac8ac708446cd42c58386158a0d3c1c10589031e0d380c6800b0014097468d89a6097a345c52303be19ba344c26f0cf1173e28285ce8d0f0ed467b41b5854e091c17440f7836a34d407b4685856e116c341c2d90cff0d4c34c467d8aa6106c18746778c7237ca33ac54b04050b1610582c48ce7061c10c81ae8733106c0a8401d803200740118c9502a50c6e1cc831a8cdb022c04484be81a7034c07f466b8162014a331c4a50cc519a61828667888a115a321c4d109a6190a332c4190875198e18184568273005409c4661856e0b6a32fc403026d196e1b58c4c8caf195c5fd836b17ed195e1b78373184512f625e842c8cab101c09b41e183c2194615d83c48c9f0d6c648464d84a2097a311c2a90c4519161db83c68c870f1c31dc25f0c730d1430f426383ca098c22b440f84da103a319c53b03d918be29d85008c5323cc2f2462584a632fa311c05f00c210640ab461d99e2078a30ac5c50789184e2a882e88c2308940c881b88c1f204418187f88a03128c0e686811b7a0a7a0ccc19703321402306c4970556355a305c0b303f236c2098c16d026118261cc831e8c0f32842924605922a325a12bc25707ad12f617b81ee806b00d425e460380c6089c04c45fd845606da2cbc3290786013c2cb80e08bf712b46d845f9841206240f481d48bef025c04581b9002e014a0b5c16b019e03fa2fac1611b0203d2164c16d044e0b222f7c0b31b6117ae174826b087d179e1da83e7078d17861da83e703660f1c30d86948bbb101c2edc4190871174e20b85528ba3105c0a845cf8956154a2e5c5030b930aac2568552862f14d40f2430d861a006418b45c780820bc418745c5857607ba2c9c49f0b25170630c864108ae136c1e24413856a0a8a11fc4a30d0208fc20945bf84a20adc13945bd83ca09b420845bb8bde092c6f9459980b2016c2cc45b98c6a10aa2d9c509057619e429145af8a12148a2d5c227059d16961208e3c8b47039c0be45a181ba051a2cfc59f09421c922cfc7250a6e016402e805b03de1a0416e823f0822136c1ec8710854b1a041298dbd0549166e12384ca8b33094c152459380ba016c2c94595922a148a0a2c05900ae05e40a24593888a10422c8c3b707b1163e1138d828b1b01741c3835886670bbc19983188b0f01046ab45838062011c04f858500f235c42c14585828601aa2aac06b0aaa05fa219c0b7007a10ca2bac16904d203ba2b6c35100a515a60208db08acf106c2a942fb85f60be4280400f84d2003c69a81ac8acb0edc1ee4563830e1aac69781ac8ac30cac027858104720e922afcd711121156e01f8d5684d708840ba826a8ab305d42a74557819603fa2aac5850b5d153e1178cb88a7f0e5c18f453385de14c61cb831883d702ac0a1803103d5124e129829e83d707ac249452787160c62276c42902fd077623781dc89cb140c2a944e1807202c465b44bd8786038220fc175083d12de0ef85d8896b00e46ab41ff86a6081a0fdc1ff0a9e07ea24dccdb07b9126605a8d56809b01ac2c38dad009901ce0af813d005601ca24bc0b51b6112561778312892701ac69c81d485eb081c1a982da85e70bd4179850089230134246cd3103a5122e68483da851b07bc17b842a850b0a14279828c858b012416244898a6a36a21cfc05b073d121e02b85dc80f3058403c44858a761aa2230c5351a19116e29a8cee884b02246b1404d808a0132027c045009d105629b849a882714dc24b44118a6e1262207c5370929103629b849287bf14e420943dd8a72103a0d6c0490359075602d81d482570164095406b80ae01aa0d8c049036106d602481b4835f01240d740f7808e03da078c04701e103ce02380f281eb011c07a40ef808e))))) (q (q (q (ReplayFast.packedGroup 6 0x674426467d92960ad4488466d8cda132a2f7c19d109207343f041db8082076c2f7867c9163102c08e48a387fe10fa431cb0d0b2919f60ed8497095619f426544978082125a3e9c867110e0fcc43a469182e6046a33ec1db008219b46d84395872a242a2d5c2b7057a1f4a218c4d10789076e56e81da84530e8421841db855612ac28281db03fa08a420d80e70aa6000c15c815484530aac25581db03fa09041198041045219ac282830f004606e4264800510c601041878023037219ac17f86910cfa09842058765083a316c5fa8c89191608642d5467d8cfa240c45189648cfb19f434288de8d23263434845ab81520b120edc041055612ac28281db012e02542d5819a879b0ad46708a930545076e03680410cd6017c47e841b01ce076c0be83ff008201b40fc8229095622c20edc0e7192a0f340ed897d013123f60fc8041045201b415584ab0a0a0c3c011819b044e000c43188b18762132a451c2cd16f222c415e88a2916322cc25988b0914723fc25988fc8cfb1b4c5bc866f056a0adc64c88a5151e228a1cac1c703822f9a114c2ab095608a426181fc845312ac28282290192066c04a83950b57008c2d580030cf925964c58964931b2e044c9899092fb047414c80fd81fa04524a0c10d00a11a4634885291277268450189cb164e2852348c6710cf2186417b893b0d2225f466e89ba927727d44c6842a91370ad415b889a919f25fc4674903920625044a583f312c9240e48183f707ea24ea5c0c9a113960fcc50a499387ee0fd44c9429f856a0a7a485cc4903862faa179c25b05e5239e488892112522c9c48548df91be233c4608b2711cd2dfe1b4869496f7106427249b38352333a4c5c95d12962c9c4a0486b9366262c1d0886a96ef14344134ac38a4a1b4c56149798a16279a435c30107e63212431c4190aa52186205811487e30fc41fb83eb10c50fc643583f110c124ce499897907e2269a5b7c30514d5097612e83c885a308841684b69880a37e25b3c695144505de1c2821502ed2c0e29b8b028c9714243254b6584a214541d34b61894e127c449468b876e18fe287868a8937126c31f42578a260ee412b8ce094ff068c53f47b3833e1eca5adc41b16b52d7e08f815484df09bc3234b5b9a0a13c45a9498d874226325a9c0e7080605f25a7c5390a6e27e2207c1e5088a103a5a1c1a908c92cfe1e4895f0ccd2cee6758272931314e44c4437d86b60df259bc19d100122262508888966302541d84b2d87e633a46664b2786020e841f98b2399d21a4258fc2370d092c761808ccc963313442ca49b98a1e249a428c4a90942214248fc441123d21ce25484a110e526a64dc89bb1352244a1ebcca707ad2c561808a8a962714e429b89f09623134430a4ae98a6e2ba24ebc23507ae21fe250887e87af0edc1eb4885894212a444249a9894226da4d1c5390a6e26c24c8c9bb07f225f24bfc8e707e623024a1c2510a1e09c2481c903128521be407819d10dd25d611b82d8927327cc1db89b892070fe449c48c7918e0fdc45d476592ea1d9448189a892eb25d44bf899092eb268c4dc83f112e926464c883e913ad26a64d483ed12f52c36284850f0a1623c2584cc810852310a4ffc5390a6e27fa583c5390a6e256a46ec5390a6e2372581c68119b6327a44ac4a1095222522dcc5b919212bfe25084a911252bee20d80e70802056257cc0e702b521fe254887e95eb14341f8859495e312ac272468394460adc3414aed87de0b32574c5350a722802545c53915152b861f38cf295bb0bc40324adb894a07ba56bc3ef07f22612569c2b703651ed60d1819f0f692b3e05984ca9597068c0cf87bc958f128449347b383461eca561c50b0a1a279a55fcca10a452aee0218310956706744184aaf880205f2554c1790cc12a8611b8cac94ef143c2508a768b3712b42cd4a9f99f6149217ec4ab05f92a6e66985ae8c0f127c3038666952f0c142fd86518ca2191a3d5c1a3033e1eaa548c3f3060a0f12547c4b30a220f6a545c3b70c291a2e128868a950f0c1c2e04389871236da17ec2fd00c922d60bc88b490a712844294a83833a204231dc63b079529fe0cf87be925f0fa41da892e88c711242598462945328a44da48919122179a53dc3b514f324bc326497f87d60fdc4bf4a778a6e249a539c4a10a6e214a206c1e504da1032537c3eb07ea2752206c44909661032535c4450a6e098a444c4a509522222321c0d90c850bf617e82f102cd299e0b3847f061d298e06e86428ee70fbc3b94a5f82f20bd252dc4450ec70c1c34e46438c861d8a48ec1c105b122d615b891c87130e2445a4a578a6a294e28484a5124d293e1c48e2a9497137c1e445c58b8a0f2a30ec3b50c39291e1838cca94870c1c2528614947f14dc25081ec8eff0fac3bf4a3b87de274251bc51309111d2e286874a8e5f007c010872f033524d60498095126928ce113816d059d16e611a85b8945f02e40294a2987de2692511c515056e0f52312c53b0c4921a629b84490a2221a24b9c2b50da63364249495f8576191a26dc6810b7a336c26d49358e4a066a499c3eb07ee261225bc251096e19323b1c5230ce233fc30c8762925f18e41e3491f85fe059a48eccdf0c99244e29a88528d1b07b40f1867104961a34292490387de0fe44b948e1855a2de245ac39509951b96372811a848b) (q (ReplayFast.packedGroup 6 0x96e011802104b5225625684e49127080c442c0b31aad220e06e873090ff2b7c2648acc8363061c0e181b090e726fc0cf881690d71e6c0cf87428f6b1ed4559888290cf219c282850310d60fd4412819f13bd21ae2a483e510ce1414281886f10d6219c1e1819f094a29ac411486f9a6e2072435c9df07ee37e44c046538ae6194a434c1430d41219e28285071016067c4d242018a96151c1a186ad0cd60802431c5050a0e26d4430c19f101d217e194832b1771216619a8a4c8f33110c131449b8a0a140c28387a10f321e3c24d877890a3127c53547a38a0a140c283898f0f4625da24ac5050a0e1252427c09902de1d2239ec0dd0e790ebe2a483af087d1f4e28c8b428acf141c15585668b83170467e456b835215aa063c5450a8207f406347c38a1a33523dec3ff02b102c601c80b08f5321540cf87a889370edc22283070d3a0d6c24d45fb8bf60fdc55f475b99960ed466b47498a9615240aa455d8a3206a42ae467f87160c7a26dc53709b5198633f866082830504577814314d905060a0813d14e11c6e29386a98032014a34bc19f033a213a2eac22d0ba911de23b83d1079e168a198c3311bd91a2e287850d117111de23b841707fe047421c811502fa0a440b980d289db105c45142a184aa0a82179c02300420bca23bc41707fe10ae687843e877702b427642259612320a0c8c191044a06da13ac2f108ed07761c2842a80ab12b402a40f184ea03c402381dc84e735fc0ec83bb04e516ce1da83eb0b660f1a078c27104ea05a4078426784ce1a5a336c2a716ad199e2528a1a85bf064c0dd412b8056030409e80a502560b7c0274655866214ca2cbc02b0b2d179e6f986390bcd190e33f88b68b47106c2d1462f8246072a2f7c0dd0c99171e20d80e7155d16d612982a08af312943a5456b84aa09c22b4ca2316fe333a2aec255055e09c2035c03100d5153e20d8b528a03127c33344f582ea153a243c09f090d11a628f82950ca91196023856a88b30c9c017804e88a303746f9430f80860c3a1e4c3ff0d8109160bc842c80db01b412243bf81f60a2a058c0b11b610b7e6a4857883ff0edc1e441f782ea0b3a030c3bf17c100060008061055607dc20d8af883ef0184155800105be12ac0308001055611640fb81fe87f336dc00142df8956080c1028167048211440cd423f8d5225e20ffc203040a09040cd41cd81ce0ffc21c805101aa05f2030c47300c207fc57f81cd118107fe0ff889505a6245456141ff80c207fc1fc868908d107fe1fc8464839b0b7c0ff853512de25b4480895d039a12cc1ad823e897f34ac070446994e6215a232ca7310b906561298194888307a416c42d38a7214ec49141ff8a6a07fc0ce87e083ff07fc15a897504a60b4a212c1e909250fe6254891285fb072424942df90b2217c3de888f11260ad4288844909660f5434a8699071e0d4c48e846485a71f8442482b50c5d087615a897483ef12ac0fb41db80e6132a0cac2b50541031e09480c70005023e042808f049901ce04b8072830308740ca4087810e2cc2049c0931a7901ce045824c80c30004255807308320182039c00100e612ac20d80618a0a0aa42a984f502ce055c0ad8061118e03343a4804300060bc4012407389560004154823d08e6060417182ad15d2076c4c682fd05be01ca0edc2d307f222143ad8a111252076c44343f995d22de403941818eca060217ec88512261f4c508892903b724e450789f3039a094c0ed42df87ea21cc48941818002060425582a9047a0b4e57488950eb224ea0c0c291030107de00b802314cd06062558001055208f4239818105a60b7c3ad811f10e6190c0284181830207da16fc2d30da61d6c33889d710e50b4e29a807311ce0af446f4273817e03c211ec2470409076e1ad88688003076c154866b09561414000841b0aa613d40b3804105fa000c11e841b05520b7c09480c704e6231c671423d836a10946d8407395fe08f4473848909a614442808a1e8003076c15484ab08e6000420c814f029a01cc020830f004609cc25584970cda15a2039c4ab08e619ac0b3845104e601cc4584273848e07f4172822f844e066a039c66b00ce060c03982df045e132c05a83b1012e09ca117c4bf045e09ce04a829105a501ce22082e5099211a40398860847b220447e887483ef221c0ce8836830322143ad4073852208cc16a80ed021201cc4c68181047a2bfc46787d30a2a094413985ef03ee179211ec98d161a1b4c3e1866f04a22cea0c0c181110a21bc489897f057a24a2039c23d185e2fa46238c3b182a070c039423d95d208f41fc8aff0bde21ac43a8b1510cd0fe6574886310e621fc3458850847b221443185ef110d06060c088cf057a239a0c0c7c307ea0fe415e8904800312ac23982a905aa19ac02f813b0a0a154c27a806902ce171c00182df025202446da890302aa020c0af8001084e06042da856f0486031c0f3806d03fa08f42ac86110e35031e2ae80c69207171c0018cc91a7523fe24781d48003043c3b28000918f008c00f8be11a76025471580028f87231c1fc87c291fb2c9c43348c191fa225a45dc28702120a3a25fc22f097d16fe28a85be8cdb02cc33648b7856a0b6a0edc1db08e60c720edc1db0956113c0b347c3916e22ec1fa88c083b711cc0ed47c18fa21f8c15787f68b5716ac3e087c291fb) (ReplayFast.packedGroup 6 0x5840258aa70426016c02284c909862ac455c83850c6e36446ce8dad03aa11642478aab00fe2ab2025c0a509d6138c123850300ca0a6400f8109051e09840168505009601e204ec4eb09c6091c28180650532007c084828f021e098401481f9005a14145648a9d163601e4052804b88de15f402783230751007e123850300ca0a64130802903f2012c0078507019e038c08a80cb0276052400f8af715922dc458d8165085213245b6401f8052012c281824700ca07e414c80cf01c60454283800f0196052413081e70312007c5928ac1013a2bba00fc0290096140c123806503f20a6406780e3022a141c00780cb029204ec130801f15aa2c045d58165085213245d3401f831200a40258503048e019408a8507001e032c0a4829904c2079c00f8ae3161e027604e81d2803f0624014804b022a141c00780cb0292079c0778abd073e173411c801e81df058c014804b0a06091c03281150a0e003c065814902760a64130854901de19a42d88d7f01ea132403b40ef82c60624123850300ca0a6413081e7084e10a443180f50b3a36741cf84c91615038e130810304f62a5454e8aa71532029410982c4819f091c28180650532098401481f90096152406c811501fa09ec00d80cf109e247421f40cf96662dc45aa80a504220b12066c05b114502762ce8d9d073d019659080a5005207e45b18189008a13242618b95173e0e1403285771c3211641918495171d019610a805b03ce170c1ac81d502ba123c00d8b9b07262e42021c4c9165d00a60168247013a01941ce80a9009e15dc6b8802914fa140c14c804304c22994066810914e201e453440cd808629942a48a8910ce01de21f88628087140c14c82610a92043c0818a8914d210fc0718a70805301941bc836f00ee091c04e81e7005204ec03280a9005a013c1bc85771ae20e7400785490a06141c14c8261019a033c075810f0206010c21f8b2917762b64071c86302c203d2067c06506de0de45558add155903360a1890315ba2ca203bcb8f15ba2e42032c09d001e141c0f380cf01c603ac00c8043019a1324032807681c704ec01480cc819f033c2648ab0819f02740f384c9150a00a40a18b2e813b141428183230992130c241845d01c62a145eb809d08e22d4204ec09d019d038e28185050646120c26180a901c60c9c19185050a0e0dbc18681351769038e22e8a8d08e229d4067c1c30d5634bc339407780ee2ee2066c4c91509032e01f80ea80ff0104282850700fd02f61c0816f003501fe178831480ef0dcc5e1401b8a96092425685a50af6017c101400f8a0a141c09c86ad048e140c007829904c201dc07180cd0196005412480bd00fe006c5828ad903a611bc2be84c910be386205ec0a5013a355c538401b848e140c007829904c201dc08780cd01961ab405e854900fe0ca470c85770b0235c411c801b1bf2218c0798ac1003f08cc261887f15d60e142af401b803e006a03fc2470a06003c14c826100ee043c06680cb0d5a2c3c03f8ae3091a386200fc5490652132421f819f0f45006e016801b09921524283843f10be0b243fc83f50ffd006e587849115c5003e356800f014a2c82007c07701961ab4282800f003616941c0804b004200542818507023603bc5ca833f06262e3c06783270721003e03b80cb019a2bf4356801f0482003c0ba8b9a81af331c5c840cf88b213245ca400f95a2138c2758289171606dc5a281c3030e003a03bc4c9019e13ac27480f901ae140c0b780770a92141c21d840b0482007c06784eb09d203e406b816d09c6091c28186ad0096044c14c828f08f606e2067c07712321ab4282801f0a06141c12081b101f6042406781b716421d2457e8a2515462d1409e81c30e7e1cdc39c87410e620ed428d859508a618fa0d8c4eb09d2035c12380bd0a0a1ab403b801b0b4a03bc08c8021002a141c491833f062606c21c8c5810472359c20541b18a0a140c2618483125206c42bb86ab08b211c45a541b18a061414241845d03620e442388b4d06d62d2a164c5050a0626640cf8806836335446b881c30aea06c4339856304c22ec41648b74925311745758ad908b211c42bb8ac51aa2070c339492380ee006c2d280ef072e2f4a1d4c4710905046605480a5165d03be281850707520eac205407792321ab402580bd048e00b43a6826101f60464571807701de11bc2be807f009e02a42648bd080ff1ab401080150a0a141c191831309922eec1938bd080ef098403f807702d20b145d5827716a91d36281874c92330f94356804b003609241208919123a026407c8114923b140c28383a907561d9248cc3e510e7152421f88728ac302a42b0490b9546213e43188668d5b0054356884e90e7242c431c5050a0621cc43183eb1412067c41b48738a0a140c28383e707de21ca485c50510ce2ac454a886f885221ba427c84f09922952427c2491216213a48ac50305322912485c0e3004200542828507062a355c5268379144d213e2828249002a008400d85070482297418a8a4d06d60de45288a270726213c6ab490594ca2ac41b78aac92070dbc0a18b2a9203184410148fd861a2a0224ac0410929239e28285070619235e48c88d7055e255246fc7ab0fdd233e14a8284918300f402948b989422c0a458c41916d11b0606e8cbe87f70fec36046618cc21d12451c21308c9))) (q (ReplayFast.packedGroup 6 0x5a632b816917f20de4612439187d60fd440e438f852a147c32f438180c61c521bdc16f07262f840108e2a86a32d8444584a314350d2615587610a761e3c3c287a109421a0466d864e835b06b416d43418c72191218dc31b0c5215720dbc209015606da19fc299022d0ce60e2815c86430fdc40440eb80420064075431b855e0a8218ac17909790c4e18280d685f7251c259894885df1f7424f87de85d71d7c06e890e8427085c1098c44803f04f445b401b8036007a164c34f09950b161b8837706f6303a054c4f309d613e427f80a881a3034403c40e9857a116a072c9fb033e20b2012c0e501d2009214ec4a5150d04ae0af812a80db0aa4036428b8a6a2d9202ac24700a90a2620283ae847f148411f423d895a08f205ac0b50b0d073620c81cc847f142411f423d854e08f209fc2ef05f204fa13dc22b037909de18383f50b8105260f78a8b05ba05241ee426f84de323a12ec4ad0acd08e61b48270842b14642b542118886198a101c1790cc1034e069855702f9080620c82a90bd613ba0fbc3ff0b45075e06c8b5e83a7141c2e940e3854e038a0dbc05b1ba106c61a284de835b33b41384199871e1f4a0c9c61904ba387a0bbc2b5036505c60b0817e82db127c5b741698cae30820b2c2fb06310576307815d060220020aec3070c1d05261b583710519030606085968283055c01f81548273078c26a845682630c1c59f41198ad6194c3e94105894a128450e4101807e126207ec2fb063903ee44d88aa81f3127c20740f78556055207ac417087d03ce2a882e281df13c427f828881c7091c17040d781ba19dc1e540cf8a720f5a065c0ab019503360c981b8801302e400440cb841e3642061c0b90e3500b6177802c817702ec1118db2809f029402740bd842a23fa054c1990335027619c867e80ff029c699407982e203fa004c33d0d5232ba003c007001203da03bc20903d208ea032c1ad1a5e3492025c023063100c62dd85b4805b0cd418d4029928a0ad4486401f91da25ac157892c8037006c45782bd11f5006e15b82b51141003e00f800f146a003c00d811100ca2cca00dcb21001f007c00785030a0e0924123801b04c20a6448a80290076040402980eb021a2b44191813b0e9a05842648b95015a10a41dd85b704720e941c180d68053132412385030036098414c8aa303ce00a453e801f122a15245ca802d15a2041c3a6843f121500b62438589045a050c01885030532141c0b085550776109c3a6840b069200b2014c2470a06006c13082991546007c48a8549049219ac01c8b69109e15b43a6401b803e091c0f38029099201dc03f891514aa28b405681610096044c51582770b0602fc03c8a49144e16740fc8d9d147a0624066839f070228c400d816f14b9012e123801f00fe01dc51684c914aa24540258029001e138c275854b04920904256810f051211c448081b9013a008c1c08320813b0584056850700be07e40658149147a28c402d80c308ca0854530855914b901fe025810d0052012c2a584ad00fe064410183410cd501fe025811100ee13241f2800f0a92141427184eb0a96092414482ad0ada00e40ad813106a201fc0ba801b072624140a0849b0c9621aa03fc5490a06141c21d840a80ef012c00f810700fd012e2648549087e01dc025809d0202242c5cc409d8a9210fc03b804b0052003c27184eb0a0e09041238117007603ac04e81f9029202a4144874d172a2d8c57e8b8b08520a7444f40a983ee2e6a04ec54b049212b46b689008097012c08d4077803e1524282807714b2132421f8a5510c621ba03bc4c9021601dc4398ab480ef042c281824700520a6413b827b03ce019457180771756011c0b080bf00f207e42ce8b711b3a016c0c4821303aa0e7c01981d7161e0bac04e8bd1015a033405e8bda813b13145278bdf091e2f1a032c10b099221ca014c01f03ce00a451c8b450216041454c8ac50b0629d41a1866a8053007c0148065009601fe0848a448097007c52c804b148a040c4278a2a80cb00a40808105154600a4083804b020a213c5cc404b8a9210fc21c83ab02e6006a014c029003e1524281850703ce012c0328a2d144e160c515810f14b2132421f8a5506f221643b240658052012c08581110992079c03b80650a9210fc4278a6508660de4555407795122b8c2c18ab480cb2a14558858315bd012e00f84e309d6092412381e70516245453e8ad10b062a8c01d8053067a0cdc5ca802d86f22e3a014c02d03f2007c27184eb048e0a2c0148914805b00b40fc84c30096132400f80290a9228b451e8a5500ca016c0568385021e17d403b8a5880cb28b451e8a551456058402d80ad070a010e05f8464805b130c0fc801f14c200a601c8200803f003c2818247005207e4032829904c2007c13b8279005a029426484c300860b14025c21104322dd2021c0a5008a2cf4562804316a22d7402d816108de05da021c507158a01e40e98a9915e60524065402d80ca091c2818299003e09dc130802903f22c6c58b8211058a02a4021401f80ca140c123801f021200b4560810f152a02fc5928169013a0a6413084c909862cbc08c8b39070a0332016c09d00b6019400f8109005200b40228233014a012c56a81630426130c43f8aeb070a36446d6804f08b20c8c24a8ad88097029404e818900ca007c087802903ce) (q (ReplayFast.packedGroup 6 0x12be25786710a46133458844af8c3212ba23fc0970bd1059e23f816689570aa46a6416788e612ac6888166889f107463e433f821a0cfa0b3c167089e0c7226bc0dd0d19134e2a88204895f135c0f644a78c220e5224dc5090a6a222449344998a1214d44938491894a12a43db448b86021d6a232c4a10ccd103643a887907ce221a1d2c30707490fd61c88837104a0f9c40b43d5811a12421d4c4a7091106fe04b81be86cf1a44372433f8162056a07dc0fb11ad08e628a83d504721a5207dc0fb057a226c47b43098a6a122a175c0950dc90afe44981fc811b0c0c18089be8107057c0b080831a42023213bc1510a9a059a114c1c1013505b600c831c80fb24cc4f489c707d2267a028c0971b710006000816d116601443ab88f50da619c467f88f30cf60d4c452801f832a007c6f9405182da000403e88f50a42235406a88cd07d616cc2d780d90ce2186458e8051117d01f60b6800111aa01f445f88e50742119203ec00102da239403e88cd0ace23ac46e857880fb00040b688e500fa11fc475416d82da14dc250892708e62c320b6c001045209dc250853702da1264493850d09a6167436088c282db128429b816d0a420afc028416d894214dc49387590ad61434345816d118509de11483ff0942105c29b868d01b209dc0ac42bf81b21a3213bc2ff06cd08a600084a10a6e078c6ff85250eb22c3423d8c8c800329dc000850f0a4a19c433d83530cde33ac47985a510ba06743f941398a4a19c46ff864102710006287833f0a4a19bc675867119fe000453b8251045209dc15f85ef08e620544e189b313910afe53b8001045209dc28785250ce218643bb847f0ee22c743c142778a1e14943388cff0c9a19046ff82770bde16da13bc2770f2e1ddc1e184a5027108a6114850f0a4a19c467f864d01b216ea114c33f14ee143c292867119fe193433d835300020afc11485ef136e339415782ea858319ac1024229845229dc000850f0a4a19c415f853d093612bc30c87930eee0fd41608782857f126c257850f067e14943388cff14ee193406c80010612094428785250cde33ac15f83a908e620d450689b314250ea628785250cf20bdc0bc8ad708590afe28785250cf20bdc3c187930ee20fbc66e42298936000453b833f075226e428785250ce233fc33c82f7057e17bc4db847f04510afe20682bf0eed0ea619f8a770a1e14943388cff0c9a036424d84af0612000433c82f71bfe0ea43c689b913e208a60bc822886131004184816709f6054a114cad70452121a24dca7700020cfc2e6850f0a4a19e417b84a50f2e281c24d89dc8b9b143c2928dff07521e342878525137237fc1d4867905ee2744589849b87de091219fc49b000229dc3b5850f0a4209442f180d901ba0cfc4a4449b94ee143c292867905ee258c24d895107de11fc66e893e893729dc4b484a50a1e2c1c49342c1876a173466542bf8a1e149433886190c0a126c180847f090d000600085210a8900060008a770a1e14943378c991bfe0afc1d4891314010afe252810515a627720eec3eb0539000653b852112a2077400088b101aa25a44a489330a1e0a720eeca7712c61bcc378813b12e2143c1f785230cf20bdc3378c9903660d8454d842d05820afc0ee83a31a81173648f863e800322c400045c193820fac4f045bb8a420cfa215c66b0866081219fc299067d0d6e1ad837e867f105c1ff842b02b1014620c8405067e05ac0aa8051087210fc0b9860d002a03fa2d8ca3f0ce116962dd85a5033a16c22ddc7bb07ae1f7a2dbc9bd033e20522d2c50f153e07044a1454588fe000224cc5370eb109de2d2879680fb0fd413b400780fa001a1cfc419093109fe02c839e81a309fc06842738a8a150c01c803b02b5031606282728233146408c4131808a35a207cc4a5026101ee29b80f8800f01ec00345b1855e215a206c40d07ea1dca2d2c29d0eed115e25681d286cf078c4938367099e1434287845711a516763a783eb0ea1155e29a85568b2f1284503459594de28a22c4c0dd0c751606340857b99321d122bac2b71011126e26b849a8adb17646758cce89af135c1e2456b917a0fdc464442b885604722abc53710950e461c885568acf0c2457d440d8efe1dd2077c4a106b61032066c0ef0199046e08b811b007628ba2b1c73d101d157e09188b887fb0ff4143455790160fbc4074093801e024a0b2c38b02c90efe64e843e84b309641df42918522101410044f98a6a342a279cb3710c913be25282068403188c10085da8947129425144e9992a05f226fc41b02b50c4618884df06de0dac60344df98e20de46044311981631e41b98c728083106c0be8159077a0c44020815a875f0bfc051425b85e60c420fbc1a30f59073612d816481ab106c0e681f701ce0ffc051843f0872010406a83ae89ab143449344a38942265a03ac6e1159e01d224dcb190c2909de1838277099e1344328869c853b0a7467e4499880e10fa248c97b060e2662246c76312be291a243c537131111be29c8ca888cb0fbc3e1445997ea070c62d445381ba2242220c1c11471103e1da81e087bb17246d843d7855e110464943af82aa183402843ab855607f21d4c53903c509de2528276874b12943cc42278a3a04da054c2270151028e20d81588143028460580af1809028605080a318d50e7e02b805d17f9) (ReplayFast.packedGroup 6 0x29402780450afa0834109822d18920e0404f80eb02de30042148c2903f2314409e80c1092e3132006c03518ae0624625830f18aa00fc0908039003a0034109838102e6045a00ec30f18aa0bc4627801d18a20cdc32d401d98a600fc6098655067a149c626801d07861bda01cc0ad015602c2006cc55006a315c1cd81891896058c1878c5305e2313c02e803f182604846fe83590ade16b404f8c0100be00e405e813b027a01bc61481e702de0264111800d189102f60b182f1189e01741ac85ad02e20eec058cc49098a314204fc163007e304c0a1827502e216aa022c045017900d604f8c0104ea00d42dd409f806a31341878c5502422d145a380b106460de4628838d092e027c05a40b18312312c10d816305e2313c02e803f182602c45f380450056029405ecd1b009d02c601a8c4d066e315204fc2ab095a10841d840358312312c10d8163061e314c1788c4f00ba00fc60982ff078607ac5f3803506e6300404f836b096a3144051833d0ded027e191866a806b0bc4627805d061e314c0c48c4b02c6086c0f58be7006a02b404f8c5109c2300201ac2f1189e01740b1821b03d62f9c01f8c131b2218dc2c6835f1b3a16b41b98c01007212d4058813b03ce05c401a8c490016182c05e8c4483d7011419480a51a360dba0c4c30f007e04741d58c4d18aa0bc4627818918ae13d42d741898756313462a817502420ccc1c6860305e2313c0c4826b00be16ba0c4c2f1189e3114247803f182604845a28b4718920d3c0c481eb18020be41d843ab86620cca1c5c5f918910cce1878c53007e304c628842906660eac5f3433398a20bc4627865b069609d4199437998a60c8c192853318990c3e1878c54866719ac600430f85e2313c0908333189a0de41cb8435156d0be625a85c901610bc61b28c5484eb0c3c6284171815620aa075c03f182605cc0b78c1b187230a409e8170807f00fc1788c4d07a20e2c1ee831905e209d401f85b305f2174407543dd875a16ca1e8c5a518a10de61b58c5086df00bc02742f185e20cc462842f185e23004187c36f0b350bc6090803f0ab509d61bc85b718a209d462683d104ea313401f81210b0e0c3c1788c0086f310142d942758b4a00fe5a38b450b6609d46008121007e0f7213ac379189a1734628827518a917361bc85bb866231322dbc5b3086a315219bc3370a650de61bc837318a2345c62745a5824216922b6c2510ada19322d9c41d18a916962ad85a48b5f0dcc60045ab898a3122178c36f05e2313a090c12118a909d61b78275189d16961bc8c008b3b0c8c231459b998e313a2bcc19f0fb502461f486868107020c04844b7876e037425b4575882e1ef22afc9310abe28822b0c53b040e0d1c6568493046607241c4455f8abe25b415a856109260d1c2bc45618ac208cc0e481e9111e0e242ba45618abe25b415a82d906a614ec2b045798abe25b434c817713c915d63ce855f12da14ec00f85618aea081a2afc5750abe15844778a210a2a0ab4244455f8cda157a2bac4a1143d158621d855f911e067442245598aea1f121d5c02b0ac10e2625683aa818f2b2c41f819d1115001600c802307f20e246638003000a08bc06343898a8217f4572838900050fe6029808b0ae20fe229ec4030ff110962128a9e8a4705dc26c42718a2a09c45bf845a8a17190c0bb42638c3233fc13181ec89b32614291898109b2260c243847d130e142c5634523833e1fea26cc7fb08e6067c4c0401f86a60d141a3801e89af1fd43f082b51099134610581c10d1d133e3d588df033a216a0d8ca8310e104e609c81b10eb113361658002839b073418c449981ce1ef2231c46b0c1111562d587c083b719fc18f860903b510be29c842e84cf144c547826708c50a161f383f30ff5033628f8503019a0a12163c535097909be15482c705c50846181826f042110c61da83e9152d0fde29a828c875f0fcc288875a87230e8459641d188320742057c0af014e2fba190c19f0721075e6f981d70b690c2e12b813d0cc108a6114830b09aa0c82114c22902ce2d3a190c30b122608a40b389e08617059c082850909420c8411481670a4a1e5c185892a864308a4036816712d10c2e338867b19fe23cc1a9801e85230c2c0ac426381ba11545254229894a067c574892709a2143441187d70e72157c40d400180da000209cc139099e133413141d38d1a133426c85e281df14d42c040c58a6e03ba023c04701890106155804083630f941d7406d80da08a40b381b10aae20e4082853c8363059c0cf8b4f14160414291406d836203540d88291045212640e988191096296c32382bb00da0c8421841d3833e0a420d8c29104522ba40d884a516ee249a0d8c49903a60a44114819f0e8603e640c884b01ba296c07c81b10c910a46114849902ce210426b80d5093208a40b3884109ae04145a789c113720fdc47682911335135e0b381050f36074c5a784d7138114f63a588268a471d2c4f042298a4612620e9c2a7095a091c02a823d03a617b425a8229025110ee15382471a9901b620c8623095a0eb4336843b00da15642cd452391c219b2218c30708620a7224dc53d1081126624d81670932148a24dc19f093615ae0b3853d833a223224dc1670935148e3df81a31081143e687810b02b112be09086a487ef0fdc18084ae89f714e429b8a3b1625)))) (q (q (ReplayFast.packedGroup 6 0xc1c1bf8265062d098e02c805d00ae0f7c316826504da0dfc2c983070e01033e02c870f019e1bfa10ac71100b2017438c87030b22336c10a868084af1284389422f8942136a001c14d0005088e20c82230007000c2e5419b926a1cbc5f0400389ce231c12b822f03363404001425789ce017402d8b6b06f62dca111c0d50446016402e86c50d7e16642f982dd0b221b22116c6bd0a2a0f32113c6d70d9a1bac58f86ae8447068c0ce81670d6d0246048812b0437101c00a42138b22189c2d0409184460244095c7170a72016402e83df19b6084c34040918122005420186fd08121be40958704812300542048403044e18c41a38599044e18ac1ba861b0db61b7436c83b71522024410d86e2844f016402e859119221bea111c70d0e0e0ee402c805d07b218c41a385990179086e23a859e842b1284394421389421c9a108c0a704163314268420d95462a942a9403d82b200f427441f783221ba40fe41d3833a067c3da87a90bce21c2051c19f0145005614b801481cf026c13983f8818303cc01c401588fa074c1138cf5002a07dc10680c101cd0836420820d103d039e23e81d319ea039c03c4015802a12040e9803f033e084c41382111071084e0cf81d3034606d43d882670f7500fe0cf803e841b099c41e41f791a623b413388ea83d70a9c44a41e5855232c20dfc31d063e008c0df41d388fa089c0e981a3033a20ea0e9c22703a606d43dc41d3833e0054113844f13b628141f6848101d500d64f388f1138a26741da83e914f1005667a81d306ce005467a803483a710e421e84c90c2504e63cf80dd138903ce13d86e905c1039e1138cf50352003413d86e905cd00d60798613095e00d203ec0dd0ea9019e033807d01aa08a203ec07d07d6268c07384a509a9039e03e83eb1346059c4de84a109a901f629080e702ce019c09c89dd00fa27ac4d386d30ce222c41318782827329cc2e089ab093e21441e181d281cf14e429b81ea80cf019c07381670b29039e190806780ce039c1144067845213ec0b380671112135409c881f0147067443b406782ce0f9405182ff09f60aac26f806703ee079426a813904ca27741ad89ce83ef07dc1f78201894a165a0fbc4a1094a27720f5c9d107d626c20c6cdf3017906260e18bee82e3094415b8685038209c20b7c5b5027a37ca0b5c29300d1058e656820704660d1c17e81fc82af055c408802b08f212044098211007d055e28f8ce702ae20c4204803f113211e430b88330c4202420abc47d07ca11e4204803f02ae058c40c8847060a145c3ad416388fa21040abc409007e11e40ab8409007e04ac204803f08f208444094157907620440ae83ae828714e425b414186821932095c3010721046e28685fa822f0d2c21540f78222143a071c4a106f9020620c8477093100562038469087e10e41b3834f031a046c00a874680830a5c2038200807f202426c80e3022e00fc073804108ea200c28b87fd16b61f9420d87d5056a122412b84a9023e03dc3d64041822e00fc20180e301ce2d6c3f287d509b203ac02088090f5a144c15a83a8807f00fc3ff84d9090e1fe41da82850282290c075403f90121f54071811708d20e7c20387c5057a050c01f82ab0f5a068c095403f873e177420384690832055c01f866b16f60d9c6c6808082871f143ea8117023e05ac242811b068e0a5c34c87450fc9038e0a1811702c61f1428f87ff01c61f9439a848702de0c541f28ce682df045c0b7847d01d505be24f880482c71cd40a187ff1012038c10187e48287038c3f2811708d215643e28809028619342ec8c9908b5050e08b84690f8a038c3f2855910121cd43fe830b09b1038e08b80e3080e136440487ff0e6a050c3fc80dd01c60f9408b84870c3a1784156829705c60a9c23e84908287038c08b83c10a79038e08b829708fa03ac4048cf50f8a14542528489055a038c0fb414188fa045a095c16701d5045e403848702ce03ac529880881d7241c08b80eb117a0504095893c828320040a0899b056a067443284a30ac103ae4cd82bd01d624f40a185e511e6124c0e4805509e5050e4cd8143022d03ae0b1899b02821a4c34c88f306a6324c19683d701d5058e3a2899a8283266c3b78141127a007c34c8523133505060a0811682870af423c8995042a20020a0c4f30256091c11e8055100219ac0c88297072904ae149880108f206744328121848e08f402a866b094d045e4cc82291332045c036893c822f266c4cc85090a4a19ec1a9867111e60ad44b9832d084a03ae0e4823307122192060c1a901c609ec00640bd82ce15e449240bb85e62aea058c19103f9027e00f8206813304d418840798d2e1e9c0d187ca80df29fc24d404f8d421ed40bc84ce808b28ac4278a588087144c1da83e70a6a12f430e83f703de0c242448163015a0b0c1c2821b00860f8a01fc1570282161201cc1a9001900d62408053002a00ec03c8116805721844da847d1351007619a8d10801b30e41788c4f18aa00341c18c51003a1954626401d98aa0bc4627800d070631441c38c570b3a00fc609801d17ce00ac02785770b8604841b9835706aa3004095805f185205bc1c080bb0716311200ec2f1189e00341c18c51070e315c19e8462801b00d462b859d006a315c0c48c4b02c60c3c6298c5505e2313c02e803f182604840068be70056) (q (ReplayFast.packedGroup 6 0xfc022881f104a202c4118827060a142430340738a060194282850700e6207c412880b047e0a72039c00f0a8e152c022861103fa141405140658a920f9421b80a480bf01f44644045808a071c2204045801e29040e18b40806f003c520832916f9003e26180450a0a140c241806500be011401f85050a06141c264800f08e204d40398a6114aa28e45288387018e012410c818707e201bc52c8a450a120424087832f145a28d451582ed006e02fc0568161028901ce28280450a0602dc0298019063201cc03680c680cb1324022805f007e1414281800f00ca2224063822900de04ec29a804d15ea028a02fc05f03ce011401f85490a0a152c2818507099201d4219866b15022a141ea832504520cfc544407583ce017c2648065144e29540228135092a29441b58a4c80cb011401f85050a0e0194542832711f9019602285050a06130c241850700ca11c424a8b511772070c0ae4065808a00fc193832b0166011428185070a8e12545dd8db100ea102c00c85310cc9017e28281e700be075a031c229018d017e0fa891300dd0116022806300be19d4032808e808b0114007806580da075a022c5490126011410f8065080a0efa032c5030466141400780a5099e031c118806f15d21d6415a82ef033e069a022c00f00ca140c19182330a0a069412680b70512011415680a5099e08c4063404584c2138c27582871176011414740658646152427184eb0442003c0d28261050e22ec1fe828f16d20116081804500ca029628285030a0e0fd4431819f0b2a277a032cb3316aa2eac052821700c9075e2828503018d069e2828855033a1f720d2c0930a060a6428284cf00f20b4403782b7171501960c381c300c9007e00f84ee81831174060419b857a09540d4827081d70ad40eb403f82ce00fc075419788fa26920c7cb4f03d9062e226844b034a0042038c0710395060e221869a830332ac50d41778abe110c2464175915210b20a6c4a111d5052e23184ca827304e42af80070ce228fc4f14139827211f44ed4139833e208201ac1390069051e0a389471292253417d851109420c220a3c473128a067c3f34043800e19c40f6891305a5000e00180428197000c0654131800604c2078c00301e1011e0018046828b000c48441338006069a095c0030c6d0046001801081d3000c0ec40cf8006347205ac0030bad02460fc861280bb100c00a405b8bde0374497403991b627dc01c882880b320bc0b3819f13f9015e50288310352238a001c0570006016c2948671046a1c2202bc057000601642c9405b80ce000a02bc05702ce1c7a02bc00300ae016632c8dff000d015e00180570b3e14dc23988530e45015e02e805b08921284208400780ce14a2001c00300b2017402b80b50e321a9c00382130e05001e04880b50e3a000c353871900b2017402b870b07720f64318833b028e036400340b58e22016402e805b016a197416e870902ce08bc02e805b0eba1c3a05ac12b019e1c2402e805b0169033e095805d00b60b740b380b515b61c7a048c7110006016402e80910d3e0f7c16e81ef09421a8a048c71100b2017404881450b520cec66d83df04ae081a048c09100b2017437783df05ba07bc25086f2816b10541314007882e13b41ff8575079202d41b18439026609fa001c12b0122088c06780e9000e000c0a5829500b2017402b805b172630246198c5f029a28cc63782b50335052e074851f000e000c02e805b0d7e052c156829518be062c61f828705ae065c0c08c688297016402e814b052a30ca0a5c05d00b6052c15c8a3318ba08dc357414b80ba0a5463740e9800e000c02c805d00ae133416580e902ea1bac36682b7186a30340a5814d00ba016c2e786e311121b9c22285bc82eb001c07482cb099a016402e805702ea1b5415782a1186a30342f8814b029a09b42e787230b261ca20bac00701d20b2c266805900ba015c15a8c35181a052c0a6805900b6104c1a3853b040e127427240e980b21b5c07486f4800f01640ba800702ee1b5c074c6cf090a2a4c0744177800605d40038177044e016402d83cd0a2214540d1859f08ea1b420bbc05900b608b435f40078006033c0038264819f000c067400782ea000c003818b03060e4c0c785ff0d26085410e81770d650856357821512e9063e02c805d00b623cc11a841307be1b7a0bac003000e062c0c183930dea1b2c375818f02ea08561568cc1119d05d602c805b02ea0a8a0c7c6eb0d961bd402c86d5055e0a840bac8f30bfe25d435d4007800608540018007019f09ac36140078306108c02c805b000e033c16586cd056e30b2067c05900b6033a003c05900b60f3415a85110a2a144c61682cb02ea0b3c1158c2b184e09e40038c188307016c0c7818300ae300c0a68b730006066c02d818f04ce1b5c13a82cb0d9a0adc6324275852a318a133c00300b6099402c82670a260f34135c19d0d61099e376805b00b20f34288826284cb016402d86c30d7e1b2c1e685130d8d098e23c859e8337052c0cd42158d96067435d419b8d96068c5788722831f066c0c1c003042a063c0c180970e49085602c805b1861033e14a8c2a8007000c02b805d019e107460840cf819e015c001805b083a300a067c19b083a000c02c805717fd000e00184e704ba085423e80cf0942129438f40cf819e017402b82630dfa) (ReplayFast.packedGroup 6 0x1c488411b800e1d82088c0070fc1043e00387a48213001c43c4105800e209207ec0070fe903ce003881681db001c3bc40e5800e21240b3819f01850206003846480db001c0b38307018500ee0d880dd0d41001e0b3803b00da001c338808101ca24aa040c0070ce200ec040896901cb12840c74081800e19c401d8b4f03da1a24082404184ba010415485410a86091c0fe84ab05ca0ba4028858f083e055408582428083010404088b102ce039403683d481cb059c4588081061a016c11e866b0259033e1f4803e8187003c4ef83b9030103061d0803e817f0edc0a440bb860200fa05cc3b90a2e060a059c303007d02b62a684d2814f029c4a7819f0fd1029e23e80a592a6001c3388a3f12a10006000825a8127000405d409180020592039c0010399019600080fc80c70004233405b8002172202cc00105bd0156129893680730cb40f4829e802306bc008402f8156033a007c06308fa00bc007805a805f018c01782a900aa0a5c1748093048e11e407987b300710156031847d00ca20a402c806300e600bc0478293033a015443e406580ca018a02ac055047a02440f5408f85260054154816b04e621ec1714073801e023a02cc48100c500de29a83a4801f016401b80ef094a003a01bc063001e00dc032c46900e500de032800f80c611f4007805902e220a2007c00f006e018a033c2b502c5003e007846900c5003e02c806701260294031800f0a260fb41c7848b135902960318481007d024e23e806280cf018c23e89ee80c701640338a7300c5019e033802f0a8a27e2033ca5700c7059c07240438af61762017c0590086059c033809313f611a401b847913ee14640178063056e1222049c043005e018c033819f105a11a43e480590aae1602017c02f011f059c02d408d835215b2031c02f00c623e4017804300ce257423488ad00b211e43f5819b12b1018e033808d094a018a046c47d011a11e425289f6811b016404684a5105102360218469011e02340b88752811f05c444e408d808611a404684a5006d023628882b504a60c6c0d4856d027a06b203ec305007d019e02c8167007629cc4fc406382ce27ea021c063008611f4033878913de01f446d820300b101f623e89ef02f20e3c4d6800f00eb037457040678086019c039c38f033e11f40ab881a80cf1294033819f0e75019e03180590a6a081c1a980670b022362033c059155201960cf87c880c700bc021847d00b7255c0cf87ea808700bc021895d005e016c4ad4043808627cc4f8805b8b62001a021c05b0086248202dc16715d2001c33881ed00b6127c3c6817900ce05d202dc0070cf20bdc3c4817900ce10b2021c2290f1e01640bc850b13a500be017822900c500ee2528042805f0174017803b033e203201dc01507ca0174240803f005e016401d8073060a016c06b819f0fb100be00a83e500760174240803f00e6019400780750bce0374017407588fa246a039c787005602f423e831313dd00ee234803a80c7018c21d803b8452059c01d80e480c722040ce882c80770054203847d0076018c03289cf11b6114c3c4406580ba11f44d6406380ba0a5c03188c508f226bc0d1886d054e0304406406380760164240803f002a0f94182805b0b12067c12887c880b71df41d784790f1500ee02e8481007e1e1c46c802b00b6273201bc47d11b500be23e8788801f11f44e74001800200bc01d854b006e0004085800f0a8e19ac2a4815b040a14142818062806f000401b80c3172900de01f8037064a239c5c7403b801e151c16440378002019405c834f0002003c2a485050a96151c3358053040a00ec03a8111006e2a240398b3280eb151c007854b040a1524282820d14fa2c84039c15b10d10196017800f0a8e132a01bc0010222042c55a402f88c60d0c000402d864a00fa000c549000200b45b4841c805b00042828503007e00bc0328329072e00b403981730caa0c640e7803700422d2c03380ff038a20fc13081a3042101ce017803f00ca0ca400085050a0e00b418684c1006e2b645df8b29014e058429f8135039e11745da8b4b070e04ca016c00f0a8e132c016885e80cb00bc01f85050a06141c4738a4d00ce0232017c02f14b20004007854703e210d40a5402f8002003c281850700e600bc0328b82805f00bc039c00f0a8e052a017c0011c3a00ba032c435081500be2828507061a2eec0e7833916a900060398b9b14ba00040178ae700ca04245ed406580e600fc52e85050a0e0ca4032402f801e2e142828503005e0714241847116b100be59a8161001e2e142608be3041e029c4738bbd005e04c41c38135179501ce000834d00020eb40528bda80cb0c345de400180022b9c0328109173501960328bda808b11ac241400180ca003c2a384cb096214142a5850300e60004022846d0c2207f406382cd00dd0006076800f0a8e132c25885050a06141c000848300ea01f40bb881680fb003c2a384cb0962141c03e82cd103101f6007850501da000411f8547099612c4281848303ba01d628285030a0e20fc408884114c62bb439f81d1106100060078547099612c428285030a0e11ec236803f000220fc408884115da298c41886650e7d000628185070002205c21888488003138c275850700020a3c15684611032046c4254073801e151c26585050a06141c039847b08da))) (q (ReplayFast.packedGroup 6 0x1f1a01dc19f101500560018297000600ec027821b002a0f940478055010200ac1da80e080ab023c001847d0006027c01d848100aa02641da806d0c2e019c3a184510fc5019e0018621001600541f2806707c1026601d804f0131027e00180550076013c24085df0576059c0368099902206d40d187ae80db000c00a83e500d9023e001803b009e120402a801507ca1ce440587d701ae01f40b3881e8077000c23e8003033e120402a808f0006086c02780a303a6013c01d408f80160482040c12900aa013c2b1406d9996229c03e873e8013002400140678a22144c09c406380fa18ea02ec30d02ba31ca02ac00305520ba426484c703ca11f400a852b009e0064186847900aa023c13784e500c60194068805c80c709f4032405d84b22f8402e8113029e026202ec66b1281001e0018019000d015600181e5003211e4028c051063d013e02e8002803f000c003c479063d00060018481000615442a6801f000204dc278800707a6045c08e40018006007c2968001000611e42a184ff00c901164b0819f0fd9007e0018417083600541c7847d009d002e23c80028003000c1c7800b000e11f42a1852d09020002003c15102a60e64003801e80831cfc3f788310f9622d442040078202001a00fc003003205442a8854d0016007c28e851f0a5a009465a82c0804b0bac18f401f803205442a1801f00c6019200fc0030032054c0a8813708c6002c1cc81030aa2153415f800f01b2174412784fd04ee0e3c05481910996221429c81ad026a097c1a2853909de05a200cc4810005002e00184810006006423c831c800f132405640058e66067c3b3400382ce031c0018081000e001451b801f02ad001604080070a6a00143408cdb001e030c07240038082000a003c007094a002c0878177028a04f43408cdb0c5e003a005c003008a002c099805502ee001c2528cbf01b2027c1fd82ab09ee115a005c067004a051400282b1056605dc00384a50d02336c001815b008a171c007818f001610bc1aa83a30255019e0128145000a0ac41598177000e12943408cdb0006056c022817b0b8e003c0c7800b06aa04aa012c177000a001c0a284a50d02336c10383470006106c09e816502b601142e3800f031e009432781cb06aa061465682f50926068c09281b6803f05dc0028007003e043c25280aa803f05dc0028007003e01b42568173094a058a002c00500cd039609e82b502ad030e32780e48157081c1a381e3049605bc17a409f81860522036c06d02ea001404f8a37014d027e29a8175154228dc082406d82ea28dc084402588020ef464a80250521011600380b3035d000e0018005800a060201cc535076a144c0ef400381da027c001804500da069c29d86811b7a18cc2ff8253015604c401c814a8157069c29d81ef05761a046de86330bfe094c0558ccb07ce066c01c8132815704f401c8108800703b404f81a702ee000c096404581da027c0d38045015605dc001c1ed0d26051400180bc8157069c0768177095a02ac15581630306059c07e40ab808a04bc076404582ee027c07681a7026204b40b581c50089027e07681a7015604c429a81a5029604b40e2809e8157059c003819f02aa03b40b380070222067c29d842700da069c07981ed0d0207bc10385ff1b7a0aec0af80dd023602aa0afc1ff001d03ce0b38007033e14ec213813b0346081c055c25306a60d1c45b832d032a0a7c055815f041208ec2ea817e81db059c033c067000d01b6076806d028d03b6076806d025a03cc0e2c131056a069c2b040038006055a08dc10f0236094c01c400395a6000a076c06d01e6069c0bb81c5026204b404fc09f01d904be0d3862502ee12b40d3812e838b05dc25681a702221894097c12f01ba0ad40b981628223059c003819f022103861e386390319002e65d8d9d0c4a00cc20083c10276168c2b380e10766001c0058127193e068c0ea82a4836331dc01f8bf2825f04bc09841af800e2144072404f899e01bc03c804f0cc106b61008cbe82d332fc25082c5018205a44758c5904d231fa0c7c3b308de003a067c0cf081d06060b380c6825f0374087412982ce086c00280c681e7052c0ce80f281fb067c00340e3894a03ba01fc327007d02d6194803e81630cac01f40a587da00fa04dc3f3007d00a601489c081071ec40d1881e801311e4004407b8eaa1cfc0d48794806300c405e4045808a00aa033c19f01f901160a38a5f01d900160338045073a00140b38181001e001c07285010c8e0a0c0714045848e12b403381670089001621d82a700f6115c07280670cda001400782a7048e0b5425681e71a4e0144058866b1c5604a404d812f041601241ae8db5010602d203dc067048e059c256807b008b0114265407b80ce19b402885710761019e0728247054e12b40fe81c908f6059c003807b031e12cc0d64041808203940b38007093e12b40528066835b067c0aa40a58536003a033c2ab01ca14dc09e80a500ce055a0d3c167010106960b380c38346001e00380c280ab001c02a419b800e10320c7c0070abd031e00380c68307001c26b4181800e0f520bbc00713fd05d6003835082e7001c1a4416b800e19f20b2c0070e59056e003872a82af001c48b4155800e21320a5c00710e905260038896828b001c49b413d800e27b2099c007142904c600389ca825b) (q (ReplayFast.packedGroup 6 0x59c00589d50272110c00f81191039004e00c802500260054000833102a213dc27f80908057059c049402589da02f405783c1083a01b40078025186e048c0928127007606cc6418c4319021a4c67f818d006612fc1dd4025800213b408f802501b204fc0ac817d00c20cd404a8318804b08940184007801600940108007142e008405484a101dd001e0128021033e028c0038842804b00840128027801623a2012c0210016067c3e640218966007c00487cf02ce002400f84b3033e23aa00fc4b9097614440138025056e007c02481a90041009601284b3033e02aa013c1a3004b12cc0138685004a144425c802f006a092c0d0804908be06ac01585bf0a6a09441d3864d0cc2058402380ca806b1a543a2402b856e14d4015402f856e094429a8ccf005717941b4860105b207cc0f64025896600940b8802782ce031a012c02502ce02e2012c2b7097212ec28881670d6a008601085bf0cc21a140b0802e804315cc34c8ce0803f094415b8270800703dc001401d81c2000a00bc10b0005005606a800280270284001400d87ce0052004c0d70005001e24f80ee800b000c00280d7033e1d5412882b7001601ec3ca823909661e5a001c00700ce002c001809d000d000e004800700fe005c034806d01a2004c001801d00ca14fc140800d02ce007c0e180bb17d9007e003806d00fe057463b4003800e01fc00b8069063e002404b80fd0005005e0048007020e01fc00b80e50bee0c7a00bc00700fe03f418f4009800e01fc004800b063a0c7c010809501fd00566748cca8013002c003807f001200940b38015009e14d400b849103da1a4c03c80ed15a6020a00bc16700d204ec0f3825d01e60c340ae8bed0226053c0268c06802b059c0038077001206fc1ca84c9002614fc0d84009800e01b400f807f02ce0c34004802b002e022405b8571037a003402b83070202005200bc00700da007c012807f0cd6059c1868009005604ec0298017004e06ec0068057060e307461e8c0702c2068c2aa4009801203040094025800e01b40b3801f0016020401a8041004a014405a802902e21dea028c00707ca094402f889100c6014202fc023033e2782011c023011a04e2012c041000e0f94035819f004a014446980a702f201d2020c00707ca01bc02780410a6a01f42e283cb093e187c1a2864d0f9d00d6040800b000e0f9406c809f006a01bc44180dd0e721cfc28d807d0eb500d60068035033e017a01ac1a9006a05c4045409f837a06ec04480170ed9020603f800680a3238c53d89d4804b1e043aa88910f21007e03380078032001c005867e800f002c0b38019003e009404080b1000e01e407682b701ea0574186805118d9020601280b1000e059c03c817101d90096058801900160094040801f001212b4265843d073619ac06481fa804b002c0124007800e033c04f400782ce001c016c04f033e2862003c02d012e001a016c02d037a02c6068809e805b013c00681a9009e059c04f80d1033e23b200fc0b1089e00240098103005a030c00f410380160072058c00b016219fc00940818032132400980b1016e0202080cc6d18ce0b5c61e40b1803a040401680b117d9040663a803f17e102ee05d80c10055030e1cb8c76811702d406e80c28097022c0254045817602d200ac0150089010600a8040800b005400240fd802a11fa07dc0150999033600a84548007033400140f9802a03ea079c5cb0005006e00a801a81db005426740e5919e000a071c5dd000503866c6800281af0a5400140d58a5a000a068c51f0005033e28e8002818f00544b440c3802a1da205cc0150fdd02d600a8146816700543b340af802a0b2a056c01512c102ae00a87f2815300544b340a7802a22ba051c0150fe102862978002813f04dc0014099802a216a047c01512d501fe204800280ef01b4186406f80521cda035c0290e9d017600a83e7014d008e00a80a68027000c240800308fa000c037840700261ed4001801500de0f945cb828d093a11e40ed401380de079c0118c6b00ee302c05081fb00ba2fbc083810d183e305c620858300d609842c581910ade0034105801280bb071c02e407783ce19ac0018bef00fe15fc2b781c7015e11e403b823b18c2082c308800c8047000c23c82490482008c040c16d00a5008e02e8189001a06e4011831c80bb000c037840300b901be001847918f602040378bee8103007c18e808b0d5101be05a8d1118e501b62018002809f000c027847d00dd013e001806d1032013c3a1825d09ee153a027c0150006212c23e8841093e155c0368819009e20e43fb8a5f071e1152036c827009e20e41da83e702ce155c5218840809f155c0b38841094a013c458816710821294027806d01aa2062036c00302ce2104059884b088a11a43e88251104e146c0674067880e000a027c74301f2000c1c787d1104e003c0278479108d00ee001847d1416067c41c4029805200ec40c404f8a7202e201dc003005211f40cf89c0805300a401d8055002a05c40a3403b802a051c0718029800600a423e88c9094a013a014c015000600ec0a3802908fa20644088469090200ac0528179058e127c40a4029800600a4234802a80530054001803b003202940a3817908fa091431e835305b600540cf8028807700ec0cb800280ab000c23e8810809f00540a380ef033e) (ReplayFast.packedGroup 5 0xc8167001600340028003002a002400b81710001000e002802d001200340028007000620ec00982510d0607042b440038012001c006807d033e14d400480050f9a1ae412880110a2a1a0c511856901be036c1058693001e000c1db84470325000600088ca802f0004409401580022712009c005004d003600680050016067c051400d800a002c05440058012059c009800d0556001400b801f08ba029c0d480150a82007400d81f716910056000801f002600140068167016a005402d805d01590056009800d002e001400f8167014e06a422e801500fe0aac25688b103ee107462d401580020aac05a84ad001e07dc073805b015a011404d80c1164500360b38001001a005c00280b5003e02cc06e85ef0bb2000412880b508ba023c011802b00710036002801f005d00160b38025002e004c00f800d002a0014010851100120aac20c83db02e21a4c67f88f301d6228200ac00d00120094009801f0f36038c02d836501f500360048017003e00a42888021002a000400788c911c60f6c1848693046a15941b68371001a234a014c01f1416000400f89c100520f9c4f040298002007c4e08009002e003c39088ed0a72050412880df01b600c401480be806306a428c83b70a720f140f086170c32112c2268cdb19d618d407480f10aba169c038842c80530ddc1b885b913c100960008029003e059c012800911da1464007814308922872012c0010052007c29a802519fe07b42f7800902ce0532012c02102ce007c3498a2300120d8446940178026007c012804f02ce005c00487ca802f059c35a80b90042079c511869319fe193401980db001e062c1db80168057112406340138026013c00f856a8027007c28880210056059c05c87b700121f2c009868303e613e2015c1670056002434b402f82ce0024053402b8042007c12881a90ad2059c0ce8098804b000402a801f833e000400f8025001e031440a4025803e067c0008818803f067c01b804e802f00841458b66802b06a415b8a2304721a5426e8198802702e415b87ca8023010c3264003830e0042000c009003201b40008013084e02bc00b841d044a00540018115010e034a00ac01f0026109c00b80af083a08941b180fb002a00aa00bc013003e0004213841d002e00944608085009600f2012c01301f20294213841d003e005c5ee801500020454069809500e5005e00980f9014a2f7400a8017079e033422c847100b1007e00a80010026109c057815102b213dc27f8017083a007c07c80a517ea321c01f80911911007e04882248027004c0b3801b033e0332009c00b0026006433f4013802613b405e88d113b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24013 : (runProg 6 (evenMask 217) (s24013,get4 s24013 0) p24013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h38 h46 h47 h64 h76 h80 h84 h90 h93 h99 h102 h107 h109 h116 h117 h120 h127 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u82 := (R u18 Z864 18)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s24013 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5132 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1126,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1126,Z1126⟩,⟨(R u76 Z2283 76),(R Z6961 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3616⟩,⟨⟨(R u7 Z316 7),(R Z5290 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1381,Z6070,Z1381,Z1381⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7788 u47 47),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3873⟩,⟨⟨(R u76 Z574 76),(R Z5519 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u38 Z1723 38),Z6258,(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u121 Z2964 121),(R Z4575 u117 117)⟩,⟨⟨Z782,(R Z5674 u107 107),Z782,Z782⟩,⟨Z1977,Z6516,Z1977,Z1977⟩,Z3359,(R Z5023 u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5160 u84 84) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1163 71),(R Z5868 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z7266,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,Z3716⟩,⟨⟨(R u7 Z337 7),(R Z5425 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1470 u30 30),Z6128,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u62 (R u38 Z2780 38) 62),(R Z4092 u109 109)⟩,⟨⟨Z606,(R (R Z5564 u93 93) u109 109),Z606,Z606⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R Z6310 u28 28) u80 80),(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,Z3071,(R Z4689 u127 127)⟩,⟨⟨(R u26 (R u18 Z881 18) 26),(R Z5707 u127 127),(R u26 (R u18 Z881 18) 26),(R u26 (R u18 Z881 18) 26)⟩,⟨(R u38 Z2041 38),(R Z6568 u28 28),(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3427,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5182 u84 84) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u120 Z1212 120),Z5986,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2507,(R (R Z7448 u28 28) u80 80),Z2507,Z2507⟩,Z3776⟩,⟨⟨(R u1 Z392 1),Z5452,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1572,(R Z6174 u80 80),Z1572,Z1572⟩,(R u120 (R u116 Z2910 116) 120),(R Z4200 u93 93)⟩,⟨⟨Z657,Z5596,Z657,Z657⟩,⟨(R u99 Z1853 99),Z6406,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u126 Z3197 126),(R Z4919 u84 84)⟩,⟨⟨(R u18 Z971 18),(R Z5778 u127 127),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z2136,Z6628,Z2136,Z2136⟩,Z3505,(R (R Z5088 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5248,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1341,Z6026,Z1341,Z1341⟩,⟨Z2631,(R Z7647 u28 28),Z2631,Z2631⟩,Z3824⟩,⟨⟨(R Z462 u12 12),(R (R Z5487 u109 109) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1654 u128 128),Z6216,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R (R u57 Z2948 57) u58 58),(R (R Z4392 u93 93) u109 109)⟩,⟨⟨(R u7 Z710 7),Z5632,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1897,Z6452,Z1897,Z1897⟩,Z3319,(R Z4977 u93 93)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R Z5806 u107 107) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z2210 u35 35) u47 47),Z6700,(R (R Z2210 u35 35) u47 47),(R (R Z2210 u35 35) u47 47)⟩,Z3570,(R (R Z5113 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5137 u84 84) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1132 7),Z5841,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u76 Z2288 76),(R Z6995 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3658⟩,⟨⟨(R u71 Z321 71),(R Z5299 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1390,Z6086,Z1390,Z1390⟩,⟨Z2729,(R Z7843 u47 47),Z2729,Z2729⟩,Z3877⟩,⟨⟨(R u76 Z582 76),(R (R Z5528 u93 93) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1752,Z6272,Z1752,Z1752⟩,(R u57 Z3019 57),(R (R Z4607 u107 107) u117 117)⟩,⟨⟨(R u18 (R u1 Z817 1) 18),(R (R Z5683 u109 109) u117 117),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨(R u71 Z2007 71),Z6532,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3376,(R Z5030 u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5166 u84 84) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1171 71),Z5956,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2472,(R Z7322 u28 28),Z2472,Z2472⟩,Z3735⟩,⟨⟨(R u7 Z341 7),Z5433,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1542 126),Z6136,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u62 (R u38 Z2792 38) 62),(R Z4121 u84 84)⟩,⟨⟨Z620,(R Z5570 u93 93),Z620,Z620⟩,⟨Z1833,(R Z6318 u80 80),Z1833,Z1833⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z4719 u117 117) u127 127)⟩,⟨⟨Z926,(R Z5759 u107 107),Z926,Z926⟩,⟨(R u120 Z2062 120),Z6584,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3451,(R (R Z5059 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5188 u84 84) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 Z1224 120),Z5994,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2518 57),(R Z7578 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3783⟩,⟨⟨(R u1 Z405 1),Z5467,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1600 u93 93),Z6186,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u120 (R u116 Z2923 116) 120),(R Z4223 u109 109)⟩,⟨⟨Z683,(R Z5613 u117 117),Z683,Z683⟩,⟨Z1859,Z6416,Z1859,Z1859⟩,(R u126 Z3205 126),Z4935⟩,⟨⟨Z1023,(R (R Z5785 u117 117) u127 127),Z1023,Z1023⟩,⟨(R (R Z2161 u46 46) u58 58),Z6660,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3522,(R (R Z5094 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z5257 u127 127),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1358,Z6034,Z1358,Z1358⟩,⟨(R u116 Z2643 116),(R Z7691 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3837⟩,⟨⟨(R u76 Z481 76),Z5494,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6224 u47 47),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u121 Z2952 121),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u7 Z722 7),(R Z5639 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6464,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,Z3323,Z4986⟩,⟨⟨(R u18 Z1077 18),(R (R Z5812 u107 107) u117 117),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z2244,Z6825,Z2244,Z2244⟩,Z3579,(R (R Z5118 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5151 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1141 7),(R Z5848 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7024 u47 47),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3689⟩,⟨⟨(R u71 Z326 71),(R Z5306 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u76 Z1426 76),Z6104,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2738,Z3881⟩,⟨⟨(R u76 Z592 76),(R Z5549 u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1761 u102 102),Z6280,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u57 Z3029 57),(R Z4631 u109 109)⟩,⟨⟨(R u65 Z849 65),Z5691,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6546 u28 28),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3385,Z5036⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5172 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1177,Z5966,Z1177,Z1177⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7340 u47 47),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3741⟩,⟨⟨(R u71 Z361 71),Z5438,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1555,Z6150,Z1555,Z1555⟩,Z2825,(R Z4139 u84 84)⟩,⟨⟨(R Z646 u93 93),(R Z5579 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u99 Z1845 99),(R Z6332 u80 80),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R Z3120 u128 128),(R Z4906 u84 84)⟩,⟨⟨Z941,(R (R Z5764 u109 109) u117 117),Z941,Z941⟩,⟨(R Z2078 u102 102),Z6598,(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3471,(R (R Z5064 u84 84) u107 107)⟩⟩,⟨⟨⟨Z164,(R Z5218 u117 117),Z164,Z164⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6006,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 Z2542 121),(R Z7592 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3789⟩,⟨⟨(R u65 Z427 65),(R Z5474 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1604 u127 127),(R Z6194 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u57 Z2940 57),Z4347⟩,⟨⟨(R Z699 u80 80),(R (R Z5621 u107 107) u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u116 Z1864 116),Z6430,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u126 Z3209 126),(R Z4957 u107 107)⟩,⟨⟨Z1041,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1041,Z1041⟩,⟨Z2177,Z6674,Z2177,Z2177⟩,Z3545,(R (R Z5101 u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z295 u102 102),Z5271,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1363 u28 28),(R Z6042 u80 80),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u116 (R u99 Z2649 99) 116),(R Z7742 u28 28),(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,Z3859⟩,⟨⟨(R Z515 u12 12),(R Z5502 u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1692 65),(R Z6236 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2956 121),(R Z4453 u117 117)⟩,⟨⟨(R u71 Z748 71),(R (R Z5649 u117 117) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u38 Z1930 38),Z6478,(R u38 Z1930 38),(R u38 Z1930 38)⟩,Z3333,(R Z4998 u117 117)⟩,⟨⟨(R u18 Z1088 18),(R (R Z5819 u109 109) u117 117),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z2250,(R Z6844 u28 28),Z2250,Z2250⟩,Z3594,(R Z5122 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5156 u84 84) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1148 7),(R Z5856 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2390 126),Z7176,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3708⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5418 u93 93),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6118,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2744,Z3886⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5558 u93 93) u107 107) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),(R Z6300 u80 80),(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,(R u57 Z3033 57),(R (R Z4647 u109 109) u127 127)⟩,⟨⟨(R u65 Z856 65),Z5696,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6554 u28 28),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3415,Z5045⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5177 u84 84) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1203,Z5978,Z1203,Z1203⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z7413 u28 28) u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3762⟩,⟨⟨(R u71 Z367 71),(R Z5445 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1562,Z6166,Z1562,Z1562⟩,Z2842,(R Z4169 u84 84)⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z5588,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u99 Z1849 99),(R Z6346 u80 80),(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4912 u84 84) u107 107)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5772,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u57 Z2095 57),Z6610,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3495,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5233 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1277 121),Z6014,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u116 Z2589 116),Z7607,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3805⟩,⟨⟨Z440,(R Z5481 u109 109),Z440,Z440⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6202,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 Z2944 57),(R Z4375 u93 93)⟩,⟨⟨Z703,(R Z5627 u109 109),Z703,Z703⟩,⟨(R u38 Z1876 38),(R Z6438 u47 47),(R u38 Z1876 38),(R u38 Z1876 38)⟩,(R Z3233 u64 64),(R Z4965 u127 127)⟩,⟨⟨Z1049,(R (R Z5801 u107 107) u127 127),Z1049,Z1049⟩,⟨Z2186,Z6688,Z2186,Z2186⟩,Z3563,(R (R (R Z5107 u84 84) u93 93) u109 109)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5283 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1373,Z6056,Z1373,Z1373⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7754 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3863⟩,⟨⟨(R u76 Z520 76),(R (R Z5513 u93 93) u109 109),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6248,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u121 Z2960 121),(R Z4483 u109 109)⟩,⟨⟨Z774,(R Z5668 u117 117),Z774,Z774⟩,⟨(R u38 Z1937 38),(R Z6496 u28 28),(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3352,Z5019⟩,⟨⟨Z1105,(R (R Z5824 u109 109) u117 117),Z1105,Z1105⟩,⟨Z2259,Z6911,Z2259,Z2259⟩,Z3610,(R Z5128 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5133 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1127 u82 82),(R (R Z5837 u109 109) u127 127),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u76 Z2284 76),(R Z6979 u47 47),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3619⟩,⟨⟨(R u7 Z317 7),Z5292,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1384,Z6080,Z1384,Z1384⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7791 u47 47),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3874⟩,⟨⟨(R u76 Z575 76),(R (R Z5520 u93 93) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u38 Z1724 38),Z6260,(R u38 Z1724 38),(R u38 Z1724 38)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4587 u127 127)⟩,⟨⟨(R Z783 u12 12),(R Z5675 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u7 Z1981 7),Z6518,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3372,(R (R Z5025 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1165 71),(R (R Z5871 u117 117) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2451 u109 109) u127 127),Z7267,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3719⟩,⟨⟨(R u7 Z338 7),(R Z5426 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1471 u30 30),(R Z6130 u28 28),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u62 Z2781 62),(R Z4107 u117 117)⟩,⟨⟨Z609,(R (R (R Z5565 u93 93) u109 109) u127 127),Z609,Z609⟩,⟨Z1818,(R (R Z6312 u28 28) u80 80),Z1818,Z1818⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4691 u127 127)⟩,⟨⟨(R u26 (R u18 Z882 18) 26),(R Z5754 u107 107),(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨(R u38 Z2045 38),Z6572,(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z3428,(R (R Z5053 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5183 u84 84) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u120 Z1217 120),Z5988,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2509 57),(R (R Z7458 u47 47) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3778⟩,⟨⟨(R u1 Z398 1),(R Z5464 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1574,(R Z6176 u80 80),Z1574,Z1574⟩,(R u120 (R u116 Z2911 116) 120),Z4203⟩,⟨⟨Z663,Z5610,Z663,Z663⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6408,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,(R u126 Z3198 126),(R (R Z4920 u84 84) u127 127)⟩,⟨⟨(R u18 Z973 18),(R Z5779 u117 117),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2151,Z6654,Z2151,Z2151⟩,Z3517,(R Z5089 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5249 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1352,Z6028,Z1352,Z1352⟩,⟨(R (R Z2634 u35 35) u52 52),(R (R Z7649 u28 28) u47 47),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3830⟩,⟨⟨(R u76 Z467 76),Z5488,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6218,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u121 Z2949 121),(R Z4399 u93 93)⟩,⟨⟨(R u7 Z713 7),(R Z5634 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z6454 u28 28),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,Z3320,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z5807 u107 107) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2212 u47 47),(R Z6706 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3572,(R (R (R Z5114 u84 84) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5148 u84 84) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1135 7),(R Z5842 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2289 u107 107),(R Z6996 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3663⟩,⟨⟨(R u71 Z322 71),Z5301,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1391,(R Z6092 u47 47),Z1391,Z1391⟩,⟨Z2731,(R Z7850 u47 47),Z2731,Z2731⟩,Z3878⟩,⟨⟨(R u76 Z586 76),(R Z5530 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1753,Z6274,Z1753,Z1753⟩,(R u57 Z3020 57),(R (R Z4619 u107 107) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z5685 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6534 u28 28),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3378,(R Z5031 u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1172 71),Z5958,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7333 u28 28),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3737⟩,⟨⟨(R u7 Z342 7),(R Z5434 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 Z1546 126),Z6138,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 (R u120 Z2809 120) 126),(R Z4123 u84 84)⟩,⟨⟨Z621,(R (R Z5573 u93 93) u117 117),Z621,Z621⟩,⟨Z1836,(R Z6326 u80 80),Z1836,Z1836⟩,(R u116 Z3105 116),(R Z4729 u127 127)⟩,⟨⟨Z932,(R (R Z5760 u107 107) u127 127),Z932,Z932⟩,⟨(R u120 Z2064 120),Z6586,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3458,(R Z5060 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5189 u84 84) u117 117) u127 127),Z141,Z141⟩,⟨(R u120 Z1228 120),Z5996,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2521 57),(R Z7588 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3784⟩,⟨⟨(R u65 Z415 65),Z5468,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6188,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R (R u120 Z2928 120) u128 128),(R Z4251 u127 127)⟩,⟨⟨Z686,Z5615,Z686,Z686⟩,⟨(R u116 Z1860 116),Z6418,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u126 Z3206 126),(R Z4936 u127 127)⟩,⟨⟨Z1027,(R Z5788 u127 127),Z1027,Z1027⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6662 u47 47),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3524,(R Z5096 u84 84)⟩⟩,⟨⟨⟨Z268,(R Z5268 u107 107),Z268,Z268⟩,⟨Z1359,Z6036,Z1359,Z1359⟩,⟨(R u116 (R u99 Z2645 99) 116),(R Z7692 u28 28),(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,Z3840⟩,⟨⟨(R Z491 u90 90),(R Z5495 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1659,Z6230,Z1659,Z1659⟩,(R u121 Z2953 121),(R (R Z4419 u93 93) u127 127)⟩,⟨⟨(R u71 Z742 71),(R Z5642 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u38 Z1925 38),Z6472,(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z3324,(R Z4987 u117 117)⟩,⟨⟨Z1079,(R (R (R Z5813 u107 107) u117 117) u127 127),Z1079,Z1079⟩,⟨Z2245,(R Z6829 u28 28),Z2245,Z2245⟩,Z3589,(R (R Z5119 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5152 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1143 7),(R (R Z5849 u117 117) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z7097 u28 28),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3691⟩,⟨⟨(R u71 Z330 71),(R Z5308 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1427,Z6108,Z1427,Z1427⟩,Z2740,Z3882⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5550 u93 93) u127 127),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1762,(R Z6284 u47 47),Z1762,Z1762⟩,(R u57 Z3030 57),(R (R Z4635 u109 109) u117 117)⟩,⟨⟨(R u65 Z851 65),(R Z5692 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2018 71),(R Z6548 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3386,(R Z5038 u117 117)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z5173 u84 84),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1182,Z5968,Z1182,Z1182⟩,⟨Z2482,(R Z7356 u28 28),Z2482,Z2482⟩,Z3756⟩,⟨⟨(R u71 Z363 71),(R Z5439 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1556,Z6152,Z1556,Z1556⟩,Z2836,(R (R Z4155 u84 84) u107 107)⟩,⟨⟨(R Z647 u109 109),(R (R Z5582 u93 93) u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u99 Z1846 99),(R Z6334 u80 80),(R u99 Z1846 99),(R u99 Z1846 99)⟩,Z3124,(R Z4908 u84 84)⟩,⟨⟨Z942,(R Z5766 u109 109),Z942,Z942⟩,⟨Z2083,Z6600,Z2083,Z2083⟩,Z3472,(R (R Z5065 u84 84) u109 109)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z5222 u93 93),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6008,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u18 Z2567 18),(R Z7593 u28 28),(R u18 Z2567 18),(R u18 Z2567 18)⟩,Z3792⟩,⟨⟨(R u65 Z428 65),(R Z5475 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6196 u28 28),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u57 Z2941 57),(R Z4355 u117 117)⟩,⟨⟨(R Z700 u80 80),(R Z5623 u107 107),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1871,Z6432,Z1871,Z1871⟩,(R (R u126 Z3210 126) u128 128),(R Z4958 u109 109)⟩,⟨⟨Z1044,(R (R Z5794 u107 107) u109 109),Z1044,Z1044⟩,⟨Z2180,(R Z6678 u47 47),Z2180,Z2180⟩,Z3547,(R (R Z5102 u84 84) u93 93)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R Z5273 u117 117),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1364 u28 28),(R Z6044 u80 80),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7743 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3860⟩,⟨⟨(R Z517 u12 12),(R Z5504 u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u65 Z1694 65),Z6242,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2957 121),(R Z4455 u117 117)⟩,⟨⟨(R u71 Z749 71),(R Z5663 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u38 Z1931 38),(R Z6484 u47 47),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3339,(R Z5012 u107 107)⟩,⟨⟨(R u18 Z1089 18),(R Z5821 u109 109),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z2253,(R (R Z6845 u28 28) u47 47),Z2253,Z2253⟩,Z3595,(R (R Z5123 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5157 u84 84) u107 107) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1149 7),(R Z5858 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2393 126),(R Z7217 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3710⟩,⟨⟨Z334,(R (R Z5422 u93 93) u107 107),Z334,Z334⟩,⟨Z1459,Z6120,Z1459,Z1459⟩,Z2745,Z4056⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5560 u93 93) u109 109),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z6302 u80 80),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u57 Z3034 57),(R (R Z4648 u109 109) u127 127)⟩,⟨⟨(R u26 (R u18 Z866 18) 26),(R Z5697 u127 127),(R u26 (R u18 Z866 18) 26),(R u26 (R u18 Z866 18) 26)⟩,⟨(R u71 Z2023 71),(R (R Z6558 u28 28) u47 47),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3422,(R Z5046 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5178 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1205 u56 56),Z5980,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z7430 u80 80),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3763⟩,⟨⟨(R u71 Z370 71),Z5447,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1564,Z6168,Z1564,Z1564⟩,Z2843,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨Z652,Z5591,Z652,Z652⟩,⟨(R u116 (R u99 Z1850 99) 116),(R Z6348 u80 80),(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4913 u84 84) u109 109)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5773 u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u57 Z2097 57),Z6614,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3498,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5241,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6016,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2611 u82 82),(R Z7627 u47 47),(R Z2611 u82 82),(R Z2611 u82 82)⟩,Z3806⟩,⟨⟨(R u26 Z450 26),(R Z5482 u109 109),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6204,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u57 Z2945 57),(R Z4383 u93 93)⟩,⟨⟨(R Z704 u80 80),(R (R Z5628 u109 109) u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u38 Z1879 38),(R Z6440 u47 47),(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R (R Z3234 u47 47) u64 64),(R Z4966 u93 93)⟩,⟨⟨Z1050,(R Z5802 u107 107),Z1050,Z1050⟩,⟨Z2187,(R Z6690 u47 47),Z2187,Z2187⟩,Z3564,(R (R Z5108 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z5284 u107 107) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1375,Z6060,Z1375,Z1375⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7759 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3864⟩,⟨⟨(R u76 Z522 76),(R Z5515 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6252,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u121 Z2961 121),(R Z4555 u107 107)⟩,⟨⟨Z778,Z5670,Z778,Z778⟩,⟨(R u38 Z1943 38),Z6500,(R u38 Z1943 38),(R u38 Z1943 38)⟩,Z3353,(R Z5020 u127 127)⟩,⟨⟨(R Z1123 u82 82),(R Z5826 u109 109),(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨Z2279,Z6912,Z2279,Z2279⟩,Z3613,(R (R Z5129 u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5134 u84 84) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1128 u82 82),Z5838,(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨(R u76 Z2286 76),(R Z6982 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3620⟩,⟨⟨(R u71 Z318 71),(R Z5294 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1388,Z6082,Z1388,Z1388⟩,⟨Z2722,Z7808,Z2722,Z2722⟩,Z3875⟩,⟨⟨(R u76 Z580 76),(R Z5522 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1726,Z6262,Z1726,Z1726⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4591 u107 107) u109 109)⟩,⟨⟨Z811,(R (R Z5676 u107 107) u117 117),Z811,Z811⟩,⟨(R u7 Z1987 7),(R Z6522 u47 47),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3373,(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z5163 u84 84) u107 107),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u71 Z1167 71),(R Z5915 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z7278,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,Z3722⟩,⟨⟨(R u7 Z339 7),(R (R Z5427 u93 93) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1472 u30 30),(R Z6132 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u62 (R u38 Z2789 38) 62),(R Z4108 u117 117)⟩,⟨⟨Z615,(R Z5566 u93 93),Z615,Z615⟩,⟨Z1829,(R Z6314 u80 80),Z1829,Z1829⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4695 u117 117)⟩,⟨⟨(R u18 Z887 18),(R Z5755 u107 107),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R Z2055 u56 56),Z6580,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3443,(R Z5056 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5185 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1222,(R Z5990 u28 28),Z1222,Z1222⟩,⟨(R u57 Z2512 57),(R Z7568 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3780⟩,⟨⟨(R u1 Z402 1),(R Z5465 u109 109),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1577,Z6182,Z1577,Z1577⟩,(R u120 Z2914 120),Z4215⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5611,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1857,(R Z6410 u28 28),Z1857,Z1857⟩,(R u126 Z3199 126),Z4931⟩,⟨⟨Z976,(R Z5782 u127 127),Z976,Z976⟩,⟨(R (R Z2157 u46 46) u58 58),Z6656,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3519,(R Z5090 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5252,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1353,Z6030,Z1353,Z1353⟩,⟨(R Z2635 u52 52),(R Z7657 u47 47),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3833⟩,⟨⟨(R u76 Z470 76),(R Z5490 u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6220,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u121 Z2950 121),(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R u7 Z716 7),Z5636,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z6456 u28 28),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,Z3321,(R Z4983 u109 109)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5809 u107 107),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2242,(R Z6708 u47 47),Z2242,Z2242⟩,Z3574,(R Z5115 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5149 u84 84) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1137 7),(R Z5843 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2313,Z7003,Z2313,Z2313⟩,Z3675⟩,⟨⟨(R u71 Z324 71),(R Z5302 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1392,Z6098,Z1392,Z1392⟩,Z2732,Z3879⟩,⟨⟨(R u76 Z587 76),(R Z5545 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1759 u102 102),Z6276,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u57 Z3021 57),(R Z4623 u109 109)⟩,⟨⟨(R u1 Z828 1),(R (R Z5686 u109 109) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u71 Z2012 71),(R Z6536 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3382,(R (R Z5032 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z5170 u84 84) u109 109),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u71 Z1174 71),Z5962,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7334,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3738⟩,⟨⟨(R u7 Z343 7),(R Z5435 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1553,Z6146,Z1553,Z1553⟩,(R u126 (R u120 Z2813 120) 126),(R Z4124 u84 84)⟩,⟨⟨Z623,(R (R Z5576 u93 93) u127 127),Z623,Z623⟩,⟨(R (R Z1839 u35 35) u52 52),(R Z6328 u80 80),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,(R u116 Z3106 116),(R Z4732 u127 127)⟩,⟨⟨Z938,(R Z5762 u109 109),Z938,Z938⟩,⟨(R u120 Z2073 120),Z6588,(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3469,(R Z5061 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5192 u84 84) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1229 u84 84),Z5998,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2522 57),(R Z7589 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3786⟩,⟨⟨(R u65 Z418 65),(R Z5469 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6190,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u57 Z2938 57),(R Z4315 u93 93)⟩,⟨⟨Z687,(R Z5616 u127 127),Z687,Z687⟩,⟨(R u116 Z1861 116),Z6426,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u126 Z3207 126),(R Z4952 u93 93)⟩,⟨⟨Z1032,(R (R Z5789 u107 107) u109 109),Z1032,Z1032⟩,⟨Z2164,(R Z6664 u47 47),Z2164,Z2164⟩,Z3525,(R Z5097 u84 84)⟩⟩,⟨⟨⟨Z287,(R Z5269 u109 109),Z287,Z287⟩,⟨Z1360,Z6038,Z1360,Z1360⟩,⟨(R u116 Z2646 116),(R Z7733 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3854⟩,⟨⟨Z493,(R Z5498 u127 127),Z493,Z493⟩,⟨(R u1 Z1666 1),Z6232,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2954 121),(R Z4435 u107 107)⟩,⟨⟨(R u71 Z745 71),Z5645,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u38 Z1927 38),Z6474,(R u38 Z1927 38),(R u38 Z1927 38)⟩,Z3325,(R Z4990 u127 127)⟩,⟨⟨Z1080,(R (R Z5816 u107 107) u127 127),Z1080,Z1080⟩,⟨Z2247,(R Z6840 u28 28),Z2247,Z2247⟩,Z3591,(R Z5120 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5153 u84 84) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1145 7),(R Z5852 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2320 u46 46),Z7114,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3696⟩,⟨⟨(R u71 Z331 71),(R (R Z5309 u117 117) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u76 Z1430 76),(R Z6110 u80 80),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2741,Z3883⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R (R Z5555 u93 93) u107 107) u117 117),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1763 u102 102),Z6292,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u57 Z3031 57),(R (R Z4636 u109 109) u117 117)⟩,⟨⟨(R u65 Z853 65),Z5693,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2019 71),(R Z6550 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3388,Z5042⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5174 u84 84) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1187,(R Z5970 u80 80),Z1187,Z1187⟩,⟨Z2485,Z7364,Z2485,Z2485⟩,Z3759⟩,⟨⟨(R u71 Z364 71),(R Z5442 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1557,Z6154,Z1557,Z1557⟩,Z2837,(R Z4165 u84 84)⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u116 (R u99 Z1847 99) 116),(R (R Z6338 u47 47) u80 80),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,(R u62 (R u57 Z3125 57) 62),(R Z4909 u84 84)⟩,⟨⟨Z943,Z5768,Z943,Z943⟩,⟨(R u57 Z2086 57),Z6606,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3473,(R Z5066 u84 84)⟩⟩,⟨⟨⟨Z194,(R Z5229 u93 93),Z194,Z194⟩,⟨(R u57 Z1248 57),Z6010,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u18 Z2579 18),(R (R Z7594 u28 28) u47 47),(R u18 Z2579 18),(R u18 Z2579 18)⟩,Z3801⟩,⟨⟨(R u65 Z431 65),(R (R Z5477 u107 107) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1606,Z6198,Z1606,Z1606⟩,(R u57 Z2942 57),(R Z4367 u127 127)⟩,⟨⟨(R Z701 u80 80),(R (R Z5624 u107 107) u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u38 Z1873 38),Z6434,(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z3229,Z4960⟩,⟨⟨Z1046,(R Z5796 u107 107),Z1046,Z1046⟩,⟨Z2183,(R Z6680 u47 47),Z2183,Z2183⟩,Z3548,(R (R Z5103 u84 84) u93 93)⟩⟩,⟨⟨⟨(R Z297 u102 102),Z5275,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1365 u28 28),Z6050,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u116 Z2694 116),(R Z7744 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3861⟩,⟨⟨(R Z518 u12 12),(R (R Z5505 u117 117) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1695 65),Z6244,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2958 121),(R Z4467 u127 127)⟩,⟨⟨(R u71 Z751 71),Z5665,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u38 Z1934 38),Z6490,(R u38 Z1934 38),(R u38 Z1934 38)⟩,Z3341,Z5014⟩,⟨⟨(R u18 Z1095 18),(R (R Z5822 u109 109) u127 127),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2254,(R Z6878 u47 47),Z2254,Z2254⟩,Z3596,(R Z5125 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5158 u84 84) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1158 71),(R (R Z5859 u117 117) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z7249 u28 28),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z3713⟩,⟨⟨(R u7 Z335 7),(R (R Z5423 u93 93) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1461,Z6122,Z1461,Z1461⟩,Z2772,(R Z4068 u93 93)⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5561 u93 93) u109 109),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),(R Z6304 u80 80),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,(R u121 Z3046 121),(R Z4671 u127 127)⟩,⟨⟨(R u26 (R u18 Z875 18) 26),(R Z5701 u127 127),(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨Z2030,(R (R Z6560 u28 28) u47 47),Z2030,Z2030⟩,Z3424,Z5049⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5179 u84 84) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1206 u56 56),Z5982,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R Z7445 u28 28) u80 80),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3764⟩,⟨⟨Z387,Z5448,Z387,Z387⟩,⟨Z1566,Z6170,Z1566,Z1566⟩,(R Z2850 u56 56),Z4195⟩,⟨⟨Z653,Z5592,Z653,Z653⟩,⟨(R u99 Z1851 99),Z6402,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u62 Z3181 62),(R Z4914 u84 84)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5775 u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u121 Z2117 121),(R Z6618 u47 47),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3501,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5243 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z6018 u47 47),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2613,Z7637,Z2613,Z2613⟩,Z3808⟩,⟨⟨(R u26 Z459 26),(R (R Z5484 u109 109) u117 117),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6212,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u57 Z2946 57),(R (R Z4387 u93 93) u107 107)⟩,⟨⟨Z705,(R Z5630 u109 109),Z705,Z705⟩,⟨Z1885,Z6446,Z1885,Z1885⟩,(R (R Z3235 u47 47) u64 64),(R (R Z4971 u93 93) u109 109)⟩,⟨⟨(R Z1070 u93 93),(R (R Z5803 u107 107) u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2188,(R Z6692 u47 47),Z2188,Z2188⟩,Z3566,(R (R Z5109 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z5286 u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1378,(R Z6062 u28 28),Z1378,Z1378⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z7763 u28 28) u47 47),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3866⟩,⟨⟨(R u76 Z525 76),(R Z5516 u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u65 Z1704 65),(R Z6254 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2962 121),(R Z4559 u109 109)⟩,⟨⟨(R Z779 u12 12),(R Z5671 u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R u38 Z1945 38) u46 46),Z6502,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,Z3355,(R (R Z5021 u107 107) u109 109)⟩,⟨⟨(R Z1124 u82 82),(R (R Z5827 u109 109) u127 127),(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨Z2280,Z6926,Z2280,Z2280⟩,Z3614,(R (R Z5130 u84 84) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5136 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1129,(R Z5839 u117 117),Z1129,Z1129⟩,⟨(R u76 Z2287 76),(R Z6993 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3656⟩,⟨⟨(R u71 Z320 71),Z5296,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1389,Z6084,Z1389,Z1389⟩,⟨Z2723,(R Z7812 u47 47),Z2723,Z2723⟩,Z3876⟩,⟨⟨(R u76 Z581 76),(R Z5526 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u38 Z1729 38),Z6264,(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4595 u107 107)⟩,⟨⟨(R u18 (R u1 Z814 1) 18),(R Z5678 u107 107),(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨(R u7 Z1993 7),(R Z6524 u47 47),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3375,(R Z5029 u109 109)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5164 u84 84) u107 107) u127 127),Z35,Z35⟩,⟨(R u71 Z1169 71),Z5954,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2454,Z7320,Z2454,Z2454⟩,Z3733⟩,⟨⟨(R u7 Z340 7),(R (R Z5430 u93 93) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1541 126),Z6134,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u62 Z2790 62),(R Z4119 u127 127)⟩,⟨⟨Z618,(R (R Z5568 u93 93) u117 117),Z618,Z618⟩,⟨Z1831,(R Z6316 u80 80),Z1831,Z1831⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4715 u117 117)⟩,⟨⟨Z917,(R (R Z5757 u107 107) u117 117),Z917,Z917⟩,⟨Z2061,Z6582,Z2061,Z2061⟩,Z3445,(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5186 u84 84) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u120 Z1223 120),(R Z5992 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2515 57),Z7574,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3782⟩,⟨⟨(R u1 Z404 1),Z5466,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1585,Z6184,Z1585,Z1585⟩,(R u120 (R u116 Z2917 116) 120),(R Z4219 u107 107)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5612,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u116 Z1858 116),(R Z6412 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u126 Z3204 126),(R Z4933 u117 117)⟩,⟨⟨(R u18 Z982 18),(R Z5784 u117 117),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6658,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3521,(R Z5092 u84 84)⟩⟩,⟨⟨⟨Z247,Z5256,Z247,Z247⟩,⟨Z1355,Z6032,Z1355,Z1355⟩,⟨(R u116 (R u99 Z2642 99) 116),(R Z7689 u28 28),(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,Z3835⟩,⟨⟨(R u76 Z479 76),Z5492,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6222 u47 47),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u121 Z2951 121),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u7 Z719 7),Z5638,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6460,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,Z3322,Z4985⟩,⟨⟨Z1076,(R (R Z5810 u107 107) u127 127),Z1076,Z1076⟩,⟨Z2243,(R Z6808 u28 28),Z2243,Z2243⟩,Z3575,(R Z5117 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5150 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1139 7),Z5845,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2316 u46 46) u47 47),Z7022,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3677⟩,⟨⟨(R u71 Z325 71),Z5305,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1393,Z6100,Z1393,Z1393⟩,Z2735,Z3880⟩,⟨⟨(R u76 Z588 76),(R (R Z5547 u93 93) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1760 u102 102),Z6278,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u57 Z3022 57),(R Z4627 u109 109)⟩,⟨⟨(R u1 Z830 1),Z5687,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u71 Z2013 71),(R Z6538 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3384,(R Z5034 u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1175 71),Z5964,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7339,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3739⟩,⟨⟨(R u7 Z344 7),Z5437,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1554,Z6148,Z1554,Z1554⟩,(R u126 Z2816 126),(R (R Z4135 u84 84) u93 93)⟩,⟨⟨Z625,(R (R Z5577 u93 93) u117 117),Z625,Z625⟩,⟨(R (R Z1842 u35 35) u52 52),(R Z6330 u80 80),(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,(R u116 Z3117 116),(R Z4904 u84 84)⟩,⟨⟨Z940,(R Z5763 u109 109),Z940,Z940⟩,⟨Z2074,(R Z6592 u47 47),Z2074,Z2074⟩,Z3470,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5216,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1235,Z6000,Z1235,Z1235⟩,⟨(R u121 Z2541 121),(R Z7591 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3787⟩,⟨⟨(R u65 Z424 65),Z5471,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6192,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u57 Z2939 57),Z4319⟩,⟨⟨Z696,(R Z5619 u107 107),Z696,Z696⟩,⟨(R u116 Z1863 116),Z6428,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u126 Z3208 126),Z4956⟩,⟨⟨Z1038,(R (R Z5790 u107 107) u109 109),Z1038,Z1038⟩,⟨Z2171,Z6672,Z2171,Z2171⟩,Z3528,(R (R Z5098 u84 84) u117 117)⟩⟩,⟨⟨⟨Z294,Z5270,Z294,Z294⟩,⟨Z1361,Z6040,Z1361,Z1361⟩,⟨(R u116 (R u99 Z2647 99) 116),(R Z7735 u28 28),(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,Z3858⟩,⟨⟨(R Z514 u12 12),Z5501,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6234 u80 80),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u121 Z2955 121),(R Z4439 u109 109)⟩,⟨⟨(R u71 Z746 71),(R Z5648 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u38 Z1928 38),Z6476,(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z3326,Z4996⟩,⟨⟨(R u18 Z1082 18),(R Z5817 u109 109),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2248,(R Z6843 u28 28),Z2248,Z2248⟩,Z3593,(R Z5121 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5155 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1146 7),(R Z5853 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2386 126),(R Z7132 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3707⟩,⟨⟨(R u71 Z332 71),(R Z5312 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u76 Z1439 76),(R Z6112 u80 80),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2743,Z3884⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5557 u93 93) u107 107),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R Z1764 u102 102),(R Z6298 u80 80),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u57 Z3032 57),(R Z4643 u109 109)⟩,⟨⟨(R u65 Z854 65),(R Z5694 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6551 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3413,(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z5176 u84 84),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1193,(R Z5972 u80 80),Z1193,Z1193⟩,⟨(R Z2501 u128 128),(R Z7367 u47 47),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3760⟩,⟨⟨(R u71 Z366 71),Z5444,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1560,(R Z6160 u47 47),Z1560,Z1560⟩,Z2839,(R Z4167 u84 84)⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5586 u93 93) u127 127),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u99 Z1848 99),(R (R Z6340 u47 47) u80 80),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4911 u84 84)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5770 u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u57 Z2089 57),Z6608,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3475,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5231 u93 93) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1254 57),Z6012,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z7596 u28 28),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3803⟩,⟨⟨Z436,(R (R Z5480 u107 107) u127 127),Z436,Z436⟩,⟨Z1614,Z6200,Z1614,Z1614⟩,(R u57 Z2943 57),(R Z4371 u93 93)⟩,⟨⟨(R Z702 u80 80),(R Z5626 u109 109),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u38 Z1874 38),Z6436,(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R (R Z3232 u47 47) u64 64),(R Z4962 u117 117)⟩,⟨⟨Z1047,(R Z5800 u107 107),Z1047,Z1047⟩,⟨Z2185,Z6686,Z2185,Z2185⟩,Z3550,(R (R (R Z5106 u84 84) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5279 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1372,Z6052,Z1372,Z1372⟩,⟨(R u116 Z2695 116),(R (R Z7745 u28 28) u47 47),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3862⟩,⟨⟨Z519,(R (R Z5512 u93 93) u107 107),Z519,Z519⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6246,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u121 Z2959 121),Z4473⟩,⟨⟨(R Z754 u80 80),Z5666,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u38 Z1936 38),Z6492,(R u38 Z1936 38),(R u38 Z1936 38)⟩,Z3351,(R Z5017 u117 117)⟩,⟨⟨(R Z1100 u30 30),(R Z5823 u109 109),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2256,Z6909,Z2256,Z2256⟩,Z3609,(R (R Z5126 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5159 u84 84) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1161 71),(R Z5864 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z7252 u28 28),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3715⟩,⟨⟨(R u7 Z336 7),(R Z5424 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1469 u30 30),Z6124,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u62 Z2777 62),(R Z4091 u109 109)⟩,⟨⟨Z599,(R (R (R Z5562 u93 93) u109 109) u117 117),Z599,Z599⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),(R Z6308 u80 80),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,(R u121 Z3048 121),(R Z4679 u117 117)⟩,⟨⟨(R u26 (R u18 Z879 18) 26),(R Z5703 u117 117),(R u26 (R u18 Z879 18) 26),(R u26 (R u18 Z879 18) 26)⟩,⟨Z2035,(R Z6566 u28 28),Z2035,Z2035⟩,Z3425,(R Z5050 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5181 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1207 u56 56),Z5984,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R Z7447 u28 28) u80 80),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3775⟩,⟨⟨(R u1 Z389 1),(R Z5450 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1571,Z6172,Z1571,Z1571⟩,(R (R Z2877 u117 117) u127 127),(R Z4199 u93 93)⟩,⟨⟨Z654,(R Z5594 u117 117),Z654,Z654⟩,⟨(R u116 (R u99 Z1852 99) 116),Z6404,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z4915 u84 84)⟩,⟨⟨(R Z969 u67 67),Z5777,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u121 Z2119 121),Z6626,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3503,(R (R Z5072 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5245,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z6020 u47 47),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2626,(R Z7646 u28 28),Z2626,Z2626⟩,Z3823⟩,⟨⟨(R u26 Z460 26),(R Z5486 u109 109),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1637,Z6214,Z1637,Z1637⟩,(R u57 Z2947 57),(R (R Z4391 u93 93) u109 109)⟩,⟨⟨(R u7 Z707 7),(R (R Z5631 u109 109) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1888,Z6448,Z1888,Z1888⟩,Z3318,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R Z1072 u117 117),(R Z5805 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2193,Z6698,Z2193,Z2193⟩,Z3569,(R (R (R Z5111 u84 84) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5288 u109 109) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1379,Z6068,Z1379,Z1379⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7771,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3868⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z5517 u93 93) u117 117),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1712,(R Z6256 u28 28),Z1712,Z1712⟩,(R u121 Z2963 121),Z4567⟩,⟨⟨(R Z780 u12 12),(R Z5673 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R u38 Z1949 38) u46 46),Z6512,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,Z3357,(R Z5022 u107 107)⟩,⟨⟨(R Z1125 u82 82),(R (R Z5833 u109 109) u117 117),(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨(R u76 Z2281 76),(R Z6929 u47 47),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3615,(R Z5131 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24013 ok24013)
