import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s26752 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035933476472012864) (lf 90117) (lf 90117)) (node (lf 7046750217) (lf 125351439925306) (lf 7046750217) (lf 7046750217)) (node (lf 14295916739) (lf 882780300735184904) (lf 14295916739) (lf 14295916739)) (node (lf 3326221) (lf 130854232637544) (lf 3326221) (lf 3326221))) (node (node (lf 109960827576454) (lf 1026906483658555416) (lf 109960827576454) (lf 109960827576454)) (node (lf 11215908654132681342992) (lf 9372062992111659581512) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 120960373571738) (lf 7305793435686459179020) (lf 120960373571738) (lf 120960373571738)) (lf 3350935)) (node (node (lf 12013723795) (lf 136347495776280) (lf 12013723795) (lf 12013723795)) (node (lf 106115691389105) (lf 1103475378200330276) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500755017) (lf 738672809240461334) (lf 66527500755017) (lf 66527500755017)) (lf 3506547)) (node (node (lf 990895282651824268) (lf 8412580083304722071596) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 57729259986953) (lf 7674512142180183867400) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523817079) (lf 972867686445547556) (lf 8523817079) (lf 8523817079)) (lf 85771235803164))) (node (node (node (lf 1597573) (lf 7114162187) (lf 1597573) (lf 1597573)) (node (lf 95669055742090) (lf 1026926274868248640) (lf 95669055742090) (lf 95669055742090)) (node (lf 9003002018649834406084) (lf 6051198665889813790732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293463) (lf 972891875701358672) (lf 3293463) (lf 3293463))) (node (node (lf 86321394720901) (lf 105557411708952) (lf 86321394720901) (lf 86321394720901)) (node (lf 169328146415636) (lf 1035944469373567060) (lf 169328146415636) (lf 169328146415636)) (node (lf 6913040483) (lf 7674521155976508391444) (lf 6913040483) (lf 6913040483)) (lf 3457353)) (node (node (lf 954848892909928580) (lf 7379562406379015110684) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235342531) (lf 134701315325990) (lf 15235342531) (lf 15235342531)) (node (lf 7315693645) (lf 1071939182069088278) (lf 7315693645) (lf 7315693645)) (lf 3506557)) (node (node (lf 14966841503) (lf 1035922479140929580) (lf 14966841503) (lf 14966841503)) (node (lf 114912455614601) (lf 6272586614173472079880) (lf 114912455614601) (lf 114912455614601)) (node (lf 206716307046488) (lf 999900283486847014) (lf 206716307046488) (lf 206716307046488)) (lf 954857684640038923))) (node (node (node (lf 1409392645) (lf 125353386082390) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 1026926275271098432) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973401685) (lf 7674521151578461880332) (lf 5973401685) (lf 5973401685)) (lf 3309863)) (node (node (lf 1302663) (lf 105560230330392) (lf 1302663) (lf 1302663)) (node (lf 1107989974287270038) (lf 1144039658134257764) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 13134568224772871192612) (lf 6493992585651732906004) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3473749)) (node (node (lf 5972893719) (lf 1026906483658948636) (lf 5972893719) (lf 5972893719)) (node (lf 125907571876035) (lf 972886379418288198) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906513073) (lf 7674593222366639472676) (lf 15906513073) (lf 15906513073)) (lf 9060171800)) (node (node (lf 15235063971) (lf 1144008871808679980) (lf 15235063971) (lf 15235063971)) (node (lf 12175328513094792527882) (lf 828753600028393480) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1810621) (lf 972878685991010346) (lf 1810621) (lf 1810621)) (lf 9328754746))) (node (node (node (lf 73735) (lf 1117019160485757030) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 954873079279550536) (lf 4228243495) (lf 4228243495)) (node (lf 8120901657) (lf 828753600296828940) (lf 8120901657) (lf 8120901657)) (lf 3244337)) (node (node (lf 14026940557) (lf 116554004594712) (lf 14026940557) (lf 14026940557)) (node (lf 35738356244527) (lf 1103492968776024076) (lf 35738356244527) (lf 35738356244527)) (node (lf 108203214782563847118798886) (lf 855765300040679444) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506533)) (node (node (lf 1946378261) (lf 9371981903129110954012) (lf 1946378261) (lf 1946378261)) (node (lf 127007083520195) (lf 7010393326728413020168) (lf 127007083520195) (lf 127007083520195)) (node (lf 13651140118577370775602) (lf 792723701350400036) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 9329000472)) (node (node (lf 125355869642914) (lf 1144024264971190330) (lf 125355869642914) (lf 125355869642914)) (node (lf 5302214727) (lf 7010555456314998652936) (lf 5302214727) (lf 5302214727)) (node (lf 3227907) (lf 891817192172601406) (lf 3227907) (lf 3227907)) (lf 136348770959418)))) (node (node (node (node (lf 155655) (lf 1116998268757737483) (lf 155655) (lf 155655)) (node (lf 7046832137) (lf 139646433312826) (lf 7046832137) (lf 7046832137)) (node (lf 1744981) (lf 891787499989942280) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 7969930296323065118788) (lf 3260687) (lf 3260687))) (node (node (lf 221195) (lf 1144000075715018776) (lf 221195) (lf 221195)) (node (lf 12953460909) (lf 1144030862041055308) (lf 12953460909) (lf 12953460909)) (node (lf 14832803997) (lf 891789699013197836) (lf 14832803997) (lf 14832803997)) (lf 3522881)) (node (node (lf 7748434236364146507923) (lf 774704902915325980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115624272048) (lf 1103489671851704356) (lf 106115624272048) (lf 106115624272048)) (node (lf 7047258185) (lf 8191102048734865047574) (lf 7047258185) (lf 7047258185)) (lf 3424633)) (node (node (lf 516127) (lf 9371810775139363586092) (lf 516127) (lf 516127)) (node (lf 57730333745221) (lf 6051207670890045292552) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523800663) (lf 828755801064947750) (lf 8523800663) (lf 8523800663)) (lf 1035913685531148316))) (node (node (node (lf 1204363) (lf 136348770959436) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 1144019866924712000) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834291348) (lf 828743704692031500) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244315)) (node (node (lf 774698310208405636) (lf 5771837464) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819308711) (lf 9150621005030519259220) (lf 12819308711) (lf 12819308711)) (node (lf 15369789635) (lf 6051225691885624573972) (lf 15369789635) (lf 15369789635)) (lf 3244363)) (node (node (lf 116558702747780) (lf 8486367050803601473564) (lf 116558702747780) (lf 116558702747780)) (node (lf 1613893) (lf 1103503966308384816) (lf 1613893) (lf 1613893)) (node (lf 1941677) (lf 828753601236353050) (lf 1941677) (lf 1941677)) (lf 3408255)) (node (node (lf 532505) (lf 8412670155297269645356) (lf 532505) (lf 532505)) (node (lf 119310502109321) (lf 6493992579054663139336) (lf 119310502109321) (lf 119310502109321)) (node (lf 1121531563521802424) (lf 8191246172719034187814) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 94565113888779))) (node (node (node (lf 4630683653) (lf 136348770959446) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486564) (lf 1116998268758081600) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5973401673) (lf 7305604284502109274124) (lf 5973401673) (lf 5973401673)) (lf 3162411)) (node (node (lf 1187857) (lf 954873077803057176) (lf 1187857) (lf 1187857)) (node (lf 16711688377) (lf 134702523547656) (lf 16711688377) (lf 16711688377)) (node (lf 1099008066820260036) (lf 6494001592850987663380) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3424599)) (node (node (lf 48929945329673) (lf 8412670146501176623132) (lf 48929945329673) (lf 48929945329673)) (node (lf 125907571875973) (lf 1103500669920936016) (lf 125907571875973) (lf 125907571875973)) (node (lf 15973613744) (lf 828755800930730020) (lf 15973613744) (lf 15973613744)) (lf 105562444922904)) (node (node (lf 12013887651) (lf 954868679756480570) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 7453232278088559411208) (lf 44535388921869) (lf 44535388921869)) (node (lf 14093884496544902529086) (lf 909820590197129258) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 9060401210))) (node (node (node (lf 1122439) (lf 136348502524010) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 109958277021768) (lf 11879702695) (lf 11879702695)) (node (lf 14564360392) (lf 828755799320117260) (lf 14564360392) (lf 14564360392)) (lf 3424565)) (node (node (lf 936845489248239752) (lf 1117009263874179096) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11732696719070832476190) (lf 1103472078591655956) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 135805726941351) (lf 8191246162823429537812) (lf 135805726941351) (lf 135805726941351)) (lf 3457383)) (node (node (lf 1279038238836817932) (lf 900814488306401324) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 126457260597382) (lf 7674476113383164837896) (lf 126457260597382) (lf 126457260597382)) (node (lf 2007219) (lf 999900283352629284) (lf 2007219) (lf 2007219)) (lf 136348770959384)) (node (node (lf 125355869642884) (lf 126450682921018) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731143) (lf 8781442887394336833544) (lf 7449731143) (lf 7449731143)) (node (lf 3514795) (lf 972885284000301124) (lf 3514795) (lf 3514795)) (lf 900825483422728203)))) (node (node (node (node (lf 286739) (lf 109960223178824) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 900825484362317888) (lf 1400875) (lf 1400875)) (node (lf 1531272257522515988) (lf 8191291192222633558024) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195157) (lf 7969930297422576746566) (lf 3195157) (lf 3195157))) (node (node (lf 1269899) (lf 94563100622872) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 125351439925324) (lf 1466419) (lf 1466419)) (node (lf 17114587295) (lf 972854492306014220) (lf 17114587295) (lf 17114587295)) (lf 3227973)) (node (node (lf 46731190542357) (lf 774704904928591900) (lf 46731190542357) (lf 46731190542357)) (node (lf 5033730115) (lf 1103512761596231716) (lf 5033730115) (lf 5033730115)) (node (lf 109412288176133265261609034) (lf 101165136936982) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539321)) (node (node (lf 6375596059) (lf 8412616112101741101100) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852041) (lf 7010438362724686807048) (lf 48933703852041) (lf 48933703852041)) (node (lf 2040055) (lf 7453277330577507614758) (lf 2040055) (lf 2040055)) (lf 94561892663307))) (node (node (node (lf 1597587) (lf 116557561380948) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 954868681233039424) (lf 26941055082509) (lf 26941055082509)) (node (lf 47834326425623) (lf 7453151215494289850380) (lf 47834326425623) (lf 47834326425623)) (lf 3490077)) (node (node (lf 647199) (lf 136347495383064) (lf 647199) (lf 647199)) (node (lf 12819259559) (lf 1117018059967332438) (lf 12819259559) (lf 12819259559)) (node (lf 1035953273856082082) (lf 7010456383720266088468) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3457357)) (node (node (lf 10256777031044749778950) (lf 900805692481929244) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 55530505183301) (lf 118759604838488) (lf 55530505183301) (lf 55530505183301)) (node (lf 13503516619794991923246) (lf 891813891624452122) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3539327)) (node (node (lf 2617548835) (lf 1144008871808516140) (lf 2617548835) (lf 2617548835)) (node (lf 972888033719779464) (lf 7305649318299359805448) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1007675) (lf 972868785957175334) (lf 1007675) (lf 1007675)) (lf 1144008872412823596))) (node (node (node (lf 13221568645) (lf 125351439925259) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 109956934762568) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526426882073) (lf 6272631652368769122316) (lf 66526426882073) (lf 66526426882073)) (lf 3326251)) (node (node (lf 5435957261) (lf 109958276907032) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957909018) (lf 134699302060040) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1099008066820014244) (lf 747678908983590932) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3375457)) (node (node (lf 10404098780955983101962) (lf 9371900838335818137628) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1026930679425286276) (lf 134705073422430) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 974931) (lf 7969759141945038684196) (lf 974931) (lf 974931)) (lf 116557292929048)) (node (node (lf 3020202019) (lf 1116998268757737530) (lf 3020202019) (lf 3020202019)) (node (lf 59928820162573) (lf 8781397851398063046664) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773386943) (lf 7305793455477668479024) (lf 140203773386943) (lf 140203773386943)) (lf 125353654517818))) (node (node (node (lf 1122313) (lf 1144050653854679160) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 1026930673317609544) (lf 12819226795) (lf 12819226795)) (node (lf 136354006204616) (lf 765688909446594572) (lf 136354006204616) (lf 136354006204616)) (lf 3359035)) (node (node (lf 3422724115) (lf 136347495612440) (lf 3422724115) (lf 3422724115)) (node (lf 140200686117039) (lf 1103500665894404116) (lf 140200686117039) (lf 140200686117039)) (node (lf 1108016365720846502) (lf 936830093333495828) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457387)) (node (node (lf 121506572230797) (lf 1035922479140782124) (lf 121506572230797) (lf 121506572230797)) (node (lf 48933166964805) (lf 6051198663690790535176) (lf 48933166964805) (lf 48933166964805)) (node (lf 1859795) (lf 7674728330355460833316) (lf 1859795) (lf 1859795)) (lf 85771235573788)) (node (node (lf 15503515811) (lf 116554004594746) (lf 15503515811) (lf 15503515811)) (node (lf 12396576851988690042896) (lf 972878683709308936) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3227913) (lf 1071965575314260038) (lf 3227913) (lf 3227913)) (lf 954868679756480519)))) (node (node (node (node (lf 1106053) (lf 116557561364556) (lf 1106053) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 9150485886046581620800) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311307530389) (lf 999873891047030792) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162391) (lf 999907975907491910) (lf 3162391) (lf 3162391))) (node (node (lf 42334217805837) (lf 1035922479140667416) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466531) (lf 136347495776332) (lf 1466531) (lf 1466531)) (node (lf 778321) (lf 6272568606372032331796) (lf 778321) (lf 778321)) (lf 3227975)) (node (node (lf 83418980732527781374738436) (lf 1026906483658801180) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 14161584323) (lf 1103489671985922086) (lf 14161584323) (lf 14161584323)) (node (lf 1941613) (lf 7674755344256643710998) (lf 1941613) (lf 1941613)) (lf 3391869)) (node (node (lf 12819095707) (lf 9371846803936382615596) (lf 12819095707) (lf 12819095707)) (node (lf 114912455614661) (lf 8191029983444245594120) (lf 114912455614661) (lf 114912455614661)) (node (lf 2039929) (lf 891813892429758502) (lf 2039929) (lf 2039929)) (lf 900814488306286603))) (node (node (node (lf 872488965) (lf 1117009264881107028) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 1035933474257289280) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151174) (lf 666609717644263436) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162407)) (node (node (lf 1302673) (lf 954868679756480536) (lf 1302673) (lf 1302673)) (node (lf 16577454247) (lf 136347495776342) (lf 16577454247) (lf 16577454247)) (node (lf 59930162274341) (lf 7969687075554907602964) (lf 59930162274341) (lf 59930162274341)) (lf 3244369)) (node (node (lf 1677910037) (lf 900805694495195164) (lf 1677910037) (lf 1677910037)) (node (lf 97926090784102505085681668) (lf 1103496271069052996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 139654017630382) (lf 6494001601647080685604) (lf 139654017630382) (lf 139654017630382)) (lf 85763786211339)) (node (node (lf 6644097059) (lf 9371972904725949218860) (lf 6644097059) (lf 6644097059)) (node (lf 58829174317131) (lf 738665112659066888) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007261) (lf 7305703380186586021930) (lf 2007261) (lf 2007261)) (lf 105562444922938))) (node (node (node (lf 11074183301) (lf 1144039658738401380) (lf 11074183301) (lf 11074183301)) (node (lf 7449485359) (lf 1117002666804346952) (lf 7449485359) (lf 7449485359)) (node (lf 66526426865737) (lf 7453223273088327909388) (lf 66526426865737) (lf 66526426865737)) (lf 3457325)) (node (node (lf 663569) (lf 125351037075480) (lf 663569) (lf 663569)) (node (lf 12953559197) (lf 1103472078054785036) (lf 12953559197) (lf 12953559197)) (node (lf 57731273252903) (lf 7969786154746709934100) (lf 57731273252903) (lf 57731273252903)) (lf 3514795)) (node (node (lf 10537361555) (lf 1116978477548617756) (lf 10537361555) (lf 10537361555)) (node (lf 56630687899719) (lf 6051162634893771505672) (lf 56630687899719) (lf 56630687899719)) (node (lf 1007667) (lf 7010555471708161441828) (lf 1007667) (lf 1007667)) (lf 125353386082328)) (node (node (lf 6778363941) (lf 109956934729786) (lf 6778363941) (lf 6778363941)) (node (lf 12249124496039062568972) (lf 7305676339897124077576) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 140203706269886) (lf 891809490222497840) (lf 140203706269886) (lf 140203706269886)) (lf 7114014731))) (node (node (node (lf 79174032212100) (lf 864776894657298456) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040583343) (lf 9150620998433449492552) (lf 16040583343) (lf 16040583343)) (node (lf 14966939803) (lf 7969786150348663422988) (lf 14966939803) (lf 14966939803)) (lf 3506491)) (node (node (lf 10403094675) (lf 1117018059967332376) (lf 10403094675) (lf 10403094675)) (node (lf 1144019871287591070) (lf 134700241584150) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 9076870067985174806694) (lf 6125012669280108625942) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342703)) (node (node (lf 990878240020267148) (lf 7379562415175108132908) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729796874311) (lf 828743704423596040) (lf 57729796874311) (lf 57729796874311)) (node (lf 2040053) (lf 891802893152731172) (lf 2040053) (lf 2040053)) (lf 900805696709787676)) (node (node (lf 2617548809) (lf 125351037157434) (lf 2617548809) (lf 2617548809)) (node (lf 5839167571) (lf 7305793433487435923464) (lf 5839167571) (lf 5839167571)) (node (lf 3195149) (lf 114361558171728) (lf 3195149) (lf 3195149)) (lf 105558888153099))))) (node (node (node (node (node (lf 155653) (lf 1035933476740448320) (lf 155653) (lf 155653)) (node (lf 3288637449) (lf 1117018059967332410) (lf 3288637449) (lf 3288637449)) (node (lf 14295916691) (lf 7674737322161552801800) (lf 14295916691) (lf 14295916691)) (node (lf 3162383) (lf 7674737355146901635140) (lf 3162383) (lf 3162383))) (node (node (lf 109960827576452) (lf 1035913683047514136) (lf 109960827576452) (lf 109960827576452)) (node (lf 106114751783085) (lf 116554004594764) (lf 106114751783085) (lf 106114751783085)) (node (lf 122059885199514) (lf 7674728317161321299980) (lf 122059885199514) (lf 122059885199514)) (lf 3375425)) (node (node (lf 14161207443) (lf 139646433312792) (lf 14161207443) (lf 14161207443)) (node (lf 106115557171377) (lf 1103478676735262756) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121032807) (lf 6494001593950499291158) (lf 8121032807) (lf 8121032807)) (lf 3252619)) (node (node (lf 1302559) (lf 8486367059599694495788) (lf 1302559) (lf 1302559)) (node (lf 48933703852101) (lf 7969660047360073564168) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121147495) (lf 999889284209819684) (lf 8121147495) (lf 8121147495)) (lf 1026906486007955484))) (node (node (node (lf 1204359) (lf 9329000524) (lf 1204359) (lf 1204359)) (node (lf 94569476931722) (lf 1035933474257207360) (lf 94569476931722) (lf 94569476931722)) (node (lf 9003002018649834406036) (lf 6124985642184786214924) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326231) (lf 999913473465630800) (lf 3326231) (lf 3326231))) (node (node (lf 95118293082253) (lf 109955995090968) (lf 95118293082253) (lf 95118293082253)) (node (lf 20669825044) (lf 116555346788436) (lf 20669825044) (lf 20669825044)) (node (lf 7181475939) (lf 7969669061156398088212) (lf 7181475939) (lf 7181475939)) (lf 3490121)) (node (node (lf 116558702747794) (lf 864776895462899740) (lf 116558702747794) (lf 116558702747794)) (node (lf 14161633475) (lf 1103512761730449446) (lf 14161633475) (lf 14161633475)) (node (lf 7315693613) (lf 6272631660065350516762) (lf 7315693613) (lf 7315693613)) (lf 3539325)) (node (node (lf 4362313753) (lf 94565114150956) (lf 4362313753) (lf 4362313753)) (node (lf 119310502125705) (lf 7305604282303086018568) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905775325369) (lf 101166210678822) (lf 136905775325369) (lf 136905775325369)) (lf 94563771711499))) (node (node (node (lf 2483134469) (lf 126452897726550) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 9371972915721065496640) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106603593) (lf 6125012663782550487052) (lf 48934106603593) (lf 48934106603593)) (lf 3375401)) (node (node (lf 1433735) (lf 1116998268757737496) (lf 1433735) (lf 1433735)) (node (lf 1107986675349635222) (lf 9372063008604333998182) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 13134568226422339960868) (lf 7969732111551181389844) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3490133)) (node (node (lf 48929945346057) (lf 1035913683047907356) (lf 48929945346057) (lf 48929945346057)) (node (lf 125908377182403) (lf 134703462809670) (lf 125908377182403) (lf 125908377182403)) (node (lf 15973843152) (lf 8191102056431446442020) (lf 15973843152) (lf 15973843152)) (lf 9328607256)) (node (node (lf 11476983971) (lf 9372062976718496792620) (lf 11476983971) (lf 11476983971)) (node (lf 13624688778) (lf 7010510420318724866056) (lf 13624688778) (lf 13624688778)) (node (lf 134156258083004) (lf 101166479114282) (lf 134156258083004) (lf 134156258083004)) (lf 116557292929082))) (node (node (node (lf 188423) (lf 1117019160754192486) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 9150539933640156676168) (lf 7449468967) (lf 7449468967)) (node (lf 66526426767385) (lf 7453232280287582666764) (lf 66526426767385) (lf 66526426767385)) (lf 3309873)) (node (node (lf 11879456905) (lf 1026937269984591896) (lf 11879456905) (lf 11879456905)) (node (lf 35738356244511) (lf 1103496267310956556) (lf 35738356244511) (lf 35738356244511)) (node (lf 131407143526567) (lf 7453367392674450538516) (lf 131407143526567) (lf 131407143526567)) (lf 3539301)) (node (node (lf 1946378253) (lf 1116978477548781596) (lf 1946378253) (lf 1946378253)) (node (lf 109964519030918) (lf 7231754255613330292744) (lf 109964519030918) (lf 109964519030918)) (node (lf 2023669) (lf 8781442902787499622436) (lf 2023669) (lf 2023669)) (lf 136347495104519)) (node (node (lf 1026915284114751620) (lf 116553870311482) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 7305703361494888349704) (lf 6375989323) (lf 6375989323)) (node (lf 3318163) (lf 972881985465417790) (lf 3318163) (lf 3318163)) (lf 139647037456442)))) (node (node (node (node (lf 155659) (lf 1116998270033264704) (lf 155659) (lf 155659)) (node (lf 1333091880531165192) (lf 1144050653250650170) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 46734814781461) (lf 8781541966586139164680) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293455) (lf 936856481612562500) (lf 3293455) (lf 3293455))) (node (node (lf 352267) (lf 94561892663320) (lf 352267) (lf 352267)) (node (lf 11879686289) (lf 136347495612492) (lf 11879686289) (lf 11879686289)) (node (lf 1826911) (lf 7969903243938975268876) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 1220629) (lf 7822194192156302082076) (lf 1220629) (lf 1220629)) (node (lf 106115490054320) (lf 1103492970386636836) (lf 106115490054320) (lf 106115490054320)) (node (lf 8121032777) (lf 747680008495218710) (lf 8121032777) (lf 8121032777)) (lf 3449251)) (node (node (lf 778271) (lf 900814488574951468) (lf 778271) (lf 778271)) (node (lf 48933166948361) (lf 6124994647185017716744) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798679) (lf 765703203097755686) (lf 7986798679) (lf 7986798679)) (lf 1116978477548142603))) (node (node (node (lf 1335435) (lf 139647037456460) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 954868679890862144) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775721031) (lf 7010429357724455305228) (lf 52232775721031) (lf 52232775721031)) (lf 3277083)) (node (node (lf 774704907479523466) (lf 125351036928024) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819308695) (lf 1117009263874359380) (lf 12819308695) (lf 12819308695)) (node (lf 15369789603) (lf 6125012668180596998164) (lf 15369789603) (lf 15369789603)) (lf 3293515)) (node (node (lf 1237015) (lf 864776897476165660) (lf 1237015) (lf 1237015)) (node (lf 46734412128323) (lf 134703731900490) (lf 46734412128323) (lf 46734412128323)) (node (lf 15906676909) (lf 6494019610548032061466) (lf 15906676909) (lf 15906676909)) (lf 3441023)) (node (node (lf 532497) (lf 954857686116761644) (lf 532497) (lf 532497)) (node (lf 119311039013001) (lf 828752500516749320) (lf 119311039013001) (lf 119311039013001)) (node (lf 136905573990584) (lf 891803992664358950) (lf 136905573990584) (lf 136905573990584)) (lf 94567328989228))) (node (node (node (lf 9463472261) (lf 139647037456470) (lf 9463472261) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 1144019866924957760) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8120901719) (lf 7453178237092054122508) (lf 8120901719) (lf 8120901719)) (lf 3195179)) (node (node (lf 1140957193) (lf 109956934729752) (lf 1140957193) (lf 1140957193)) (node (lf 16644571321) (lf 1103489669972656136) (lf 16644571321) (lf 16644571321)) (node (lf 1099008066820260004) (lf 828753600833699860) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490135)) (node (node (lf 5972893705) (lf 8486457122796149047324) (lf 5972893705) (lf 5972893705)) (node (lf 125908377182341) (lf 972891876976427088) (lf 125908377182341) (lf 125908377182341)) (node (lf 15839396016) (lf 7305676355290286866468) (lf 15839396016) (lf 15839396016)) (lf 109960223064088)) (node (node (lf 15235113123) (lf 1026926274868150330) (lf 15235113123) (lf 15235113123)) (node (lf 59928551710789) (lf 7674593206973476683784) (lf 59928551710789) (lf 59928551710789)) (node (lf 14093884496544902398014) (lf 972870984980430890) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 9328836666))) (node (node (node (lf 1237127) (lf 136347495776267) (lf 1237127) (lf 1237127)) (node (lf 12819243183) (lf 1117002666804428872) (lf 12819243183) (lf 12819243183)) (node (lf 16644776148) (lf 7305676342096147333132) (lf 16644776148) (lf 16644776148)) (lf 3473717)) (node (node (lf 1204243) (lf 1144030862041055256) (lf 1204243) (lf 1204243)) (node (lf 12953575599) (lf 134702523645972) (lf 12953575599) (lf 12953575599)) (node (lf 131407143297191) (lf 891794097059708948) (lf 131407143297191) (lf 131407143297191)) (lf 3359083)) (node (node (lf 86322065875085) (lf 94563100737580) (lf 86322065875085) (lf 86322065875085)) (node (lf 126457193447558) (lf 630578721601978376) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023651) (lf 101166076461092) (lf 2023651) (lf 2023651)) (lf 139647037456408)) (node (node (lf 1368103) (lf 7114162234) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 882806691161735176) (lf 7449862223) (lf 7449862223)) (node (lf 3383707) (lf 107764488405060) (lf 3383707) (lf 3383707)) (lf 900825487919087680)))) (node (node (node (node (lf 548883) (lf 1117002667811340360) (lf 548883) (lf 548883)) (node (lf 58826892337187) (lf 8412616123096857378880) (lf 58826892337187) (lf 58826892337187)) (node (lf 1531270608053633044) (lf 936823496263729160) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227925) (lf 936857581124190278) (lf 3227925) (lf 3227925))) (node (node (lf 1400971) (lf 954857684640038936) (lf 1400971) (lf 1400971)) (node (lf 483379) (lf 1117018059967332428) (lf 483379) (lf 483379)) (node (lf 17047478430) (lf 1071933684510949388) (lf 17047478430) (lf 17047478430)) (lf 3342661)) (node (node (lf 5704458261) (lf 9150359765465805717532) (lf 5704458261) (lf 5704458261)) (node (lf 5033746499) (lf 1103475378334548006) (lf 5033746499) (lf 5033746499)) (node (lf 109412288176133265261609002) (lf 7453367393773962166294) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3187075)) (node (node (lf 4228112407) (lf 8486403088396713525292) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874249) (lf 7305586267904576503816) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114783975) (lf 792724800862027814) (lf 17114783975) (lf 17114783975)) (lf 94567328596012))) (node (node (node (lf 1597603) (lf 1026937272601968724) (lf 1597603) (lf 1597603)) (node (lf 11068532859376786292772) (lf 9150539929242110165056) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232641372183) (lf 7674512144379207122956) (lf 52232641372183) (lf 52232641372183)) (lf 3178785)) (node (node (lf 81605370723245044590002182) (lf 139646432919576) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819259543) (lf 1144039658134208598) (lf 12819259543) (lf 12819259543)) (node (lf 1876069) (lf 7305604288900155785236) (lf 1876069) (lf 1876069)) (lf 3490125)) (node (node (lf 10256777031044682629126) (lf 7822320292945868685340) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 55531042054213) (lf 134705074077790) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114718439) (lf 972878684917268506) (lf 17114718439) (lf 17114718439)) (lf 85771235328007)) (node (node (lf 2885984291) (lf 8486529189186280128556) (lf 2885984291) (lf 2885984291)) (node (lf 972891882211819656) (lf 7453223270889304653832) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1007725) (lf 999890383721447462) (lf 1007725) (lf 1007725)) (lf 1144008871808172043))) (node (node (node (lf 10000375941) (lf 1117018060974129252) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 1026930672914759752) (lf 1433647) (lf 1433647)) (node (lf 5973385289) (lf 6493992581253686394892) (lf 5973385289) (lf 5973385289)) (lf 3375405)) (node (node (lf 139273) (lf 1117002666804314136) (lf 139273) (lf 139273)) (node (lf 11585104751532957843482) (lf 1103463281961631756) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892455) (lf 6494019607249497178132) (lf 1892455) (lf 1892455)) (lf 3408225)) (node (node (lf 10404224882845128286218) (lf 1026906483659030556) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1026937276495052932) (lf 134706147213416) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 974899) (lf 8191120070829955956772) (lf 974899) (lf 974899)) (lf 116557561364504)) (node (node (lf 368677) (lf 1144019866924613690) (lf 368677) (lf 368677)) (node (lf 59928551661581) (lf 6494019600652427411464) (lf 59928551661581) (lf 59928551661581)) (node (lf 140204243271902) (lf 7674728336952530599984) (lf 140204243271902) (lf 140204243271902)) (lf 126452897726522))) (node (node (node (lf 4899151881) (lf 1144050654123114616) (lf 4899151881) (lf 4899151881)) (node (lf 16040452267) (lf 9150611991234194735176) (lf 16040452267) (lf 16040452267)) (node (lf 14967087315) (lf 828759097855049740) (lf 14967087315) (lf 14967087315)) (lf 3391803)) (node (node (lf 5570207763) (lf 139646433148952) (lf 5570207763) (lf 5570207763)) (node (lf 140200686117023) (lf 972858891627593748) (lf 140200686117023) (lf 140200686117023)) (node (lf 1071983720075411622) (lf 8191327227616722354196) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3506539)) (node (node (lf 103914386137229) (lf 94565114003500) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259987013) (lf 6124985639985762959368) (lf 57729259987013) (lf 57729259987013)) (node (lf 1859763) (lf 882795693897973796) (lf 1859763) (lf 1859763)) (lf 864776899422322716)) (node (node (lf 15503581351) (lf 1026937269984591930) (lf 15503581351) (lf 15503581351)) (node (lf 14027399313) (lf 101164197412872) (lf 14027399313) (lf 14027399313)) (node (lf 3260681) (lf 972888582535184458) (lf 3260681) (lf 3260681)) (lf 954868683179196480)))) (node (node (node (node (lf 1138821) (lf 9060401228) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 9371846814931498893376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510599237829) (lf 1071931485487693832) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211543) (lf 8781650087062056714310) (lf 3211543) (lf 3211543))) (node (node (lf 80999653353768227677749252) (lf 94565113888792) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466515) (lf 139646433312844) (lf 1466515) (lf 1466515)) (node (lf 729169) (lf 6493929535256949604372) (lf 729169) (lf 729169)) (lf 3260743)) (node (node (lf 117108525670547) (lf 1035913683047759900) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235326147) (lf 1103490771497566246) (lf 15235326147) (lf 15235326147)) (node (lf 7315742821) (lf 936831192845123606) (lf 7315742821) (lf 7315742821)) (lf 3416479)) (node (node (lf 14966579355) (lf 954857684640301100) (lf 14966579355) (lf 14966579355)) (node (lf 119310502125765) (lf 675614717875765256) (lf 119310502125765) (lf 119310502125765)) (node (lf 1693419988264484952) (lf 909828290939273254) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 94567060308012))) (node (node (node (lf 1409359877) (lf 1117009263874179083) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 105560230510656) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151126) (lf 8781316788803793485836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211559)) (node (node (lf 1433745) (lf 105558888153112) (lf 1433745) (lf 1433745)) (node (lf 16577454231) (lf 1144050653250650198) (lf 16577454231) (lf 16577454231)) (node (lf 13134568226422340206660) (lf 693635713455046676) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3342673)) (node (node (lf 13745439023113) (lf 9150485866255372320796) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681079912863791333380) (lf 1103500669115629636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040960209) (lf 828753601907441700) (lf 16040960209) (lf 16040960209)) (lf 85771235328024)) (node (node (lf 11208532131) (lf 9150620983040286703660) (lf 11208532131) (lf 11208532131)) (node (lf 12175202411205714526218) (lf 8781388844198808289288) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2007229) (lf 7453277332776530870314) (lf 2007229) (lf 2007229)) (lf 109960223064122))) (node (node (node (lf 13221666949) (lf 1144039658134208523) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 954873077937373256) (lf 3154468903) (lf 3154468903)) (node (lf 66526426865689) (lf 7969732107153134878732) (lf 66526426865689) (lf 66526426865689)) (lf 3506477)) (node (node (lf 5436219409) (lf 7114162200) (lf 5436219409) (lf 5436219409)) (node (lf 12684992669) (lf 1103473177566429196) (lf 12684992669) (lf 12684992669)) (node (lf 61029808365639) (lf 792714905257377812) (lf 61029808365639) (lf 61029808365639)) (lf 3391845)) (node (node (lf 10671579283) (lf 1144000075715493916) (lf 10671579283) (lf 10671579283)) (node (lf 98530627489893313900199942) (lf 6124949611188743929864) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811091) (lf 7305703376888051138596) (lf 811091) (lf 811091)) (lf 125353654517784)) (node (node (lf 125905692565667) (lf 1026930672914726970) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465227) (lf 7453250292487068925960) (lf 5436465227) (lf 5436465227)) (node (lf 3162371) (lf 936845486496284720) (lf 3162371) (lf 3162371)) (lf 9329000506))) (node (node (node (lf 900799099506311300) (lf 900805692213133336) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450033) (lf 9371981927318366765128) (lf 1450033) (lf 1450033)) (node (lf 122060556353738) (lf 792710507210866700) (lf 122060556353738) (lf 122060556353738)) (lf 3522875)) (node (node (lf 12013707411) (lf 1144039658134208536) (lf 12013707411) (lf 12013707411)) (node (lf 1581121) (lf 1103472078994309146) (lf 1581121) (lf 1581121)) (node (lf 66527500755045) (lf 6493992586751244533782) (lf 66527500755045) (lf 66527500755045)) (lf 3482023)) (node (node (lf 990895282651873428) (lf 864785691555921964) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 44535120453641) (lf 7010429355525432049672) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007269) (lf 7674755351953225105444) (lf 2007269) (lf 2007269)) (lf 954848891969896476)) (node (node (lf 7046750245) (lf 7114244154) (lf 7046750245) (lf 7046750245)) (node (lf 5704933395) (lf 7453367386077380771848) (lf 5704933395) (lf 5704933395)) (node (lf 3244301) (lf 999917876880851032) (lf 3244301) (lf 3244301)) (lf 105562445103168))))) (node (node (node (node (node (lf 286725) (lf 105560230330379) (lf 286725) (lf 286725)) (node (lf 7046832165) (lf 1117019159478976570) (lf 7046832165) (lf 7046832165)) (node (lf 1728707) (lf 7969885227341442498568) (lf 1728707) (lf 1728707)) (node (lf 3211535) (lf 7969885260326791331908) (lf 3211535) (lf 3211535))) (node (node (lf 1138699) (lf 85769020735512) (lf 1138699) (lf 1138699)) (node (lf 11879702701) (lf 116555346772044) (lf 11879702701) (lf 11879702701)) (node (lf 1810645) (lf 882782499758440460) (lf 1810645) (lf 1810645)) (lf 3408193)) (node (node (lf 12013756563) (lf 7084324429206577840156) (lf 12013756563) (lf 12013756563)) (node (lf 869299194305118384) (lf 134702523777060) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274569) (lf 828753600967917590) (lf 7047274569) (lf 7047274569)) (lf 3375481)) (node (node (lf 253979) (lf 864785693569187884) (lf 253979) (lf 253979)) (node (lf 57729796874309) (lf 8191020976244990836744) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121147479) (lf 1071946878650482724) (lf 8121147479) (lf 8121147479)) (lf 1026906486276390940))) (node (node (node (lf 1335431) (lf 136348502523980) (lf 1335431) (lf 1335431)) (node (lf 95668988559498) (lf 105560230428736) (lf 95668988559498) (lf 95668988559498)) (node (lf 9002984002601856041108) (lf 6272559594774731063308) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162395) (lf 999917871512141912) (lf 3162395) (lf 3162395))) (node (node (lf 6346382602072256233604) (lf 5100748824) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819308723) (lf 1117009263874195540) (lf 12819308723) (lf 12819308723)) (node (lf 7181492323) (lf 8191029990041315360788) (lf 7181492323) (lf 7181492323)) (lf 3162443)) (node (node (lf 116558232961156) (lf 7822284264148849655836) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235375299) (lf 134701583761450) (lf 15235375299) (lf 15235375299)) (node (lf 7315497005) (lf 6493992588950267789338) (lf 7315497005) (lf 7315497005)) (lf 3359103)) (node (node (lf 237593) (lf 1116987273641558060) (lf 237593) (lf 237593)) (node (lf 119311039013061) (lf 6125057697579801018376) (lf 119311039013061) (lf 119311039013061)) (node (lf 136905708437720) (lf 1071957877524906022) (lf 136905708437720) (lf 136905708437720)) (lf 1026915282100977708))) (node (node (node (lf 4630618117) (lf 126453166162006) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577741) (lf 9150620994035402981440) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426882133) (lf 6272586616372495335436) (lf 66526426882133) (lf 66526426882133)) (lf 3408169)) (node (node (lf 1433759) (lf 1144019866924613656) (lf 1433759) (lf 1433759)) (node (lf 1107989974287171734) (lf 1144050653250650218) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 125909316706469) (lf 738671709728833556) (lf 125909316706469) (lf 125909316706469)) (lf 3539285)) (node (node (lf 1677893641) (lf 85769021128732) (lf 1677893641) (lf 1677893641)) (node (lf 125908377215173) (lf 1103512763877933126) (lf 125908377215173) (lf 125908377215173)) (node (lf 15973843120) (lf 747687705076613156) (lf 15973843120) (lf 15973843120)) (lf 105562176487448)) (node (node (lf 12013854883) (lf 900825483422728250) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 7231871349203642138632) (lf 44535388921925) (lf 44535388921925)) (node (lf 2089087) (lf 7674755355251759988778) (lf 2089087) (lf 2089087)) (lf 116553870163979))) (node (node (node (lf 319495) (lf 1144040758250029158) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 1026930672914841672) (lf 7449600047) (lf 7449600047)) (node (lf 136903762026697) (lf 747674510937079820) (lf 136903762026697) (lf 136903762026697)) (lf 3375413)) (node (node (lf 14026940553) (lf 1035944469373550616) (lf 14026940553) (lf 14026940553)) (node (lf 69823350956091) (lf 1103503963892465676) (lf 69823350956091) (lf 69823350956091)) (node (lf 127008828350631) (lf 7674728321559367811092) (lf 127008828350631) (lf 127008828350631)) (lf 3408231)) (node (node (lf 15944730714125) (lf 9372062967922403770396) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035937878814244998) (lf 7305541231908302716936) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007267) (lf 909828290805055524) (lf 2007267) (lf 2007267)) (lf 136348502523928)) (node (node (lf 125355399856260) (lf 5771984954) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731147) (lf 7453277314084833198088) (lf 7449731147) (lf 7449731147)) (node (lf 3350935) (lf 104465953521726) (lf 3350935) (lf 3350935)) (lf 139647305891898)))) (node (node (node (node (lf 286731) (lf 1144019867529101376) (lf 286731) (lf 286731)) (node (lf 1333122667527847944) (lf 900825483691229248) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 48933972254741) (lf 7674755336560062316552) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326223) (lf 972885278631592004) (lf 3326223) (lf 3326223))) (node (node (lf 614411) (lf 864785690750451736) (lf 614411) (lf 614411)) (node (lf 12953460881) (lf 139646433149004) (lf 12953460881) (lf 12953460881)) (node (lf 8523604055) (lf 909804097522712588) (lf 8523604055) (lf 8523604055)) (lf 3178821)) (node (node (lf 5704425491) (lf 8412490002516081475612) (lf 5704425491) (lf 5704425491)) (node (lf 1597507) (lf 1103500666968145956) (lf 1597507) (lf 1597507)) (node (lf 59930564976683) (lf 792716004769005590) (lf 59930564976683) (lf 59930564976683)) (lf 3473785)) (node (node (lf 2080595991) (lf 7822320301741961707564) (lf 2080595991) (lf 2080595991)) (node (lf 57729259970569) (lf 6493929528659879837704) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114800375) (lf 828759099599880230) (lf 17114800375) (lf 17114800375)) (lf 1116978478823964700))) (node (node (node (lf 1597579) (lf 139646433067019) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 8412670166292385923136) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775720983) (lf 7231790286609372577804) (lf 52232775720983) (lf 52232775720983)) (lf 3293467)) (node (node (lf 774704907278172292) (lf 126450682773528) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12416508055) (lf 9372062998708729348180) (lf 12416508055) (lf 12416508055)) (node (lf 15504007363) (lf 6272586620770541846548) (lf 15504007363) (lf 15504007363)) (lf 3342667)) (node (node (lf 10256524826167014998022) (lf 9150449837458353291292) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 55531042021443) (lf 134704134553680) (lf 55531042021443) (lf 55531042021443)) (node (lf 1957999) (lf 828755800259641370) (lf 1957999) (lf 1957999)) (lf 3473791)) (node (node (lf 10625612833327407104016) (lf 9150539918246993887276) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 972891882211819716) (lf 7010501413119470108680) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1040507) (lf 936839988938145830) (lf 1040507) (lf 1040507)) (lf 1116987273641295883))) (node (node (node (lf 10000343173) (lf 1035953267681312868) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 9372062987713613070400) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973401625) (lf 7969687071156861091852) (lf 5973401625) (lf 5973401625)) (lf 3244331)) (node (node (lf 139277) (lf 1026930672914726936) (lf 139277) (lf 139277)) (node (lf 34638576050203) (lf 1103500665089097736) (lf 34638576050203) (lf 34638576050203)) (node (lf 1099004218327990436) (lf 7010510426915794632724) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3244383)) (node (node (lf 1269787) (lf 954848890023739420) (lf 1269787) (lf 1269787)) (node (lf 1026937276696404162) (lf 1103503968992739416) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1007735) (lf 7453250307880231714852) (lf 1007735) (lf 1007735)) (lf 109960491499544)) (node (node (lf 8338730055520019054755) (lf 1035933474257109050) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 8191102041038283653128) (lf 42336231399437) (lf 42336231399437)) (node (lf 14093884496544365527102) (lf 972878686393663536) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 125353386082362))) (node (node (node (lf 1368199) (lf 136348770959466) (lf 1368199) (lf 1368199)) (node (lf 16040468655) (lf 1144024264971305032) (lf 16040468655) (lf 16040468655)) (node (lf 136354006204616) (lf 7453250294686092181516) (lf 136354006204616) (lf 136354006204616)) (lf 3506485)) (node (node (lf 1543675923) (lf 125351037157400) (lf 1543675923) (lf 1543675923)) (node (lf 12953575583) (lf 1103489670777962516) (lf 12953575583) (lf 12953575583)) (node (lf 135805189808295) (lf 7674755343157132083220) (lf 135805189808295) (lf 135805189808295)) (lf 3391851)) (node (node (lf 103914386186389) (lf 954857684640153644) (lf 103914386186389) (lf 103914386186389)) (node (lf 1646665) (lf 5534689829625983565832) (lf 1646665) (lf 1646665)) (node (lf 2023635) (lf 1071957877390688292) (lf 2023635) (lf 2023635)) (lf 85770967138332)) (node (node (lf 6912532515) (lf 136347495530554) (lf 6912532515) (lf 6912532515)) (node (lf 1712209) (lf 891813890416492552) (lf 1712209) (lf 1712209)) (node (lf 3178761) (lf 972886383511928902) (lf 3178761) (lf 3178761)) (lf 105562176585792)))) (node (node (node (node (lf 548899) (lf 1144024265575612488) (lf 548899) (lf 548899)) (node (lf 58827831877675) (lf 8486403099391829803072) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531272257522401300) (lf 8191327221019652587528) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3277077) (lf 8191327255104513048646) (lf 3277077) (lf 3277077))) (node (node (lf 1663115) (lf 94563771711512) (lf 1663115) (lf 1663115)) (node (lf 417811) (lf 1144039658134208588) (lf 417811) (lf 417811)) (node (lf 6376071249) (lf 5682272796012252938260) (lf 6376071249) (lf 6376071249)) (lf 3162439)) (node (node (lf 5704491029) (lf 85767007715356) (lf 5704491029) (lf 5704491029)) (node (lf 13356277955) (lf 134702523793446) (lf 13356277955) (lf 13356277955)) (node (lf 109412288167125515646877738) (lf 7674728322658879438870) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3219847)) (node (node (lf 6375596055) (lf 900814490588217388) (lf 6375596055) (lf 6375596055)) (node (lf 57730333745161) (lf 7674521149379438624776) (lf 57730333745161) (lf 57730333745161)) (node (lf 2089207) (lf 855785095410728998) (lf 2089207) (lf 2089207)) (lf 864785690750451723))) (node (node (node (lf 7158066364012550996100) (lf 116555346771979) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532857727317475340) (lf 9371900858127027437632) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 65427317907479) (lf 7969660049559096819724) (lf 65427317907479) (lf 65427317907479)) (lf 3244321)) (node (node (lf 1187979) (lf 900825483422728216) (lf 1187979) (lf 1187979)) (node (lf 12013854871) (lf 1117019159478976598) (lf 12013854871) (lf 12013854871)) (node (lf 59930430971973) (lf 7453178241490100633620) (lf 59930430971973) (lf 59930430971973)) (lf 3178833)) (node (node (lf 10671546515) (lf 8412616103305648078876) (lf 10671546515) (lf 10671546515)) (node (lf 55531042086981) (lf 16443179112) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911023) (lf 101165405372442) (lf 16040911023) (lf 16040911023)) (lf 136348770959367)) (node (node (lf 2886000675) (lf 1026915280154820652) (lf 2886000675) (lf 2886000675)) (node (lf 972891882211803272) (lf 7674584199774221926408) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 25502367852) (lf 828759099868315690) (lf 25502367852) (lf 25502367852)) (lf 105562176487482))) (node (node (node (lf 11074117765) (lf 1117018059967332363) (lf 11074117765) (lf 11074117765)) (node (lf 3288719403) (lf 1035937872303718472) (lf 3288719403) (lf 3288719403)) (node (lf 8120901717) (lf 828752500785184780) (lf 8120901717) (lf 8120901717)) (lf 3391789)) (node (node (lf 5435957257) (lf 1144024264971190296) (lf 5435957257) (lf 5435957257)) (node (lf 11585104749883086422042) (lf 666609718919331852) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 61029942616135) (lf 7969759133148945661972) (lf 61029942616135) (lf 61029942616135)) (lf 3440993)) (node (node (lf 10404224882845061103626) (lf 1035913683047989276) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1026937276696404100) (lf 5460866824533992112136) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1007715) (lf 765702103586127908) (lf 1007715) (lf 1007715)) (lf 9060401176)) (node (node (lf 6778363941) (lf 109956263641146) (lf 6778363941) (lf 6778363941)) (node (lf 12249124497688531386436) (lf 828755799051681800) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 140204243271870) (lf 882802290967740464) (lf 140204243271870) (lf 140204243271870)) (lf 126450682773515))) (node (node (node (lf 79791760533807327459983364) (lf 774704900767711256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819226791) (lf 9371972920119112007752) (lf 12819226791) (lf 12819226791)) (node (lf 14967005387) (lf 7305703363693911605260) (lf 14967005387) (lf 14967005387)) (lf 3440955)) (node (node (lf 1812127763) (lf 1035953265466703896) (lf 1812127763) (lf 1812127763)) (node (lf 17114325167) (lf 134700107366420) (lf 17114325167) (lf 17114325167)) (node (lf 1108012517094375590) (lf 972858890352525332) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3285391)) (node (node (lf 121506572181645) (lf 1116987273641410604) (lf 121506572181645) (lf 121506572181645)) (node (lf 40136939708425) (lf 6272559592575707807752) (lf 40136939708425) (lf 40136939708425)) (node (lf 1728691) (lf 7674737337554715590692) (lf 1728691) (lf 1728691)) (lf 864776894657298443)) (node (node (lf 1035923583015338118) (lf 116555346772026) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027391120) (lf 1071957875511640072) (lf 14027391120) (lf 14027391120)) (node (lf 3326217) (lf 111063023288394) (lf 3326217) (lf 3326217)) (lf 954868683447631936)))) (node (node (node (node (lf 1204357) (lf 125351037075467) (lf 1204357) (lf 1204357)) (node (lf 90068884532267570048622602) (lf 954868679756578880) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510599237781) (lf 5534689831825006821388) (lf 121510599237781) (lf 121510599237781)) (node (lf 3227927) (lf 972888577166475338) (lf 3227927) (lf 3227927))) (node (node (lf 81000833945388945089052676) (lf 1116987273641295896) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 20669939748) (lf 1144050653250650188) (lf 20669939748) (lf 20669939748)) (node (lf 193520355442768) (lf 828744804740546580) (lf 193520355442768) (lf 193520355442768)) (lf 3293511)) (node (node (lf 117108525670533) (lf 85769020981276) (lf 117108525670533) (lf 117108525670533)) (node (lf 13624729795) (lf 1103492970520854566) (lf 13624729795) (lf 13624729795)) (node (lf 7315742797) (lf 8191327228716233981974) (lf 7315742797) (lf 7315742797)) (lf 3441021)) (node (node (lf 12819095703) (lf 94563771973676) (lf 12819095703) (lf 12819095703)) (node (lf 110514274869385) (lf 6051225685288554807304) (lf 110514274869385) (lf 110514274869385)) (node (lf 206716307161192) (lf 936849888703545382) (lf 206716307161192) (lf 206716307161192)) (lf 94563100622859))) (node (node (node (lf 2483101701) (lf 1117009265149542484) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 1116998268757917760) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511405016791359471638) (lf 7231799293808627335180) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3227943)) (node (node (lf 1302667) (lf 1026926274868150296) (lf 1302667) (lf 1302667)) (node (lf 855785096216887446) (lf 1035953265735155812) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 13134568226422340206628) (lf 6125057704176870785044) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3391829)) (node (node (lf 48929945346069) (lf 954848888547278876) (lf 48929945346069) (lf 48929945346069)) (node (lf 97926681115941660810297348) (lf 134703328591940) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040960177) (lf 7305658340891777351716) (lf 16040960177) (lf 16040960177)) (lf 94567060045848)) (node (node (lf 11476967587) (lf 9371981911925203976236) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 6272640657369000624136) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941725) (lf 7969786166841337839658) (lf 1941725) (lf 1941725)) (lf 109960491499578))) (node (node (node (lf 13221798021) (lf 1144039659006836836) (lf 13221798021) (lf 13221798021)) (node (lf 4228243499) (lf 8412670170690432434248) (lf 4228243499) (lf 4228243499)) (node (lf 8120901705) (lf 738667311682322444) (lf 8120901705) (lf 8120901705)) (lf 3522861)) (node (node (lf 9731940489) (lf 136347495530520) (lf 9731940489) (lf 9731940489)) (node (lf 105565801250972) (lf 134702523580428) (lf 105565801250972) (lf 105565801250972)) (node (lf 61029808136231) (lf 972878684514615316) (lf 61029808136231) (lf 61029808136231)) (lf 3424613)) (node (node (lf 711654513434574986) (lf 1026906484061798428) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 98531217785703672605851654) (lf 6272523563778688778248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 7453277329477995986980) (lf 811059) (lf 811059)) (lf 126452897726488)) (node (node (lf 125905692565637) (lf 109958276907066) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465223) (lf 765686710423339016) (lf 5436465223) (lf 5436465223)) (node (lf 3187075) (lf 972874283515314224) (lf 3187075) (lf 3187075)) (lf 136348502523962))) (node (node (node (lf 900799099506311300) (lf 85767007469592) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362477613) (lf 1117002666804592712) (lf 4362477613) (lf 4362477613)) (node (lf 122060556353690) (lf 972878683977744396) (lf 122060556353690) (lf 122060556353690)) (lf 3211583)) (node (node (lf 14161191059) (lf 126450951569432) (lf 14161191059) (lf 14161191059)) (node (lf 4362592305) (lf 134702523695130) (lf 4362592305) (lf 4362592305)) (node (lf 57731273498697) (lf 7231862349700968775702) (lf 57731273498697) (lf 57731273498697)) (lf 3359091)) (node (node (lf 990895282651873420) (lf 7822284272944942678060) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57730333745223) (lf 7305577260705321746440) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007253) (lf 909817291662245924) (lf 2007253) (lf 2007253)) (lf 954848892238331932)) (node (node (lf 3288653833) (lf 136347495612474) (lf 3288653833) (lf 3288653833)) (node (lf 5839151123) (lf 7674728314962298044424) (lf 5839151123) (lf 5839151123)) (node (lf 3260685) (lf 118759604682840) (lf 3260685) (lf 3260685)) (lf 1026926277217255488))))) (node (node (node (node (node (lf 548869) (lf 1116998269764829248) (lf 548869) (lf 548869)) (node (lf 7046733833) (lf 136347495776314) (lf 7046733833) (lf 7046733833)) (node (lf 1728659) (lf 8191246156226359771144) (lf 1728659) (lf 1728659)) (node (lf 3244303) (lf 891820485338775620) (lf 3244303) (lf 3244303))) (node (node (lf 106507) (lf 1116978477548142616) (lf 106507) (lf 106507)) (node (lf 12953460911) (lf 1117009263874179148) (lf 12953460911) (lf 12953460911)) (node (lf 1810589) (lf 7674737324360576057356) (lf 1810589) (lf 1810589)) (lf 3440961)) (node (node (lf 14161240211) (lf 7379472334386467536924) (lf 14161240211) (lf 14161240211)) (node (lf 106115624304816) (lf 1103486373316771876) (lf 106115624304816) (lf 106115624304816)) (node (lf 8121032805) (lf 7674593214670058078230) (lf 8121032805) (lf 8121032805)) (lf 3408249)) (node (node (lf 253975) (lf 9150449846254446313516) (lf 253975) (lf 253975)) (node (lf 44535120437257) (lf 666607518621007880) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523800679) (lf 6494019617145101828134) (lf 8523800679) (lf 8523800679)) (lf 1035913685262712860))) (node (node (node (lf 1597575) (lf 136347495530507) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 1116998268757835840) (lf 1417261) (lf 1417261)) (node (lf 9003002017000365523092) (lf 6493920523659648335884) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195163) (lf 1071978764487688286) (lf 3195163) (lf 3195163))) (node (node (lf 702640716170477700) (lf 116553870163992) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12416606375) (lf 9150611997831264501844) (lf 12416606375) (lf 12416606375)) (node (lf 15504023779) (lf 675621314945531924) (lf 15504023779) (lf 15504023779)) (lf 3195211)) (node (node (lf 954848892909928580) (lf 864776896133988380) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8338874188302428700867) (lf 1103500667773452336) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941733) (lf 6272640667264605274138) (lf 1941733) (lf 1941733)) (lf 3383707)) (node (node (lf 532509) (lf 1144008871808434220) (lf 532509) (lf 532509)) (node (lf 114912455598217) (lf 6272631650169745866760) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905708437688) (lf 7674737338654227218470) (lf 136905708437688) (lf 136905708437688)) (lf 1026915279751708683))) (node (node (node (lf 2483200005) (lf 136348502523990) (lf 2483200005) (lf 2483200005)) (node (lf 6936768500368374268044) (lf 9371981922920320254016) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106603545) (lf 828747003226963980) (lf 48934106603545) (lf 48934106603545)) (lf 3457321)) (node (node (lf 783713206245867654) (lf 109956263641112) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 1107989973884518550) (lf 1103472077786349576) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 130307497435301) (lf 6272640663966070390804) (lf 130307497435301) (lf 130307497435301)) (lf 3359063)) (node (node (lf 5972893717) (lf 1116978477548535836) (lf 5972893717) (lf 5972893717)) (node (lf 117111478853765) (lf 134703731245130) (lf 117111478853765) (lf 117111478853765)) (node (lf 130857723101360) (lf 6494019616045590200356) (lf 130857723101360) (lf 130857723101360)) (lf 105557411430411)) (node (node (lf 15235080355) (lf 105558217064506) (lf 15235080355) (lf 15235080355)) (node (lf 59928820162635) (lf 7305658325498614562824) (lf 59928820162635) (lf 59928820162635)) (node (lf 14093884496544902529118) (lf 8191264189316566958122) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 116557561364538))) (node (node (node (lf 581639) (lf 1144040758518464614) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 1035937872303800392) (lf 11879702699) (lf 11879702699)) (node (lf 136354006204616) (lf 6494019602851450667020) (lf 136354006204616) (lf 136354006204616)) (lf 3391797)) (node (node (lf 14027202705) (lf 116555346771992) (lf 14027202705) (lf 14027202705)) (node (lf 11732417495893935505438) (lf 134699570495500) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 135805726941383) (lf 7674737328758622568468) (lf 135805726941383) (lf 135805726941383)) (lf 3424615)) (node (node (lf 1946329101) (lf 864785690750566444) (lf 1946329101) (lf 1946329101)) (node (lf 1035937878814244998) (lf 7453115184498247565320) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007251) (lf 936849888569327652) (lf 2007251) (lf 2007251)) (lf 136347495104523)) (node (node (lf 1026915284114751620) (lf 125351037075514) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989319) (lf 792708308187611144) (lf 6375989319) (lf 6375989319)) (node (lf 3449251) (lf 891820490707484740) (lf 3449251) (lf 3449251)) (lf 900825487650652224)))) (node (node (node (node (lf 548875) (lf 954873077803057159) (lf 548875) (lf 548875)) (node (lf 1333122667527831560) (lf 7822320312737077985344) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1531272257522516036) (lf 7969930263337716285448) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3178773) (lf 1071964470836527172) (lf 3178773) (lf 3178773))) (node (node (lf 1155211) (lf 900814488306286616) (lf 1155211) (lf 1155211)) (node (lf 864788446912544912) (lf 1035953265466703948) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12913288357382309134366) (lf 936825695286984716) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3195205)) (node (node (lf 1946361877) (lf 8486276978811053899804) (lf 1946361877) (lf 1946361877)) (node (lf 4765294659) (lf 134701181108260) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 972878684648833046) (lf 61030076604459) (lf 61030076604459)) (lf 3506553)) (node (node (lf 4228112411) (lf 900814489246040108) (lf 4228112411) (lf 4228112411)) (node (lf 57730333810761) (lf 828744803935240200) (lf 57730333810761) (lf 57730333810761)) (node (lf 16712130791) (lf 7305703377987562766374) (lf 16712130791) (lf 16712130791)) (lf 1144000076319801372))) (node (node (node (lf 1335443) (lf 116557292945492) (lf 1335443) (lf 1335443)) (node (lf 59926403964965) (lf 8486457142587358347328) (lf 59926403964965) (lf 59926403964965)) (node (lf 48934106488855) (lf 7305577262904345001996) (lf 48934106488855) (lf 48934106488855)) (lf 3391773)) (node (node (lf 385041) (lf 7114014744) (lf 385041) (lf 385041)) (node (lf 16577405095) (lf 1035953265466703958) (lf 16577405095) (lf 16577405095)) (node (lf 15504007331) (lf 828747003763834900) (lf 15504007331) (lf 15504007331)) (lf 3391821)) (node (node (lf 84023517438318590189256710) (lf 9371810766343270563868) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 46734412161093) (lf 134704671424600) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826438324327) (lf 7453250302382673575962) (lf 69826438324327) (lf 69826438324327)) (lf 3506559)) (node (node (lf 1335331) (lf 1116987273641639980) (lf 1335331) (lf 1335331)) (node (lf 936859236700815496) (lf 7231862342004387381256) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1007723) (lf 8191327237512327004198) (lf 1007723) (lf 1007723)) (lf 1116987274916986924))) (node (node (node (lf 11074084997) (lf 1035953267949748324) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 954873077803089992) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526426882121) (lf 6125057699778824273932) (lf 66526426882121) (lf 66526426882121)) (lf 3309867)) (node (node (lf 3288473613) (lf 1035937872303685656) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957909034) (lf 972852294557827080) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9003074083391570215076) (lf 7305658332095684329492) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3318163)) (node (node (lf 85231410240267290920763402) (lf 9150539909450900865052) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 954873085387358340) (lf 134704670769240) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 974947) (lf 7674611236765148987428) (lf 974947) (lf 974947)) (lf 9060319256)) (node (node (lf 1351717) (lf 105560230330426) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 747672311913824264) (lf 44535388872717) (lf 44535388872717)) (node (lf 140204310388959) (lf 101166881767472) (lf 140204310388959) (lf 140204310388959)) (lf 125351036928011))) (node (node (node (lf 1630343) (lf 139646433312779) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 8486529204579442917448) (lf 11745452199) (lf 11745452199)) (node (lf 16644776136) (lf 7969759128750899150860) (lf 16644776136) (lf 16644776136)) (lf 3522869)) (node (node (lf 1812111379) (lf 7114244120) (lf 1812111379) (lf 1812111379)) (node (lf 17114341567) (lf 1103496267847827476) (lf 17114341567) (lf 17114341567)) (node (lf 1108016365720846534) (lf 909808495569223700) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3441003)) (node (node (lf 103914386186381) (lf 94563771826220) (lf 103914386186381) (lf 103914386186381)) (node (lf 44535120453701) (lf 5682263782215928414216) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023603) (lf 7305793448880598712356) (lf 2023603) (lf 2023603)) (lf 85765799510027)) (node (node (lf 10847144907794593103878) (lf 139646433067066) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436448841) (lf 909828288926007304) (lf 5436448841) (lf 5436448841)) (node (lf 3211529) (lf 108864000032838) (lf 3211529) (lf 3211529)) (lf 105558217064459)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144024264971190283) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831894059) (lf 900825485704495168) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311307530437) (lf 972852293282758664) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326229) (lf 972886378143219782) (lf 3326229) (lf 3326229))) (node (node (lf 1155085) (lf 1026915279751708696) (lf 1155085) (lf 1155085)) (node (lf 3959840787) (lf 1117019159478976588) (lf 3959840787) (lf 3959840787)) (node (lf 778329) (lf 6124994653782087483412) (lf 778329) (lf 778329)) (lf 3211591)) (node (node (lf 5704425477) (lf 85767678803996) (lf 5704425477) (lf 5704425477)) (node (lf 13624713411) (lf 101166210834470) (lf 13624713411) (lf 13624713411)) (node (lf 109412288176132714901618730) (lf 8191246163922941165590) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3375485)) (node (node (lf 10671579287) (lf 9150485875051465343020) (lf 10671579287) (lf 10671579287)) (node (lf 99135754527527676485877828) (lf 7969669054559328321544) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2023655) (lf 882806693175001126) (lf 2023655) (lf 2023655)) (lf 900814492534374444))) (node (node (node (lf 1089541) (lf 116557561544788) (lf 1089541) (lf 1089541)) (node (lf 11068532859376786243596) (lf 1026926274868330560) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 65426780905495) (lf 8191020978444014092300) (lf 65426780905495) (lf 65426780905495)) (lf 3277089)) (node (node (lf 1187975) (lf 105558217064472) (lf 1187975) (lf 1187975)) (node (lf 12819161239) (lf 1144040757645852758) (lf 12819161239) (lf 12819161239)) (node (lf 57731139018789) (lf 7674539170375017906196) (lf 57731139018789) (lf 57731139018789)) (lf 3211601)) (node (node (lf 86871553228934) (lf 8486403079600620503068) (lf 86871553228934) (lf 86871553228934)) (node (lf 55531042021381) (lf 1103490773510832196) (lf 55531042021381) (lf 55531042021381)) (node (lf 17114718383) (lf 972862188887408666) (lf 17114718383) (lf 17114718383)) (lf 85770966892568)) (node (node (lf 3422871587) (lf 9150611975841031946284) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 8191093033839028895752) (lf 1663051) (lf 1663051)) (node (lf 2007277) (lf 7010555475006696325162) (lf 2007277) (lf 2007277)) (lf 105557411708939))) (node (node (node (lf 13221601413) (lf 1117018061242564708) (lf 13221601413) (lf 13221601413)) (node (lf 4228259887) (lf 109958276939848) (lf 4228259887) (lf 4228259887)) (node (lf 5973385241) (lf 7305649320498383061004) (lf 5973385241) (lf 5973385241)) (lf 3440941)) (node (node (lf 401425) (lf 5771984920) (lf 401425) (lf 401425)) (node (lf 12953559213) (lf 1103466580496564236) (lf 12953559213) (lf 12953559213)) (node (lf 61029942616103) (lf 765693307493105684) (lf 61029942616103) (lf 61029942616103)) (lf 3490145)) (node (node (lf 10671595675) (lf 85769021210652) (lf 10671595675) (lf 10671595675)) (node (lf 1630279) (lf 5682227753418909384712) (lf 1630279) (lf 1630279)) (node (lf 1007699) (lf 828759099465662500) (lf 1007699) (lf 1007699)) (lf 9328836632)) (node (node (lf 827429) (lf 954873077803057210) (lf 827429) (lf 827429)) (node (lf 12249124497688531386380) (lf 7010528434717234380808) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 140204243140798) (lf 7674737344151785357360) (lf 140204243140798) (lf 140204243140798)) (lf 126453166161978))) (node (node (node (lf 110510650499205) (lf 85765799510040) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040452263) (lf 1035937872572366920) (lf 16040452263) (lf 16040452263)) (node (lf 14967005339) (lf 7453277316283856453644) (lf 14967005339) (lf 14967005339)) (lf 3473723)) (node (node (lf 10134659219) (lf 125351439925272) (lf 10134659219) (lf 10134659219)) (node (lf 17114325151) (lf 134702523662358) (lf 17114325151) (lf 17114325151)) (node (lf 1108016365720617126) (lf 1071938082557460500) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3309935)) (node (node (lf 846763051944411276) (lf 1144008871808286764) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 48933703852103) (lf 6493920521460625080328) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108019663920054450) (lf 7969885242734605287460) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 864776899690758172)) (node (node (lf 3288653861) (lf 1117009263874179130) (lf 3288653861) (lf 3288653861)) (node (lf 1728595) (lf 855758702970912776) (lf 1728595) (lf 1728595)) (node (lf 3178765) (lf 972891881070067792) (lf 3178765) (lf 3178765)) (lf 105562176667712)))) (node (node (node (node (lf 1335429) (lf 126450682920971) (lf 1335429) (lf 1335429)) (node (lf 783720904639398026) (lf 105558888251456) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119311307415701) (lf 5682263784414951669772) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277079) (lf 1071967769371410506) (lf 3277079) (lf 3277079))) (node (node (lf 81000834017446539126980612) (lf 1144008871808172056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 20669939732) (lf 1026937269984608340) (lf 20669939732) (lf 20669939732)) (node (lf 1859683) (lf 7010438369321756573716) (lf 1859683) (lf 1859683)) (lf 3342663)) (node (node (lf 85771907383428) (lf 1116978477548388380) (lf 85771907383428) (lf 85771907383428)) (node (lf 14161600707) (lf 1103500667102363686) (lf 14161600707) (lf 14161600707)) (node (lf 7315742765) (lf 999881587628425238) (lf 7315742765) (lf 7315742765)) (lf 3473789)) (node (node (lf 14966579351) (lf 1026915279751970860) (lf 14966579351) (lf 14966579351)) (node (lf 119311039013063) (lf 6125012661583527231496) (lf 119311039013063) (lf 119311039013063)) (node (lf 206716307161176) (lf 972878685722574886) (lf 206716307161176) (lf 206716307161176)) (lf 94567328743468))) (node (node (node (lf 4630585349) (lf 1144030862645379156) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511141) (lf 8486529200181396406336) (lf 103915728511141) (lf 103915728511141)) (node (lf 1777753) (lf 7453160222693544607756) (lf 1777753) (lf 1777753)) (lf 3260711)) (node (node (lf 1433739) (lf 1035933474257109016) (lf 1433739) (lf 1433739)) (node (lf 1107989974287270054) (lf 1117018059967381604) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 13134550210374361710628) (lf 6272631656766815633428) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3424597)) (node (node (lf 1677910025) (lf 85767678951452) (lf 1677910025) (lf 1677910025)) (node (lf 117111478853827) (lf 1103500669249847366) (lf 117111478853827) (lf 117111478853827)) (node (lf 16040730801) (lf 7453232293481722200100) (lf 16040730801) (lf 16040730801)) (lf 94560952975371)) (node (node (lf 12013838499) (lf 1116987273641803820) (lf 12013838499) (lf 12013838499)) (node (lf 12175328513094859710474) (lf 6494001586253917896712) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1941693) (lf 792726999885283370) (lf 1941693) (lf 1941693)) (lf 5100748811))) (node (node (node (lf 7231862348606289805445) (lf 126450951569419) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449468971) (lf 8486457146985404858440) (lf 7449468971) (lf 7449468971)) (node (lf 5973286937) (lf 6494001588452941152268) (lf 5973286937) (lf 5973286937)) (lf 3211569)) (node (node (lf 11879456909) (lf 139646433067032) (lf 11879456909) (lf 11879456909)) (node (lf 1564735) (lf 1103489670241091596) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798918) (lf 101165002719252) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457381)) (node (node (lf 1286173) (lf 9150611967044938924060) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 6493884492663606050824) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 679987) (lf 7969786163542802956324) (lf 679987) (lf 679987)) (lf 126453166161944)) (node (node (lf 94569074278532) (lf 1117002666804314170) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449747535) (lf 828759097586614280) (lf 7449747535) (lf 7449747535)) (node (lf 3195139) (lf 1071953475720249392) (lf 3195139) (lf 3195139)) (lf 136347495383051))) (node (node (node (lf 109960357789828) (lf 85767678558232) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288702993) (lf 1144024264971468872) (lf 3288702993) (lf 3288702993)) (node (lf 122060556288154) (lf 101164465848332) (lf 122060556288154) (lf 122060556288154)) (lf 3277119)) (node (node (lf 10403111059) (lf 1117019159478976536) (lf 10403111059) (lf 10403111059)) (node (lf 175926223028272) (lf 1103473179177041956) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047274597) (lf 7453223278585886048278) (lf 7047274597) (lf 7047274597)) (lf 3391859)) (node (node (lf 8117414155484147122316) (lf 864785692227010604) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933166964745) (lf 7453151213295266594824) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023543) (lf 936838889426518052) (lf 2023543) (lf 2023543)) (lf 85770967367708)) (node (node (lf 7046832167) (lf 1035953265466703930) (lf 7046832167) (lf 7046832167)) (node (lf 1745107) (lf 7969876220142187741192) (lf 1745107) (lf 1745107)) (node (lf 3293453) (lf 1071975470918910040) (lf 3293453) (lf 3293453)) (lf 1026926277485690944))))))
set_option maxRecDepth 524288 in
private def p26752 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16d639185b48e3b1c842da47198e3216d2380c71f0b691bf638e85b48ac31c042b045e18dfa158200bc5e1002d177e2ef80168bb7176c00b4ebb81ea018c75d45cb8b5a172a7aec58f0b4939ce0498e728b5315e42d440ad811e02b2265c57b09950f0e04a83c283eb01b40fa42258126089210fc093043d088604982208447024c11144238afa108a040c0690101029604780a48157023c055413780d604da264c57b099113462bd84d0899b15ec26644cf8af6133a214c57d085110962be8424884315f421044278afa109a03ec06900f9169e2bc85a682bb02440ae436780de0d9a1b4c06f06d13d6e2c78e7e9eb30c7472a4e4d809e393232cc279018d05e637d865882ef05e42e081769eaf058c0b08c309e13063c0328f089eab0bf41404f5384ae0a021b5c06f06d51ab634086ac9ea3038c06346258e2618927a7c0ed027204b27a6c03306a53d2e0dd81e49e930de47634e41812639027a3c19f058d18fe02580690c7d3d160278e689e870fe47214079804a007c03c4ecd9d9a027a041c0510105198e0638029026d185637a86148167018405980610cc53d0617e81ac8c071a542f645dd816617743014f3180c202342f28f309e7f0c4c1e04f3d81ce031a353c7150d4d3cee0498267018d1a6614580c68c0f02cc30186070e261c0c2f6869900ea001c1ad4f3981be3cda4f4c52f13d13cde0368269018d3cd601c809e9e630f6c03083131e613cce0308f3186f60d72797c39f07e9183630680b28cff107c238460980c204fc09743c18a1e0f02173c0b30c121bd433f82e69e5b180c05942e9859a0ba237fc71b0dfe1582795c059023d3ca614483069e4f02e41fa4f2580c200fc1c680749d6f005c0598eb70bbd193e367864e9e4701ac09b819d057d3ae60498eb89e4303dc78e4f1f84da14e2788c1bd1e213c76035819f026d1a4638186909e3706f4126469f8d021a7a78cceeb1e2f1ad47724ecd9d9a02ca78ac1bd03bd181630280b29deb024c77a4f1381be0a3a788c0930472088a787c2a9060d3c3603080cb013601d4785c5f10bf53c2607a812c84330b3410c4f0785960b02782c26b05f13c0e04582189e030b9417f46738e3619ca77fceeb1dfb0a4c74c4e6780d201347334efb8d761a04300436380de0c541b14ef98c9e1b3c2ff4ef781be09041474ed5811e037c1208ed49deb070c13782249de73bcc087811312993bce473811511093bc62ce8eef8b6a1c1c38d87188c8f1bec3234eed8172030476145e98bd21b0a775c5810b393ba629685448e131c2c384460b8c1602ca35ec71b0d793b9e149829e8b97162424685ca9dcb0a4c14e47258e4e1c9474d46118c221c542f74ecb81ba3b2a771c0e50a953b6e1498eda8c97086c0598eb70c95192638986489dc306d426e81ee8c7b1c0c31e4edf8c6a17c638185f09dbb04fc0d64ebd80c602cc75e81329db70a7474482d08ce31c9c3384ed9853a1ad42ce40a9811e02a22fcc7150bf1390e2b085b51c861bf276bc5eb0b953b5602a80a49da71c543254ed1830a058c767c0b3013a3b3630187130bed3b2e047804b0149179634f80b30bca1832764c60701653b1e059835d0c0e3b1638186988c831904367869c9d87013403c4ec1812a031a75fc66301651876381861c9d7b187438186068cc7182472e812c8bc7178c33146198e261862753c0b31d4e17b2315c6f50c55029e04780a69d77063409646398e2618e2313c7150c4d3ae60de82248d2b1c4c34a4eb78e2a181275ac0b9051d18fe06e80788c3f187c37a863e9d67186438985ec9d631c5430841e9812607a2757c5e30c813ab639486ed8e361bb2755c6410166178c30541e984e208820f0c1e1003e07a2754c3a900fd3a9e389860280ff01a403f4ea59c66166a1b2c06f06c93a8e0108ea18066077a03dc05100f53a7e2c385c90bd71c942f587178e2e16d24d8c44f13613a7629985d49d133a2433841c5838a071c2bb45a58af211942d245e98bd21c3a74dc5811d193a0e74186709d330a7c35ac7070ccf1c6c33345e78e12179c34382fe8bbb177435a83f09d2f16442bc82c90b4d3a560d084929d27395c01a4e91837a01540f14e8f893a1af438d86d29d1b16b42e54e8b8e4a3a2639386649cb30a7c334c5b51cb219a2743c3ed0a851afe38586be9d0b16342ea4e838e4e1c12740c5bf060d39fe2bc85a48d8f1c9c3634e7d9cee15da73dc70b0cd139e61468287018d39de0178031096139d616c85c29ce709bc10f4e71893a1c2438586d49cdf15ec26485bd0841110e2218e6d87f2103a735c01d00620d3a734c0691ccf038c03c4e659cca303c1bc8c049ccb3984609837d1805398e16b85c29cc30e3c1bb8c089cbf1a6c72ec6f50c3d396e2da86dd1cb31c2c38e4e57837e07042bb4e5580de0d8a729c26d018d33a66798ca5085e33a22d4c58f0b51394603480789c9f03dc09045ab8af216aa726c06901c601f2725c06f07320d9618a83649c9301a41d0836480f701a407283a700f5391e2da82ff0e321c6c3424e4585b6170a721c7270e2d390613982209c7f167425e8e3d8e0e1b6e38d86da9c7708cc71cc5b50cb21bec38f4e378aea15b40cb8e3583320b02719c7051c631c9c3924e2f8b0a11442cf4e2d8a1611742d044018802100c01a4e2b8b3e38a62a9829c872f11241f78359072d) (q (ReplayFast.packedGroup 6 0x32b66568163195a023c049816118493ffe22a871d0dfa1b0c7ff48238a3e208a848c095012242162429084a11f423c08781150ea5423e39d81130ef942361fc84470821422e2089089853e421e33786c49f6f023c014801b01223edc0bb508587fe1202841c01b0056077a840c08f012232ac0b38c42a0ff3f54127507d8a52093283dc7010dbe12ea656c08f012602446228167195941e61279077803600ac0f2481f903e144a83ac5b10db141862d89060a0e70a4c72c507188aa20da837c5e90821401e80386fca0db408c207506b82c2058c615506984de070c0fa50679e4a4196759812ca0c709a482e4e9f8b5a147c2978e9ea0c3147c10a87170ce20b3a82fc1c9039615da82ec1bb03e9416e7af82db014d416604683e30d49415e1048da29c57037c11d80a88d0f1a1434386670e1238aa392c7250e09415625184c0a0a70f241e28c2c9fa33f441ad5051986a050c60e504f80720f2404e4ef984563be2826c05902493be604d8ef91e05412e0c680f5029d4126135828e877f0f9428780d1079202742fb868b077d3dde0248f76a08f024c13880c68c230e2c206861100e9411607680f5183d18463088118a08714a4054504180ba00d281fc5970aed40f612a81b30452086a81dc3e909aa0d72122c2452073037c05450379cf61a1a81ac4a1097940ce1fc8441082140c62158410a05f0fe422085cb08221afc395502d8b22169a094c0f902b9048e094801d024540662909018a0570ffc21050298a4e152a813c5270b850d562bc82db0a52170a1a6c34d00420d52812c317069d408e361871ca043045420a501f890a0ffc211501d8a363f9280dc6bd0db612ec2ad840ea0330cd41ec501787fe109a80ac2e505a5404e38086f10a290c662b884cb0992017418c834ea0231bac329500f8cea39ec773500d8abe0a7a805c08901163faa804c6d3093939be1a28e6ea00f1afc20850058b02167a801c27105f1400619d868f0d6d3ffe38484110aa2167a7fec11d084d3fee25584a900693fe61ff847a8d330a1434c4ff78a6e031a7fac11502d13fce32e823490bf11147f3481f8de21c023eac7d510be147440f47d590be16bc044808d011616d438b867b0dd614542ae82d50fa93fc62da854d0b3d3fbe2d88717052619c416a4fed9dde166a7f5c29305a93fa60de821e9fcb02340458fe49fcf3bbc2cf4fe5894614527f1c08d07ca1a927f0c01d03bd3f7e18a839b1ca93f7602b80a69fb717e434b4fd78082018c0668fd70e2a3f6630c85f69faf059c04d4fd58af60792173c25705fa0b9a7e9c03f06ea0d747e8c60300e93f3e0cb80ff02b93f360c9812c9f97034402283cf013d3f260ae810708f53f1e02b80a89f8b0eac0404fc38a7a170a7e0c4b10aed3efe2df85429f7b12242e14fbb86d60eba18fc321063e15da7dccf3f069d3ede092848902f93ed61d1807c9f6716c47234fb18df200bc08f4faf8606170a7d6c039070e0f3c7d5c0751e173c2c04e4fa980a602a27d3c01d1ca13c26136828e8c9b193430e8f089f4b097c7644fa381ce0fd27d0c06b033a031a7cfc053014d3e6606f80551f313e7616d8529049d3e6e13581a11e793e6612080a89f2f0c3c1ad4f9580ba0d3a7c9c19d00d619627c8c2bb056615da7c7c6130bf53e3614982ce9f170f3c04e4f89806607927c3c6671f0b1a1417f4f838c3e07ba7c0c1730b853dfe0708175014d3df62bc85c29ef716fc2a54f79886604ca7bbc40d02313dd60d086589ee70c541b54f7189a60daa7b7c055014d3db672b81e69ed7013c7284f69861e0d72125c04b014d091e12585bf048d3d9e2e884929ecb396c2604f638d9615827b0c05501c2029a7afc0e101513d3e02980ac9e7f0c6c18c85769e6b0f7c1f84f338bd6171a798c04d1ca13cb638e8f0d8dae1272770c6b30e393b6e07b81369daf1bf4768ce7b1dc93b3607b8f2a9d7704fc75d4ec386da11ba33eced30cf90b1602a80a8857b0af42b782c48c8319041ae4e61810e3b32393c5ad1dad1c8e0668ed08e430f847984219811608621e0c08d07811c7e0468f3e8e37019c7704719810e3c3238ac1871e9d1c4e0378f3c8c13061c304470b87ba3cca381c0871e691bee2d88eda8df301640ef46f78722398203ac06100e9145e2d785168a2b16bc28a45138b5e144a288c5af0a21053e044814e813f021c04f421b8116086a0a8c08902a10556044815486bf019c1af435d80ce0d7204dc08701350ef604683bc86b7019c1ad41538112054a0f7c06503dd04ce0318132825f018c097413180c604c2096c06302590eee04683ba877f02341df409d810e02722e3c5ad0b8d0b3e2d882ce85ab16c416a42d38b620b4a168c5b105a117262d685c88b9b16b42e6421d8116087237ac06b1d851b9e38586e68d931c2c36446dd8e161b7236cc71b0e311abe38d86ae8cab1c6c32a462f8e3618ba00bc703002d184e38186128d4b1c4c79645db8e26176a345c7130d491a2634586888cf71a2c33d466f8d1619ba32ec68b0cb91b5e36c86d68d971b6436546c38db21b0a359c6d90d651a8e36c86a28c631b6431846f18df61bc2374c6fb0dd11ac637d86b08d431bec35046df8df61b7a2f0c7270bc11bae39386ea8d031a0437c46bb8d021aea349c6810d251b3e36786f68c6f1bd431b45df8e2a177a347c7150d1d) (ReplayFast.packedGroup 6 0xdd41c0837f1d8611bc7064ec386fe0e0427b8b6d06da090c05b867f07ea388227bcb6d06da02dc27b8cf187020fd46784ccf8cce0a8a27bc06f00da333c1008cea89e713dc2b584f29003059c4004c4982ce05846244b6d96da0e4c1c88ec306da4476121806f08de385a88dc55f0aa610e2813c57b204d44662c085c696db090c5b690ff88ba11244234b6d80de3b0c0348b6d18093b0e121806906f20dec1bb8ec3182d43a62c990e8a1fb01b4035856d0aea0b1a872c02707853e3e18983ba9dfb1c1c652c6670539301e0eb8ee497133bf42d04b5782ce05845ab4b6d86da090c2374801813a3e3c08c477b80de01a45c3837916f9090e87e877b027e1dec1218e9721fa4404036806b00460064747814508ca04946538201192d1dee1218e97016e43f488080c300da01ac0348023003220045cd8b8b1d1e11940928b6d03fe07ec3bd8b8d1712121c147823f1dee0602400c2431d2e43f4880806f00da01a401180191d1e04e42328591024a2e1c5b98b7d194a136487490e48487030474b90fd048601bc036806b180e43fc249880109ea13dc2b985d1058d445e037806b00d22e6c1bc8b92900306a403780690fee2004039850506b2302287ec24321fa440474b82430af21d143a58465034e1cdc037806907da0ebc1f680c3016e009c00c83530a4e152c14782db21dd445629384c8a22700fc03a833b0d1e17ba888c2d705120c2a87ec3ef0e9d3866035806921f9301e0378069222238641c98c06a2230dec1bc8c18a21f14ac2e1510d822610527e9c30f1fa534f6037806d00d22f1c69e82031b1d442e0eb8840a213426c14e5107a20e113422f8810a20f1d2c2248754a1ff030487f51058d1e0ce2881c06f00d601a460a8b99085e301a121c2432203164473f50ff8b1a124a2d1cbf102822e3a121c0c10486124c2d150fda1ee2de4035806921f304e45c750f7827e051464e50e583522002713c1ef0c3e04ca70dcb9502722e02608c023003204922d1c5a31c3601a471390df1821389e036806b027e342403582011a3d386e2d1824308ca32960608493004600640928b8580d601a46528b9902722e12652c06b027e05146524d419a82386426b8e1a9a83136426e8e268b4740b4121876b087e006401285a31a820b243a281e521ee43943ae858721e73c347464d4184861dac2d1843f1a8243cc87c827b0ed601bc036853f09ee1d742c390f71d1a43ee17f86890e6143ce87990f985921d125f3c1f717cd43ce87990f785ca1d02879c06f00da43cc17f86831c623a342e685870a5a13dc3ae50f384fa1cf429485450a5a1734786cf0d0e5d3a3e3a581a90fcd328609f81451941090e8558e8f0592090a875c4d916e5090e2c68579016e43ac0d481a70e6e0fd43a580c3016e01bc0368027003235048798da71b5a384c0fe83751bb6382c147823f048643d62e18489069d369e037806d070208046d350f380de01b40348c0318262f2c26c85090eba43943ac50eb816e1f9c3a2807307ea01bc03680691806304c8758bcaa1e307fc5d450eb89b2142440090e50ff93a3e855843f08ca3a3c1d282c921d51e960e981d70f4943be24385c2a1d743bc8754cdb99b62ddc1008cc8a1df43bc0d48741093a16c436986d70e3a199c28c8ee5039e075c2688758a1df1fdc3a287b521db044c86e90871dcd3a3e0378069004600641d783290592049474790eb8ea206a43f94e8fa1d61d541fc8e8f081d43ae03580690226328409f8b809a8301b403490eb21da2ed66a08201176943b6036806903f6081c5e550eb80da01a46098dad03f235fa874c06f00da14cc27b50e783f2304a872c06f00da438e25384f4a1c301b403582ef0579437e05b83f4a1bb044c81950db9d0a163418085a6a0ff16ec83f50d98be61a6c1bd835b000e01d286bc5710aea073277cc197026d3aa624381808d570c3c1b8835a8d03012c340464f80a23aa2316c021004e00b40198401084917f62ca85d4829f0ef429886cf0d550016166822b000a053c00180111df10016316862b0c9e17f410c800501353be612a8ef8a1ab0c942bb50d3803e047a868c25b03dd426602d835106a6107c1d9468181ba01f213fc08d0a1e06d413f865184361944340853084ff09fc84c8530825305b409450cf864a0f0a866c6eb0cc9432e09b82c69293432c44081131291432e087811511c51dee08781130ef5198e0358662a19301b40fa802b018d431e38386db097543162c68e7ea18714cc2c985d2a183160c2cd43d58a4a0f521d8c36b076142fe026807ea17b128c25d50bb8aa2154c84550b98b2a0bbc2eb4ead8a223ab42e350b78b02166a205c55b081613027d4c5bf0b7a05f47d4817aa16b129c26450258996132402e9024a1670d041a48034815b015c05650b19b12366c2878da4a15f1bf473d829ca15b16bc3ed4e9d8b263a7268ac23118d1310604a8091090e11fa61ecd1518820f1461e4d1587920f3468a50ab8b1a169a854c58f0b4d429e1898eb68ac31584361840e9047149441150a58a5a0b7c2ea4caf995e058c61447ab8f561e7a851c29f214319bc388859e8f5714743d5509f811e006c049802b03ca093a84ec08f01260934123852b20ed426e36f866aa0fb0b5c0478093051241f20bfc10b02fd4266367860aa12f058c61050958cce3b92849c4a30979))) (q (q (ReplayFast.packedGroup 6 0x4156229845514f9410e20a9087054540461cf84f29fe716342eb4fe581f2049a7d6c45308aa11045354f8b88a611044654f7f889623825a6c49b1699379e80684109b8f16b46e2c5811fcd364677785a09aa716147f34b4d89322d326a7c44b1fcd053e1f2814e800b095c0024d4d89f6431a69fc5b720fd348e06a90d885d30974174472181aa1c8263bc51b228d19661f6912e813f023c32c40438086027a631c3811bcd2cfe8998b3e98b303848214c5181a23e2a5edc0d11f59086612e821887830f941e0471f87c21c7a38dc25f0e351c6601c871890a30f6c89f47a38082441a3d0c51b20a91e7607f8ef88f33038482d471580c61c52381c0cb0e051bce2d890ac87af014c7bf4245848a0f5c043808d0a52149c37981e118b11bce29385290f411ace1e183ff0cb70c5c21343d787ae0914043808b0a52149c0f087a118a10f5e2948e730cb61acc13983c3063a16bc28c808d011613cc3cc87d4848b091437983d701c214a4046808b18c6371c24c8dc487af196c294879d0a32149c2d7808d010e022c3d18dc709320f5a3d1c0a900aa012c00f8e73043e099c3d0808d1aba2ecc0fe8d3e8de7091442880e1078600cc01085290de6149c0f387a290a314a4054883580420f0a3d1c08b0a4e1e846a984991a9d1e860eb81d30f4d196e3ce85bd0a320234043808b0cb51bce05d86b3843e00cc1e142458f3a16f428c808d010e022c122865ba2b2149c42881d9046a195c32d8e7b0d660f641948335106a0ffc80842458a32021c04585af0f421e8c12281cf0b6a3fcc3794245811a022c0438c6d1a9a31dc1228dc90096081c5ed4c77811602346a6808718da14a46dd8d2301ba31da691c0870116023463680a9009631de1018bda8f4714a43d18c63817608823d1c5291ce61e8429387a318ee07846314c778112021c0468c4b0336099c10f80251e75318e043808d18b2318c0fb8c7697cb09cc06347a39ce602a400f804b00aa087c133808d0f462f945d981fd1ab92f960fb81f917c91e8e69f8d9104062f223d0c5270a520224043808b078600cc010847903ce088c6228d230152091406e8d2b04062e823ccc4a520251bce3ce85bd0a32023404385290a4e1e9c7f286ef0de61c2435983d906520cd419887a10f320ffc210873f08ca1e8c71787aca2b314a43d451578882103a8aac1d904694046213882182160a8a1ebc7010d620f5a3cec527103a14a428c808701161e740ec8821046a40447f2515385de17f28a8c2df0bf9181e017801d03c9003e3038001001e3f4233fc67f0ec9453e2cb82c3229b15cc27a514b8aea0b0a759ceb300e90d7e187835ea1a306d4868514980b2049a700cdf51c02143c6e15147866a4152561c58b0b0a1624561512f86f62db2732c597094e13ba675cceb1cc91bde6758c130dee305a675d12f19d545165b58b9b1fae2e1a817c115205d196603480dd0cb1450e1d5868084970374125514187fe11f2752c5811d4a171a89fc311078a0eea739c1c31ce524360e981d7121944f6294828ea26b09a40fa51178042395225dc5210975431e2c184a1218e16726d3c455089620ba24ac06d00d6369a0dcc06b00d206e424a836d016e44d488b83f51729445e0dc9116a26b01ac1bd8381226a346a6d3c1f90406340a0dccda706da11bc0dc8139092a19fe33f8242a277171c719859ea273077c26751318afa44962bc846698c7021c0468c62a2471af42074c4d82ce058462650df84861d926d3c49506da437c8984ce7832a10cc0974b6d99ce0e1c1c68e12892b2db489a849500de369c7094b6d89322db2883c167019a0272730d01f069d200602080cd10011256034806f06da441c602846f0486437c24c8c0283730db405b83f5037212540378069224639845fc51239bce30041b78c129cc3300c1c28c089bcf0de489144959bce0e341c3849506da01bc86f8e12813f08c404f4de7892a06e4037913519cf380c1c98e068ef7149c85a467f88661d5224ac38106f60dd40dc836d016e0fd470541b9892a0db405b8027003219fc1a7841f037201a41b6802700320d3c20f80b70ef64492608c2631cc119fe0378069226a3044673867f16f93046608849497db19bc1514beb97d62fb41c58de697d70dfc1b88bea89ef16142cf449589ee44d489c913100de01a46018495180944e6897806f19d53a6674c859ca26f0df41c48bf8a26b0db486f513180de01a48978e6522620ddc6094b3f967e38141ca8e06967f0e2c1c68e16966f44cc59f838b166d44ce1ba838106fe3832898c06f00d2399460b512f86fe0e041bd8e20a25b08fc37c512b8e4a3baa894cc0906e23002606c023003215f40924b69981a0f345b451278e8242868508ee69823107c6084cf18aa60a7a675cceb07220e4c70b4ceb9c220e54709467f872633aa0dcc37b19e106de0dc81b70bc113de1b680b700d22db427b867f224b0fd45c0467f89ee2db41b6806f00d219fc86f8c02a2470dcc5fe51218946146c25e50ff894e132a5f3cbe7179d19fe1b680b709ee0fd45b6824300d219fc87f8c0e8cff01a45b6836d048619fc5fe83731825447e2e1830305951c8e0448722a23b3f8c2f64ec38d4e18ea27bc4f716da0db405b806f1d8644741ca838d223e090c037867f21be380a88fc3f51c2144761b6824321fe4472761c36d0486) (ReplayFast.packedGroup 6 0x4402228c451136149e65f98dcf03fa368a93bc489080200d408d8422a4eb114c4ef52738aea0afa507ca0f1432114c5194a0f88aa283a938cde305fa3732914c2e5059d3e2e7c59228801f019c007526f80b60492936c2e50f7503f607d80fd0aed446614d82be97bf44646c6820117bd49ae243847a9d133b941728e88a4d312343e452678b06291a932c06b01820be415e5263880e11f2907c2cb241d2ade2c18ab6a23307fc1048bc0a1b3436488c5261814609324d8c9b114651146228844508a2116c45d51af88aa46ba228ca2b08a222e24d8ca3d088e230a231c9b11331116622c846311c1497e4d78447113949761d991851ca11e5e0dc8796a4b7161c55a525985960af26b6c2cb058535966a48d6d0a1e359292bc9a31b8d49562cb84f0a4a70cd41998a58a35b112c8d6508da11a38ba8d6c46111d92a7e22a8a9e8f4307648d687a0a4a3112c2308894a3db47b425e52418a464902846c7070e0a1af4363908c8e4b16043925109a2121e82920c1d90dfa1b7473d82a3053a042c2ae9241084d38f628d8e3ca49f148c28d89bea49b036c1f8524b83b23fc2849c533218615147cd85429c7b166c71e9092a49345c463b524788d24312922c14d02f51a8e35186e0a487115c089916b8dfa396435f916aa4830ca4260523f8a5e260a91ec4a30a251b3e2d786cea47708d432e86e2a47344248494a918352232a4d1ca91134548de2a58f45075d48d618f836aa46716bc72d8c76a46305ec0be8053024948be264922d80ba077a914d22914b611344644e338b3e38cc2e4508da11a04e421d522b8db23a1e36987291d0d3ac67588696a453112422f88e09d0f16242468e86a44f42cc2644ea180ba3a841a751b9822646e2912c3f70901488e2d685af1589110e1978442a4430ca488a485f8b0a217a90fc52721fd487629384d0a43739c42cf49aba436149428e89aaa4372a1428f899aa433266428089bca40f007c019834ea07f15ec253903e9fe33fc433792070539297e281850b14bd485e23088eaa42b09f417f4a0f88ba283a909ce21093238927d6cfad241223a42268aa4a4233954279520f826e0af2906c46f0841482e44e844d135d4826230844b08ba232a7f8c7111fe1481e2ac85531fcd3b862c090a287ab3b841ea49c19382147428f89a6938327042928a9aa40b112c22e8a6ca407480c28e851f1349480e4df8525153148061fb855f22ed47fe148829ca3fb149c7be51fb8ada105c73f50fba1f617228fcc1d3053947de72a84f4a3eb042c8515177a2ee109a8f9ce5703bd05fe04b817e899b129c26650c7a18e15342ac90a2a3e3160c7f651ef9c7e1c1c2ae8ca4a3db154c88451eba2b616828f4d1e9125606a444251e9834e069446051e78a4e46728f2c2690a89478e2cb84af0aed380e1f7849c86fb0e3c1c4837d1c0546ce29391b2a18f3f9c37e8553218d478649681a9110d477e24283ff23bb017402c8426864b149c19251db8a4e150a8ecc1d30465179e2f3859ca17b150c89e85488d9f396c85e469d8d9e1a728ebc11308214756089917c9d0f171c743849ca3a719bc71451d18b063f9a8e7c52f0b0e171a80dc33520354736089916ca39707648c050898e0e043c6674415a11210528e4c48d0b8d44fe252852f227d471e84d82a29e3f3c7c2a551c58b2e0b0a8e1c1cf099547062c884691cfd46ee8dd871ca37f044c43d51bda2d60a828ddc6c321b946e684490dca36f0a8c14f855f0aa6104c25b859ca36b16342e951b3864a0f0a86ac3c3064643525f6cbed0b692a4628d91b2864b00cc010832487b302641ec49b581ce0a3a4d1c9b50a4614844d149b5936a149454851b38a3e14744cf5139813238e411a4325864a0c5c89c51b1822a45b28d7c44b154546b684d82a0a3471b84371866f0d86468c15051ab822a11548b651a989f643028b6d0bb22d9469e124824d00aa029c070854aa34b07dc17f51a38abe104a8d0c51d0a362a4a743c52d1d0d467e28e851b128146768b783c2a3370c5c1e1519983ae40d28cbc66d0cde1b0c2da8557082535362908d4ca32b16542eb500da01a104a8c9c1a71299464621f9100a0271474809518f9482069c4ae5023a0461052803c115200d46361fc9006a3170cd4290906ca31314847f35187863a0f0a8c2c3ad00a20eca8c1c51b0db146062d784a30a3645fe72d84bca2fb456c2cf46b58d6a168232dc095006a047c32d517b88ba118446648138372204a3f3c1b90fcd353e2c28d4ea2f300c40108124a2ef042c14f4a9f88962a7a558c441156145d61658b049d133a247c651738b6241ca741c2e51dd63a0c7c651718d861b828b7c325062e13220e5c1cb037a132a8a8c52d22a1436686c872a9d173a2c2e4516d8b3e379e38386670d7a379a8b5c55f08213bf677e85a0a2d316b485b51678e0e16728b2c7070b4133c636c86fd0e0e39ec678859ca2bf129c8af5163a046104a8b0c1f709c1457e2c784eea2bb045408988889f17115c7c55013894a404a8adcccf0e0d33ae0d389628def33ac37b4879822a044c43c515980ba07928a3c02103c93fae7f58e891dc91c96392859ea27f0d6426f5133894a14bc28b512f818600d2883c1dd099d43663848eeaa18f39ec14f50b78db21c1c77550ad89b23a92809c5af202541fe17286faa0b716b436c8707216d)) (q (ReplayFast.packedGroup 6 0x134c6a48a0f1f5a0a2c34c83f51b8237cc63e8df71bda2fc40c186f707921c8452b821713a92ade0ac903918f2076c16d8527141e0a2c1428ab698f30b6c63c4d499e22089405d827307ea152263cc5270d422b0e25592b6956f0fd429c8542941f093411280bb04e64a024f4c527049e09442678285095608924c1cac3156d1a861278251050a089213fc48d1e5905660ac877b04fe4b040ac45cd85ca3a2c7724463842a08ca229c50314290f566b58c7f045a370a0acc15907aa118c90286a087ab056421f848707aa40ac7d643d58b5a4ad40ac843f0a4e15ec63c881313061734229909107fe0d0c1a5927709560f541728d490996466c3418e571d3e38c42bf848b1d19114e50789e908a627da6dec0b91d6a4a2263cd20902b1316e87b90f916f1292e10a928b1413433428949e985ca1c3a4bcc29314951c3e0e9909482b3056439889c10e1e25e44e1470f93821cc43878c791b2125e6505879783a63b5a398c5b10b5e2822387c1d31fe11a8654e8a0b03a614941e3c5b11dad05661e381590ef609fe8cd827f1d3d1406292851f13d50f560d488b082b305641e38487253508be0e78ee482b316b41e392b5090e0ca40ac85cd2406260c1ff822f05ca352434286830ce638c48cd8e9f0902122c0a682d10aa63a32117c9df13da0fbc1ea83b70db21cc474f4159878e0d2c1a183290b5a4ad42438527200a1c143888e310d121e5c8cd909107fe3a7c240848b029a05643978e9b006a12ac117870f05ca316c4f485251b8908be802870d0d421c1c3338979045e14048e18ee49b6b08a47c64d5f8a4a147c512497998b625e21eac9df13da0fbc29283d4930727444c38a2703a63b94292866892ff08447c6497992f625e44c1839712fd1cc624590088b9b48644ba8987137626fc1728587094a14bc2e487290e561cc433386e70d123b948d284e0878f0f1c91192b5240616d432e85cd149a270c87a827d23b117361e39223256a480c37e8e7b0db21ca4960852723660c646af84d1039e49ac24590550b99357e293831923664ad41e3920324461b6439492c1090e40e475084cb09520d3c02d926b0916173429692bd1f463efc0c04d4985ca485268acdb51a2a35223f3d28d0a911e5e3f381b924da1e5a6a8c095255d31e62858998878f4b041e38c6f8a4e4af262dd1f1252929ee53d8dbd18f208b46af4a7b94f608a41188c6e94f7316c1158d5094970b9416849d3809e01fa4b8c0b5017e0a3a1e3d2b5090e40e42938fa3258246cc95c89d306323efc0c0810b24d6122c4b883c71d5a142c53d43c7878e074c8f549718b5a40142c0870f0e5e1c1452f8e311d1a0b944f489710a4a3ffa4e9d2b525824ae48d98fa3090e40e429383191f7e274c80287070cce05f40c0814d021649ac2458a4b1dce1402931c15924c54b0e249847e859f085416752c18a4e1dec75090fea57f014403f52bda5124aee94685449d6b031475a52b9a51a3c2295bc527099531460228c50a56b0b64293857b21dd48be0de8222837f15cc0df922ea567085471d4fe1805e3f82958c05d09914abe18b8034a55b115452f445d88aa1172651cb97170604fc65152ab80161a92954c0ed025d4a9e1448250972f04e40a28b96a54b0d3c25484caa5470a2412492a1860e09c4112421b8a1e086a791cf2305854a7e2b884cea41b1004906529b87fe48323cbc797242a1f9a92dcac324b54a4e13a81f4a0734a4c81c8527253601540ef84ab099144ae13c853894970f1c895822f149208544e8422f8e5e292c117496f891a25ba280c9cd0a02271287ad0f51385425684a9214a527028c81c852725261342602c37318094a761658dfca53740e490e5299890e101c0ac9297878612020abc15708f9425684a8684a52b140c4c9529384824a22744c2151d114a462cb8ea50aed4a3e24689fc9503143c0a74a7b94fe29ec2d7851f23a22a0293ec50314f549d60e98feaa0ab3b9493d4e9f87fe49aa229c45320aa3a7c53c4a0f941e0b9493a927c88bb11744eb528b83a63b9293eca3305ca27da932c2c3247f040c2bb505b817602e417c4547a51a151a117ceeb0e1e1c1c93e8667053a08bc82d50f5958a0854505503980ae43d481c923ea3e3142c8f8523fa1ea25dc8145219932e47c628289ba9d5b48644e14ea585324a2a4dec06d018649924bbc0571ebd25c64b8852f12e5118e23189c2878f25dc1e389bd0e1e26fc29789ba937b48fc4c243c78b5a3a944df89a51376173490184a50b0e0f1c756497792ee270c4de89c10b6247c2946c0bb0a7109fe1ff827ea5170a6c01a50f5a1ea0904051852725130fd42a5528797c610cc5c65285973610cc604526784ee07d2719c5811c6509fe243848102ae124a131c26304fd44ee06285388b9b171c2e68587140a0b94522472f8b0244ea36bcee50a3a19a21e3c72f0dae38c424e83c70e2d274e4e99267149943d602b90f4a4ff0564240512ba4fe292c86c829313a1292e149912a93a729344e98a29149616c428e8fe69fdb067417c470f9dd63a9438786d71fda1272941c51d14114a061fa8546a4ff16b493e8a49148a289c8e7851d0bd549f67758ea50e0e19cc16a912b939e14bc4e64fed8b5a160489582e51fda27a41f7851d13b927a64f489eaa4f7281c2978a04a1eb0b6c293857b099612a487a49b1874a) (ReplayFast.packedGroup 6 0x39b437f851909720ca424f84cf0eb101be21880470e8216c485c87450932069c39b848700de10d42cc8ff3035619fc16f84951c8e34f476b44958af214642e182db0e1e1cf221ac5b103721d2c3b2846b0b0a353c08c83450e9e14843ac41ab8e8242e4036806b236a3fcc16f81ab1a0e080468d41ab8af216c43a2853f092a1c3c76b873d0a323912037c06f00da01ac03481ab17162e4c94284d921d21d720d5d0b90e8a069c39b848709321d040dc874b00de01b40358069086a10cc6018bc7074a4a1408c8765236a14fc0ff9286823310fc2cc90a108d6042c80b4047837210c40358069048615fc3b2844b0b0a13dc85c87070e0a1d143a086670d8e06ac8508ee5034e0ff402385cb08d6102408c860f0c2a18642f980750e2a2e622e5c06d220607e46d7457f848610c42bf90b9107d15fe226858521722e1408590a109f306a43da44318862030c2bf880d0f9210fc27b87051c621c1c33385850b3201bc036806b08d611bc3c7848d0b961cbc16f852d058e43f42b984f90eba1f4c0d290a11dca1e1c08581d7091221341a284268f1f1f8c4328ee52516075c3d888590ed70d1429590b48863030c2bf880d0f9210fc27b87070cce16142cc80c1092611ac23784310ed61f8c2d8829321423b9494590950216073c0eb87b10f1e216424483450a564a7c4154431887e13dc3828e310b0a01bc036806b0b5a12342e5872f05be14b416382911a8210c2408c0d30e2a00ec759443180de01b40358da91a12136c21885e08f9320342bf843f1022042c425858121421f22408c57f101a06e4408884b0b0216b42cc843f08d60ffc2428427068a206c8c48840901b15fc4068847048621849578023003211940924861901a1d5440688471c320b2440ac1a90fed203643088150182124c406929b17092036121848d10d206a4406486985923862430c57f0046006409288612536119495748618216030c037806d00d6090c43885890fba3b9c3328e310b96171c16f852d058e15cc27c8861239e21a241fc1a9100d20563b290e5048515fe2bf80c1092601bc036806b102a16b441f8581182a40143828e3119e612342e591031c2a36bc68e8ce904c210c485680ed032604ec09681b71f0533ce60a857f00d601a46518754982b442c41fc815107e3054246844d21bd30560618c14907f20542bf80c10926030c41f8c159cfe211a41fc06f00d6123412191031a3a33a409d8764902b15fc425806b00d21dac2268ca28aff030c085857f1096205441f8e7f10e120fe425858521421f8a40ac44d0ed515fe0608493102a20fc881824300d630542bf8d1d027e1d9260ad1030b12112c0358d1d021604fc893483f8486042c42387c922160a4c77048158216030c41f848d0f920a4c7708814907f442c40ace7f253515fe226876487fb03b41fe843a8187030c885857f018216542498d168aff03042ca8493102a030c2bf85970b3201bc036806b00d2008c00c812508d636bc68e8c151c2a33cc09d90ad0eb915fe2bf884b107e0fe4846876a8f07075c3c14d4d8372204419483451a9a2102885c44b08c21d52168c29305a1425623090949057109c1a2882b10b2369e2908d4e902b030c2b685951b4e12340dc881521ca112c27b87070d7a199c86e883f090a442c0858427068a20ac42c87e30a4216c46a7510b9dce1f8a6d3c0c30b2a212c2bf856d1b4e167c383866721ca49a47738113105e06e440a884b090a49a47738ee50216109c1a2910a9b4f06e440a884b087e369c815881b068a210428392b98a4245a268bc56d1a2d10e61fc8438a15b13748564edf81a606b476f8074a56b0dd470552af83722052872c76b091a1d52061c5910185345e24290e508f52056408848d1029030e68b80c100da01a406187650b2a124c94d813f1799030e06180c100de165c2ca886109264a6c29c8d409a3f122473a4d17818201bc036806b0b2e165443084932536342468b84d91a3d4a961a29114a53721c424688469cb7396c25d52958b620a4c2f0506fa0de166a940c52905121512936c70724c71af4736525b80de01b4035859702b215cc1634d3d84f6073c0fb8d3ca47b149c90cc3452169483682f8224a40b13ac93342e9831e0ba27e8c1391fa147c628d923c813f068404f4043819e010a8f5c48724c52ade2958ab68e6316b4398502b890a40aa75fc0631d7d0b9e0c482e69fa3061c9544d23870e00fc03a4609827e348c1bd8e5d0c12004c0018fd0a3b3013c74951c3895a39528d2c58d0ba609e47f9512f9cd649ba87cc04d00f943de29390f5a1263a72866c293212b043c85142f185e60bc40634f1f9e3e150a82accdd17e204ec687428384a2093c1418224a073024404a8480980b2cfc5ff8c05182d4026048808f02ed3ffe2b6856f02113ab606e80a89d4312a41a184c89d3f35442404e9ba54a1342745c0bf225d2e360a28139171935262b9856b058131e631385ee93d3160492d49bd89d215da0acc59709e9009e81c92b502b20b6c0138c79059627a40ed81dd09123edc4de920c98f34ad463c82cb137931e60ac82db004e3edc293903909120d0c55b834b006a046c0c04ab78956076c2654a0f9dea1c8427841cb83960892390c5350449009e0ac8527156e43fc0ed81dd094e1dec95a9039204a0b6c03f82cb08e20d3c18a8027005a)))) (q (q (q (ReplayFast.packedGroup 6 0x2f43e8886310ce1f5c74b82f910060b9405f801b005607d40f28bc303f62eb23e8c7e50f0a136427f80bf017a00ac42b885d0fa23a5c17c87ff05ca07d45e146cda1e22e92247c091173e063404a8bc906260f84016801b0866123c3668ec506b60db41b9835117892d965de850f17a11f963f282df16ca0254048909117aa120c620856d0ae213d415485a710e6212441e902f0f192f565b28b908fcb2d943f28bd497af019c0688f4897a73b141ae4b91817a124a3f2c58f0b4e3a5c5c887e517a61d0c0d487b897a7006c01581e5012602441728bd30ffd1f9600d802b03ca024c048885d0fca2f4e0eb8bd29723006c01581e501262f5c0478b61175a08b405f80b50052006c0fd820517862f84156828f227a2e441278fd705b6047c5bd4bd58122024c3f08857003600ac0f281d7175a2f4e5ce82cd174d2d965b28e9c800b063c0b1800496cb2d94855886d012a024c5ea8bef0a66143c5fa4ba3811e033406b8b5e96cb14cc15484f296bb2d745d3823117a51e163c28857212220f44148c4718891e160488ba3011e2d9405f80b50036024c0158e9703ca2ec464d8247227a093c16d816303ae1e1264dc971040a2f8a63cc4ff10ad311e016801b21220d4a622c33517f1310e28381d722b63baa60ac5291ef930362d78be78a3a1b6241fc507107d2e66295834b220d2e5e06f80a6972b08ec7654b8d8db632942ae84be8a9f14842a74b859e6e13c24d0c1d7154d267e2ae829c91c3051c2bc88f10afa115447046038c0615fa420c523108126762fc87a29337128483d492981aa348a367c51b0d9d21fe23088e490e3076447c48698226253a432c3f30a95218629a854490bf16e42b3903890b3165c16348538526085416a484d83ae3c6240ac52723b620542a240a381460942425c57d05b63ef2423c2f7026d210e15f82c3033a499409b484183b2153a41fc1d70a9d20e629584ca905f20ac5f38bb8905720ac0fe81f91ac120ae6a282031b25209610281f7179d206e2be84850b8520568da8f9b1d09204e7a284d0901b16f42e0824c8dff122437f480780963ab2210c05b08411ff624484268fef16ec2dc817a8f63059c3d847f382ce058462147ed9bc213646ca47e38ada49ca139c27304491f763ee8d6b1b9e07dc6d147dd8fba08140fd8d8c8fbb355c0ff8d3a8fa70cc425d47bb8f7630ba3dac7b518451f3672a87c9804201f23e1cc3502c632e23ddc16319651ed60b18caa8f63058462347a590ae07643d7479f807a01d22d1c5a3029604fc687479b83ea0abc0e2412f81ea04ba3c7c0fd023d1e1e07a8150843f417c10f4783830e04fc76f477f827e329a3b9c31307c20d723b6c03900e91d960618b8d16ed1d76045808918891d660728fc48eab013c0f281df0ea314ac264474f910606a4494474b809a04923a2c31d06d51cf60d3887e8d3b1a7446281a5125d1a760d481a7111114c634e85308a9f153c8f7859c8c2b267439e89a50f361e7c28185070a1626844cf898b0ef6149c194834521ea266c30a89a68e830f6c1f8473d9d2e25ec0d488908e6f129c90f877b1d4601748fb81f103bd153e2a791ec8e5b160c29785c68e2b15c486784808dff100421046e98dd21cb2355c2d71e5119fe02e8d508c2b111493690048c232afc2908a988c1f00ec077816101a6054463c8074885b065421692a88b970f9c355457f87c20c4c1ad44f987320d8a261c0ef030a054221ac38b079a3eaa218c03b0c21090e0ca8f7883731e8c7ec87148187051409f8c9a80d712148a04047808e1d5440a806b21c210c2035c0470eaa06e442384610862030c036806b086a130c17782c724b60a44421858321464254089877f105e121c12144c3808e1d540dc884708c2008c00c811f024a303416c84890b86146408590c6886b06e4165424380da01ac163925b0aea210c2138d4d103506e602387550862090c24581a921721fda0d5c4871ef90466773806fa10e40ca023c1b9008e122c121806f035611ac242846f0352201c3da85850b6204641a287ed1b4e1ff20dcc0470916090c03781ab08d6121421a8740835706ac0358069089a2e5c41f844d0afe13e2037c047091610c403782430356030c036806b05de0b1c14885750372172c3dd87dd1c5e161484a87070eda1af424390dd09861f0a2e5c1ab21da183c40988390b9640aa307c44d00d601a45cb857e83571d940d5874080df011c2458243087e11ac237848500de1d942c284f70e821c1c14981190cce0a741a281d70eb101be023848b048611ac1ff848508de10c4061806f098715f4036806b05de1f741638e2f0b0a0a4438390950db6199c3b682d90b8614648bb8329068a1f3428381d7098501be023848b048611ac1ff848508de01bc2d8857d004600642e584270216047c77382d91cf6170c28c86fc8b9716c41a2882510a612560eb85211dad01be14984850afa38bc2c2909502321c1c1a286671dca1e0c16c85c30a521e92023c431217210c4023806f092a11340dc806b00d212640d281a91d1e1dcc24387b521da1fcc23288070b0a15fc08c814502720e945ca4495892a42e427c4495889a01ac034849521722e5c41f857f8b0a428224ac0c31cfd01be061874100de06ac73f876483570a4c2d8844b0b0a13dc85087070216199c35e901f1dca1d440e783f910be) (ReplayFast.packedGroup 6 0x106c277473588aa112c41846f987f211142084657989a1f0a002d0910009143604a808f01223d5c39a816718950016002808f0052006c048812502ee423c286873b0efa116c8b6450d803600a409286f9011e02440bb908f000a32b439a87490cae41c42d7850d0db21c7472c86fd0e0e1b0c1498e7b236e1f1a3a4c091011e006c014812502ee423c3e180050b3211aa37cc6f9000a006c0148125011e02440bb908f20e21d2439d845b0ef91d2639a8cad0a4e16bc286871d1cb21bf4361855f052639ec15181cf09a20ca420987c68e6b025404780911eae32d237cc08f0122006c014812502ee423c00286f9106e206428e90c68df345b4002467d821e431a32bc75b08b620ca322c08f01263e722f2c1df243d001600285e50f1a1da47db82d90352202a2f2c005034a1da220dc77b0a4e13e42a14217817a025404892c2800b0014016821706d50a3e10082091991085e01680051caa3a5c2c785a5042e1fec3a487f521da1ee210bc08f0122006c014812502ee069c39d87810efa43b43b84213845a08ac660420b8ade15cc27740c387022db2002c005017e02d404780290036024c015809104163a5c2c88201040e030c109909d227a3df412785a71cfe07947db811f051e438c10b841b2122423c66387b5059a1cec666813f0556325a20dc091210232ac0a2873a851f006c0148fb7023e10fc05f8095011e0214015809103ea0ab415484d31cca1dec29f83290836423c14785e50c8a307c65a8cb1196e32cc64a83e10626064c12e8bd68c8b179416686448bcb024c65685e519311916047906b193e179609f873a851f410c3e342139d2e02d405f828f040e08240308095011e021400d8093005602440ef86451aae35746928d5b18a6351c0fa82ad05520f8418983810196134c67d8d5906ba063412e85e48187081c10485911d2e02fc05a801b012600ac04885a70426030c14781df0c8a34946a382a9059a3562061c5910b4e082410082db0cfa08fc32b801b0052047c04780910eee1d2408787b5055a030a33ec01b0052047c103808f0122195c3bb8749021e425c65446579cfe081c772866d0d86195c39d80730ef211943c090dd0ef9195e00d8029023e39fc04780910f760e040d1874d08ca1d5c84790330ea5084e10982db0f721d0c0d187708427081c1048061017e02d404a808f010a006c049802b01220a3c0ef86451a4a356c6298d471aba0ab415483e10626032c01c8cfb1ab21f6c0c680f50f2609741098eb68c8b02fc05a801b00560a3c0ef848f840208241038d3884171f84105907d000a21b41038209091d14e61f090a68417202c105886d000a08241008061017e02d404a808f010a024c01585390fc22dbc14787af042a361c6dd8db918ce36dc0fa838107c20c4c06582e305c2134c763453990da001410482df0fc2202c414851d1f65082e3f08005040e0824105448f8f5e0ba628f84631da2195a105c78d0416069c405420b90da082c28f907d0f5d082e43685b120fa4acc3d74005817e00ac174800503ea14e44318b6105d20014105853910c61f84436802b017e07d404a808f012602445ce8b5d042a07fc41287af1792123c406907d16ca2f0c5b788730ba211fa29cc5271d2e164433e8e7f042e14e40478029003600ac048817716de1be4092841f09a1177626c8c0a8417001405f80b504163a5c2c8867d051e085c5b785398a721e2440181a30ebd14e600d8029023e00ac05f81f516ae213c0478029003602442d2812502ee2d5c847877d02321e0210bc6f30fae1f6c3a185050f7a16943e587c70f8214748dd420b8fc2082c165886d04f60014105880b017e191410b88630a0a1cd401581f5012214e46cc8d3103f60b347c38ee48a7302fc04a808f010a024426a84d918c2366c6948da507c20b3429f85390fda36742e880d1079236840c885dc96df0b6c7db4b57811e02445ab90eb0f752d8605a808f01223cc40bb878d0f76136484081610f6919160028863005602fc0fa80b5011e024c0488b9d1e6232b40bb878c84170014431886d005602fc0fa80b50036024c83e87e10f5e08547288b9c800b0ba400d802b243e077c174921f039e39942538159000a09ec33e81eb16c2082c32286671dca1f825b0d21f047e399429f877b094e05642cb84d3012a023c04280290036024c04885a705520a9c81f91fb1f6e04948478b7b16aa2dd45be8b7f16de2e040c7825d07c20c4c5eb40058cfa165c05f80bd011e00a404980910a4e1dec90f8533039e420c83e824d05f20b6c43985a71e560a9c5d1903f23f60012439c0bf017a0be404787e110e6202c3c682e520fe058c5b04005a11e2dec5bb8b5516ea00145b74b9d97b213645de47bb98921eea5aecbe309b22efa433cb5d10ce2d641148b5e90cf08ac1168ba890bb0b6c12648578a4e1512427c7890a0a1de23ffc56f22991f9661084b718590ba633e82e88fa302fc05a90bc8f0b44f42a1467d816a006c72842e98fa21f943c287ff05d231e2247c09301222ef41668b9e85d3135426c85c5017e023c00d80930056024485581f503ca2e945de8b9f16b62f440d9822d091e2f0c174867d0431123e2e282ab0ba22e2c2478bcc8fff02fc00d80930056024442788630fae3a5c40181f503ca075c7728b9d174e2e9433382cd03fe3e123e8c7e5017e)) (q (ReplayFast.packedGroup 6 0x2bbe07a87e516aa2b741ef83e5186630c418e818316aa419c61683991ca92b7607a8089030602ca3f2cb5504be09646128c271e22081c610442f9ca22d521afc1a11ecd0cee5658c2a8283095c61380e71e6d04c6071826903ea394460e8c39004200dc02780510fca04c46168c3918660e14071808102820e8c61783dd061e2b7434b868f06760f0c3fb414195de30ca098c051185a134c0718c390eb230d41c4814101020e84617842f0262397c1af47c987421f24724400d80160034713426387ca098a57fc18715fd2c16080923e95ff30740c482b718552bf66198af787462bbe24d8c3495db001461c4aeb80d23d42573c15f02b92b960c482570d492b8e045825d1d912b8679f904095bf30a41568c1c95bb0d7481d84d309b230ec611807924cd036e06d836f0d721d0256dcc21040a309a56cc0e3184e081461c4ad7855a30a2328c25f0ca12b2e1548c28959307fc61c4a81a0d23092330c379150219845658c2903fe308c1548c2b0312036c12c8281044e0f740338ec51d92022c5644acb83fe30a461182a905fa30aa564ce73184919861bc86611d8a2a0681d830d06260f0c6184a799872269e0fd8f451841268680782d09297485481b91f89217148c29089a68f631ec4657488381a63b72431ca33022a24b241bd15d11d520c6418810f0226242a418c893022a21d20abc48702ad20be8298ce48fef1fdc67683cd18651fde1e783c51861071e01981c7256e0d4a3cfc30f2075006600c828910621fdc41782890f3e00642dd828b050a14a441b801f009607d412787210a8520be02788828f3f1e7c00c828b051220bc41b839f222d20be29f87f7003215942b1828b050a0a2427781f5003e20da3cfc79f051220bc2be874b10c5220e2bd8f4a90e74814275803306d51fde00c828910621fdc3cf828b05121bd443988638af20b2c7a28883165e218c58248739e3a21cc3ac8b3309322cb2439c579059504c60c3842f026120be00c82891061206601083668fef158c2b482c30af20a24165464b81da3afa00cc0190af20a24165820716690ef60298126804b0f143a0850f0d6e1a9c1de401981a6206400c879f0afa0a2411387f70c9620bc56f80250e32057c0b3914915d920be11c882f0af615f402e8352909f016c093401980321fde14482410c9715e48ba40198512006401f879f0b7216ec2be864b15c62b641c3802500ea17d435d849915ca1d04570847915ae05f40c2860f22922b4a3a0c3c50e81192e3cf8289044e20642bc9175007e15f401280750e3217bc0af81670bf245247e58aee804b15f40a2904d1105006643988190a7e1e7c2b28563050a0a2429482270032134c27884ef00da1fdc0128361073e192c5848b3b1dee06ec7ea814b15be016438c816715d9192e0c18061007e192c11d824116022c44586825f230e052c585911d00e9192e2bc864b03763f5402c83c30596220c5978b2b15ba051401f81670869192e05e806d00e216ec2be8227161a093c56c814b03861c6401a815f0246017a012c57b1caa00cc01081e516120894588857b0afa2c0412f918716160c442878a7114c20cd40a7401980c20a1400c806d20c607d48348033035e2c0429f8b1104be022c11383c30fee2c2c0c1850f07ca192a00cc873103214fc142828912963bdc11c882f109e268401280191fa9213e1b3884f167a2d4c5908b2516860c3c320c3e90e361374320484f8af615e44278a790a0e29ba4d0c53f103221cc4a5823905120a1477b882f00c2089c1e187f70306268459e8b5315ce2d1c590803f079a0f9460849a19342080459149a19342080458c8adb16262c7412f8311079a2a024d0c061109e135c1cf8b1f15b62c4c58e814b0eda097c88e48738a7e15ec2b285630afa0a141a6839909de21cc0fa915912972c3c1008afe90e715ec2be801f1e991fde2bd85bb051614a434c8f3b011e41e23cfc57905120b2c43987f701ee2bdc09f87f701ee2bdc07c8afd0af6181c582887301a61e7c2f686191d751e7e40c879e8fef008c01485630ad215e42b3828b050a0a2416587f7021238d406347f78af20a24165857b0c0e2c1444180ff0af615f43fb81d71291220e2bc82cb15d5218e43188e090e700741458289106d218e2bd85790afa110422589a0909f213c26b84d91689213e59184d5163520de7288830904b3bec1f84819906e209440c836d0af615f41a68b38906f0db4419c28b07e920962bc8289059620941c68b34904b0a2441288318af20b2c564482f8066008469f482586da1d7a40cc36d10320e141c3875f15a120661b6857b0afa0d341b68b3d07261d7c565480380260d6a3f6c7ed1ad6368c0fc8bf28fdb1fb410081fb17551fb669d820717811ee6441811312951e4e5ef92788ecb0a3c3b291450f2607f43dc47938f2631923b2c765040208246818fd718bd1d963b281ff17163f5c5ad47658eca2d745af816711051f5e3ac86cc8f8703841fa47bd842e031a147ccdb051e2e1c0fe8cd08f7331ec7eb8d0c8f273f5c6854781820a0572147c28f03fe2dca366c82f0f02123c366478981ca43e23c0c82f040a081c0fd8bbe8efb3c9c24947798a42262a3bbc5210db11dc61bd836f18011da61c28e108ebf038c040475ba04a0d323a4d1fb08d11cee02d80f70249179600d802b0bc9106e25385330b26) (ReplayFast.packedGroup 6 0x308c5648a79184d06c60f787d5036e30bc1f48c39036230cc03d8c2d06e60c3c1ae869f01ca019c002800f20d2309412f8aff0c1a035c79b8c2683df06dc61c852d000a01a400384f303de013c0dd8035095a165c27741ef8a5a06dc2798c39036230cc0728005001e3cdc56d41b1836e30bc61c8661184e1d7c24d8c35036e30bc61c8661184e0de406c83a9185a06c476286b9134e1d0461841b7987200140348007036e309c0ff82051846308402781bb006a0c541908754836f30e4002800f01c63cdc53c8c2283630f741b78f6882ab0dac0168c390fca003c79b80e7026330cc001cc29055a0aa460e8003185502ce1d283f480f3001c56e402f870240ea011c18b20b100365aa8023001a2bba011caed001e2bf400ac26d1e79003603681fd1845001e0038c2f002a307c00683e707c202cc61b400d8046308c0068c37000e30bc03c80d71616309c13682671876309426e90d11d8600ba03ccad7183a061c03c8023163101e603c8c270176008c611801d085d01e60118c23000e30bc56b8c1d00c60cec13682671876309426e808b1d564342011c00d186e008c1378c2504ee30ec045833b04d2309c06b8ad7183a018c13a8c2b03261834356802f802a307c0038c2f08f21c7c618402380462b5c60e8155005e30ec0988078805f005460f8107020a00bc5698ade82ab2c2c56b8c1d067603ac0c381551d7d04c60038c2f15ae00bc61c81310cc2309a059c4791861008e0068c371616005460f8ad7183a0cec07580230052003c61980c7030e03945aa813f08f230c404680b2801b003461181b104ea2b5c60e8195000e30bc219833b01d62c2c75e808b0c7906c60068c230362035c6138269161506c66158007185e03ac56b8c1d048618740068c23032a10cc031833b1d7a2b8c612826f02a900365648c27000e30bc0d88c3b09ba06dc56b8c1d032a10cc19d80eb1616003475e41b7800e30bc56b8c1d01d6099c612861f048506c65648c2715ae30740ca8007185e10cc19d80eb04da2c2c75e8155805e022c584401585ce308c58d801518762b5c60e818d0112001c617833b01d6008c014800f04da2c2c0638aeb01ce2d54619813f07ba3afa00ac155184e035c00a4155836e001c61782e718462b5c60e818d01d6099c1358c2518560b3438d863b0c4e055200ac007185e0fa456b8c1d031a0cec04480630c1a1a7c3058eaf05ce308c26e80eb1d7e07bc56480150362309c1ae8c2106da01cc7268b54836f001c61783e905ce308c26e8ad7029a30740c6808900c60cec07580230052003c56a829b02120fdc585860b0c1a3afc75e8eaf0d3e10dc56481ef184e00540d881b71e7a0d743218c3300e60de410742e7805e188417380d7226a309a173cb1d150209bc13a8269184a30ac1738c26950318845404b1d800e30bc0118029001e0fa41ee8c3b186609dc79e80c701ca2bf601e8b5485cf2b5c60e808900c60b34173462195ae001c0a6862109c600c400e802300522b4c20392908c7b3bd461246219ffe082c27785710211001e0188e550c422d5431e8c23007a00bc007800704d22c7231ec1830c430e8457e400795ae3074031833b01d600c4003826d04d209ac1338c3b184630ac6128193011618f476480d9186639541cf8c3909ae434475783a10c422d548288fcc8c3f187c868400795ae307419d80eb004600a400780c70e262bac0648c3316aa04fc0c3812d1d7e397400085f3000d2c763858c3b09d607d231ec63d1ee24342009c01316a910be0fe842e96372b246134ad796362b5c6138269184629e40c1c18316a92b5e5648ad718452c4e5898c2296372b5c58ccc2300522c4e61c8b11801e07fc1008c2715d62d52585c0230052003c06480c69613089461244ed89ca13b42bb4a81805e07d2099c1331cbe15fa19dca8104a600bc1128c2504ba0cea56fc1f5137b138c4de4a819846096c6128253005e0892385c3df07d20f946198c2f18620254389403d984e004e1048c388007064c03180d9027e000c01e85ed0be21a5430c812d0016004c56f8c3b10e630bc1ee870b15c6134c540403d81b2001e03a83931871000e0c9806301b200040038003007a04b461086230c3a418c34f84d30e1630bc2758c3b15bf0f7c1328ec895bb003c09b49a7985a30bc18783dd00ce02541b680d9001e269c61d8add00d2038c5758f371e7609ac6118c25185613740c48bd315c52b761f683ae934f0fb4007826d0c132bac1d7414b81a6052c03a421b84be086a1f5c0e50101060e1008c38801f003c611818316aa30e41f589a7184d0fae61c800f055f07fc61141839872003c1008c2280f304fc5aa400f95be01e45aa813f001d01e603c80b903e204ac61c8131184e08147b58c2080f302e4062807903e9003e61c8c29055a0aa40078c1c81830e7c7ac400f96aa034c6158183018202f456983eb18762b741038c21185206ec8318609055e0a9c2718c2f0aee003c61b819b208a419c616840715c12b763f28b5487d72d541f587e58412309a1f5cb5501a62b7460f819b186e0fac3f28c2b0306030405e806115a6081c6108c290376003c83182af054e30bc2728577020e2b846168f2520ce4aac2f64609818a13ac82e400f81a6060c1c0843307ce003c304826504ae30cc61d8aef8a7e309a56ec7e516aa2bbc61783e915b9))) (q (q (ReplayFast.packedGroup 6 0x166a5d1cf1d058d2e7e24b92128427084c0004b9d81160954764444da41211344694b658a562d9455b90b2971f4824478845f14d52e2e2b7857309e12e0692789b70a3e2afa5bfcb1916f70f0c16286b28fa713f425087d2897f13fc25f4b7985ae0b6c8f04b778a0624da5bacb1308b12dce0fa906904d2091a5b2cb65099120de8ae8837021e25425b7c5210fc92db6283850b14252d967fd81dd09a12d8655b922690d32d84087886896c323a408a888696bf16c46c84b5d83ae28b20aec7811cfa05725abc2931613075c5844b55822a41ca5a9c5730536489a5a3cd2b1a4e07f45d04b4591c6146c4734b3d8a362a6a59cca2f0a5e28c2599d1b11229248e50e91b11245098648e811513e90976130825d1b1121fe165887e924306a44904b2da10e0a82595c935235629ca592c56f0ad215d49064a0f8ae615bc2ba905f141d2c8e2b9856f09e20ac42ea4b1f8c4e120258ec5212035183e0c2860e909b16248e4477186f21dc2231c51f08c520ae283884c891f123c4154b1b87be4932131c2631d3927a60fe90568acb0f847c744bb8aca12ea11ec23d1d211db60478f38885b032c3b6413d827a10b22e5c42b0b95130e0b084c28b8b17144f449838b32260a57bc52915ed2c662428ff88f130eac3c4475d810e1d72589c0e11fb901a603491d8962314a49514b0b85364992141c2d705052c2628d923895ff14849194afd8a464552131d0e9212501960328262930716044c14af785ae4a9a577c29923c52bb61cc83f495cf0164749412f831a04ba56fc057062e0d423cfc3730f3d2b762b6914a897715ac2b984ba8d470fdc2b89221081d0e5e351839695b71234879484b8a52212a56cc1f520c612ac2654ad7851a2196293886495ab14cc8a946ad8a520a2435692a695a70ed47b983b2839b07c40e64acb82164912088c11120dd2b262bd910e954b0b7c8ca4a81a3be3db20aac2d702a929e62ba829902ba3a7a4d3c51b0a462612492c0991c7208da22cc273048d113e227845891cb471c81a48838b223a7429990ab055213c243fc2c1058609d406d48199a0a04fc5e041c5838a499a3f2c1d709790fc61ee83f0897b1c042da86df0cde267c25e47c99e2e40123dcc02509e11c7e22584f68e37110405b470b9cf2003a356c1e103ca14a478d467f998a31746808d7d1afe0f240dc466187f2161483746518ba244aa326c1471eed183e0a2860e8c8715cc14d82992166445231ec10f0226249231dc2c5096239dc869462782ba066c23d462197fa0f245fd461f987a344a30ec0970456345218fc31f1ca918363dc8115021e23920f7c23903dd10c607784308a73023429c4219836a193410c44e98a421474560407985ae01e225dc31f06cd115e2838a74860b075c18282a2886f14a47d4442f83423a721f4c3e9085e10dc24c8bb4886f350c1008bb6885f081c0fd8bcd09322f2a1f4c3e91b0612646bf43e987d210bc0fc84991b6510be24c8c1887d3439c6d6433b8a520a242a54323866a12ea18ec5551c7d0c3616d817a860b426c25f42e78a52152a162c0310042047a133c46104cd0abe22a887e8017002c63d8c5d045231c2137c5bf0609099e2268457154906c60d888e9088223c2107c0d320cd050e82a8143193a05245c74143828604f45bc41b188aa3dfa0c1c56d0aea0b020aac289060901b6036820e8283149489c4131888a02de1fc8335081d01e6294881a807b01ec7a2854a804b15cc2b582be8027037c162400f85b20c1a006c04d1f69002e0058dbf045a3582005c23104563552003c8351ebd000e02b8d50800306c405d80b5162600040d880b5004a2d540078acb1856095c0a08131184d000600081b1017602d458981b1004a2d540018c210016001c617802516aa0f7c61d84eb02a9001e01283dd07d230cc0068c3a800706ec0d880bb004a2d540fa803d036202ec00780e70e1630cc61d83dd09d630ba000c18318462b2c61581b1016e00945aa80070306308c133808b011a309461881c3000230b433f8c210006002e61980e70406309a001c1b1004a0fb400180e88003099c005800100f230740c981b1019200945aa8013184e039c6198387027e419403a426780f230740c981b1019200945aa80610d4a3b24319861d04ce000c01e426780f230740c981b1004a2d54003800f1866039c6138ebb05fa307c5738882841f06ec5704003804a000c5aa4183804a060a0d8c1b10027009400941b1984e06c461c41b78a1e19420d8c005004a2d5400782011e6e308a06dc1c503e900960078069187200140128c3b01b609bc06d8025036230ea06dc20f09a606dc6178025187630e40028069000e2b4c07180e5184e30cc1ee837904ce308c2748205184230a402781bb054e00d44de8ae1061a0c8c616835d18623b1406d4267987202ec0028b10841f30e4002820f1846099c05d8b1084cf30e4107802518760014034800f04ce09be7298c2684cf2b24611424380a23942107c025187609dc933905d003e308456c8e5083df013c78a41b198720014034800f018e09dc15740259872001403480070362134c26b84d5184630bc8348c2503de30cc06c83df0486308402781bb20ba00d405d830d062a0c741078c2d18620db4012424395b230e40d884d309aa30bc0f78c3315ee083e40c807c83df03943e441b18362) (ReplayFast.packedGroup 6 0x3264063819f1e0d327603285970b32001464d8e950a66098c59184f10b7a1c543ce8d6c99373a74249819f24b1326674a81a1187b0bd406344598d3211624fcd099075d12b661e8c951c660b9428389f88797139427183b3230a39a42a440658b3211ac1658065036237dc24c8dfa829f16fc2a24065a186319c2cc81b108d60b2c6fd8b2d07e60db42cb800500ca12b40f981f11dea031c6e0814f0a7614fc4398dcd1bda0f2c15a82b11a1e378c21982fd19290f2e2cc81b108d60b2c59785771c6e10141e1847f0b82121c5b392570d39053e59884d31bfe13bc12f9187073237cc6f4850f0622053c1e58fe6895b165c27881590a7e0e843c9406589a615cc25683c31be60f8c0328ef509ca138c6e08ded1bfe097c28785310ee501962cb84d3057e0b0c6cf879d033a3e4c6998f05200637fc0c88dcd00ca370264bc5b70a95319e2c08c66992b141c51b4c7b8a0e290a633c585187b141c5594c359656150a618cc790db1309e249819b09012f9616582c116db067c5824b6989e6470c2784b6784922ed41264b2d96da141c2858c3088af142c22b4aef80323ad2210c42108452b9e4d186d895032b9c21346dd87fe1b72538c1a1018d29be2448575187e0d1c7fe49c582362b9a492c525124924e60f88158920f15f41ff8aef0ffa0d1c19f86eba53200d236ec57d15011a1e34382fe8cfb16b42d78ac08ca716bc50044fb85da031a22ec3f9022a2cb4208411188b6044216ac5bd0a8906560ca8e9705a9102e163879b05810ede61e8cfe85ab0b541db8c2303ae30d476b43b7938a06a445142d59862284a0cac4fb08ba24ec33e899713be29cc2058a59032a29f414980990a46128c10a82350cea194c16a86eb029a14541db908488bb29bc22e46758946148c33a86770dba05e437884c115fa0f3428a467d98ce117227dc67d186a19f422e8c2305de3a7453784fb0db21c1c22681a52352233a27dc45d149e0bbc74e8939120e24dc61384fb0b062da471e4a6fa2a60bbc205857d09120b647e1800e949f0bbc355467d949e19f2529c57d1a3d19f64ed845d14a624d44668b670cf9294e63389910526102c611848914e2294c10a8fef17ca053416f8e9d14de160c80984a5076e48947214c6780f2102a22ec45d18ce234a63ccc35149f293c5294c719846353c5334c6788ba233441f8521118d11760d2845c924308548f847798a5a17f416f8f8c88bb2484205884b08ba1de463c899088bb11342058c7b1096308c36c870718e211746338a1888bb38bc22e4c7b8352284a63cc52514a531c661189df1aa627625b4c93b08c221ea5b3d17b14e518863108b69078a0f3c5b34c6798463b5c0d481d9111d06560ec899682670654076813298bf04548df45e9a1ba17a438f4c558b0a3bc2629c0df01552f0e27f9198808f011c5e14ba9808e2ea25dfc047177d2ef60238bbc95cf011c5734b65808e2d925b0c04716c12d4e0238b5294f3011c53c4643808e190a385c0470e1531360238ec08007011c0014ae1808e2b8200ac0470029312e02392909893011c7fd47bd808e1ef2623c04721ed205602388148dff011c37f42f1808e0bc2622c0471fed31060239276987f011c752465b808e196a61dc047216530e602390468d33011c34c4c37808e3dd2595c0471f352c760238f3c94bb011c73c40c7808e031a01ac04700691006023840094b714a41314a4f8a3a29c2498c4691eb5102e923840a8aa3110483644b5822a046222ed24b131d102e2058a5d149e14845318c231a9e296a205c45d08162cac7d684b50aa2148452c91ab1261154661186fd20da1afc2a88fe7163930d6290851b14ad102e22e8c35186e3eb425a840a986f117461a84870a520b6c2e1834d1f5a119c25a8b3a986b308c5398a5314e214746a78a64881730d42918c230dfa41b481186dd03b2102a61acc23132e262c6d3898e896b3eb46118c29066a294414984b51a9d30ce7e4847e986306a44664b1d94b21c6c535445d88ba276c4ea89d71846148419a90c5087e41b41fc89d888bb276c4ef89d713aa11742838b1c896b12e425a8efc84e3089413982710ba91de62918778985f037c0be4c2d808e16542fe8f9b0ba52c7658e91649857160c7784c2994c6494c5394c2783b224d25c7c32322e202da226c44d171d3096237901e984716c42d789dc96c707c492a4b05960a04da310c62116c530862a6855720dd307e6b484991acd307622d91b098330bbc1634c11890a405a605c2db04912fee250830497eb14842508e5a97df107c93746598cb2304c95a8e1297cb29c483089908ee309c459246598cb21dc46044be1a32e0a7c2ac855f22c52f7e244842897b315ac2b684651cdd2f5e25581bb09952f560d0876c8e070f243814bd3816a01f25e6ce810a892f2e24d8e22979308a462a476986e61da25e2ce0d1c2e0dbc7104133886604ca5e1c401084d06c613381b0859b0b344e8433d881a012419e4bbf8aee2ef620384050069187e61e861f178a30fa3aac04f1ca202ec82e8bbd03762efc2718754977f2f0c0278e5101762efc82e4bc5879e34625e1c04f1ca202ec82e8bbd037613943aa4bbd977a131c01e4bbf837639940f24bbd809e3d2a5dbd149109e133a5dac05503c92eb60c2818719f12eae08a8bec9753024c5f244bf8942075c25f4ba59e2e)) (q (ReplayFast.packedGroup 6 0x16640138fad0d8e1e140918ca30d561e3c09b801d1fc23a6a3c7cf271e3d1b1e88886c7240e48b43638e6b240e00dc2cc802702661c8417c878f0a4e132c2b9856b03060bb409b46c7806e166401381330e420be43c78527099248742b9856b0956060c17691110d8d1e3e29387250246050a329c0050ca6445402e8c3f0d5a0b1a329c5270ae6194a3c2c2df06023ba4719476d806e149c002875b0992477c624463b8ae618ea3adc00509a2132c1a58c48858315cc160473d8af600146248ae122291cbe5f8814519b91c964e992bf09a11c86281850b119d060e15f81f524ce0a1c0c146c79fc204da356c52717ae499c94081de8cb70b1c3cd9267050e1512329c4ab058e499c83185448c7715ac15a45078596048c66e85030c190b060df84ca856b0b0c15a82c089ef09a43cd434f8a1649f215acbd7252504ce01b8527000a165c3bd921f094e01740998ea102ab47dc0f88c7c8267166401b8527004e1dec90f920908de055402e84a70b2e1d6c1a783191cd601fc18a812121c6399481f852d054e0ad434e8ded1be62fc466e8d0f0e5e0e0409941558ef6487c02e84a70b2e149c00281551d4230fc02641558ef6487c02e85970a4e0d3c18c831521c640fc15882a702aa06fa256ce7701f90f2e29685fc867f0cfc6204037806e141c28189ff157a16c41e5851d1a9e12b20f1c0330042078a276c5b10ca512b62818aae8797140c547426f8c761e3a0c1c26f0a8900de01b83cb09da3c9c256818289c70ffc2428457963e03e424043cb806e13b427183cb13462b5422b873124123712277c28d0a9513b601b833b006e060e4d18ad50e62319c0c18fe689cb001452e8861018d138e0028065000a0efc52e8535179912b6002843d80ca1aaa210c0b909250f2e1e5828905ae14a400f86ad01c24a2220cc2d70d590f2e144928105ae14a43908b6685f31664237420b8a7e0c1a0c1c4610896141c476406585da0bac1df405f85ee0bd41df404d8afa0ffc2bb403780be14cc0268493034200dc02f85330b322cb40268493033e122c29682cb0b2e019415e8d490582060c43983cb087e1cbc34e800514de241c19f8eed075d01960268599165a00dc02f853318ce14d41658597000a0efc0cf819b07fe121416084810522466c3598bd520550136596803700be14cc29a852d0afa001403282df0416013421081f105620be40cc89bd08020d1c8c283af087e106431f8e3302ee1a72210c04d0b32017c29a80650a660b2c7f6914e809b00142cb8b2d006e166402f85350416019416f85330a5a0b2c1b0887320b63e841618add14de30fc026843f1c661a72032c05f006e15f42cb806503e2138c1ff8b19090a15dc14d842102ae20d432d4421965a00dc02f85330b2e0194271887304160ffc1e5843f0afa15dc148806b000a319c3c091f5120d0b9e002869905cd0f2e2be8005075a461419f8c4a8417017c29a8037165a00141df83ff090a055c5bf40658b322cb401b805f0a66319c29682cb0afa165c00282bf057a1f8c14887ff141e04ac398835706c230fc1a38065009a10fc2cf84ad0e0e1c1433386c7087a1214900404d868e01341da4065868e14fc1cf8421084a0f5c406810b1346396202fc59905962cb401b8597000a017c032854904f6082c16f81a104d6139427984ef056e0f2c21f84ed04c616f489e80e3075e1c5420f814d120e316c39284f70e7a3252392c7070e2219cc34482ff05a22282276c1a11e0913962be859706c2124c1ff848516460f0c27684810f3a0b0a105c5990596017c2cb8e9d09ca082c160819f092513962cc82cb0f7207c459680371d3a319c02f857d0b2e00141b084e518fa2f941a38575052212148158bd5084d01962cb800507e6326474e8c9b092607c41ff8485033e352416084ef05360d841cf84210069017e2cc8b2d006e430c63382cb0b2e2cbc16f8b8b18f6152413d805f09de0f2c21f859f0e221a240328725091a0bfc64a405f8b3200142a48b2d006e0b2c5c582b103e207cc2be836109ca13b463e8785068e001457586990eda0ed40f0841900bd31ee5978b2d006e166416590c3171607cc00283bf033201aa5c5c59709e213cc5c585710586067409b80f718f63c142a44c7ba0220e642124b2f8b322cb48618c670596165c3dc8b2f18f613bc1e58731087e3f9c28c854298f7166416587b903e62cbc2a4878518f531f62be8401189531ee0028597165a00dc2cc82cb0f722cbc1b084e5218607cc2a48c670afa2bac34c876d160a07841608291187e0d1c1da805f17ab10fc8fa4b2f8b320b2c01b8597165e082c160879d00d501360268424965f2cb401b839f073240aa3dcc5970f711e1605c8784877f0fcc063420fa4c61ca20c9c4e91529019617f8c7a806f01942458b2d0b2e16640028c9d036211ac01b8573056a0a9c1588d0f1d3a124c05c819b1a66022407a820f1bee497415380d90562378c15a8d0f03260d844398c3f1bfe0f7c1328ebf0b4604e40268cdc841f378c68781931d3a083c277852d0a7e1cbc9388c7a841f343c1d0839917e2168c1078de8806f166423581b1193a01945968c9f079607c42cb800505962cbc6fb8577194a3a5429985491bfe11dc23a8bd5177e3bd46998df318fa00dc6e08163077d32962cb8be4993f166464e81f300ca2cb42cb800507e6) (ReplayFast.packedGroup 6 0x4c2d8854d0aae16bc48e89f5022222ba2f5c345243917660b18718836f0f940db44ef8a52151221ec529000a1a64622854485e702e41798437001e066c29e85d885e30fcc27742b78fe61ed215acc3b22290a0e293857b1ce907c622a9216837f0cd45144155877e1522061c2f122550136026928880d3138c80f404d81c2093201bc0c318c62fe41c28c02802701a40098037009a0d140028527188e190c90e8ea106d648dc02f82b6809b01a40098595006e15ec2cc800502aa01342958ab703ba3a840df8c3f006a10042bb8785098a17ac07b8c10837f129c0028ea1099247dc0f8843c809b055400980370a4e01a42ca8fe1037e01320aac03700d20554293875b0b3215ec00992b70ae615c425582b524ce17ac07b8c24809b121402684c5050517a62d885af12e5116616d8ac888a7201c0c042f9839e3fc2173c595174642e215bc005188e16542bd923505ea175c22c85e9033e198c1df860910c901a600980370a4e0bd40028c47056e073c034805d05f2114c2f482df05ee017c2a582e704f62bac569843f0d0e194c7f845e98af6165426280050c8615dc17a8c470bae11640818f1c88b341741634453800a190c62386ad0a150be615b806900ba00dc26280130a4e0ad40028c470b2a15ec2cc8319240e3ee40ef82f90bae0bdc7c882a5188a0b9c07284670b461c8217cc0130b2a01a401b857b056e01747dc920703be149c73582f905ea2c9415a8005188a0b9c34c80e1101a217453c42f98922004a034c013006e149c17a8005188e16542bd8599222a15cc25592350f0a01a428582f905ee017c304854a85f3116488a4069806e004c15b8527056a0be403485d108a50ad60028543185a1512034c013056e001401b8c4714be4ab417c85270632114c17b85950ba6311417a81cb222a12ec2cc846700d23f84173869901ca0384602824d05b646c45bb4069800a004c01b8c47222a12ec25485730af6165472b873d00d2077460282b50f1d114e0028013006e311c88a82f50b32116215ac50305690be60028c470a4e16542bd82ef21720c6472b878508a60be43558ea288a715cc5d186ab1fc10ade0098599006e001462382f5256e149c2558785056e15cc285845900be152c17b80c701c600dc0098005188e1664229450b85ea165456b82ef21723d1c0634459859617a215bc03700260014623921d255a149c2cc8e9b1cd6015c32b8847000a004c01b8c47256e12ac2ca85fd0bae067c28582b70f1e149428e845913291e3e61191d118e1195e2938005188e4adc25587850ae615c42bd85ea8ca7357c30a851d130917ae2ca8c1910fd0bd617a85370bf910f61a1843c8a0f17ac42644e58a562d82229c46b15a505562538597000a13341a5834302a910f6253834b18f90ade2818a54856b29dc28f899285073a842bd8005099215c42b58a8082672adc5ba84d080cb001461d8c490991004e09980370a4e15ec0028283056a004c1a292a51d4215c42b589c50ff9004e00982b5039e0a0c01b813300ca260c229859908d60b2c5988005056e2d941a7c03125310ade15b89c11fcd01961418133000a0d3c19d828900ca003a1a7c03702662b5c2cc846b0026260c22982b5039e3a8c21e83ed069d10f61b5925c856f0adc6e389ab0f92044c280888a869f1cc47f389c10f92486c280896e856f16048be42b5850600dc099852709a20d0494c865285070a0c0998037068a4a942b885270b32004c750921d0ad60ad415b8485084d0ad600286430af60ad443f42838026166401b8133000a11ac2838ad705063dbc21e834f25020a2416b8f93060d0d3e3ce859908d6114c09186570a060d3c6e38960887b004c2cc846b0a0e04cc00284e5087a0cea272c0130b3211ac2838283006e04cc2298ea3056a15ac88a832909c9141e22985990a0d0a0e01b8527026613441948ac30026114c56b8fdd050613923c2c1f524ce4792329c527000a13445618c3a856b001432185270ca60ad403283012051114e22a844b08a517a625581f5004913964c1859f0e0e1af43988fe713564084281834e88a7140c5504013806e04cc29390b50b2e0d2425380050c8615ec2cc84530bd2149c90f923d15ae0b6427282ed001e1aac0098fe1209a3aa2229c0370266149c85a85970692129c00286430af6166422985e98596210c0f88bbe88a700dc0998527247a1664002864315ae139417686ab0362149c85a903f15ae3f7491e81230692487c2cb81df17ae438c42c839b1f9e195c229888912a217a44ad445387ee48f429390b50652114a3b6c44b13e107ce2cb853503e613c2363c39d0eaa438a32dc4551355114e8028dc70e0e448c4d54425834e1d3a1a7c90f0a4a250a17cc527030744547ca84ca826704cc2cc8037004e060c28584530a06069c49b42b781ee047c02c875a830704cc1a78599006e009c29382f90d8e060c15b82ab0d561e3c2b8865b1d9a1314212465b806e1d6c07b901e856f00dc29387210af60adc2b885730ad612ac90487850cb50ade01b85270e4a4454265834b24121e1465186ab1f61060e01b81330e420be436387b92222149c392878f0ae615ac2558183056e1db47f087ec8edb00dc255856b0ae6149c2bd80050eb62b843b6478f8a4e132c7f0878f026d1ee629387250b451b1e17c80370a4e1c940998721069e))))) (q (q (q (ReplayFast.packedGroup 6 0x2112012c0690b3217ac237802483ef28940d389448237357c3c7898480d3046c266801303ee0a0403444cd8b6216bc4fa428188962a0c28e8aa283ef004c0fb80690b6216bc1308a5483ef046c007801303ed046e22a811a844716c42d789fa8237004c08d82230b0a166c38386bd0df236442d885af04c1088e5af82228237046c29580130502168438387050d7a13342c283f91cda0ca4267849f252907de0fb91930a3a069c49e44cd899a14748d5893e899b2c944ab42af93ea14744f1428184461984130851d1665088e592891683ef248c28e892b164a28c208dc0130b3211ac0d8811b055e048c2d78ef315e5046e4d5811b239a2c9443e411b8a3a14948e6889a80d33bc42c2858312aa2c8c550400fa43e003c2f58068822315c408d87fc80d318ec03482d9001e07dc08883011f6e0b642938ad7243a2b0c1408fc7187603dc75441f780d2003c16c8527256e2b5c90e8ac30f0a15cc2b58fc7058e1cec75441118026166423581b10a4e2b0c3c28ddd1b6207dc6c04069801e01a4266834521fe146408882ef0e62129c41c89110026088a034c00f0bd604442a3830105d6003c0098527165a0a240e580688a8f003c293921d1586152c3c283a70d99044600785eb02220f562cc81b0844707c432d91688223088c87f851902222442111c00f044642e42ca8527256e2b5c56182f50ae61e14163819f0cc5088e0078013165a2bdc111406982460f544188cde801f4824007402580d2407c815831709c5003e01282d9165e003c1448025001e0b64146921d1f8e44bc7544025a43e0092143c0fd176d088e11185fc804b004c0078025050e1664181c46f1bf9088e4e0858104450a1e29383031035088e35a8222804b003c144921d240e0a1c01280130c390096177915324ce0092143ce6b240e003c1808013050e07d42a3861d8e62260c2cd87070cce3644111c2230cbd009601292b68a8f2b242b992b6801f487c00744d995ca30420e6c2990399003e0078b3114f60b5c3ad852b05ae094430e801f09b2029c589854694f7003c2cc91b30e791d6e17783068e7b11bc034465f8eb61404866873c84474a2c280400f8446166401382ef001d088e31d8222857b446478e82bc8c772b0c30e42818c76132a111c5270b3211c417d8ac304460a0405684d08503048c0098a7b106200046618cd519b206cc12a80cf0502197c7698b891e052cfe48a810f11492cc616c8b2f8912409a596cad71fba4872592c1152176379c2cd4911802636423adc75b12212c8e08a8cf09623038c1284ae5858a138a567c5af0db10dee6118acf16820dec5a548478336031a39ec7c91135140639e8501108d2abe2ca8aae95c300dc1d78194855f0abc6c84add817a02d405f90c91ca21b32547cf3f151d2b666248bbe855f30ac1574ac98b2a2e8c8ca4abda4a2482a558c2f718792abe17b8135058d2a4e31f8f4504992a3e72b8fc0950327dc22089fc94f3085483090a50cad028e29480a28eff1dfc5ee4611a342184253bcab1154d29d619a8bf494df118422588a894bf2ae42208aaa94ab004c2d885af184227d2514cd01027e2ee215acc490569283e1ac88d293ff0b9450349c5865e30a24cacca11c35264e2d885af140d07a672081e90ba90d1e1a38c10925b084c65f465388d6194a485c90b125925ee29085b492d706a4310492d952a14944dc462191860694496461f8fee188409d861e92a325ac4434391872225445c3497982b60422411d27b14151da60108033012a2efa1bec5ad1e650dc63b4837d06e2382c1bb8e068ed32f143b48e0906f238121b8c38306e2384a197c979065e2a9a3d5c8230f550cbe1978333152525e61988333150d25ce3d782150fc125be1e1848292d7069c4614943834e22d245fc425117d1cd639a883d08822122483c3650ded1dfe6df81fd1b150e460a2877e871f0e444a1839507120e3c5fe482f980a2cfc89b89068fef1fdc4178ce28723250c1c8838b0706304a1c8cc010722382a4a1c94312d60e141c38c1692d7303c1c68e2092b712241a6495182722e6a26cc5270956133a22fc95117811136226920908bd0dd65f5837489af256c26b84d91be1256e6cc84d51b4917762ee8bc709aa2f424a8cd9906f636724a1ce0d1c120e4c5ff45dd89ae1772487cd3b18c208b46c44909802637f232ccbb31776143c5d34037806e1962483cb3f2251117e22f844911e10dd61ba8de8917323c40d2895886eb2fc41ba8dec85874a4c1614891890e2b22444c34b023a304243fc3ff0fe60c5c24048798b06161451c4865878a0f3c645486192f20584773455b8ab6104a127c093011e093a322c529213d028e32286990146031a42ec51d13cd21662b782730ee21752423c51d12d5210e28e8d90903f303451047ff8b5e460a3f9c3ff252d1f2628f851d11211ee628d851d11b11ed634090bf030118f643c863d1171046e08e811b18911e3e28e897a8edb272410a897c8eb71474484473d8a0225ca21ac0cb08691c862b48a0e863b153418e41c78376071a356c4af16c51a1e0ca8a748caf16bc40f453980ce14e221ac0450869187616b8b1084d309a456c431d8b660c72218c27b0c3905260a4843088b7035c57241c7803e071a222c76d088a116c45444e38786138a329c1b11bf9182679f805b06a517f63988d908223) (q (ReplayFast.packedGroup 6 0xe0c1bb8d9706c63662535c9e91b3529a64648d9d14d2368c1c28fdf1b2d29a64648d9d1b320de46d148bf917e3632522c3811b4528161c68da2872b0e546d149e982c626ee23c8d289267062c0c48da106be3652483cbc10172226a47fc819028a3c8466548fd885a226e40c8145113523260738d8d01ca22fe4f48bc091373b6c66548858f46332a426caf50b8521062ca8ba31fe51d8600988408e9f2ef493f80348ca70b2c32946d1998a2e1c0fc8cd08d8b1d3c45f46a3a1ae2ef232dc5b10b6a19ec1e381cf1c8e3e3413d821114a910e621c8a45035223fa150c2a1234619b4260855b8d86156a229c5250df90bce179870a8873281454b8439137614942d88669087226ec9458a048873281447f8079155243b455a410f98be24cc08788c8871f241c1c7435783a626920ffc48d1e1a2132095ce9711821b144818439065223bc246858908ca239c1fc843f0af20d5c1f6865b093a236c16f86d30daa1b4419a86bd0d9238c447b843b109a1dec29391150d4604ac29681ff0a8910e623288e711de10fc53343578d8a240c23288e711de10fc1ab91db0ec10d5e194848d0b1214b442687290e561af436490330872069c0858357110a0ebc44d85bd0b7e14a4229489b865248dc268876191ee0cd446d46c58ec229a453586c50a6614dc47e88f720522bac44d8329075e3eec190911491371d845348a6b11fa23dc81486991136236c292846511ce23bc1fc843f0dfe41b247ec6c50a6623f423288e711de10fc46d84a109fe2e3a362c46511ce1d84477843f102a1b1405bc0b711b529ae23288e70ec223bc21f83f311b6311440a86c5016f02dc47b4a698b1a0bdc24885d68d8b10fc74282df236a122c35e86d30d8a1a2424e83ed0a9209ec86d82ff1181299e73686bd07f216b4743851920d929962b88573021129562948c0a925b122c8ca4213842624b2525c08b1f4928961e48c7e9423075c4db4a0f88de4a9423549b783a626da4ecc1cf0049179e6da85e6931f16d48e98ef09197199c35e8a54801f003c5488a11141e299c53484a522a614b417789d90a061aac4c745038a3e292a007c9d914da232c5358a2514ca283c53385031e32073c0074a55853e157c8eb4a098a3e08545048ee694a309f44fa4a0f941e2994512ca690a36308c37e8e7b180e2762507c4a7141e263c41c81cf14a227641e3851d14d1283e113873691973a5c46581a9142127d60e982e89383006c5e949798cde19ec43044f783ba076c01a41ff8ad615cc27b8d48826b04d44bc41fd938207f460481ff178d07f610481fd1b5527066ec8be30402363a4d9d11509520f0a4d4c3c50e820c44800498580ce02341f08ec88e9706040be80f90e9525ce0d4895783ae074c4c0474f834a1d3a4aac1d31351254e02e80570d41250651281a911b524fe425859b8966166a49ed1b9117924ae00990b692470d9c417491783a62fb245cc1cf078d1e6644e82151161015602a87991ec2316487743f186de0fc2401c6190d2a10cc1f3880319cd1cbe01f80d300e9188618f882e884714a431f8b110101100605d83f485f7113423782fb0e5e254217dc44d08de0bec16283671bd90bee31088b90352283c17d429b853639f2023c401008e0ea4211487190e22272488c97310d9242e0498e0110d922461a28111099121fe94992671d0921662b88b9908011ba624686e888bb074c22e48458a3e0a4c10a906122a2144a39bc5970e6d1ba62c491cf0dd244fa25dc22d1b710d9625d836509911de63388778907f258c08a8aaa9063065450d4323864645c438d42138002084c1188cd290572c1473b81368ffb06944b147d38b7e0c2a2e2c5c51d190d1e08e83468dff16c42d788ae872f0cc41cb87d284ff16b413f420f841e21322b0c3f90b16158232fc2150cbe214a19fc33f0dfd1fce1d28dfc8f1f03e4937475b8066451a168cee715960b420fbc34f004a07dc3ad8a21034e25023adc75b03ee0094009878f0b0a3bc42ac85af12ba425447b478f804a0d3c0fb875b0f1e069c4a9478f802628dc62a85af14811d6e28e8025069e07dc8c74413866a104a0fbc83f0eb60d3c28d81f68973045415184b920191d6e290883e8e7733c42a685591d311be60e488588d6b121443f4675890a1fca330c29b155d073625781cc884b2f642d241338a5604ca17dc2fb08490b9e17782e68cbf076433a465b8b122b6a30ec48b173d0a6614c8b5289ef13dc16345fd80362b721a7c0130bfa293c1a745fd8bfa0d3c0128ad5134613b477885b50aa6160c33791f913650d3e009834f004a187441f84e91679187654a867d09d2187231dc1d7078d187662a8ab2869f0d3c77587070db64ae431d434f869e1874425834f15ee18fc30e8529051200942cc8a9f050211ac5668b2704062c3230ec34f004a18748b4852110562cfc621461d80f2187231dc82b03ae44844f5461d92923bfc4558919183a27ca230c44b08c223ba1a7c34f0bfb00942cdc9a3107d0d3e012834f121626e40e98ff108962aca2a3c01322d10d3e0128013134645a2181c94903b220c2140c2d921dd085e16d8890804b487c007d21d042e16540078349004a4adc56185710ae615ec1a7848720722b6210bc00f0692009495b8ac30ae615ac2bd834f090e085c56c400fa412166400782cb00260c0a034c5850b06) (ReplayFast.packedGroup 6 0x27469483d3030a054c0a882971cb103de1c3814500b5018e51c84ff146d0036031800d1b3e366c02d8055073e36641f08da300061bd45e081211b2e01c40698fd30aca135a006c12f18c2003403180f700b604bc630814580a631641eb8b151f0103de07b83bc825f368c001800d00c61bd409080551782365c6cd831106da01c421a80cb079a057c88984b71a76016472740639a0a366c03181011b3d018e02d805506da01c43c4839f1782366403183830afe318434d87930fda39740978ed480c7016c02a839f1b320f843c48bc11b46018c04681211b2e0db42198da1028a057c0b1c03f1b32001403180710006034c0c387831e4a3f4c2f684d70c4a1a941af82531b2a031c170819b209634a20a2c05b00aa0e7c6cc83e10f12368c046836d028a17b434a877309ae0d7c6ca845b063d040621f800d020105165e08071085a1e4c3f68ed518c1048602d8055001a0e94090412f82d604ba090cd9f020316ac0d8405b9b3a016c08040a9978201c42f8841c80b7367400180a9070e01c402d8d97001a000c0af8bdb18c205cc0b5817501ea11aa02dc05b02420514682412180aa0ea45e0836d00e210dc0c3815f001a18ac3c3878f1a51016e02a83a900b60db4006800302423f9407580f71a522eb42fd862b02a2058c7ee8c608bf72f0403884378be610762168c610f263e643f643d1928621ea1c3c00d024503d621b8f7c80ab01540068f8b1b3d0156234800d801a015404bc0971b3d02a67988bc0801b107c6cb80551b3a1024038800d06da02a46cc830f01ea0e1c5e0803f07a224a21c3c0031e6103d620f8d9700060f3c63080531f3e057c0b58d2901ea39445e040f5830a01c449485ed0c4a12646d08f2101e902a6232841f1b2e368c05483c5230e366a054c07100262372006c41f1b2e01546ce840900e2000c0548d99001a3d645e08d9b070e00fc49483c506220f42054c41f1b2e107402a8d9d06de02a21e8d1050bdd02a60388003118e11bc1e78c6100a63e7c1aa80a880ab000c1fa83d120560f446cb85fb0f1211945e08da3040e34ec6cd8071162a004c46e83cd00aa31822fdc3c30bf6367c3c48bc107a2368c1038d3b00b226cc7c445fb87a210fc81543d180062bb427383a7083e0f442b2c53f0f25139e00183f487a3368c2d584f309ae004c21c412f825e34a21c1c60308590c7e29f8d8c856713e46cc41ad845608c46c4922f1a75051e1c98da2828b03dc5f740c981a2209404e4071800601c45e080c91a0a04e47988cca819301c45e080030192332c0a381451b3d055e00181459f4e3c746d081450756010a0a2c003010103260388bc100061bd2038c0710d7205146658819019206b40ab806b0245055e0ce87e302ad06b6038889a819301c43ce88188007000c541404389323672001c043070623246ce81c90006365c0648bc1120e1cbc01f85ed0bde18942fc83d11a5206b46288edf056631820d6c31f18c20f4469481611996014c02180fb035a047a1e8c0031b2e0e0c46480c9120e2f0439785ed0d16367423c8564863f000c6cb8383119203244838bc10e5e17b43458d9d13d21592064c1ad008602e406e8c610192058c3c08d288567037c6c682fd1b2a0acc07ac15101ea34120d6c15f0006365c4648d9d035a2f044838bdb09cd06b60af80c98006365c1c188c91b3a032407180dd1b1a31841e78c5107a217fc30085e30d762c6c6d2835f1b2a0bf47a94003808607241c188c91b3a03240018bc101c603740288d8d18c2021c0d68d9f1fbe0ea46cc806707ba0c7c2fd8ccb00820f4404d85f70fd21a946ca825906be36922fdc3a9217d0c7e0af816302ce34a4665841f1fc907260c481871b2a0acc68240039192367400181018936367a01cc60f1a51000e0808d05030e01c44838061008623246ce80c91fbe36641ee803901be363418f85f1173a36240e485fb011a02246cd8d29020a000a2fdc04300e23f7c6cc803901be363403081011a0a061c4648d9d07ba0324483831f0be22e746c485fb0ee2365218fc071063d17ee0388fdf1b3200e406f8d8d119236741ee890700c2116c2f6831e8203010c0808f1c87a3010c2b7857501762c54113822b07a115964288d9a87a3087c6c4431f97820e0c216831f18c1010e0218d9f035b232404bc49b1b39010e54188c91b3a032404b8d99110a31840218d97079e01141f886b70d4e17e42b24043910a31844648d9d00860f245368d9a808706b40718d8d110a31844648d9d012e36641ee838301920f4469d882500850f460d683a901c62a0c1c188c908420654263854a835b221404b8d99150600e66308bc1007223241c188fd01d21ae42fd86290c6a1aa413d842d0bda021c4648d9d07ba019c064856507920f446cd84791a52058c0c281ad02a61a941708fb28acb032404e856514d5221606e80df117d1fa616f82fd08b60c243f446b991fe2f0204bc09709cf318406e831f81be1e4a04bcfdf1b2e0e0c4648d9d01920f3c04b8d8d01c62f0418f8f351b4a139c3a287411b35139e54184e70842174415f431f8d721adc2f885f914d2221204bc8c9012e2c5413d831f074603a218fc369063e139c2a44a83919229ee6ce84991b4129b61e7919b1b2d23f60388383017217c447e4a6980e20e0c05c842d1db620621c1c8c91b3a0db45348d9f06ef))) (q (q (ReplayFast.packedGroup 6 0x31c1368f551b19029e0c480451b360234352863300e2054c24d809f9b1a14fc6ce409b83120034665807102ce029c0a9831e80230184008400980a2000c004836d00ae0302004c02f1b2a09940c480511b3e01146cd808d001a332c0048bc100c200ec06980119d4e052a004c0091b2e01446cf8003093604046ce4009805e3654132818900a2367c0228d9b011a003466580710652103404d8bc1002200240338d990152318404f80b3078a092c6ce8bdf0742203a059c0451b360c440068ccb00920ce4346868b077502a61e68800802301146cd808d00a2367c0178d950312099404d8bc1001a332c008809f18c203341e6899d0c09027e1b68680802301146cd808d00a2367c0178d950312099404d8bc10022036406680d71b3a31846c68da3013e1a3434a879f1b320e843e1409f808a366c188800d19960cf425b8f991a7500460228d9b011a0624132809b17820c440068ccb081a01240388ec90c0a3f8c30986911da618cc19c83cd18c2012c125880702be089c0a98f771b1a0044715821b1b11026e030838b01a63a9c090402f80a2367c6d080451b3600346658003034230e46c4802f1b2e0124206831101362f041c581210bda17bc345868f06720f34630808f186e0f046d2409b801a332c0288d9f005e365c2068da1008a366c03880030136369404f8c3718c202441e6880101de34a204dc00d199600bc6cb80491b42068400180971872362402880451b36097c04d8b2b0122023c69481770f62318439983cd0e45026e6c4825f008a366c287852d001a332c6cf8d97081a368c1c4809b1b320e8416a842914c1026e3cf84d50a6100be04b80f7012e01446cf802f06fe0aca017c0d3001a332c01d8da10342000c04b8c3900a2367c0a585ef0bf202a463081670136243c0178da2815317b432485f101a601840d080031872362416f8045011e25dc61b8a711656089c6d290b104a63634525821d207a061437d409780a2025a02bcd9f06da0dda028cda100a202a402b80b3014e055c22f40b39b4202a427340579b4202a400183f500e200346658da102c62f0401d80d300ea17b430c80571a0a03b40c3812c80af368405980a718c2015c04780a9001e01446cc80451b360f841898071001a332c0b18bc10076034c03a85ed0d2a0d742c58067087e02340018b15162e067c14b8185039206246948d9501fe30dc15d8da51e7e136c01a81af0bb603c40798f6307f90a5e04780451b360f84033808d00061a940b9c253018d058e05980a90006020a053c00d014e332a059c003016602a41fa40b3808a366c0548d9701661adc6ce80d90e81055e3408c60816701146cd8003016603061fa8d9c815303041b680451b3601446cc831307c2019c0068ccb00e2000c1d283a91b3a2f046d180d9007601d400280a90bda1a5430c835d09ae30dc6ca818915c636245d4819b033e34a468280ef025903061b680451b3601446cc83e100ce02340068ccb00e2000c6cb80c107562f046d180d31fa63c9400284d70bda24cc3528253018e066c0cf8d291a0a05840b140c180a2365c0228d9b1b3a0f1406c8d9907e21adc059c6a710a101460228d9b00e2000c7ef8d971e5e367406c805106da0e8c5e089290bea1aec3a0405186d242a40068fdf1822119a022c00d199601440608c6102ce02cc02240c181822f04403824b02ae003423c8487061903060608d9d2336365c0ab800d199601c449485ed0c4a0a5a0abc0c114f5051e0ab8d0481830144059c0c10165032667384330c461a7c7cb40a782ce0112028c8352336365c0288c610006029c0af800d1996367c0648d2901de01c47bb861302e5032623c809d1b41014604e8da1137600346658167008a05cc3098050813b125c6cf4039801a332c0cb8038805f011407b804500e210b438c85ed0d2a02746c6853f1b4a466c6cd802f1b320e6418a92111c9500be189802e813b089c02e822b1e2a3622022c097008a3674068800d199601040648d9907463d646cd83c9013a17dc3458fdf07463d646cd8d9d10a2365a064cd9d001a332c02083dd028e365c1e7836f0191051e02280030752020a022cd9d001a332c02080711782051c21680450bda0f243128d9b0932368414bc479098634a20a3cd9d028e2f020ccc00d1996000c7e8861b0bf21e8c1e68d9702030e9c1fa40b3800602cc7e28bc0816706646cc800d1996000c14b85ed0be61a5431b80b302be059c6308835014d02ce03880030166365c6d1879f1b4a14fc49981ad1b1a31340a981008167000c059429781a60034665803b1b3201c45228074833306645e0800d199634a400183f506da183a0ccc0031f8901460068ccb02c203bc0388d9f03323ddc5e080511b2d05ce0068ccb01de06140b941ad80e209b413c8d8d02a63652028c31700a20e9c7304199801a332c24d8d9d01a605246cb84f91b320dfc30741738c5205420a9c0d71e8105162e58eb11eed04be1c48da2824300fc0a541018332365207bc07b1781032e1ce836280b701ec6cb40559e4a368a022c42d01963c2a006cda300b6003407b8c61070e057c0908d9700aa0db40858071008a366418781011b3e1e245e0842d0e3217b411386952076369429f81ad1b19011663080cd008a057c1b68071162e0e7c1d08d9f178210b424b85ed0bde368431285f908f2) (ReplayFast.packedGroup 6 0x3a5c259819511aa223c0ea88b51d12228a004c81523b6151446a852f038a233c4da8eb50b1e129c00441af835e054c0eb851b078e228a0d7c00f0372223c0d788d50a3e308c28341c59d2e06b20dcc1b9035906be0d681af111e06e674b821707a106be28f874d188e233c2528657042a228a0d6c8d300261d340d788d5032a311c4678583035a16720d7c0131dd606b63838c0d118d06661548b68831f004c2d0418b8ef6445425483b10c7e013c6488e51079e0fcc710418987f2455a0c3c13b102104d6203813481a30344827418589fa0e5a0b9c52507b103ee07d914882d712bc49c40a58b0602920b2c57b15b1058e2d6850681470b6c05141619276069c50c415780263baa0a9c9db02a6055c74b8a1282af055c34382e50e1e264463c865a82af24d40ab8a13034623320abce9702a71a1c53980131e32073c0fb868714e6004c78c81cf02a60d3c50941538d0e29cc2c080130b3a1c4434487070ce63c640e782e51d063c042f3821104f629544c8414b8a5e17320a4c9d30845010e17a8b650cc2010a0a3c5271122009a0a2c3412169033e1798a5280930764251851f052608547728feb221219ac332804902f21bc43388afd08c6144c28a8f8d019e05941e6826507ca063c767413d842a3b9c50487790cc904be49090a5059d004667b8c931a4200440dc4121839e07da087c5910b49013616b8289009a0cea07fc2cb058503de0ec83c681e7119407980ff01ee119407981cf0bd6075c47c41018b5a48aa07fc0f308ca03e6480851d11b903de1e388b081e7004c07985eb039e10fc2d087070cce3b944578c0d114903ce21f85a10e0e03cc46c8c0d11ed03ce21f893f0b421c1c36d81f7039e448418e877711b503c64bc85b481db0ffc18c40d994fa0d6455c40d782722e4a069c10f051d032e95884ca819307ec5ad40c198ba31940fc8b6a8167454c4b840b1936a150a057c9df14fa265c054c4a50a05029e2c390fa814b161c2c58aba813f12a4267409d92363c644b0409b9fc24ada04bc5810b3a1c1c333807b845e009203ac1d703a626e201cc1d7007101c615c80da80c329340d3896480b7162424683f9088216b48c6827f0e3a0df4393818901b21b2c1ef82650c9610ea02bc8070e950156340874a80a7014c07c816b023d01468148f450a4e445491b83211f75012e2b884c5084d01168d78a5e80870efc34c9028807740d4371866f053a156425e403983a6225a017c18f15c5008e36681c5004600bc60d82031b0900be10482051775008e6ef8be9040e358a00ac61d1796484a008ce0f19260f3470f400d817a066c5328034801302ec1368b84800700240218009031601146cd800d199601c40088d970092000c00a84e706da0eac1cf8bc11b32034c03a85f1130900566cf84970011000e0048003004600545e0802f00721f346cc4039801210ac21981471b3d00be1d083ab1b3210ac6cf4015815e094c0068ccb0022365c02480451b3600241f18071002a139c1b680750bda00e40178d9880730db40068ccb00060e7c6cf8da3027a00146828039018d00be7e988031a0a00bc6c6853f09ae368a011c0af0022365c0118bc100762814007403b801a332c0088d97009201146cd800907c601c41b680750bda1a547cb8d99073e0272011c0231a0a0034665803b01d603bc77c8d288077008c682802f1b1a00ec6c4825f0a7e369201dc0231a0a00bc6c682530022365c00480451b3600346658071012614fc6d282651b2a06743898d99007605146cf914318c20f346d187a31fb61e7a01dc00d1996057c0b38b9518c100be001825704aa09646ca8d891b4a024c7c94023808a366c0088d97001a332c0048fd1002a2f040cc8c610d02003466580ed008a366c1f1807106da0e840648d98802b39742f980af0022365c03880548023004403d8bc11b460e041594011802234a40488015032e03dc0228d9b0012003466580710006018401d80d300ea17b40b98022802b00240068ccb00e2341403d8bc10076034c03a85ed10060aca008c00d1996183c07b4009808a366c00483e107b636646ce801109f2365a008cda100a201146cd800907c236641ed8d9d07ca36940088d9f001a332c0178bc10076052c2f986370bde1a3c2f686490162000c206831106720f341dc8c610c1e023c694819b1752031c00a8d89035a36340af903d1ede34ea017c051008a366c00483e11b320f6c6ce80111b3e003466583a106c6365c20683691caa16a43168da30026298a008cd9f06da0d8c0978d9680130144004801100ae3672008c0511b3e00241ca8bc100b601446cf812f001300246d2802f1b2a06240288d9f1b4201146cd808d001a332c001804b178200ec069814b002217cc12b825d0c6e36345d4809b0336318424d8d29047636740b0814912ee365a025c0091b4a00bc6ca80511b3e36840228d9b001a332c001809f014a012c12b825d1b1a2ea40f7819b1a7634a40778161012e01ec6d18d97096e0c44326833d0d26185a052c0511b3e01146cd800d1996019c6cc80a51b3a032c6cb840d078a02ca052c0671b32367c0068ccb09f20e8472a8d970c5a1034407409f81b2035c04f404b9b4200246d2802f1b2a06240288d9f008a366c046800d1996000c30586a50bc618cc04d8c61011e012c053815f02c2029469482270336)) (q (ReplayFast.packedGroup 6 0x236003808502d21f542d7808d10b620740ab851d1ddd0236253921f03e6001c009808d01163ae48f38dc882d3023404584a5226605cc28a40858112023404581e30e0e19cc37680850faa05a416f8245094a145428e82a082d302143ea81e30e0e1bb433982450796023404582b2810b078c3838673010a311c15d408782de001c043815702d238b440b4169800e004c0b7816915aa014486087d4810f05a4003834f002608d40f082890eb6001c009808b041e021c103823d0efd021e04680870786323211ac08d010e15ec56b852705023dbc8f38c8c82df05a4383816f0caa021c045828f00f20ae43d389a303a608d215cc6ed0caa021c045901d05710a3e33982bb051e19cc35782c320161efa161c08d010e406215dd00b0f9d0ae657e87a8851f402c3e2416f8af61c1c3178089010e05bc29382b905ae0a0440d828e8573001c01287910caa021c04581cf046a14943df42b3894a145a0b7c16f0e0d0a3e14787c485430b4c3df428f9fea1dba122d00b0fb1078e003818f802605c602885a082d3001c0b4870702e2112c3fc4171831e001a0b4c7ef181a2012003c00702d205c40d4873882e3069c0b4c00702d21dd40d2874682cb11047434007800e05a440481a90ecd001e0b48171000e0a3c044808b02ca078c80a82e50ce61a1417f827d03521cfa0f1c089011649d43d941658b2206a40b24171851e1e543db8089011649d20b7c6732015001e147858d02de001c7f991a503d20bdc04280c70112022c3ae8d2d01ba037c1548b46800f05bc0b8828f0112022c122875d054211d40038d2d0c7e2e84742875d0af214dc789854b0a4e3a743cd83c303c6123a150c16f051e05c4122858d090e1c5423a85790112022c2bb82a51a5909162c681e882df163414781e902e205bc23c858d0af2021c0458ff318d20a9486a4171851e1634044808d011605c40f48d2e82e30a3c150816f8af205bc0b882450b850a862c6808d010e022c0f48c6c852f06843de41738a3a20b20b4c089010e3a5c3ef900b0cee19e43588631052e1e2c7fa8169048a20ec0858c1102e615f42428e630f5905ce194808d02e6209a14bc7df201619dc378829710aa4074435429785b215ec12290ee851f121c1aa427f85d60c22136c2eb09f50996773818484bf251c0d38a2684bb23dc0d2895c847308e495041e5a3ba079212cc96b12a102be057843884af27d40c242558b6a396433782930546074c4ba4253824600148478cde84973c3c185420783762ed2064c039034a2432060c0c101922d641008c4e8193081c064423b89fe183210ec4ff11c9086e0eb8521066a0a82108c01d00420f0c58f420f8c7e013c20c405188c216bc10783d5002646b401281cf131e48241a2843f004a166428c851f24322af495281dd095201441d883f31ca1083e230801316ae29ba101c3ff18222b7c24041ff89422e3a0fdc1fb10ea069c44641fb8352069448241ef850a14dc2a241c98b6a3d94337899e838b044c5f0418b889209fa0c2c1310b2205960c288a5031605940e2418b914a22b40b288b3031614bc457418b8262062c21f8165116607241f683ef0012169445488a7041e0ca419a88ab00a248720e4c1651166062c21f81ff1151062e8808130830b22ac0b288b30b5a07bc5b788a482cb03cc43b8131034e3a5c45040f3915e059407988ac82cb22a43a18165188e22aa0b2c4a30b5e04c42c681ef1eb6062c21f88a50eee2e3c36988a71c06169400440f39152121c25284d30b5e04c42c687430b1607240fd80330062101407988ab08b231240b2888b0522147c0c2842506860da41928326830b3d0c45340f3806612940f78743114a0614004820301e60cfa0e4c4a5039222ac45281ef030a00241a382038646229a0e4c889114e229425285af039107ee24381fb040611642558211114e11041fc888b0a3e16bc910906c842312ac098858d0af20ffc72b92b68407121c098820306aa222a101c8ab03de472a0fdc7430dd507be09881ef03f622ac212800904061414456420383f622ac3a188a5188e071690f88b3039e071445741fb83f6142400441fb826207bc7ae84ff115907be45488a703de22ac45786ff114a07ec45684a503931474220852702620fe42bc8743200e21dc0e488b3102a14b410b828111162284380906d03a609f40bc86f1046e0f3428841fb914a1d0c623921f1166073c0e2c1c9038907be45384ff115a22a40988f5b087e0fe437f918b1149062e245848d218622ca098c8b114de04c445588a90e3e1c1c35e81ef114e11ac45483f9081e0ca400988a5004a110c0c5800883df22a409888ab03aa22c401281cf0e3e1c1c33382a30216407a098c8b102620754454871f0e0e04c480f810b03ae333a0eac0f308dd04c64548585114e11142cf87070d7a04c445241c98a4e025c45881ab039214b4297814f0a8622b4073915f15da1dea0e4c51d02c622a20e2c527012e16bc0e288b110ee2294606851d1756229c21280091152112474341c5812e16bc36b88dd10fa069c74b88b6812f071428e851b0026236404b88a4838b2b3c2c0801322cd06e60eb82a3060a156c33641af8e9239fa004c00911a106b672383c70b6a09ec0e7867b12fe0922004c1af0a5a0024294854310661512004c1af0a5a06b43a681b902a6149c00441b9835a) (ReplayFast.packedGroup 6 0x15cc1738206820f039c8e090c5135610fc266813b020e044413d80e713563a5c266813b0b6a19740988233028606a412b88e682871db4518413b81ce073c90f812d1d2e074c098c97d0352224a096c7010db21bc4383818f135a10e455589f7094a2112088c5270a960fb402f892d1e59041e1e387c6820b156411184cd23721bfa07ec5e5188d03ae07384671f5a03ac009929c81d7149c6de80e71f5a119c18c8c4706d2480c07585d50bae14dc24580fd2052041c575837b0dee298c0078a5907f23cb4432906c81fb0fb42eb848b24063eb44c98f2c81d7480c6de8fad08ce0b7c07580bb01fa1514328926b04b103f613d89b515d60dec37b8e47143103ae8249288815f14b441780ae81ab03542d98ff0813f0d0c04f40e78a4e165407381050bd6151429b92a50ae6486407e80eb1fc241741658f2281cf16542938ea1020a48641a285eb06d648dc29f80e70baa174c135909114e104162938ea1078603f439e85271d421224813810502da19d2083cf9901be3f1c268410581fa3092081c02500a20be207ec5950a4e467473f8ea101fa122408192b709a212ac1a5841f20121d3a06bc99507220e4c1bc80d716f9040e24490270b2a16942bd8103069647ec8f941038912149c26484ab0222012c05a912d251103f6293881b01d60b72076c0b5251103ae2ca80eb01da149c52983430af6424462384850cea0f0c7e7862702b6297458c81050a8a14dc1af840a81db0d1429380ec81d7149c529848507fe304422b832509c503565d285011b2101b60c787070cce00940e7829d013201b42cb8291094e15ec293877b01963ee2068c9e3164a245204cc06d0e6e063c3838667094e00940e78ee5013215ec2cb81db10b247fc2bb409980261bcc3ed87c100a2210a036d23d00da00940c787070cce073c7728445031e1c1c33381cf1dca166414e81310aa647540e7829d0ab23b944b689f113c614946a7406d831e1c1c33384a7004a073c77286bd0ed61d44194805100da1f2c73687c680db14ac2538145004a076c036857b177a312a036c1dd004901964c7854d0ab23b6202dc57b050d001e003805a807f001c2ef4003894e000c88a402f98b6005a001c5970b4e0d040018005069230fc2cb857b094e00bc0b58013243e1b1c81f84c700ca02641a2846a805f000c00285970af6129c009839b0b52487c3638341069230fc81f809918761ab403682bf04f247140ce80c70a662b5c82d4003894e4adc253800302b237bc01f836d09a61d545f9802f0ef60d141d287f3233616a46fa87730d3e17d4068808f109220f463f8447085903460018def06da134c3bd919b1bea1dcc34d8e5d06920d0425381590eaa2fcc0b5857b0b2e30ec0758c4a805f129c00181590eaa37bc0b583b3005e0eba001c4a700060e6c88a4003807e03448c38df501aa37e42cb84a70af613ac58585a9000613940478a251051000e3bd84d3073a2fcc1b680d109d6000c0fc8d6b068a37f42d484a703e6099c7f487931b863e648688c7f0c7217b421640d5894e0352068c03f094e165c73286ad01a203561cc911481a337e41b084a709e2461c06a839b073a034206acdf5094e1d446f58e73078a38048548a9881a3129c2bd85a9076a0d244858c4b1876026608180fd0286005a01fc03f094e00940b581591bde01446fe9115005f1d545f983a5098e37e4017919d1be900be06a83dd00ce0db4269877306261a5c34d8ec50d4e17e472e809905321c8415880911b8637940178d348133129c2bd8597207e03ac61d808f18fe0eec381809901a103ae0758103020e03f46888d3519be063409d812c807f0d841078df900a20db42598dfd07360e8c6f58bf3078600fc06a89a91be9083e1cf820e847b16fc265921f09561e1211ace8b03e9086e2d180170026083e0288dfc840f25c436641e3866a075c290821b0aba157c2609171082506fe52181bf1469075629184bc83973a7485482a90395074621790c2839716342998b6882ff11a44174173a4921c6a0b8c51f052629e20b7cab70a4e072c13982850a8905a655b85270f0a010a0abc1a5002d05461a78a4f03c1050608988ca822f08ac1188d4a821b3454218822d1aad03e60098868811b2f3c60484dd1835022e0eb8abe8113251c5458a87096a27b2043c49114b901be03782a2802f021c044801711862cc403c8887120222743cc88dd120216bc0e981408113022443488e9120216bc46e851d0dfa1afc045408991d2240400b88c305b2023444e818505262374243828311f221c419a865f01121e840a6817e811b085c47c80f911ba23a448085af0dfa1afc38d88f08093001c024408ba06623c200bc131002e023408588dd011645ca00bc8e9002e0464478408d83aa407a00bc8e910d2043408a8117011a23e446e8901002e085c44e4017800e16c428e86fd0d7e16d433d83c711d20a4c3b1885320c20744171815111e206c43148e6d0656005a046c4b3010d022e28e8900811322742908799247631da043c8dd11f22404044808711d1022647c89010a3616bc2da866f03aa407c0858264810f075c57f408595ca048a003c085000e004c04385a10e0e19cc1224085810a001c00981692039021e0288006810b001c043808d0112022c042886f02ae1c1c33990150fb102360038013011a05a6377870902e1)))) (q (q (q (ReplayFast.packedGroup 6 0x50c28e82e51572258c8178aaa817f16d48b9866f0cf6218c43082e516f206b2057c731141604f44b28b551559020e057808301ca0102057c003009a11341658909010b0b2c17d4041851640a200ac00d016a0014020846f07ea0052020c003005a0dac55b8029003608d4026800d00821d442b585730052006c0168235017e02f405a866301fe483a020c005012a023c014809301220d1439a884f08d636c470b8c911b9634dc7128e1d19ea0334020825b036a064407785388007003402682cb00da430c001802704b101a64b7916f0905003655b80af033e066c05e801102da03ec295806923fa06ac239800d03ba03140b58b65010a0422062c57b094e163c5df40698022122c29580c500a201b478f83ed00d1031600880af017a085c0268ab7018a08940d0819f02da03ec245852b025605c40fa82c70ad6132c3a881cf1626093413d816b16ca04d4085873100c2097c5f681430a3a27fc0ac4171956e14ac2bd8170825702bc05e8ab701f614ac2bd812b02e3129c0658597177d04ae008852b1e3d02be008849280d339c40c74011883605bc0b6852b02e200441278699049100460b8852b03de004404782410a960efc3e14011802205b481380fb0af611cc2ca8576802314ac0b7816d049a0a2c0b88ab70f0a03ec026856b098a035421e80292122085c78e802922920254048857b246a122c0ba83ed0a7e0fd41b68011015e1cd40348cad0a1a0adc09583130c8101a63c68069243504660008b870bb232ea057c0af0722423c0c2875702321d4a0bac7d106be0b1a0b8cab70a561e1407d80d2801b067c05c8ab70a5620e426886a10952254c7ee8175001905b629585c105b605bc0b6883909a215c42b58171031a2c4c123828b0a7e060c05e814a831b14ac0b688390ad61704268857102e208f407d8f7b0516034c0c1d03901a905c68cd8c2682db479c295823f02da129c55b878501f615ac2b8854506be0b6c2e084811f9e0b1a0b6c52b047e15142e080fb0af61d448cd816d0aee173c613416d82da077455b8bbc82db14ac11f854506be03ec55b80bf172214cc2e781f5017a00a486540fb82e203ec623852b0ade052c3288ab70ae607bc0fa80cb009a05b461f82bd1d424704165416d956e14ac0f78c4703ea010a07dc57302e214ac37c8751099615ec1138091016a0014848821701f6094c847824302da0a941538ca71976334466b8ce1072208620b8cb910a5615cc0658751009a15ec210824302da05c41658643187e3a848e041718ae615bc2d38a0f043505b62b9856f16d905ae21083f51e3d05a62c78f5b1fbe13d20acce4705fe04f43418e310b89052e2a285d5186a174a0a2c5af0a3a45aa0a1ca270a3a292209eca9d0a3a2b1209dca99151629643748a9c81a7165406941338b0e052a098c491232904b60d3893a8257023c3dd411b9326296450c8a7d13be14740d6404da0fa013456b826d0d550136940833b156e3a5c527828905ae009c026823902650136295804c8223212c0734107949e026a032c01300c903f60ec81d4809303f4516810700921fd404d8169248e28cc07e8a2d031e1c1c333807b139103f60eb80fc820f28d40888049145e28c451a8b390b0e041c1be4111891a28aa07ec049145e13fc8c08a3080931fd407e8c47145a27240248a33020b063c3838667180d01264e487f5188e28b43f88263110628c4294849f12fa012409e40fd946228d42d689c901fa28cc009892b1e32146c0e78104820f147450e40fd946a3d6c21f89c9020e25f4294811101fa3b92088c1cf243e2d72083c51f078e073c0ec8105a43e28b207ec6671d0e28aa075c0130a0a10e206ac0c7188a151413585d4815f149c2c68e7f0eb240a432788128137039c29382f5015e47048628145058204ec07583bf01aa40a407180af01ce470417a90c50276051429382c101d60efc814827b0af603f42ca9235020a10fc1d78329020e026c24f8111025606144fa8293112622542b08898822306a407380af1d2e4704862843f028a16542bd80fd0a4e0b0491a82f5027603ac1df83af065240a413d811112fa27244fa8a308223044c82184150526074c4b3410781ce02bc8e0857b01fa165429382c1246a0bd4862813b028a03ac1df83af06920ca415a80e7015e3a5c8e090c50b2a2b0c0e781110af6395c1fb8105087e041c83681a90235044609581850f920f1a075c2f70cc22102057c143015d035617a80c6815f16542938145058202bc069c2f71e8e4652057c111025a149c17a80c7015e2bac77140af8a4e044406980e701d63a8c0c1811101a603ac0e7852705ea02c416085950e6e0da40738fad0af6131431080af001e004c2c280d481d704440968595256e433c07540d38a4e0bd409680c7028a1cdc1b480e705de0a3438587250246467418c80d3060e20bc2e08e6b163d04b60a2801b005202d4841807d02624ada088c1450b2a039c0f4816b02b2044429382990a1504460b5920301ce16540f48159188e10e44c982f50a4e02c40888a81008a04b4252817124bd02c60588544822305ac90180e70b2a07a40ac8c4713260bd40888f09136a038c569416b802601440c787070cce00940e78e2901a9056600287351222372a0a2c52717ae03f43c2414381ce11aa09dc0fd0a4e00ac01490830f0a134495b83a90263) (ReplayFast.packedGroup 6 0x642b4805d07e6217c03a80c50baa034c62240c58ad201d406280190ac63d1c2494075818a034402e885f00be3a5200cc0110b6e151413b80190386089200cc5b9018a017406883f301c209dc296848b002215ec2dd85790b6e00641248075000a004c4238a1104962bec5818b01160e0bf41664075961e15ec2bc857d1422019403a40e18ba209e414b4075a1b201d2068c07b01a244c456640d181a203848988363167503862be857b0af200241978065018a03442dc856701b33d6461340d1801215ec2be834d224a2cda062c5790afa11ac06240cd802216dc2a240c5802203140668b2904122d42066c0c50022125c5938209169d032e2be8122818b15e42be807b08d62b3203dc5790afa06c202ec011192d0066008857b0b7616dc0dd8b6703c1004602e80110af615e43af8ad1002600640f08a11158d01762be80110af60d3400880090af215f47d6846d16760e345a74041953e29da00ec63f0e95004602e807b008201742bc836d05960c04009818f0e0e1c343338647003a2be4062801104c900762bd82ad026e2c8400e86071cd22c3c0fc8ad0808315f402e836d0b7216ec2db856715de01ec1808013031e1c343238041024621340628197033e11f2062c27b0ac615a457c82c7030e07ac1064041831e1c3432387070cce004c577830104f616e42b185690b7615f40209231032e2be4163801103d609940c3820c80832bbc2bd804080f7004c59a405d8af215ec02e80191421017600c85790af615f40f081b108d62c32008c5b90b7616dc09f813915a2399c426400f94222ba2004c0cb001e036450a80d1001201ec52981a5126d003e06c805d00223a5c50d80c502a60334007405d81a201ec0088579032a3a5c87f84a7216a1fac02e8ea123f6312a06cc1a90011034606889310021034600880d100120b2406581a9142903468168010819b01ec0088f5b087e285c28d81008197004401a815309fe308c63c87e4818b00d4008407b8b7e16f4008807b019612cc0ca80cd133203144188a7f14a22782066c0c5019a283406680cb1316076452b8e8913a9033606581d7096607842de851918461c0437e8bed078e05e473d810b053a15741488f65066a0344066854101b208dc1e783cd1af61acc4eb40d9819625a2068c3350652032c0628c11131a09f402440cd8a3200440668d5d079a08dc4b440cd8af2164486a40cb8b7e00442de8c14818b3a5c008407ba3fa054a008c011018a054c611818f0e0e199c36c807b0a3a009411789d480f701ec4ee40c58022063c38384b3184630c205fc2e505a102c60e28016802302fc4cb80b1009a286409680b1017e265c026852905b6009c0088aa5023502c60a980b114b102fe0e989df078e149452c40b18a4218ec4ef40a580ca2a9c0528e97009102960d488e2811b02940468065107e2ae40eb806e814b3a5c8f4408da3d2019474b8aaa80cb004c0c787070cce1af405280b100ca045425c873a80cb029404681d700c9023604680a5031e1c1c36c851b0a422512058c0a5031e1c1c04680b10ffe2532052c08d014a02f600a809a814b063c383808d014a46ac058c043015f069c02440a592ba16bc8cf86d8814724640908ee480cb16cc032409d890e30ba046c08d042e021204cc4ed0db1023604682f70261023604282f50146021416d864505ea3ae434c80898a520b6c93080c6810b063c383809b01072b9c2f4876109d901a625084a5157d016e68a810d179231ca021c151009a026c0a840418c0e0d3a01ace97006900f62ee808c806b00f401a8527008209a45eb8737216a487c1a481de8083149c02090b5094e05a2020c591006a149c160803d1d6a026c0208fe1026e0b1c1359049251a02c2020c5911cfe00f401a809b0a4e01047d18f1e8083149c26883a51e3d00f688080350136149c2a58545058200f41d284d10ef613247f0856b038244ac89d81370f0a0b1a01ec0350e6e00d404d8c6e806b00f42958571042e01040b791a7001a01a4048803502b61a62020c03d0ad615cc2b8857b0b8205b486a847a807b010429584cb007a08fc3a88043019615ec2c891c10aee3a840768c3e808715b40d740418a56132c01e823f0a9626c43a8403d8a56132c0658751156e089c02080430b2239fc02d803d08d20db41d29029172e020c0488029017a0014847813707220462041c57b0c862efa021c52b1035010629581aa806b12a455b852b09ee00d44a984d0802b00940e780650b32003455b852b008616548ca8271002a0bdc8ce80d50d320104070880d1865010e001804d004a073c0c787051c62004c057809900a2260c5d28083008602740d389cc81074a0c4f740438086273c0d3891c80871474396848d13c9000e02680430106050c05f813d0112000c21c8085039e17ac0b080eb027614746754085826633aa021c00d156e013429590c30b2a46543c2801505ee010c06a804101ca0212041c52b0006029406283c7039e13442f5846f0105031650589fd1046058a044c089014902fe503851d13d90296026852b00060292044c00d156e14ac0f790c3232a1e1421c801501120bdc063869900861474020836501b203940fe40af8e62063c0128707039e199c36c80131dca0a8c13082af0a3a115406840a58e6210e40528089015e02fc5038823251e14741be40bf817e)) (q (ReplayFast.packedGroup 6 0x6cc0db412384f63a7416f812302a600542d7851d05de391c0a841239d3a0bbc0218a5b188e05842998e9d21862cac135859303a22bac0f0816d03d200540088123002a0ca41d7918705963592021c27b03a200240ad8c470d32072c0b0801102da010c0bb813d05d202c20bbc3310247128c091415b8a6602d41fa8543000a14a429381cb002a00440ad918082d30fbc00441099c8e04220afc0490293069c03241238b5e3d92084c049027200740eb81728187100c084404d80f2030c00482d7002e11c47d68149009a057c09180731705013616b852900f2030c7d684710292031400b8009009a256c0b4807317fd031e27f84bc81874a0406382890a52152c83e83f301861aaa063c52905e24a0429a907d0676031c16b82ed041504d60c58008825b069c04140458352005a00ac045002a04d2008c011025901d6008807480d3004403440038022000a017c011005d005e008801682eb004412f417180220952030c01100c105be008843882db0044508416b80220d5a0b4c0111389058e008899282c300445c0415f802221a20aec01116f1056e00887a482b3004491141578022480a0a9c01110510546008880a828f00444fe41438022274209ec011134904ee0088a8a8273004451341378022244a09ac011149104ce00889ac823300444c341118022270a083c0110f5d040e0088a4c8203004454e40f78022282a05fc011157502f60088aac816300444f640a3802225d204cc01113ed025e00887e08117004448f408980222592042c011135d020e008895880cb00444a7404580220114026812d00ca258c4258aab1532184419a80b0808b00444df8045025a07645c083c7140d01160088ab9010a020c562886d0256149c02292030201021600887fd002d020e0088043002a041c52440658022055a021c011011604b400a8a49004a281c772866b0dbe2f0c56a8438804b004430840158022005467540198022006200ac011002a00944258aaa802b004400a8aab004b00445038293002e46e455c40158022480c4df8a0710da04ac07b812c8027004404d8b80802300440098043009a063c3838667004a073c77287310a021b62009c01100ca004c0c787070cce0054042401380221664032818f0e0e199c009808905b6020c012822f055d02263d5812b13550216012822f0a01004e20485990026194a041cfb702550196081801080a3248c004401180860194008805104ba020c0d28096810700448cf854680cb01440c787070cfa2b045f38a948023063c383804300ca073c36d805100220262032c083008601441a7818f0e0e0194500808513cd01960c7870700a2019440f8a40810b147404c4065831e1c1c028867d0db2064c0c787070ce6199c16d8487017d0046009805100223c6442e8a008087010c03281110179010e0328085031e1c1c021805110960224051881e820b2ac409880c6814701440c787070cce069c051408980a2010c8c74083831e020c383405183ae046408280130112166c4f2884b0b0a07dc02881cf1c7a27aa08cc0130a9d0226044859b03ee03be16d80ee8113063c38381cf00261b6c8908089150a0c743bb4089839e004c0c78707171a0cd436d9121199e044c46d406385ea0db42c68369006a3fcc2e982f705520aac03187590a7e1f5c0f0860720ee3ae411380891e563d843b240639fe60a941548e9706da16341b4803500c61d7c570841702320fa2031c03506da3dec2a585bd0a520784366863f0c9e1ed403181fa825b04b40ab895e825b04cc0af812c8267280c5c089b7078d04b65bc80ef8a5203ba036c487040605da031c12d00c60e141b78c891af208c46ec406380c601b41bc8c85046235ca096c12d02660dcc6e98d710462320a099cddb1afe08c4647412d990e375c1188d748243463400e406d9ade08c46404037806e0022031cdd506f2374201fc03f0d2d007651d806d146e287c2d7801d00c62dba00ec4a30b5e148400e858f0242075c7b24121866a0cc402485a5001101b601a801d947a22ec00e8121146d0076036801d0ff61664095c111028d01b603688790b320124228811313b245f2090c0131476063c38386db03ae448200ec92703ee073c00e400f801e09ba08dc00f095904660078a8e821b003c88f4023801e008a038c00f00e10426007829a81ff003c41540db801e036a07dc00f0c1103e6007876881df003c87740ed801e0572075c00f1f85039e00789bc81c3003c10f40d3801e48d2068c00f1f5d03360078f3e8197003c72b40c5801e170a03dc00f0aed01d61498a0a8043007c01084b080bb0a3495d40559e0208a4914404f85ca06b2020c33300110076844818e8033000c073401189d22a548908a9a801f033400c857b0b7616dc007804f03c23f540de8a92801f003c00c80110b6e00741d5854a803b01ec00e8019002215ec2dd85790b6e2c34508863f04a1003e00e8019002216e42bd85bb0af215f42db89d30d02015412888690196003a00ec57d00ca14b4020848b00ba004c86c801d106d0176009801d019616e42dd85b710990106020801d8afa00642dc85bb0039010600c8075019601741d583a1008203145a88b4f168610ac47040c58afa15e407c40418afa01942bd857915e2010462181f080eb15f4004844f00ea44c45a68b4880eb0fac00cc0d10ac6) (ReplayFast.packedGroup 6 0xb940ae81ac804b055c00a80250a3a054c006c00d023647ac5b2801a803300641e3405780ae02f2036c0110d9e0052034c0010fcd018e04581150131010e0588043078d017e5d7813f19f9015e08a80888033074c099400990ce002400c404383ae0042019c13d020216b407e403186da0d6a004c381001100b603980088057141400440298a120022013c3730011008e1c6800880430d64004401f806a04aa00dc001004d0066037801918d608a463a4019822e12ea009c137034e0462007c011094205b48bf400586620022000c2f50b2a000400283ff090a424400d80b900260064007853f15d6297414580eb01be1b7406d82dd012a0b2c73f810f01fe00241b48ae1083e01b406b8063007211e433f85090a0a23d200cc0350136085c00c400f800a165400080c3090a0ffc00f884b163e084400786b2803f00142ca80010186007c0148023004100a6848848507fe033c5bd8b1e8047165400286dd2122006c009852d07fe00040728022804300141ff80012122006c2428f7b00421ad4240874515c203740be84d880433dec2ca82f5000a0ffc00080db2122006c05c86dd002614b424280ed0fba0b2c08787b50045007e2ca80050026424400d80b9090a17440358b190786433c35980f902520a94062853b0219004e00283ff0b2a424400d82f5000217540a585290a4e1b74009854901ca01c436640138b2a0014848814b0a4e14a42df85d5003602e424283ff05ea000458e8aeb01be01c404a82a501a601ec57080210e2a0c6c1a880ed13f20602002c595000a14642938013003602e400f8163002a0044014827b0a7a29742ea82df021100a600285270026006c00f802b00521522015c00107e603940048369069a119c4174029800a149c000801f02de01a40b18013003614a42df85bd0a3214ec014874506d600c42028b1f08d603cc06e874a80530044014832902da3d92014c46b075a0dc4004401f800a004c00d80b90a4e165429481e90b7e16f40008e7f0b4e078400f82a9054a00a42e9853b0a7a11a4069802b15c203348cd835318660284074402b817201dc02b86a3013900a62ca85a7003e0a9415482df1cfe00142948e970026006c05c85270b7e146417a80010ba211a4069805f0a9209ec7898aeb15c203ec75491e9019216bc723863c803f0014294852703c2165474b8013003602e40f485bf0b7a146417a80010baa465429d853d01fe00a406d887f10e6101c23a8477003e071c0928ae102f60374060800b03f500a62ca8e97058e0a4401484ed014a00ac49e801c805704c4857402983c200a43668b0900ae13fc3624029811a015c366401b85ea0412009c5270a520bd42ca80010056006c05a81e700263a5c89e85fc8027005400881070086025a002c005006a026c001c217000500160098001005a00cc015808f0c8a0b6c83b8b7300a2038c00d8029024e001484786d080a3001404b801516ae0042016c033000a023c2ca81e90026078401680510d9a002c071810680a314fc05940338026165417a800100a2465424883bf00660352028c0011562017c019c0e500120da41a6817e805b004c2ca82f50002036c3c285750056034c01691951562017c15480e50012481c2d3846706e900b62ca802b080a004c17a800109220efc06a81c701ca11a4028401385ea00042a1854b0122026c01680f509222bac009926710e6007c019835315c1004e048809b0002021c0b78163002600440b680c6810f16542a5827b0122026c01680f509220bd4575854301e610fc06a80df010e1744000846901fe032c163829102422b841948123025d04c60d48038825f026c14e866b0cda1b7c3618131025e15542d984c082630294736910d11d904be04d89a3215d04867b987450242048e4b980388243268c0f0867f02421bfc85741218c3e06a430a894113ea271a07ac5950122026c8ca810d055203d2086c1e10b4e05b460f40f58a960bd4016919505ee2bac048809b03c20fa204ac1e10fd900b6048809b0a96000400d802d06d60d4c570801b1cd102462a5854305ea000407a8091005600a404a81f5024211fc24085d10aea1f8c420810c824317042438645023700d400140f585162ac4098869881e70004569838f0011038e2c68e7f07562702064c1e10da203245b882011979032e2c680350002046c5f791791f7503060f080c104762522060c2130fee185204ec0ed08f9024e06581e480870764772866b0cca1bc43388293025d000674e82ef0a66000442b84ef008600ac00d81e7000a02d404780930122000429982d5029e002c08380f503f501be6a58c570456356a021c0011d3a074429981e1008601bc0aa82750fb901be0218009215205b400881e10a1235aa021c0011d3a164c299854900be0662000ce9d05be164c861853304f609ac021836d024600d47ad90a90b4a436c21f82ab00022cac52d82631f7e268c0f085bd013a16bc0378c53227a038c44182a90e2a07a4279814d08f20e6c0798303018219640b381870df60edc48a40f39c8e0484024406f8b5e16f44d1826b04f60b7c78981810216391c024895700de007204ec5bd04d60b7c8f4913d1e2602740c0814d021626844e781a901e5000629980430246164c2d2803509a6024c00d8029011e02540029077024a40248478cc519de33dc66b8001045a))) (q (q (ReplayFast.packedGroup 6 0x1400d8011002e008417281850352006a010c0130b0e029c2e4827d0e521cac44b86670dce044c14f82a30aba08148b0401b800a00440258013006a02a402f40178022005c0048011000a255200bc0090092004c2c385cd000a27ca008c0090022005c28d85211509005e00b84ff0b5a1f9200bc011001213fc0eb8001002e2a22008c0110002044c00d88df03ae13fc00b401b8022044c0eb84ff0b5a29d48c088da802f148401d4011802e00040eb821d09fe075c66784a10b662fec00882a3065a0cdc332866d0d86006c81988f2803f009c208401b8e521b942c380130b8e137c00d801f07f240c200dc29507f6178200bc003000200cc00b84ff03ae333c0f184a1003612fc196833721760a8c33686c321ba10441fd8a8d003f1ca437280130b8e137c27083e700ce07b401f803080371b8437186c30cde46f200bc4ff094201041824015808e07640e440118052005a007d16b0aae156484540098002006c0088b191eb2007c004800e80230ffc2428c270012007c24283ff01b2003e8cd803680131df47d18b19001e002416283c2801f2c648cd8c1080132c647ac806b0f3a053400f83ff090a003c001841f00a600142008093109600440708731002a00e40048023030a0b940234013800600bc21f800500a214bc2d6806f0056008401688f70026236a010c52d0a5e01442698003005e10fc037806900560da4604803d004200945fb82e513f501a6040875f07d601a2037c005003601bc27f81a911ed01be0d488f711ce236c0ff88ee80a314bc028806f003a008401584d30a5a00b4007836918121d643af854880df14bc0018005003600bc024801d087e01bc86e86c10d7a1b7c74385191786017a037c0050b5a015402b84ff16dd00961548024806f0ebc01b400b8b5a45ac089800711ad0026004800a80731bec0c24011807200444b9406d802206fa032c011134d018e008863c8007164400140618b1e000a02fc01114810176008892e80930044024405b8022288a02cc0111441015e00888b680ab004445e405180222302027c011118901360088a3e809700444c0404780222232022c0111485010e0088a46806b00444e54033887e00be73f8002804f4644001401d80220072012d02d0005008e01180110d39008e001884b004a407c23280051822193c013802d0352008a013c8fb11be00a45b74025800612141aa811d02160094132889f1cf6114c46f40258036000c03f802d035200d4011c0111312074c0f08a4300522ee200fd2bf217e304200dc10f0005006600880ae802f01040dc40159452017c01180271761004674b8002801f4404001400d9eb6000a002c035000700140018010800b001400a8139000a005408c800d003a054400885250002040c00f8017001d005600a8001000a018400a80170032055c09a812c8033001400a801702d205d200bc00d090a004495285eb0952138c0254015801a12141ff9039003e004602280108027148400b4011800a00040818139028600442d68494801f05a409a40058002006c006807902da00bc0128019000a09ec00a81590086249471d8215011500160068079001e0014017801b03c200640198013008e0ffc02786cd029e0a9c0734047801a090c7988c108027006c0068079001e0014028802f02da0784026802501760bc41f980e9044216f403b81cd008e004c410404d801a3d3c0568c10806709fc110805b01561f4c178402f801a006c00884890032056400683ff24810016006807900360044014803300360044014800500d9006e007800d00f2006a012c00d00f2055a00cc00d00f2003c0888019003748f439b4019801a01e400885ad027a25ec337816d1dca028a00bc0051335003e026800f001a006400b90831fc2016400f811e802f003c00685eb0a4e027c1b38019021600040ac816f002e021400d813a802f0084226801702d611bc6bb40178036044400b8169093a1b4c36a86670d92446c14f401b8a4a245a00cc00f000200342938019068a0d2c02e807d001e0034000852700320d1400d805d251200342938ea1090a0ffc94b80d11f9e00ba00ccc110019003e006800102b201e40b0816f0022003c27f816e802f1234042400d801a009402680170032026200bc0550226005a02ac00102b20034026802502e1013e12586cc80270564334400d8026015c027800d004a16c438b867120ea1a141498001078e018c05e80550265018e01283c70b621c7436187170ce241d434282930002062405f80550109015e0068001004a026407b81c500c5013e012800d009e071400b404f8026026402b815e8027000408185ad00920034012801d07f21542006c013009e04640248025001a04e2027c0010026040c2d680250f2e050a009c0010026013c04c80bd05260b9402b894b0265015e00080bd05ca009432d404f8002004c01280570a520b6c027800d8a520ca419a801109a222e404b800c809f0564080804f0161015e012800102b2490c1948057215e0f1c03a8063800e051a02bc1cf243a05b2009c001004a018c0a4801300ae245c2d6855900ca0224220845c80af000401280570b5a490c0d38083000e0222032c5ad017d018e000802502b2018c05e809901e20192031c00102b2009437e86bf00de018c819814680df00948b9800102b214a40128057022a) (ReplayFast.packedGroup 3 0x42948013002a003421f8009003a012473686bd1d0e01740d2804e801703bc005401380120074008800100920cd403684411d0e1af486e80568017002400e8011000201240328013066a01b4220800a802b002402480030086110453340138e62002402481c50029004602a80090006013402f804900c200cc089814500b1000e00480130092005c00880050006000402a80450a5200cc0a080090092059400e4013835200140098017002203bc4404013802600040028011035223ea009c0090032045400986670d7a0a7c2af801e8027004c2c387290b920b940d18184802f004400b8001000a23ec0d48044802f)) (q (ReplayFast.packedGroup 2 0x23ec479800d03ae240c0b988de800f00240058005000e14640b287b90d7a02da005c00511da23bc0eb8aff11ad0026002800b0012075c1e38184801300245a2400d801223aa005c00911c5000e004801100020124001801d0016004c032800d00b60cd400a400d80120124006843f00c6003a009c00b003a) (ReplayFast.packedGroup 0 0x138005000606a40028001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26752 : (runProg 6 (evenMask 217) (s26752,get4 s26752 0) p26752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h26 h28 h30 h46 h48 h64 h76 h84 h90 h91 h93 h102 h103 h107 h109 h112 h116 h117 h120 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s26752 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4450,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z980 20),(R (R Z5573 u93 93) u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u121 Z2117 121),(R Z6861 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3380,(R (R Z7768 u28 28) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4745 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1206 u56 56),Z5707,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7009,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3613⟩,⟨⟨(R u65 Z427 65),(R (R Z4899 u76 76) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1637,Z6354,Z1637,Z1637⟩,⟨Z2674,(R Z7213 u116 116),Z2674,Z2674⟩,Z3840⟩,⟨⟨(R Z704 u80 80),Z5241,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1828,Z6743,Z1828,Z1828⟩,⟨(R u57 Z3019 57),(R Z7562 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4539 u102 102) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5602 u102 102),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2183,Z6887,Z2183,Z2183⟩,⟨Z3428,(R Z7844 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z284,(R (R Z4813 u76 76) u93 93),Z284,Z284⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5756 u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u57 Z2509 57),Z7048,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3656⟩,⟨⟨(R Z488 u76 76),Z4979,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1701 65),(R Z6442 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2789 62),(R Z7292 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3878⟩,⟨⟨(R u71 Z751 71),(R Z5263 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1851,Z6767,Z1851,Z1851⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7594 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,Z4215⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4598 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,(R Z5639 u117 117),Z1114,Z1114⟩,⟨(R u48 Z2243 48),Z6912,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3505⟩,⟨⟨(R u71 Z327 71),(R (R Z4834 u76 76) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1390 91),(R Z5859 u117 117),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2585 u58 58),Z7084,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3712⟩,⟨⟨(R u16 Z553 16),(R Z5006 u102 102),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨Z1741,Z6639,Z1741,Z1741⟩,⟨(R u120 Z2920 120),Z7496,(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R (R Z3994 u76 76) u93 93)⟩,⟨⟨(R u65 Z847 65),(R Z5309 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1897 u45 45),(R Z6808 u28 28),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u126 Z3209 126),(R Z7648 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4380 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4702,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5668 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u48 Z2261 48),(R Z6961 u28 28),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3547⟩,⟨⟨(R u71 Z364 71),(R (R Z4859 u76 76) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1555,Z6078,Z1555,Z1555⟩,⟨Z2635,(R Z7143 u116 116),Z2635,Z2635⟩,Z3782⟩,⟨⟨(R u16 Z653 16),Z5050,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1794,Z6722,Z1794,Z1794⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7520 u116 116),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5531 u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6830,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3321,(R Z7734 u28 28),Z3321,Z3321⟩,(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4463,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z989 20),(R (R Z5583 u93 93) u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2136,(R Z6867 u116 116),Z2136,Z2136⟩,⟨Z3386,Z7808,Z3386,Z3386⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4750 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1223 120),(R Z5716 u102 102),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u126 Z2393 126),(R Z7020 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3619⟩,⟨⟨Z436,(R Z4926 u102 102),Z436,Z436⟩,⟨(R (R Z1657 u80 80) u128 128),Z6370,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u20 Z2682 20),Z7224,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3860⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z5246,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1832,Z6750,Z1832,Z1832⟩,⟨(R u57 Z3030 57),(R Z7568 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4548 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,(R Z5607 u102 102),Z1077,Z1077⟩,⟨Z2188,(R Z6891 u28 28),Z2188,Z2188⟩,Z3445⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4817 u76 76) u93 93) u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u91 Z1372 91),Z5781,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2541 121),Z7054,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3665⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4986,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1712,Z6522,Z1712,Z1712⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7322 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3882⟩,⟨⟨(R u48 (R u16 Z777 16) 48),Z5271,(R u48 (R u16 Z777 16) 48),(R u48 (R u16 Z777 16) 48)⟩,⟨Z1859,Z6795,Z1859,Z1859⟩,⟨(R Z3121 u116 116),Z7615,(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4616 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1124,(R Z5648 u117 117),Z1124,Z1124⟩,⟨(R u48 Z2247 48),Z6925,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3517⟩,⟨⟨Z334,(R Z4839 u76 76),Z334,Z334⟩,⟨(R u91 Z1427 91),(R Z5990 u28 28),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2607 u116 116),Z7096,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3719⟩,⟨⟨Z561,Z5015,Z561,Z561⟩,⟨Z1754,Z6674,Z1754,Z1754⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7502 u28 28),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,(R Z4000 u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z5511 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,Z6812,Z1928,Z1928⟩,⟨(R Z3233 u64 64),(R Z7676 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R Z4386 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4714 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5676 u107 107) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z6972 u28 28),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3566⟩,⟨⟨(R Z386 u80 80),(R Z4866 u76 76),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1579 u27 27),Z6114,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2657,Z7155,Z2657,Z2657⟩,Z3789⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5223 u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1816 u103 103) u107 107),Z6726,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u121 Z2953 121),(R Z7528 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4044 u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5537 u93 93) u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z6838,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3337,(R Z7744 u28 28),Z3337,Z3337⟩,Z4423⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4478 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R Z5589 u107 107),Z1023,Z1023⟩,⟨(R (R Z2159 u46 46) u58 58),Z6875,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3413,Z7823,Z3413,Z3413⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4773 u76 76) u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,(R (R Z5739 u102 102) u117 117),Z1235,Z1235⟩,⟨(R u109 Z2443 109),(R Z7032 u116 116),(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3635⟩,⟨⟨Z453,(R Z4933 u117 117),Z453,Z453⟩,⟨(R u1 Z1666 1),Z6398,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2740,(R (R Z7255 u28 28) u116 116),Z2740,Z2740⟩,Z3864⟩,⟨⟨(R u7 Z720 7),Z5252,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1836,Z6755,Z1836,Z1836⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7582,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4556 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R Z5613 u117 117),Z1088,Z1088⟩,⟨Z2204,Z6895,Z2204,Z2204⟩,Z3456⟩,⟨⟨(R u7 Z315 7),(R (R Z4824 u76 76) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 Z1378 91),(R Z5805 u107 107),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2556 u117 117),Z7059,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3675⟩,⟨⟨(R Z518 u27 27),(R Z4991 u102 102),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1724,(R Z6555 u28 28),Z1724,Z1724⟩,⟨(R Z2848 u56 56),(R Z7355 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3886⟩,⟨⟨(R u1 Z814 1),(R Z5284 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1868 u116 116),Z6799,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7628 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4250⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4679 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,(R (R Z5654 u102 102) u107 107),Z1128,Z1128⟩,⟨Z2252,Z6947,Z2252,Z2252⟩,Z3525⟩,⟨⟨(R u7 Z338 7),(R (R Z4845 u76 76) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1470 u30 30),(R Z6022 u116 116),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2612 u116 116),(R Z7105 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3758⟩,⟨⟨(R Z621 u45 45),Z5020,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1761 u102 102),(R Z6702 u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2940 57),Z7508,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4010 u76 76)⟩,⟨⟨(R u26 Z869 26),(R Z5519 u93 93),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1940,Z6817,Z1940,Z1940⟩,⟨Z3257,Z7705,Z3257,Z3257⟩,(R Z4400 u93 93)⟩⟩,⟨⟨⟨Z141,Z4730,Z141,Z141⟩,⟨(R u71 Z1169 71),(R Z5694 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6980 u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3589⟩,⟨⟨(R u1 Z395 1),(R (R Z4874 u76 76) u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1588,Z6154,Z1588,Z1588⟩,⟨(R Z2661 u116 116),(R Z7165 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3806⟩,⟨⟨Z687,(R Z5230 u93 93),Z687,Z687⟩,⟨Z1820,Z6734,Z1820,Z1820⟩,⟨(R u121 Z2961 121),Z7541,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4068 u93 93)⟩,⟨⟨(R u91 Z958 91),(R (R Z5542 u93 93) u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2053 u56 56),(R Z6844 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3353,(R Z7753 u28 28),Z3353,Z3353⟩,Z4429⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4516 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1044,Z5596,Z1044,Z1044⟩,⟨Z2166,(R Z6881 u116 116),Z2166,Z2166⟩,⟨Z3422,(R Z7830 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z267,(R Z4779 u76 76),Z267,Z267⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5748 u102 102) u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u48 (R u16 Z2463 16) 48),Z7041,(R u48 (R u16 Z2463 16) 48),(R u48 (R u16 Z2463 16) 48)⟩,Z3645⟩,⟨⟨Z462,(R Z4973 u93 93),Z462,Z462⟩,⟨(R u65 Z1694 65),Z6418,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2772,Z7278,Z2772,Z2772⟩,Z3874⟩,⟨⟨(R u71 Z745 71),Z5257,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1845,Z6761,Z1845,Z1845⟩,⟨Z3071,(R Z7590 u28 28),Z3071,Z3071⟩,Z4207⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4582,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,(R Z5620 u107 107),Z1103,Z1103⟩,⟨Z2210,(R Z6899 u116 116),Z2210,Z2210⟩,Z3498⟩,⟨⟨(R u71 Z320 71),(R Z4828 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1385 91),(R (R Z5812 u107 107) u117 117),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2579,Z7064,Z2579,Z2579⟩,Z3691⟩,⟨⟨(R u16 Z547 16),(R Z4998 u117 117),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1734,Z6610,Z1734,Z1734⟩,⟨(R (R Z2877 u103 103) u117 117),Z7490,(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,(R Z3975 u76 76)⟩,⟨⟨(R u1 Z827 1),Z5302,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1874,(R Z6804 u116 116),Z1874,Z1874⟩,⟨(R u126 Z3205 126),Z7636,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4690,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),(R Z5661 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2256,Z6953,Z2256,Z2256⟩,Z3531⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4853 u76 76) u102 102),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u126 Z1542 126),Z6046,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2623,Z7124,Z2623,Z2623⟩,Z3763⟩,⟨⟨(R u109 Z632 109),(R Z5027 u107 107),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1773,Z6717,Z1773,Z1773⟩,⟨(R u57 Z2944 57),Z7513,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4026 u76 76)⟩,⟨⟨(R u26 Z882 26),(R (R Z5523 u93 93) u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1949 u46 46),Z6822,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7716 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4738 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1175 71),Z5700,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u109 Z2336 109),Z6988,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3595⟩,⟨⟨(R u65 Z418 65),(R Z4892 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1603 u93 93),(R Z6226 u116 116),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2665,Z7175,Z2665,Z2665⟩,Z3825⟩,⟨⟨(R Z700 u80 80),Z5235,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1824,(R Z6738 u28 28),Z1824,Z1824⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7550 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4076⟩,⟨⟨(R u20 Z973 20),(R (R Z5553 u93 93) u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u57 Z2086 57),Z6856,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3373,(R (R Z7761 u28 28) u116 116),Z3373,Z3373⟩,(R Z4435 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4452,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z982 20),(R Z5575 u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u121 Z2119 121),Z6864,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3382,Z7798,Z3382,Z3382⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4746 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1210,(R (R Z5708 u102 102) u107 107),Z1210,Z1210⟩,⟨(R (R u109 Z2347 109) u125 125),Z7011,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3614⟩,⟨⟨(R u65 Z428 65),(R (R Z4900 u76 76) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1643,Z6358,Z1643,Z1643⟩,⟨(R u20 Z2675 20),Z7216,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3854⟩,⟨⟨Z705,Z5242,Z705,Z705⟩,⟨Z1829,Z6744,Z1829,Z1829⟩,⟨(R u57 Z3020 57),(R Z7564 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4540 u102 102) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5603 u102 102),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2185,Z6888,Z2185,Z2185⟩,⟨Z3430,(R Z7846 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z287,(R (R Z4814 u76 76) u93 93),Z287,Z287⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5757 u107 107) u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2512 57),Z7049,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3658⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4980 u102 102),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1703 65),Z6446,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2790 62),Z7308,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3879⟩,⟨⟨(R u16 Z770 16),(R (R Z5264 u102 102) u117 117),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1853,Z6772,Z1853,Z1853⟩,⟨Z3107,(R (R Z7595 u28 28) u116 116),Z3107,Z3107⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4602 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1115,Z5642,Z1115,Z1115⟩,⟨Z2244,Z6919,Z2244,Z2244⟩,Z3508⟩,⟨⟨(R u71 Z328 71),(R Z4836 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1391 91),Z5868,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2586 u58 58),Z7091,(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3713⟩,⟨⟨Z555,(R Z5007 u102 102),Z555,Z555⟩,⟨Z1746,(R Z6646 u116 116),Z1746,Z1746⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z7498,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨(R u65 Z849 65),Z5312,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1920 u102 102) u103 103) u117 117),Z6809,(R (R (R Z1920 u102 102) u103 103) u117 117),(R (R (R Z1920 u102 102) u103 103) u117 117)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R Z7650 u28 28) u116 116),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,(R Z4382 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4704,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),Z5670,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2262,Z6965,Z2262,Z2262⟩,Z3550⟩,⟨⟨(R u71 Z366 71),(R Z4862 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1556,Z6082,Z1556,Z1556⟩,⟨Z2652,Z7146,Z2652,Z2652⟩,Z3783⟩,⟨⟨(R u16 Z654 16),(R Z5052 u117 117),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R (R Z1813 u103 103) u107 107),Z6723,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u121 Z2949 121),Z7521,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4041 u76 76)⟩,⟨⟨(R Z913 u84 84),(R (R Z5532 u93 93) u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1992 7),Z6832,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3326,(R Z7737 u28 28),Z3326,Z3326⟩,(R Z4418 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4464,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u20 Z991 20) u28 28),(R Z5586 u93 93),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨Z2145,Z6868,Z2145,Z2145⟩,⟨Z3388,(R Z7810 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4770 u76 76) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1224 120),(R (R Z5723 u102 102) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2401,Z7023,Z2401,Z2401⟩,Z3620⟩,⟨⟨Z440,Z4927,Z440,Z440⟩,⟨(R (R Z1658 u80 80) u128 128),Z6378,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u20 Z2686 20),(R Z7225 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3861⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z5247 u102 102),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1833,Z6751,Z1833,Z1833⟩,⟨(R u57 Z3032 57),(R Z7576 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4550 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1079,(R Z5608 u107 107),Z1079,Z1079⟩,⟨Z2194,Z6892,Z2194,Z2194⟩,Z3446⟩,⟨⟨(R Z297 u102 102),(R (R Z4820 u76 76) u93 93),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u91 Z1373 91),(R Z5784 u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u121 Z2542 121),Z7055,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3668⟩,⟨⟨Z493,(R Z4987 u117 117),Z493,Z493⟩,⟨Z1717,(R Z6546 u28 28),Z1717,Z1717⟩,⟨(R u126 Z2816 126),Z7332,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3883⟩,⟨⟨(R u48 (R u16 Z778 16) 48),(R Z5273 u117 117),(R u48 (R u16 Z778 16) 48),(R u48 (R u16 Z778 16) 48)⟩,⟨Z1862,(R Z6796 u28 28),Z1862,Z1862⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7616 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4618 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1125,(R Z5649 u117 117),Z1125,Z1125⟩,⟨(R u48 Z2248 48),Z6926,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3519⟩,⟨⟨(R u7 Z335 7),(R (R Z4840 u76 76) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5998,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2608 u116 116),(R Z7097 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3722⟩,⟨⟨(R u16 Z564 16),Z5016,(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1758,Z6675,Z1758,Z1758⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z7505,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩,(R Z4002 u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5515 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1930,Z6813,Z1930,Z1930⟩,⟨(R Z3234 u64 64),(R Z7683 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R (R Z4388 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4715 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5678 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6975,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3568⟩,⟨⟨Z387,(R Z4867 u76 76),Z387,Z387⟩,⟨(R u91 Z1584 91),(R Z6130 u28 28),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2658,(R Z7156 u116 116),Z2658,Z2658⟩,Z3801⟩,⟨⟨Z683,(R (R Z5224 u93 93) u102 102),Z683,Z683⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z6729 u116 116),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u121 Z2955 121),(R (R Z7529 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4046 u76 76)⟩,⟨⟨Z917,(R (R (R Z5538 u93 93) u102 102) u117 117),Z917,Z917⟩,⟨(R u7 Z1997 7),(R Z6840 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3341,(R (R Z7746 u28 28) u116 116),Z3341,Z3341⟩,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4506,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1030,Z5592,Z1030,Z1030⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6876 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3415,(R Z7825 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4774 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5741 u102 102),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u112 112),(R Z7036 u116 116),(R (R (R Z2452 u103 103) u107 107) u112 112),(R (R (R Z2452 u103 103) u107 107) u112 112)⟩,Z3641⟩,⟨⟨(R u26 Z456 26),Z4935,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u1 Z1672 1),Z6402,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2741,Z7266,Z2741,Z2741⟩,Z3866⟩,⟨⟨(R u7 Z722 7),Z5253,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1837,Z6757,Z1837,Z1837⟩,⟨(R u121 Z3055 121),(R Z7586 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4568,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1098 u30 30),Z5615,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2207,Z6896,Z2207,Z2207⟩,Z3469⟩,⟨⟨(R u7 Z317 7),(R (R Z4825 u76 76) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1379 91),(R Z5806 u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2560,Z7061,Z2560,Z2560⟩,Z3677⟩,⟨⟨(R Z519 u27 27),Z4992,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1726,(R Z6558 u28 28),Z1726,Z1726⟩,⟨(R u120 Z2856 120),(R Z7358 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3898⟩,⟨⟨(R u1 Z817 1),Z5298,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1869 u116 116),Z6800,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u62 Z3181 62),(R Z7630 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4251⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4686,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,(R Z5657 u102 102),Z1129,Z1129⟩,⟨(R u48 Z2253 48),Z6948,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3527⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4847 u76 76),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1471 u30 30),Z6030,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2613,Z7107,Z2613,Z2613⟩,Z3759⟩,⟨⟨(R Z623 u45 45),(R Z5023 u107 107),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R Z1763 u102 102),(R Z6710 u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2941 57),Z7509,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4012 u76 76)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z5520 u93 93),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1943,Z6818,Z1943,Z1943⟩,⟨(R (R Z3258 u125 125) u128 128),Z7707,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,(R Z4402 u93 93)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4732,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u71 Z1171 71),Z5696,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u109 Z2322 109),(R Z6982 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3591⟩,⟨⟨(R u1 Z396 1),(R (R Z4875 u76 76) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1589,Z6155,Z1589,Z1589⟩,⟨(R Z2662 u116 116),Z7167,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3808⟩,⟨⟨Z695,(R (R Z5231 u93 93) u117 117),Z695,Z695⟩,⟨Z1821,Z6735,Z1821,Z1821⟩,⟨(R u121 Z2962 121),(R Z7544 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4070⟩,⟨⟨(R u91 Z961 91),(R Z5545 u93 93),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u120 Z2075 120),(R (R Z6846 u28 28) u116 116),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3355,(R Z7755 u28 28),Z3355,Z3355⟩,Z4430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4518 u102 102) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1046,Z5597,Z1046,Z1046⟩,⟨Z2173,(R Z6883 u116 116),Z2173,Z2173⟩,⟨Z3424,Z7831,Z3424,Z3424⟩⟩,⟨⟨Z268,(R (R Z4780 u76 76) u117 117),Z268,Z268⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5749 u102 102) u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u48 (R u16 Z2472 16) 48),Z7042,(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,Z3647⟩,⟨⟨Z473,(R Z4974 u93 93),Z473,Z473⟩,⟨(R u65 Z1695 65),Z6422,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2777 62),(R Z7285 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3875⟩,⟨⟨(R u71 Z746 71),(R Z5258 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1846,(R Z6762 u116 116),Z1846,Z1846⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7591 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4210 u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4583,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,(R (R Z5621 u107 107) u117 117),Z1105,Z1105⟩,⟨Z2212,Z6900,Z2212,Z2212⟩,Z3500⟩,⟨⟨(R u71 Z321 71),(R (R Z4829 u76 76) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1386 91),(R Z5816 u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2581 u58 58),(R Z7066 u116 116),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3696⟩,⟨⟨Z548,Z5000,Z548,Z548⟩,⟨Z1735,Z6614,Z1735,Z1735⟩,⟨(R u120 Z2907 120),(R Z7491 u28 28),(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u65 Z840 65),Z5305,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1893 u45 45),Z6805,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u126 Z3206 126),Z7637,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4374 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4691,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R Z5663 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2258,Z6955,Z2258,Z2258⟩,Z3533⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4855 u76 76) u102 102) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1546 126),Z6050,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2625,(R Z7126 u116 116),Z2625,Z2625⟩,Z3776⟩,⟨⟨(R u109 Z638 109),(R Z5028 u107 107),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1787,Z6718,Z1787,Z1787⟩,⟨(R u57 Z2945 57),Z7515,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4028 u76 76)⟩,⟨⟨Z897,(R Z5526 u93 93),Z897,Z897⟩,⟨(R u7 Z1981 7),Z6823,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3317,(R Z7725 u116 116),Z3317,Z3317⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4739 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1182,Z5701,Z1182,Z1182⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6990 u116 116),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3596⟩,⟨⟨(R u65 Z421 65),(R Z4893 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1606,Z6238,Z1606,Z1606⟩,⟨Z2668,Z7204,Z2668,Z2668⟩,Z3830⟩,⟨⟨(R Z701 u80 80),(R Z5236 u102 102),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1825,Z6739,Z1825,Z1825⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7552,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4082⟩,⟨⟨(R u20 Z974 20),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u57 Z2093 57),Z6857,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3375,(R Z7763 u28 28),Z3375,Z3375⟩,(R Z4436 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4455 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z983 20),(R Z5579 u93 93),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6865,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3384,Z7799,Z3384,Z3384⟩⟩,⟨⟨Z194,(R (R Z4747 u76 76) u117 117),Z194,Z194⟩,⟨(R u120 Z1212 120),(R (R Z5713 u102 102) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7014 u116 116),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3615⟩,⟨⟨(R u65 Z430 65),Z4924,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1654 u128 128),(R Z6362 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u20 Z2676 20),(R Z7217 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3858⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z5243 u117 117),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1830,Z6745,Z1830,Z1830⟩,⟨(R u57 Z3021 57),(R Z7566 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4546 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5604 u102 102) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2186,Z6889,Z2186,Z2186⟩,⟨Z3441,(R Z7849 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z294,(R (R (R Z4815 u76 76) u93 93) u102 102),Z294,Z294⟩,⟨(R u91 Z1368 91),(R Z5759 u107 107),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u57 Z2518 57),Z7050,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3661⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4981,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1704 65),(R Z6486 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2792 62),Z7309,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3880⟩,⟨⟨(R u48 (R u16 Z771 16) 48),(R Z5266 u102 102),(R u48 (R u16 Z771 16) 48),(R u48 (R u16 Z771 16) 48)⟩,⟨Z1855,Z6793,Z1855,Z1855⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7596 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,Z4230⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4604 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1118,Z5645,Z1118,Z1118⟩,⟨Z2245,Z6920,Z2245,Z2245⟩,Z3509⟩,⟨⟨(R u71 Z330 71),(R Z4837 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1392 91),(R Z5871 u117 117),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2596,(R Z7093 u116 116),Z2596,Z2596⟩,Z3715⟩,⟨⟨(R u16 Z557 16),(R (R Z5008 u102 102) u117 117),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1752,Z6650,Z1752,Z1752⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7499 u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R Z3998 u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5509 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,Z6810,Z1925,Z1925⟩,⟨Z3211,Z7673,Z3211,Z3211⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4706,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5674 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2282,(R Z6969 u116 116),Z2282,Z2282⟩,Z3563⟩,⟨⟨(R u71 Z367 71),(R Z4863 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1557,Z6090,Z1557,Z1557⟩,⟨Z2655,Z7147,Z2655,Z2655⟩,Z3786⟩,⟨⟨Z657,Z5056,Z657,Z657⟩,⟨(R Z1814 u103 103),Z6724,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 Z2951 121),(R Z7525 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4042 u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5533 u93 93) u102 102) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z6833,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3328,(R (R Z7739 u28 28) u116 116),Z3328,Z3328⟩,(R Z4420 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4466,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z5587 u102 102),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z2151,Z6869,Z2151,Z2151⟩,⟨Z3390,(R Z7813 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4771 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1228 120),(R (R Z5724 u102 102) u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u48 Z2407 48),(R Z7025 u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3632⟩,⟨⟨(R u26 Z450 26),Z4931,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1659,Z6386,Z1659,Z1659⟩,⟨Z2729,(R Z7246 u116 116),Z2729,Z2729⟩,Z3862⟩,⟨⟨(R u7 Z716 7),Z5248,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1834,Z6753,Z1834,Z1834⟩,⟨(R u121 Z3045 121),(R Z7578 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4551 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,Z5611,Z1082,Z1082⟩,⟨Z2196,Z6893,Z2196,Z2196⟩,Z3447⟩,⟨⟨(R Z298 u102 102),(R (R Z4821 u76 76) u93 93),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u91 Z1375 91),Z5788,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 Z2547 121),Z7056,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3670⟩,⟨⟨(R Z514 u27 27),Z4989,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1720,(R Z6550 u28 28),Z1720,Z1720⟩,⟨Z2825,(R Z7333 u28 28),Z2825,Z2825⟩,Z3884⟩,⟨⟨(R u16 Z779 16),Z5275,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R Z1865 u116 116),Z6797,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7625 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4247⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4674,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1126,Z5652,Z1126,Z1126⟩,⟨(R u48 Z2249 48),Z6928,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3521⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4843 u76 76),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1461,Z6014,Z1461,Z1461⟩,⟨(R Z2610 u116 116),Z7098,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3753⟩,⟨⟨Z599,(R Z5017 u117 117),Z599,Z599⟩,⟨(R Z1759 u102 102),Z6690,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2938 57),Z7506,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4004 u76 76)⟩,⟨⟨Z859,(R Z5516 u93 93),Z859,Z859⟩,⟨Z1931,Z6815,Z1931,Z1931⟩,⟨(R Z3235 u64 64),(R Z7693 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R Z4398 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4716 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5679 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6976,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3569⟩,⟨⟨(R u1 Z389 1),(R (R Z4870 u76 76) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1585 91),Z6138,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2659,Z7158,Z2659,Z2659⟩,Z3803⟩,⟨⟨Z684,(R Z5225 u93 93),Z684,Z684⟩,⟨Z1818,Z6731,Z1818,Z1818⟩,⟨(R u121 Z2956 121),(R Z7530 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4066 u93 93)⟩,⟨⟨(R u20 Z921 20),(R (R Z5540 u93 93) u102 102),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z2030,(R Z6841 u28 28),Z2030,Z2030⟩,⟨Z3351,(R Z7750 u28 28),Z3351,Z3351⟩,(R Z4426 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4510,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,Z5593,Z1032,Z1032⟩,⟨(R (R Z2162 u46 46) u58 58),Z6878,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3417,Z7827,Z3417,Z3417⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4775 u76 76) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5742 u102 102),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u48 Z2459 48),Z7037,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3642⟩,⟨⟨(R u26 Z459 26),(R (R Z4968 u93 93) u102 102),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u65 Z1689 65),(R Z6410 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2744,Z7267,Z2744,Z2744⟩,Z3868⟩,⟨⟨(R u7 Z723 7),(R Z5254 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1838,Z6759,Z1838,Z1838⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7588 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4575 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1101 u30 30),Z5616,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2208,Z6897,Z2208,Z2208⟩,Z3471⟩,⟨⟨(R u71 Z318 71),(R Z4826 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1381 91),(R Z5809 u107 107),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2572,Z7062,Z2572,Z2572⟩,Z3689⟩,⟨⟨(R u91 Z531 91),Z4996,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1729,(R (R Z6562 u28 28) u116 116),Z1729,Z1729⟩,⟨(R u120 Z2858 120),(R (R Z7360 u28 28) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3966⟩,⟨⟨(R u1 Z823 1),(R Z5299 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1870 u116 116),Z6801,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z7633 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩,(R Z4370 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4687,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),(R Z5658 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u48 Z2254 48),(R Z6949 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3528⟩,⟨⟨(R u7 Z341 7),(R Z4848 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1472 u30 30),Z6031,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2619,Z7114,Z2619,Z2619⟩,Z3760⟩,⟨⟨(R Z625 u45 45),(R Z5024 u107 107),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1764 u102 102),Z6713,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2942 57),(R Z7510 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u20 Z877 20),(R (R Z5521 u93 93) u102 102),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1945 u46 46),(R Z6819 u28 28),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7710 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨Z163,(R Z4734 u76 76),Z163,Z163⟩,⟨(R u71 Z1172 71),Z5697,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u109 Z2332 109),Z6985,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3593⟩,⟨⟨(R u1 Z398 1),(R Z4889 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1597 91),(R Z6162 u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2663 u116 116),(R Z7168 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3823⟩,⟨⟨Z696,(R Z5233 u93 93),Z696,Z696⟩,⟨Z1822,Z6736,Z1822,Z1822⟩,⟨(R u121 Z2963 121),Z7547,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4071⟩,⟨⟨(R Z966 u84 84),(R (R Z5547 u93 93) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),(R Z6847 u28 28),(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨Z3359,(R (R Z7757 u28 28) u116 116),Z3359,Z3359⟩,Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4531 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1047,(R Z5598 u102 102),Z1047,Z1047⟩,⟨Z2175,Z6884,Z2175,Z2175⟩,⟨Z3425,(R Z7838 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z269,(R Z4782 u76 76),Z269,Z269⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5752 u102 102),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R Z7043 u28 28),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,Z3649⟩,⟨⟨Z484,(R (R Z4975 u93 93) u117 117),Z484,Z484⟩,⟨(R u65 Z1698 65),Z6426,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2780 62),Z7287,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3876⟩,⟨⟨(R u71 Z748 71),(R (R Z5259 u102 102) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1848,Z6765,Z1848,Z1848⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7592 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4211 u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4584,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R Z5623 u107 107),Z1108,Z1108⟩,⟨Z2213,Z6909,Z2213,Z2213⟩,Z3501⟩,⟨⟨(R u71 Z324 71),(R Z4832 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1388 91),(R Z5853 u117 117),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2582 u58 58),Z7082,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3708⟩,⟨⟨Z550,(R Z5002 u102 102),Z550,Z550⟩,⟨Z1736,(R Z6622 u116 116),Z1736,Z1736⟩,⟨(R u120 Z2908 120),Z7494,(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R Z3982 u76 76)⟩,⟨⟨(R u65 Z843 65),Z5306,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,Z6806,Z1894,Z1894⟩,⟨(R u126 Z3207 126),Z7639,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4376 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4692,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),Z5666,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u48 Z2259 48),(R Z6957 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3534⟩,⟨⟨(R u71 Z361 71),(R (R Z4857 u76 76) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z6062 u28 28),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2632,(R Z7133 u28 28),Z2632,Z2632⟩,Z3778⟩,⟨⟨(R Z646 u93 93),(R Z5043 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1788,Z6719,Z1788,Z1788⟩,⟨(R u57 Z2946 57),Z7516,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4030 u76 76)⟩,⟨⟨Z909,(R (R Z5528 u93 93) u117 117),Z909,Z909⟩,⟨(R u7 Z1984 7),(R Z6827 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3318,(R Z7728 u116 116),Z3318,Z3318⟩,(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4740 u76 76) u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z1193 20),(R Z5703 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z6997 u28 28),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3608⟩,⟨⟨(R u65 Z422 65),(R (R Z4894 u76 76) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u16 Z1614 16),(R Z6254 u28 28),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2669,Z7207,Z2669,Z2669⟩,Z3833⟩,⟨⟨(R Z702 u80 80),Z5237,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1826,Z6741,Z1826,Z1826⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7555 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4084⟩,⟨⟨(R u20 Z976 20),(R (R Z5557 u93 93) u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u57 Z2099 57),Z6858,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3376,(R (R Z7764 u28 28) u116 116),Z3376,Z3376⟩,Z4446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4462,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z986 20),(R (R Z5582 u93 93) u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6866,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3385,(R Z7801 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4749 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1217 120),(R Z5715 u102 102),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7017,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3616⟩,⟨⟨(R u65 Z431 65),Z4925,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6366,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u20 Z2681 20),Z7222,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3859⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z5245,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1831,(R Z6746 u116 116),Z1831,Z1831⟩,⟨(R u57 Z3029 57),Z7567,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4547 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R Z5606 u102 102),Z1076,Z1076⟩,⟨Z2187,Z6890,Z2187,Z2187⟩,⟨Z3443,(R Z7852 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4816 u76 76) u93 93),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u91 Z1369 91),Z5777,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u121 Z2535 121),(R Z7051 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3663⟩,⟨⟨(R Z491 u90 90),(R Z4982 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1706,Z6518,Z1706,Z1706⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7320,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3881⟩,⟨⟨(R u48 (R u16 Z774 16) 48),(R Z5267 u102 102),(R u48 (R u16 Z774 16) 48),(R u48 (R u16 Z774 16) 48)⟩,⟨Z1857,Z6794,Z1857,Z1857⟩,⟨(R (R Z3119 u116 116) u128 128),Z7613,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,Z4231⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4614 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1123,Z5646,Z1123,Z1123⟩,⟨Z2246,(R Z6922 u28 28),Z2246,Z2246⟩,Z3512⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z4838 u76 76) u102 102),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u91 Z1393 91),Z5974,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2605,Z7095,Z2605,Z2605⟩,Z3716⟩,⟨⟨(R u16 Z559 16),(R Z5010 u102 102),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨Z1753,(R Z6666 u116 116),Z1753,Z1753⟩,⟨(R (R u120 Z2928 120) u128 128),Z7501,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R Z3999 u76 76)⟩,⟨⟨(R u65 Z853 65),(R (R Z5510 u93 93) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1927,Z6811,Z1927,Z1927⟩,⟨(R Z3232 u64 64),Z7675,(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4708,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5675 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6971,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3564⟩,⟨⟨(R u71 Z370 71),(R (R Z4864 u76 76) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1574 u27 27),(R Z6094 u116 116),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2656,Z7153,Z2656,Z2656⟩,Z3787⟩,⟨⟨(R u16 Z663 16),(R Z5222 u93 93),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R Z1815 u107 107),Z6725,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2952 121),(R Z7526 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4043 u76 76)⟩,⟨⟨(R Z915 u90 90),(R (R Z5536 u93 93) u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1995 7),(R Z6837 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3333,(R Z7741 u28 28),Z3333,Z3333⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4473,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u20 Z996 20) u28 28),Z5588,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6874,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3412,(R Z7817 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4772 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5738 u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2427 u45 45),(R Z7029 u116 116),(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3633⟩,⟨⟨(R u26 Z452 26),Z4932,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u1 Z1663 1),(R Z6394 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,(R Z7253 u28 28),Z2735,Z2735⟩,Z3863⟩,⟨⟨(R u7 Z719 7),(R Z5249 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1835,(R Z6754 u28 28),Z1835,Z1835⟩,⟨(R u121 Z3046 121),Z7581,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4118⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4554 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1083,Z5612,Z1083,Z1083⟩,⟨Z2198,Z6894,Z2198,Z2198⟩,Z3452⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u91 Z1376 91),(R Z5802 u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u121 Z2548 121),(R Z7058 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3672⟩,⟨⟨Z515,Z4990,Z515,Z515⟩,⟨Z1723,(R Z6554 u28 28),Z1723,Z1723⟩,⟨Z2836,Z7337,Z2836,Z2836⟩,Z3885⟩,⟨⟨Z811,(R Z5283 u107 107),Z811,Z811⟩,⟨(R Z1867 u116 116),Z6798,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7627,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4676,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1127,(R Z5653 u102 102),Z1127,Z1127⟩,⟨Z2250,Z6946,Z2250,Z2250⟩,Z3524⟩,⟨⟨(R u7 Z337 7),(R Z4844 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1469 u30 30),Z6015,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2611,Z7100,Z2611,Z2611⟩,Z3756⟩,⟨⟨Z620,Z5019,Z620,Z620⟩,⟨(R Z1760 u102 102),(R Z6694 u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2939 57),Z7507,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4006 u76 76) u102 102)⟩,⟨⟨Z864,(R (R Z5517 u93 93) u117 117),Z864,Z864⟩,⟨Z1937,(R Z6816 u116 116),Z1937,Z1937⟩,⟨Z3254,(R (R Z7695 u28 28) u116 116),Z3254,Z3254⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4719 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),Z5693,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6978,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3570⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1586 91),Z6150,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2660 u116 116),(R Z7161 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3805⟩,⟨⟨Z686,(R (R Z5226 u93 93) u107 107),Z686,Z686⟩,⟨Z1819,Z6732,Z1819,Z1819⟩,⟨(R u121 Z2957 121),Z7539,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4067 u93 93)⟩,⟨⟨(R Z943 u27 27),(R (R Z5541 u93 93) u102 102),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u48 Z2041 48),(R Z6842 u28 28),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3352,(R (R Z7752 u28 28) u116 116),Z3352,Z3352⟩,(R Z4427 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4511,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1038,(R Z5594 u117 117),Z1038,Z1038⟩,⟨Z2164,(R Z6879 u116 116),Z2164,Z2164⟩,⟨Z3420,(R Z7828 u116 116),Z3420,Z3420⟩⟩,⟨⟨Z247,(R Z4778 u76 76),Z247,Z247⟩,⟨(R u57 Z1254 57),(R Z5745 u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u48 (R u16 Z2461 16) 48),Z7040,(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,Z3644⟩,⟨⟨(R u26 Z460 26),(R (R Z4970 u93 93) u107 107),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u65 Z1692 65),(R Z6411 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2745,Z7275,Z2745,Z2745⟩,Z3873⟩,⟨⟨(R u71 Z742 71),Z5256,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1839,Z6760,Z1839,Z1839⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7589 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,Z4206⟩⟩,⟨⟨⟨Z35,(R Z4576 u117 117),Z35,Z35⟩,⟨(R Z1102 u30 30),(R Z5619 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2209,Z6898,Z2209,Z2209⟩,Z3472⟩,⟨⟨(R u71 Z319 71),(R (R Z4827 u76 76) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1384 91),(R Z5810 u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2576,Z7063,Z2576,Z2576⟩,Z3690⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4997,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1732,Z6602,Z1732,Z1732⟩,⟨(R u120 Z2860 120),(R Z7393 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u1 Z825 1),Z5301,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,Z6803,Z1871,Z1871⟩,⟨(R u126 Z3204 126),Z7634,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4688,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R (R Z5659 u102 102) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u48 Z2255 48),Z6952,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3530⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u126 Z1541 126),Z6038,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2620,(R Z7116 u116 116),Z2620,Z2620⟩,Z3762⟩,⟨⟨(R u109 Z629 109),(R (R Z5025 u107 107) u117 117),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1765,Z6715,Z1765,Z1765⟩,⟨(R u57 Z2943 57),(R Z7512 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z5522 u93 93),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R Z1948 u46 46),Z6820,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7713,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,(R Z4404 u93 93)⟩⟩,⟨⟨⟨Z180,(R (R Z4737 u76 76) u93 93),Z180,Z180⟩,⟨(R u71 Z1174 71),(R Z5698 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u109 Z2334 109),Z6986,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3594⟩,⟨⟨(R u65 Z415 65),(R (R Z4890 u76 76) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1598 91),(R Z6194 u28 28),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2664 u116 116),(R Z7172 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3824⟩,⟨⟨(R Z699 u80 80),(R Z5234 u93 93),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1823,Z6737,Z1823,Z1823⟩,⟨(R (R u121 Z2964 121) u125 125),Z7548,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4072⟩,⟨⟨(R u20 Z971 20),(R Z5549 u93 93),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2083,(R Z6854 u116 116),Z2083,Z2083⟩,⟨Z3372,(R Z7759 u28 28),Z3372,Z3372⟩,(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4535 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1072 u117 117),(R (R Z5599 u102 102) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2177,Z6885,Z2177,Z2177⟩,⟨Z3427,(R Z7842 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z270,(R Z4783 u76 76),Z270,Z270⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5755 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2507,Z7044,Z2507,Z2507⟩,Z3651⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4977 u93 93),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1700 65),Z6434,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2781 62),(R Z7290 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3877⟩,⟨⟨(R u71 Z749 71),(R Z5262 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1849,Z6766,Z1849,Z1849⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7593 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4212 u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4586,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1113,Z5638,Z1113,Z1113⟩,⟨Z2242,Z6911,Z2242,Z2242⟩,Z3503⟩,⟨⟨(R u71 Z325 71),(R Z4833 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1389 91),(R Z5858 u117 117),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2584 u58 58),Z7083,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3710⟩,⟨⟨(R u16 Z551 16),(R (R Z5003 u102 102) u107 107),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1740,Z6638,Z1740,Z1740⟩,⟨(R u120 Z2914 120),Z7495,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z3983 u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z5308 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1895 u45 45),Z6807,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u126 Z3208 126),(R Z7641 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4379 u93 93) u102 102)⟩⟩,⟨⟨⟨Z87,(R Z4695 u117 117),Z87,Z87⟩,⟨(R u7 Z1145 7),Z5667,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u48 Z2260 48),Z6960,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3546⟩,⟨⟨(R u71 Z363 71),(R (R Z4858 u76 76) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1553,Z6070,Z1553,Z1553⟩,⟨Z2634,(R (R Z7135 u28 28) u116 116),Z2634,Z2634⟩,Z3780⟩,⟨⟨Z652,Z5045,Z652,Z652⟩,⟨Z1789,Z6720,Z1789,Z1789⟩,⟨(R u57 Z2947 57),Z7518,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4032 u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5530 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R Z6829 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3319,(R Z7732 u116 116),Z3319,Z3319⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4742 u76 76) u107 107),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u20 Z1194 20),(R Z5704 u117 117),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R u109 Z2345 109) u125 125),(R (R Z6999 u28 28) u116 116),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3610⟩,⟨⟨(R u65 Z424 65),(R Z4896 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6350,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u20 Z2670 20),Z7209,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3835⟩,⟨⟨Z703,(R Z5238 u107 107),Z703,Z703⟩,⟨Z1827,Z6742,Z1827,Z1827⟩,⟨Z3018,(R Z7559 u116 116),Z3018,Z3018⟩,(R Z4086 u107 107)⟩,⟨⟨(R u20 Z977 20),(R Z5572 u93 93),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6859,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3378,(R Z7765 u28 28),Z3378,Z3378⟩,Z4448⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26752 ok26752)
