import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s35591 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033491552) (lf 828753601907441700) (lf 57349)) (node (lf 3691307043) (lf 1144000075715493916) (lf 3691307043) (lf 3691307043)) (node (lf 5436465223) (lf 1103463281961631756) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 7969759126551875895304) (lf 2007253) (lf 2007253))) (node (node (lf 109960357789828) (lf 954868683179196480) (lf 8781559997477323096102) (lf 109960357789828)) (node (lf 7449468967) (lf 9371981911925203976236) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769431) (lf 1130511268944838682) (lf 66526963769431) (lf 66526963769431)) (node (lf 3449251) (lf 8781343810401557757964) (lf 3449251) (lf 3449251))) (node (node (lf 5570224147) (lf 136347495776267) (lf 972881979022901310) (lf 5570224147)) (node (lf 21072691242) (lf 1116998268758081600) (lf 21072691242) (lf 21072691242)) (node (lf 53332690051105) (lf 1130507971483648042) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522871) (lf 81368558338068) (lf 3522871) (lf 3522871))) (node (node (lf 846763051944411276) (lf 737366) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 6778593349) (lf 136347495776342) (lf 6778593349) (lf 6778593349)) (node (lf 61030211084331) (lf 1130534363252768862) (lf 61030211084331) (lf 61030211084331)) (node (lf 3424615) (lf 855766397270605846) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597573) (lf 819740903148535836) (lf 101166076264484) (lf 1597573)) (node (lf 3154485291) (lf 9372062967922403770396) (lf 3154485291) (lf 3154485291)) (node (lf 6510223433) (lf 1130534357749841932) (lf 6510223433) (lf 6510223433)) (node (lf 17114783927) (lf 7969849198544423469064) (lf 17114783927) (lf 17114783927))) (node (node (lf 80999653353768227677749252) (lf 109960223342664) (lf 8191327239711350259754) (lf 80999653353768227677749252)) (node (lf 4362477585) (lf 8265096208204882935862) (lf 4362477585) (lf 4362477585)) (node (lf 136354476007624) (lf 138002265882656) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260687) (lf 828753600296828940) (lf 3260687) (lf 3260687))) (node (node (lf 117108525670547) (lf 109962706092076) (lf 999917870841004112) (lf 117108525670547)) (node (lf 8523341879) (lf 1008916274808094792) (lf 8523341879) (lf 8523341879)) (node (lf 15101313240) (lf 138000521101360) (lf 15101313240) (lf 15101313240)) (node (lf 3227975) (lf 747678907372978196) (lf 3227975) (lf 3227975))) (node (node (lf 6375858207) (lf 136354475212896) (lf 6375858207) (lf 6375858207)) (node (lf 56630687899719) (lf 8486529217773582450784) (lf 56630687899719) (lf 56630687899719)) (node (lf 893029) (lf 828743704423596040) (lf 893029) (lf 893029)) (node (lf 3506547) (lf 882790193923620890) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630585349) (lf 1144000075715018763) (lf 8781559996377811468324) (lf 4630585349)) (node (lf 59926403964941) (lf 900814489246040108) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544200348022960848916) (lf 1130525562193559572) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007277) (lf 8781650052977196253192) (lf 2007277) (lf 2007277))) (node (node (lf 1433745) (lf 126450683002891) (lf 8781560002974881234992) (lf 1433745)) (node (lf 20669825044) (lf 8486529194683838267446) (lf 20669825044) (lf 20669825044)) (node (lf 6241869853) (lf 1103486373316771876) (lf 6241869853) (lf 6241869853)) (node (lf 3375389) (lf 101164465569804) (lf 3375389) (lf 3375389))) (node (node (lf 819742003734659206) (lf 125356540198966) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1144019320927797406) (lf 116555346821204) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1603340847750348836) (lf 134705074077790) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3342673) (lf 972858889278636052) (lf 3342673) (lf 3342673))) (node (node (lf 2617548835) (lf 774704903854850076) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852041) (lf 1130484879457419272) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911055) (lf 675614715594063880) (lf 16040911055) (lf 16040911055)) (node (lf 3473789) (lf 972878684917268506) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221798021) (lf 1144008872412823596) (lf 972878685722574886) (lf 13221798021)) (node (lf 130303739076749) (lf 1144008871808516140) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106587159) (lf 137998776188950) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310388959) (lf 8781316788803793485836) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5435957261) (lf 139646433181707) (lf 130854232637510) (lf 5435957261)) (node (lf 135802505322647) (lf 1008911876090413120) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909938767) (lf 138001058676774) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260715) (lf 8191029990041315360788) (lf 3260715) (lf 3260715))) (node (node (lf 85772310036618) (lf 13422477384) (lf 85772310036618) (lf 85772310036618)) (node (lf 4765294659) (lf 123151745499222) (lf 4765294659) (lf 4765294659)) (node (lf 15504007335) (lf 138002265882694) (lf 15504007335) (lf 15504007335)) (node (lf 3539291) (lf 6494001593950499291158) (lf 3539291) (lf 3539291))) (node (node (lf 1351717) (lf 8265042150715703230492) (lf 1351717) (lf 1351717)) (node (lf 113263322349706) (lf 138001058430984) (lf 113263322349706) (lf 113263322349706)) (node (lf 2007267) (lf 6493992579054663139336) (lf 2007267) (lf 2007267)) (node (lf 11543085067) (lf 96761721258016) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 548869) (lf 15301640203) (lf 828755800930730020) (lf 548869)) (node (lf 127005875298467) (lf 1116978477548650524) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 137998104789004) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 792708306576998408) (lf 8121147479) (lf 8121147479))) (node (node (lf 106507) (lf 1008911876090232843) (lf 792726997603581994) (lf 106507)) (node (lf 12819243183) (lf 864791190053584950) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865737) (lf 1130525562596212762) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 855760899175350284) (lf 3178761) (lf 3178761))) (node (node (lf 14161191059) (lf 109961632350236) (lf 972885277557702724) (lf 14161191059)) (node (lf 12953559213) (lf 954873079279550536) (lf 12953559213) (lf 12953559213)) (node (lf 53332555800609) (lf 138000118448170) (lf 53332555800609) (lf 53332555800609)) (node (lf 3473723) (lf 6125057704176870785044) (lf 3473723) (lf 3473723))) (node (node (lf 8117414155484147122316) (lf 868438) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377182403) (lf 1117015860944044122) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076801067) (lf 630578716770140168) (lf 61030076801067) (lf 61030076801067)) (node (lf 3441003) (lf 882787995034877974) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597575) (lf 954848888546885643) (lf 855774093852000292) (lf 1597575)) (node (lf 7181033515) (lf 8412535047308448284716) (lf 7181033515) (lf 7181033515)) (node (lf 6107603027) (lf 1103472078591655956) (lf 6107603027) (lf 6107603027)) (node (lf 25233924214) (lf 7969876220142187741192) (lf 25233924214) (lf 25233924214))) (node (node (lf 702640716170477700) (lf 1144024265575612488) (lf 972878686393663536) (lf 702640716170477700)) (node (lf 12953460911) (lf 9371900852629469298742) (lf 12953460911) (lf 12953460911)) (node (lf 52232909905995) (lf 138003205521440) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195157) (lf 828755799320117260) (lf 3195157) (lf 3195157))) (node (node (lf 116558702747794) (lf 123156845821996) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115691372719) (lf 9150611991234194735176) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181475939) (lf 1130534360165761072) (lf 7181475939) (lf 7181475939)) (node (lf 3457353) (lf 7969786154746709934100) (lf 3457353) (lf 3457353))) (node (node (lf 12819095703) (lf 136354743648356) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768226848774) (lf 1035951066711900256) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941677) (lf 7453151213295266594824) (lf 1941677) (lf 1941677)) (node (lf 3408249) (lf 972862187813208090) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483200005) (lf 864785690750451723) (lf 828755801064947750) (lf 2483200005)) (node (lf 11068532859376786243596) (lf 9150485875051465343020) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119311307530389) (lf 1103472078725873686) (lf 119311307530389) (lf 119311307530389)) (node (lf 1941693) (lf 6051198665889813790732) (lf 1941693) (lf 1941693))) (node (node (lf 1695883) (lf 136347495612427) (lf 972881985465417790) (lf 1695883)) (node (lf 1396180759832092710) (lf 9371981917422762115126) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 761941) (lf 137999715713060) (lf 761941) (lf 761941)) (node (lf 3244321) (lf 7453340366678639755276) (lf 3244321) (lf 3244321))) (node (node (lf 819742003734659206) (lf 139650191573046) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926223028256) (lf 8486511196778003169364) (lf 175926223028256) (lf 175926223028256)) (node (lf 15906676901) (lf 1130511271360757822) (lf 15906676901) (lf 15906676901)) (node (lf 3473749) (lf 1071938082557263892) (lf 3473749) (lf 3473749))) (node (node (lf 6644097059) (lf 7379517370382741323804) (lf 6644097059) (lf 6644097059)) (node (lf 13490495625) (lf 1130488177992351752) (lf 13490495625) (lf 13490495625)) (node (lf 140203773452463) (lf 8191029983444245594120) (lf 140203773452463) (lf 140203773452463)) (node (lf 3383707) (lf 909811792090808346) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 900819990092513334) (lf 7969849215037097885734) (lf 188423)) (node (lf 8707709976289488486540) (lf 94565114265644) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232641470535) (lf 1103500666028621846) (lf 52232641470535) (lf 52232641470535)) (node (lf 1148555360443678910) (lf 6051225687487578062860) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3288604689) (lf 1035951068658057312) (lf 1071967774337515594) (lf 3288604689)) (node (lf 9076653869361651925142) (lf 1008911876090445888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105785658223678075989245982) (lf 134701315047462) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522861) (lf 828747003763834900) (lf 3522861) (lf 3522861))) (node (node (lf 18143888236557) (lf 126457259802696) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570617411) (lf 136347495645270) (lf 5570617411) (lf 5570617411)) (node (lf 1892581) (lf 138003608223814) (lf 1892581) (lf 1892581)) (node (lf 3375457) (lf 747680006884605974) (lf 3375457) (lf 3375457))) (node (node (lf 6778363941) (lf 9371846795140289593372) (lf 6778363941) (lf 6778363941)) (node (lf 5436432397) (lf 1130511267736879112) (lf 5436432397) (lf 5436432397)) (node (lf 2023651) (lf 738665111048454152) (lf 2023651) (lf 2023651)) (node (lf 12886007872) (lf 111063023042592) (lf 12886007872) (lf 12886007872))))) (node (node (node (node (lf 548875) (lf 868359) (lf 792723699068698660) (lf 548875)) (node (lf 1035927981531652230) (lf 9150593952646429409308) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449862223) (lf 134702523580428) (lf 7449862223) (lf 7449862223)) (node (lf 8523800631) (lf 101164197134344) (lf 8523800631) (lf 8523800631))) (node (node (lf 1155211) (lf 105562176831552) (lf 909828291207708714) (lf 1155211)) (node (lf 16040452267) (lf 7822320307239519846454) (lf 16040452267) (lf 16040452267)) (node (lf 123709622493385) (lf 137999849668640) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178765) (lf 76971182915596) (lf 3178765) (lf 3178765))) (node (node (lf 12013756563) (lf 123155772080156) (lf 8781623064364780814404) (lf 12013756563)) (node (lf 1564735) (lf 109958277021768) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517664) (lf 134702523875376) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3350935) (lf 738671707447132180) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 15301640282) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276696404162) (lf 1117018059967332442) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13355938164705535475754) (lf 828739306377019400) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3244399) (lf 909809593470238742) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1335443) (lf 85770967400476) (lf 882795691616272420) (lf 1335443)) (node (lf 95669055742090) (lf 864785692495446060) (lf 95669055742090) (lf 95669055742090)) (node (lf 14295916691) (lf 134702523645972) (lf 14295916691) (lf 14295916691)) (node (lf 16711884985) (lf 999873890375745544) (lf 16711884985) (lf 16711884985))) (node (node (lf 139275) (lf 1117009265149542484) (lf 7969876242132420296752) (lf 139275)) (node (lf 12953460881) (lf 1144014369366655030) (lf 12953460881) (lf 12953460881)) (node (lf 12765570287955625000986) (lf 1103473179177041956) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3211543) (lf 7969759128750899150860) (lf 3211543) (lf 3211543))) (node (node (lf 1237015) (lf 136350985551916) (lf 1237015) (lf 1237015)) (node (lf 140200686117023) (lf 116554273046612) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369789603) (lf 16443179078) (lf 15369789603) (lf 15369789603)) (node (lf 3342667) (lf 972878684514615316) (lf 3342667) (lf 3342667))) (node (node (lf 53330676293661) (lf 139653412798566) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166964805) (lf 9372063005305799114848) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076833871) (lf 8781316786604770230280) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506553) (lf 7969732114849716273178) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000343173) (lf 94567328858156) (lf 792724798580326438) (lf 10000343173)) (node (lf 130304007577771) (lf 8412670155297269645356) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510599237781) (lf 1130496975025029142) (lf 121510599237781) (lf 121510599237781)) (node (lf 69826975227999) (lf 828743704692031500) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1433759) (lf 123151745499147) (lf 909834889216999492) (lf 1433759)) (node (lf 105015777091751) (lf 900825484362317888) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101304989) (lf 1103500666968145956) (lf 15101304989) (lf 15101304989)) (node (lf 3227943) (lf 909804095509413900) (lf 3227943) (lf 3227943))) (node (node (lf 6107144219) (lf 12885639232) (lf 6107144219) (lf 6107144219)) (node (lf 106115691389105) (lf 1026937270387376212) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808365639) (lf 1130522266477199422) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424599) (lf 828747003898052630) (lf 3424599) (lf 3424599))) (node (node (lf 12013838499) (lf 8486322014807327686684) (lf 12013838499) (lf 12013838499)) (node (lf 6107553867) (lf 1130493675550572552) (lf 6107553867) (lf 6107553867)) (node (lf 1941681) (lf 7453178234893030866952) (lf 1941681) (lf 1941681)) (node (lf 3506559) (lf 8781559990880253329434) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1237127) (lf 100064618561590) (lf 882796791798988838) (lf 1237127)) (node (lf 3288719403) (lf 1008900881645305900) (lf 3288719403) (lf 3288719403)) (node (lf 65426780905495) (lf 137999044313114) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 828747003226963980) (lf 3187075) (lf 3187075))) (node (node (lf 11879456909) (lf 1144037459983581280) (lf 1071978769453793374) (lf 11879456909)) (node (lf 136902151184567) (lf 1144019866924826688) (lf 136902151184567) (lf 136902151184567)) (node (lf 123160269275294) (lf 137999850012710) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391797) (lf 7453178241490100633620) (lf 3391797) (lf 3391797))) (node (node (lf 51129505521677) (lf 14227783764) (lf 51129505521677) (lf 51129505521677)) (node (lf 13624713411) (lf 1144037459110920278) (lf 13624713411) (lf 13624713411)) (node (lf 1892553) (lf 1130525565817438282) (lf 1892553) (lf 1892553)) (node (lf 3514795) (lf 792716002487304214) (lf 3514795) (lf 3514795))) (node (node (lf 125905692565637) (lf 954848890023739420) (lf 125905692565637) (lf 125905692565637)) (node (lf 7315480589) (lf 1130514566271811592) (lf 7315480589) (lf 7315480589)) (node (lf 2056403) (lf 7231871349203642138632) (lf 2056403) (lf 2056403)) (node (lf 14227767307) (lf 972881979022753824) (lf 14227767307) (lf 14227767307))))) (node (node (node (node (lf 1106053) (lf 16644104312) (lf 855785095276511268) (lf 1106053)) (node (lf 3288637449) (lf 1035913683316555804) (lf 3288637449) (lf 3288637449)) (node (lf 16040845519) (lf 137998105100300) (lf 16040845519) (lf 16040845519)) (node (lf 17114800375) (lf 999900281473581064) (lf 17114800375) (lf 17114800375))) (node (node (lf 1155085) (lf 954873081494143048) (lf 909820588586516522) (lf 1155085)) (node (lf 8781505959783715651750) (lf 8486403093894271664182) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1117015867454554312) (lf 16845832224) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293453) (lf 6493992581253686394892) (lf 3293453) (lf 3293453))) (node (node (lf 5704425491) (lf 136349911810076) (lf 122052099571782) (lf 5704425491)) (node (lf 35738356211759) (lf 1035937872303833160) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025212121) (lf 138000521019440) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522881) (lf 828753600833699860) (lf 3522881) (lf 3522881))) (node (node (lf 4228112411) (lf 17046683738) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276495052932) (lf 1144040757645852762) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941613) (lf 666607513789169672) (lf 1941613) (lf 1941613)) (node (lf 3482023) (lf 738675003700281370) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 1008892087498440732) (lf 90165322760228) (lf 1089541)) (node (lf 26941055131685) (lf 864785693569187884) (lf 26941055131685) (lf 26941055131685)) (node (lf 51133264076821) (lf 1103489670777962516) (lf 51133264076821) (lf 51133264076821)) (node (lf 25502253148) (lf 972852292208951304) (lf 25502253148) (lf 25502253148))) (node (node (lf 81605370723245044590002182) (lf 123151745466379) (lf 999895880608301104) (lf 81605370723245044590002182)) (node (lf 100067571941522) (lf 8412724203990356328502) (lf 100067571941522) (lf 100067571941522)) (node (lf 1810525) (lf 1103478676735262756) (lf 1810525) (lf 1810525)) (node (lf 3162395) (lf 792710504929165324) (lf 3162395) (lf 3162395))) (node (node (lf 10256632915856606773254) (lf 116560447045686) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1144019871287656622) (lf 1117009263874195540) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1603340847750594628) (lf 16443179088) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3178833) (lf 882786896194338836) (lf 3178833) (lf 3178833))) (node (node (lf 87046201075363972919820304) (lf 6715389547731715719196) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933166964745) (lf 9372063008604333998182) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503516619794991923246) (lf 6124994647185017716744) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3375485) (lf 828755800259641370) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11074117765) (lf 1026915279751708683) (lf 882806693175001126) (lf 11074117765)) (node (lf 97318390243469) (lf 1008900880974135340) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406036) (lf 1130507970141470742) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1720444884563640414) (lf 7453151215494289850380) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1187857) (lf 126453166162010) (lf 111063023042630) (lf 1187857)) (node (lf 135802102669479) (lf 8265096213702441074752) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690034767) (lf 1130496976098770982) (lf 53332690034767) (lf 53332690034767)) (node (lf 3457321) (lf 8191264172823892541452) (lf 3457321) (lf 3457321))) (node (node (lf 87421711769747) (lf 12885770304) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115624304816) (lf 9371981933915436531796) (lf 106115624304816) (lf 106115624304816)) (node (lf 13208400242012121219142) (lf 134703328395332) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391835) (lf 6125057705276382412822) (lf 3391835) (lf 3391835))) (node (node (lf 15235080355) (lf 864776897476165660) (lf 15235080355) (lf 15235080355)) (node (lf 58829979639883) (lf 1130496974085505032) (lf 58829979639883) (lf 58829979639883)) (node (lf 811091) (lf 74772159660040) (lf 811091) (lf 811091)) (node (lf 123154362793995) (lf 101166210138144) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 9740205138888510980100) (lf 1035927978913873974) (lf 972868784883286054) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 1026915280154820652) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348821) (lf 1130500273828397082) (lf 53332287348821) (lf 53332287348821)) (node (lf 3252619) (lf 7453178237092054122508) (lf 3252619) (lf 3252619))) (node (node (lf 1543675923) (lf 1117019160754192486) (lf 104458973921342) (lf 1543675923)) (node (lf 16644513974) (lf 1026926275271098432) (lf 16644513974) (lf 16644513974)) (node (lf 139652943691934) (lf 1130534359494672422) (lf 139652943691934) (lf 139652943691934)) (node (lf 3522869) (lf 747678904554356756) (lf 3522869) (lf 3522869))) (node (node (lf 103914386186381) (lf 126458065109076) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235375299) (lf 1144039658134208598) (lf 15235375299) (lf 15235375299)) (node (lf 16711983305) (lf 138003608223824) (lf 16711983305) (lf 16711983305)) (node (lf 3457381) (lf 101165136658454) (lf 3457381) (lf 3457381))) (node (node (lf 125355399856260) (lf 1026906483659030556) (lf 125355399856260) (lf 125355399856260)) (node (lf 12249124504285802479684) (lf 1130522262853320712) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1728691) (lf 7969741112153366380552) (lf 1728691) (lf 1728691)) (node (lf 1138774) (lf 5369282592) (lf 1138774) (lf 1138774)))))) (node (node (node (node (node (lf 90117) (lf 15033171979) (lf 747687702794911780) (lf 90117)) (node (lf 3691372583) (lf 1008892084881145884) (lf 3691372583) (lf 3691372583)) (node (lf 6376005711) (lf 1130484879725854732) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 828759097586614280) (lf 2023543) (lf 2023543))) (node (node (lf 109960827576454) (lf 105562176667712) (lf 972868784883367974) (lf 109960827576454)) (node (lf 7449600047) (lf 1116987273641803820) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882121) (lf 137999044624410) (lf 66526426882121) (lf 66526426882121)) (node (lf 3514795) (lf 738667307118886924) (lf 3514795) (lf 3514795))) (node (node (lf 10134659219) (lf 136348770959466) (lf 8191327250706466537534) (lf 10134659219)) (node (lf 21072691226) (lf 1144019866924957760) (lf 21072691226) (lf 21072691226)) (node (lf 53332690018385) (lf 1130511270018580522) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359035) (lf 909808493555613716) (lf 3359035) (lf 3359035))) (node (node (lf 990878240020267148) (lf 15033172054) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042054213) (lf 1144050653250650198) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930565173291) (lf 5460866824533992112136) (lf 59930565173291) (lf 59930565173291)) (node (lf 3457383) (lf 7453340372176197894166) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1138823) (lf 819740903416971292) (lf 972878685588357156) (lf 1138823)) (node (lf 58827026571307) (lf 7379517379178834346028) (lf 58827026571307) (lf 58827026571307)) (node (lf 12396644407632502259728) (lf 1130488178797658132) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577781943) (lf 8191210127429340741640) (lf 16577781943) (lf 16577781943))) (node (node (lf 95118293082253) (lf 109960491778120) (lf 8781623050071129653290) (lf 95118293082253)) (node (lf 11215908654132681342992) (lf 8412670160794827784246) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1117015867454554312) (lf 16442327072) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293455) (lf 747674508655378444) (lf 3293455) (lf 3293455))) (node (node (lf 117108525670533) (lf 116559775957036) (lf 117108525670533) (lf 117108525670533)) (node (lf 8523341871) (lf 9150593976835685220424) (lf 8523341871) (lf 8523341871)) (node (lf 15101296856) (lf 1103500667773452336) (lf 15101296856) (lf 15101296856)) (node (lf 3260743) (lf 7969741118750436147220) (lf 3260743) (lf 3260743))) (node (node (lf 10671579287) (lf 139653010145376) (lf 10671579287) (lf 10671579287)) (node (lf 56630687948871) (lf 1026943867457142880) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693613) (lf 7010429355525432049672) (lf 7315693613) (lf 7315693613)) (node (lf 3539315) (lf 84667093221402) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1409392645) (lf 1144000076588236828) (lf 972867685371740196) (lf 1409392645)) (node (lf 26941055082509) (lf 900814489514475564) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544200349672429617172) (lf 1130534358286712852) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2007261) (lf 5534689831825006821388) (lf 2007261) (lf 2007261))) (node (node (lf 1695889) (lf 126453166162006) (lf 972874282441506864) (lf 1695889)) (node (lf 1499191) (lf 9371972910223507357750) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 1130507971080994852) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 909828289194442764) (lf 3490077) (lf 3490077))) (node (node (lf 86871553228934) (lf 126456051843126) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581121) (lf 1117009263874228308) (lf 1581121) (lf 1581121)) (node (lf 15369789637) (lf 138003608961118) (lf 15369789637) (lf 15369789637)) (node (lf 3375445) (lf 999880487445512212) (lf 3375445) (lf 3375445))) (node (node (lf 2885984291) (lf 8264916049926136627228) (lf 2885984291) (lf 2885984291)) (node (lf 12101460473106039095364) (lf 1103464381204840456) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16040911023) (lf 7453160220494521352200) (lf 16040911023) (lf 16040911023)) (node (lf 3506557) (lf 999900282681540634) (lf 3506557) (lf 3506557)))) (node (node (node (lf 7231862348606289805445) (lf 1144008871808172043) (lf 999900283486847014) (lf 7231862348606289805445)) (node (lf 6936768500368374268044) (lf 1008900880974168108) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232775721031) (lf 1130514567211335702) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204310257855) (lf 5682272791614206427148) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2214731785) (lf 139647305891930) (lf 111063023091786) (lf 2214731785)) (node (lf 135801968320663) (lf 1026926274868330560) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364451415) (lf 1130507971215212582) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309867) (lf 6051225691885624573972) (lf 3309867) (lf 3309867))) (node (node (lf 86871821664394) (lf 13422510152) (lf 86871821664394) (lf 86871821664394)) (node (lf 5033730115) (lf 125351037190230) (lf 5033730115) (lf 5033730115)) (node (lf 16577847527) (lf 16442327110) (lf 16577847527) (lf 16577847527)) (node (lf 3277151) (lf 828753600967917590) (lf 3277151) (lf 3277151))) (node (node (lf 303139) (lf 8486403079600620503068) (lf 303139) (lf 303139)) (node (lf 5436432453) (lf 1103486371437723656) (lf 5436432453) (lf 5436432453)) (node (lf 2007251) (lf 828752500516749320) (lf 2007251) (lf 2007251)) (node (lf 11543863340) (lf 909823886718533664) (lf 11543863340) (lf 11543863340))))) (node (node (node (node (lf 286727) (lf 15436144742) (lf 7453250307880231714852) (lf 286727)) (node (lf 819750800901554310) (lf 1144000075715526684) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731147) (lf 1130493675819008012) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 7969786148149640167432) (lf 8121147447) (lf 8121147447))) (node (node (lf 221195) (lf 1026926277217255488) (lf 7453277332776530870314) (lf 221195)) (node (lf 16040468655) (lf 8486367065097252634678) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769417) (lf 1130534358689366042) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 882782497342226444) (lf 3227913) (lf 3227913))) (node (node (lf 10403111059) (lf 116558702215196) (lf 1071964470836248644) (lf 10403111059)) (node (lf 12953559197) (lf 9371900862525073948744) (lf 12953559197) (lf 12953559197)) (node (lf 53332555735073) (lf 1130522265135022122) (lf 53332555735073) (lf 53332555735073)) (node (lf 3506491) (lf 6493992585651732906004) (lf 3506491) (lf 3506491))) (node (node (lf 990895282651824268) (lf 16643981398) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 125908377215173) (lf 1144037459110920282) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076604459) (lf 6051162634893771505672) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457387) (lf 882787995705966614) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1204363) (lf 954848892238331932) (lf 7453340379872779288612) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 819749697295401004) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 1130494775867523092) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161176) (lf 909801896486158344) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 774698310208405636) (lf 116557292945492) (lf 7453340386469849055280) (lf 774698310208405636)) (node (lf 106114751766673) (lf 1026920777310191670) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909840411) (lf 134705073340448) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 7010528436916257636364) (lf 3227925) (lf 3227925))) (node (node (lf 116558232961156) (lf 125355869110316) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691372703) (lf 9150620998433449492552) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181492323) (lf 134702926594110) (lf 7181492323) (lf 7181492323)) (node (lf 3490121) (lf 882806691967041556) (lf 3490121) (lf 3490121))) (node (node (lf 14966579351) (lf 139653278580836) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 9150621011627589025888) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676909) (lf 666607517010395144) (lf 15906676909) (lf 15906676909)) (node (lf 3424633) (lf 6272631660065350516762) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630683653) (lf 900814492534374444) (lf 7453250308979743342630) (lf 4630683653)) (node (lf 97318390292645) (lf 9371846803936382615596) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510330785989) (lf 1130493676490096662) (lf 121510330785989) (lf 121510330785989)) (node (lf 1810621) (lf 6124985642184786214924) (lf 1810621) (lf 1810621))) (node (node (lf 1302663) (lf 136348770959446) (lf 999903583229689918) (lf 1302663)) (node (lf 1396180759832092694) (lf 1116992771199942710) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 6241820701) (lf 1130514568150859812) (lf 6241820701) (lf 6241820701)) (node (lf 3277089) (lf 882782497476739084) (lf 3277089) (lf 3277089))) (node (node (lf 1269787) (lf 109964048269376) (lf 1269787) (lf 1269787)) (node (lf 175926222913568) (lf 1008922871877861460) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369543845) (lf 138001460543550) (lf 15369543845) (lf 15369543845)) (node (lf 3490133) (lf 8191327227616722354196) (lf 3490133) (lf 3490133))) (node (node (lf 6644129827) (lf 7822239228152575868956) (lf 6644129827) (lf 6644129827)) (node (lf 14564270217) (lf 134699301470216) (lf 14564270217) (lf 14564270217)) (node (lf 1144045712428351662) (lf 693629111553441800) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3408255) (lf 84667764621338) (lf 3408255) (lf 3408255)))) (node (node (node (lf 319495) (lf 954863185889493046) (lf 8191210143922015158310) (lf 319495)) (node (lf 8707709974640019669132) (lf 1116987273641672748) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 47834326425623) (lf 1130525562327777302) (lf 47834326425623) (lf 47834326425623)) (node (lf 1148555360443547838) (lf 6125012663782550487052) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 5436088337) (lf 123154362876000) (lf 118759604551760) (lf 5436088337)) (node (lf 9076626847213796245654) (lf 1026926274868363328) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202833862863) (lf 137999849930790) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211569) (lf 7010456383720266088468) (lf 3211569) (lf 3211569))) (node (node (lf 51129505521691) (lf 13422641224) (lf 51129505521691) (lf 51129505521691)) (node (lf 6644359235) (lf 139646433181782) (lf 6644359235) (lf 6644359235)) (node (lf 16711999717) (lf 134706147213382) (lf 16711999717) (lf 16711999717)) (node (lf 3408225) (lf 8191102048734865047574) (lf 3408225) (lf 3408225))) (node (node (lf 827429) (lf 954848888681562140) (lf 827429) (lf 827429)) (node (lf 7315480645) (lf 134699301781512) (lf 7315480645) (lf 7315480645)) (node (lf 2023635) (lf 7969732104954111623176) (lf 2023635) (lf 2023635)) (node (lf 12885426187) (lf 12348686368) (lf 12885426187) (lf 12885426187))))) (node (node (node (node (lf 286739) (lf 1106026) (lf 7453277329477995986980) (lf 286739)) (node (lf 3288653861) (lf 9371954881531346681884) (lf 3288653861) (lf 3288653861)) (node (lf 100949364644900102929465414) (lf 138001058463756) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986798679) (lf 909828288926007304) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269899) (lf 1116998269764829248) (lf 972878685991010346) (lf 1269899)) (node (lf 12819226791) (lf 900819986804178998) (lf 12819226791) (lf 12819226791)) (node (lf 136904298930389) (lf 138000118136864) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195149) (lf 972854491231813644) (lf 3195149) (lf 3195149))) (node (node (lf 14161240211) (lf 125354795368476) (lf 111056043720774) (lf 14161240211)) (node (lf 4362592311) (lf 1117002666804428872) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600452128) (lf 138001058758704) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3408193) (lf 738671708118220820) (lf 3408193) (lf 3408193))) (node (node (lf 4228128799) (lf 15435874394) (lf 4228128799) (lf 4228128799)) (node (lf 954873085387358340) (lf 1144039658134208602) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13355938164705535279146) (lf 7453115184498247565320) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3285391) (lf 8781559988681230073878) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 85767946993675) (lf 882795692287361060) (lf 1597587)) (node (lf 94569476931722) (lf 8265006130714777223212) (lf 94569476931722) (lf 94569476931722)) (node (lf 116562394103954) (lf 138001058529300) (lf 116562394103954) (lf 116562394103954)) (node (lf 1121531563521802424) (lf 909801896888844296) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 385055) (lf 1144030862041055243) (lf 909823886718713904) (lf 385055)) (node (lf 864788446912544912) (lf 1035927976699183158) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765570287955624935450) (lf 1130494776941264932) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3227927) (lf 8191120057635816423436) (lf 3227927) (lf 3227927))) (node (node (lf 47830836371475) (lf 139649520484396) (lf 47830836371475) (lf 47830836371475)) (node (lf 140200551833775) (lf 1008922871206690900) (lf 140200551833775) (lf 140200551833775)) (node (lf 15504007331) (lf 16845832262) (lf 15504007331) (lf 15504007331)) (node (lf 3457357) (lf 855765298430066708) (lf 3457357) (lf 3457357))) (node (node (lf 53330676293649) (lf 16643981418) (lf 53330676293649) (lf 53330676293649)) (node (lf 40136939708425) (lf 9371981942711529554020) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324271) (lf 5682272789415183171592) (lf 69826438324271) (lf 69826438324271)) (node (lf 3539321) (lf 828753601236353050) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074084997) (lf 1008900883591462956) (lf 7453277330577507614758) (lf 11074084997)) (node (lf 95119232770189) (lf 954857686116761644) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307415701) (lf 1130500273559961622) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826975227967) (lf 7010429357724455305228) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1695903) (lf 123154631229530) (lf 107764488208452) (lf 1695903)) (node (lf 105015777091735) (lf 8265042170506912530496) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803997) (lf 1103503965503078436) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 972854491232124940) (lf 3260711) (lf 3260711))) (node (node (lf 6107160603) (lf 123158187999296) (lf 6107160603) (lf 6107160603)) (node (lf 106115557171377) (lf 9150611997831264501844) (lf 106115557171377) (lf 106115557171377)) (node (lf 56631493189671) (lf 1130525565012131902) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490135) (lf 7453178242589612261398) (lf 3490135) (lf 3490135))) (node (node (lf 15235063971) (lf 7379562406379015110684) (lf 15235063971) (lf 15235063971)) (node (lf 6107521091) (lf 1103473177297993736) (lf 6107521091) (lf 6107521091)) (node (lf 15973843120) (lf 101164196823048) (lf 15973843120) (lf 15973843120)) (node (lf 3539327) (lf 90164651393056) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1368199) (lf 100064886997046) (lf 7969876236634862157862) (lf 1368199)) (node (lf 3288719399) (lf 9150593961442522431532) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151174) (lf 1130493676758532122) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195139) (lf 7010456379322219577356) (lf 3195139) (lf 3195139))) (node (node (lf 11879456905) (lf 1117018060974129252) (lf 882809985267433534) (lf 11879456905)) (node (lf 12886417590) (lf 8412724209487914467392) (lf 12886417590) (lf 12886417590)) (node (lf 139653010940062) (lf 1103500667102363686) (lf 139653010940062) (lf 139653010940062)) (node (lf 3424565) (lf 693635711844433940) (lf 3424565) (lf 3424565))) (node (node (lf 10478164982626875817996) (lf 14227816532) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14161584323) (lf 1035953265466703958) (lf 14161584323) (lf 14161584323)) (node (lf 16711999689) (lf 1130534361910591562) (lf 16711999689) (lf 16711999689)) (node (lf 3375461) (lf 7453277321781414592534) (lf 3375461) (lf 3375461))) (node (node (lf 94569074278532) (lf 9371900838335818137628) (lf 94569074278532) (lf 94569074278532)) (node (lf 6241787973) (lf 134699301863432) (lf 6241787973) (lf 6241787973)) (node (lf 2056371) (lf 747672309632122888) (lf 2056371) (lf 2056371)) (node (lf 14228217940) (lf 107756837699616) (lf 14228217940) (lf 14228217940))))) (node (node (node (node (lf 1138821) (lf 17046757502) (lf 882806693040783396) (lf 1138821)) (node (lf 162730942447652) (lf 9371981903129110954012) (lf 162730942447652) (lf 162730942447652)) (node (lf 130856783569098) (lf 1130514566540247052) (lf 130856783569098) (lf 130856783569098)) (node (lf 16712130791) (lf 855758700689211400) (lf 16712130791) (lf 16712130791))) (node (node (lf 24740957921293) (lf 109960223178824) (lf 7969903260431649685546) (lf 24740957921293)) (node (lf 1450033) (lf 9150485880549023481910) (lf 1450033) (lf 1450033)) (node (lf 123159866671304) (lf 138001460477984) (lf 123159866671304) (lf 123159866671304)) (node (lf 3162383) (lf 828752500785184780) (lf 3162383) (lf 3162383))) (node (node (lf 5704491029) (lf 139648446742556) (lf 999917870841004102) (lf 5704491029)) (node (lf 69823350956087) (lf 109958277054536) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709958095064) (lf 1103492971191943216) (lf 123709958095064) (lf 123709958095064)) (node (lf 3547567) (lf 7231871355800711905300) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 125359358771296) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276696404100) (lf 136347495776346) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7315742821) (lf 6051198663690790535176) (lf 7315742821) (lf 7315742821)) (node (lf 3359091) (lf 747682203089240090) (lf 3359091) (lf 3359091)))) (node (node (node (lf 872488965) (lf 1008892084880637963) (lf 972867685371658276) (lf 872488965)) (node (lf 26941055131661) (lf 9150449846254446313516) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972254741) (lf 1130514567077117972) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056429) (lf 999873890375827464) (lf 2056429) (lf 2056429))) (node (node (lf 1187979) (lf 125353386082390) (lf 909823887121399856) (lf 1187979)) (node (lf 2523172) (lf 8486511180285328752694) (lf 2523172) (lf 2523172)) (node (lf 6510321755) (lf 1130500274499485732) (lf 6510321755) (lf 6510321755)) (node (lf 3195163) (lf 7453277316283856453644) (lf 3195163) (lf 3195163))) (node (node (lf 10256777031044682629126) (lf 12214517814) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1144019871287656606) (lf 1144030862041071700) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1603340847750594596) (lf 16845832272) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3244369) (lf 7969876226739257507860) (lf 3244369) (lf 3244369))) (node (node (lf 10625756967207516225552) (lf 7379472334386467536924) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933703852101) (lf 1144050653250650218) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503584176538449985582) (lf 6493929528659879837704) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3391869) (lf 7453250302382673575962) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221601413) (lf 94567328989228) (lf 101166210400294) (lf 13221601413)) (node (lf 103915728511117) (lf 1026915279752052780) (lf 103915728511117) (lf 103915728511117)) (node (lf 9002984002601856041108) (lf 1103489670912180246) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1720444884563640382) (lf 666609716033650700) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1140957193) (lf 9329000538) (lf 12348686406) (lf 1140957193)) (node (lf 105015642841239) (lf 954868681233039424) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701915) (lf 1103478676869480486) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 8781559983183671934988) (lf 3162411) (lf 3162411))) (node (node (lf 711654513434574986) (lf 136352327729216) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115624272048) (lf 1117009263874359380) (lf 106115624272048) (lf 106115624272048)) (node (lf 13208400242012121219110) (lf 1103500669115629636) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3440987) (lf 6493992586751244533782) (lf 3440987) (lf 3440987))) (node (node (lf 12013887651) (lf 7822320292945868685340) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 1103478674856214536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 203417570787410) (lf 972852292208558088) (lf 203417570787410) (lf 203417570787410)) (node (lf 10470088732) (lf 91264163037216) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 79174032212100) (lf 100064618692662) (lf 999890383050162214) (lf 79174032212100)) (node (lf 4228243499) (lf 9371972904725949218860) (lf 4228243499) (lf 4228243499)) (node (lf 48934106603593) (lf 134702523695130) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260675) (lf 693631313797922828) (lf 3260675) (lf 3260675))) (node (node (lf 1812111379) (lf 1144040758250029158) (lf 972881979022819390) (lf 1812111379)) (node (lf 136352328261814) (lf 9371972915721065496640) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 1130500274902138922) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 101165002129428) (lf 3359031) (lf 3359031))) (node (node (lf 121506572230797) (lf 14227947604) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 126450951569494) (lf 1613893) (lf 1613893)) (node (lf 2040009) (lf 138004682096720) (lf 2040009) (lf 2040009)) (node (lf 3506533) (lf 909828289865531414) (lf 3506533) (lf 3506533))) (node (node (lf 1026915284114751620) (lf 1035913683047989276) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124504285802430476) (lf 1103503963624030216) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 9224480056518695862450) (lf 8191102041038283653128) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1106010) (lf 118753161953312) (lf 1106010) (lf 1106010)))))) (node (node (node (node (node (lf 155653) (lf 15033524320) (lf 7453232293481722200100) (lf 155653)) (node (lf 6912663591) (lf 1035913683048022044) (lf 6912663591) (lf 6912663591)) (node (lf 7449747535) (lf 1130485979237498892) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 792708305905909768) (lf 8523817079) (lf 8523817079))) (node (node (lf 109960827576452) (lf 105558888153099) (lf 8191327237512327004198) (lf 109960827576452)) (node (lf 11879702699) (lf 1144008871808679980) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332425) (lf 1130514567479771162) (lf 53332287332425) (lf 53332287332425)) (node (lf 3547567) (lf 747674506507845644) (lf 3547567) (lf 3547567))) (node (node (lf 10403094675) (lf 94568469331996) (lf 8781623061066245931070) (lf 10403094675)) (node (lf 172627486654490) (lf 9372062987713613070400) (lf 172627486654490) (lf 172627486654490)) (node (lf 53332690018337) (lf 138000118366250) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391803) (lf 81369229426708) (lf 3391803) (lf 3391803))) (node (node (lf 990895282651873428) (lf 15301640278) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 6778691653) (lf 1026943867054456922) (lf 6778691653) (lf 6778691653)) (node (lf 59930564976683) (lf 5534653800828964536328) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359083) (lf 7969849206241004863510) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1204359) (lf 864776894657298443) (lf 999900283352629284) (lf 1204359)) (node (lf 3020251171) (lf 819749695953223724) (lf 3020251171) (lf 3020251171)) (node (lf 1728595) (lf 134700106776596) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 882780298453483528) (lf 2039929) (lf 2039929))) (node (node (lf 95118293049477) (lf 1117002667811340360) (lf 101166881488944) (lf 95118293049477)) (node (lf 106114751783085) (lf 8486457137089800208438) (lf 106114751783085) (lf 106114751783085)) (node (lf 52233044189259) (lf 16844980256) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326223) (lf 7453232280287582666764) (lf 3326223) (lf 3326223))) (node (node (lf 85771907383428) (lf 11543429164) (lf 85771907383428) (lf 85771907383428)) (node (lf 8523341855) (lf 9371954905720602493000) (lf 8523341855) (lf 8523341855)) (node (lf 1859683) (lf 1103503966308384816) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 7453250299084138692628) (lf 3293511) (lf 3293511))) (node (node (lf 12819095707) (lf 126459138850916) (lf 12819095707) (lf 12819095707)) (node (lf 98530627489893313900199942) (lf 9150612004428334268512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892973) (lf 7231790284410349322248) (lf 892973) (lf 892973)) (node (lf 3252619) (lf 909811792090497050) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 819749699241558060) (lf 999889283538616356) (lf 2483134469)) (node (lf 11068532859376786292772) (lf 8265042159511796252716) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121510599237843) (lf 1130488178931875862) (lf 121510599237843) (lf 121510599237843)) (node (lf 2007229) (lf 5682263784414951669772) (lf 2007229) (lf 2007229))) (node (node (lf 1302667) (lf 9329000534) (lf 8191327243009885143088) (lf 1302667)) (node (lf 34638307581975) (lf 1035927976967716918) (lf 34638307581975) (lf 34638307581975)) (node (lf 794717) (lf 1103489671851704356) (lf 794717) (lf 794717)) (node (lf 3178785) (lf 101164465651724) (lf 3178785) (lf 3178785))) (node (node (lf 100065692762246) (lf 12214681654) (lf 100065692762246) (lf 100065692762246)) (node (lf 35738356162593) (lf 1144030862041104468) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789605) (lf 134706147819630) (lf 15369789605) (lf 15369789605)) (node (lf 3391829) (lf 909808493958610964) (lf 3391829) (lf 3391829))) (node (node (lf 6644080675) (lf 8412490002516081475612) (lf 6644080675) (lf 6644080675)) (node (lf 14564270277) (lf 1130485978969063432) (lf 14564270277) (lf 14564270277)) (node (lf 17114718415) (lf 675614716265152520) (lf 17114718415) (lf 17114718415)) (node (lf 3539325) (lf 7453340374375221149722) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1105927) (lf 1144008872681259052) (lf 1071957877524906022) (lf 1105927)) (node (lf 8707709976289488486564) (lf 1026915279752085548) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232775720983) (lf 134700241387542) (lf 52232775720983) (lf 52232775720983)) (node (lf 140203773386943) (lf 6272568601973985820684) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3288473609) (lf 1026943869403299936) (lf 972888582535184458) (lf 3288473609)) (node (lf 7010591510958326464662) (lf 105560230510656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 105784551419033653416149022) (lf 1103489671985922086) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326251) (lf 6125012668180596998164) (lf 3326251) (lf 3326251))) (node (node (lf 1286173) (lf 123158724870216) (lf 1286173) (lf 1286173)) (node (lf 5570601027) (lf 126450683035734) (lf 5570601027) (lf 5570601027)) (node (lf 16040911015) (lf 16844980294) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 747680006213517334) (lf 3318163) (lf 3318163))) (node (node (lf 6778298403) (lf 900805694495195164) (lf 6778298403) (lf 6778298403)) (node (lf 6241787979) (lf 1130507969201946632) (lf 6241787979) (lf 6241787979)) (node (lf 2007219) (lf 738665110377365512) (lf 2007219) (lf 2007219)) (node (lf 12214919222) (lf 107764488110112) (lf 12214919222) (lf 12214919222))))) (node (node (node (node (lf 155659) (lf 15435874315) (lf 7969759141945038684196) (lf 155659)) (node (lf 1035923583015338118) (lf 8412724189696705167388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 1130494775330652172) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 855785093397463048) (lf 8523800679) (lf 8523800679))) (node (node (lf 352267) (lf 1026926274868150283) (lf 7969786166841337839658) (lf 352267)) (node (lf 11745452199) (lf 864791191127326774) (lf 11745452199) (lf 11745452199)) (node (lf 12691792317210438565960) (lf 134701180551200) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260681) (lf 76970511826956) (lf 3260681) (lf 3260681))) (node (node (lf 12013723795) (lf 10469687324) (lf 7969903274725300846660) (lf 12013723795)) (node (lf 12684992669) (lf 109957203279944) (lf 12684992669) (lf 12684992669)) (node (lf 53332287299617) (lf 1130525563669954602) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522875) (lf 828752501322055700) (lf 3522875) (lf 3522875))) (node (node (lf 1302559) (lf 17046683734) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 1035953265466703962) (lf 117111478853765) (lf 117111478853765)) (node (lf 58830516477995) (lf 6272523563778688778248) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539307) (lf 82468741365782) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1335435) (lf 85770967367708) (lf 7969849213937586257956) (lf 1335435)) (node (lf 783720904639398026) (lf 9371765739143089799212) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839151123) (lf 1130496974890811412) (lf 5839151123) (lf 5839151123)) (node (lf 25233924184) (lf 74772159971336) (lf 25233924184) (lf 25233924184))) (node (node (lf 774704907479523466) (lf 116554273030155) (lf 882802288686039088) (lf 774704907479523466)) (node (lf 12953460909) (lf 1035927976699150390) (lf 12953460909) (lf 12953460909)) (node (lf 50033349713947) (lf 138003608223776) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277077) (lf 765688907164893196) (lf 3277077) (lf 3277077))) (node (node (lf 954848892909928580) (lf 126455380754476) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200686117047) (lf 1117002666804592712) (lf 140200686117047) (lf 140200686117047)) (node (lf 15504023779) (lf 138001461477438) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 101165002440724) (lf 3195211) (lf 3195211))) (node (node (lf 14966841503) (lf 15435907174) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 9371981940512506298464) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 7969660047360073564168) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 6493992588950267789338) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 954857684640038923) (lf 7969759143044550311974) (lf 4630814725)) (node (lf 103915728511147) (lf 954857684774584364) (lf 103915728511147) (lf 103915728511147)) (node (lf 117112149942421) (lf 1103473178237517846) (lf 117112149942421) (lf 117112149942421)) (node (lf 1126034063100707004) (lf 6272559594774731063308) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1433735) (lf 139647037456470) (lf 1071961177267748926) (lf 1433735)) (node (lf 1396180759362191382) (lf 1144014369366818870) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 761885) (lf 134701180911652) (lf 761885) (lf 761885)) (node (lf 3293473) (lf 7453367388276404027404) (lf 3293473) (lf 3293473))) (node (node (lf 1946378259) (lf 116561118134336) (lf 1946378259) (lf 1946378259)) (node (lf 106115691421881) (lf 9150593983432754987092) (lf 106115691421881) (lf 106115691421881)) (node (lf 9003074083391570215076) (lf 1130514569895690302) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539285) (lf 6051225692985136201750) (lf 3539285) (lf 3539285))) (node (node (lf 11208532131) (lf 8264961085922410414108) (lf 11208532131) (lf 11208532131)) (node (lf 118760746287240) (lf 137997836353544) (lf 118760746287240) (lf 118760746287240)) (node (lf 1958125) (lf 828747002958528520) (lf 1958125) (lf 1958125)) (node (lf 3441023) (lf 909811792493494298) (lf 3441023) (lf 3441023)))) (node (node (node (lf 581639) (lf 100064618528822) (lf 882796791127900198) (lf 581639)) (node (lf 8707709976289488437388) (lf 1144008871808548908) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 65427317907527) (lf 1103512760656707606) (lf 65427317907527) (lf 65427317907527)) (node (lf 1148555359906676926) (lf 6272586616372495335436) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 5436219409) (lf 1117015861950873696) (lf 999917876880851032) (lf 5436219409)) (node (lf 9076653869361651826838) (lf 105560230543424) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862815) (lf 1103492970520854566) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309873) (lf 7231817312605183361044) (lf 3309873) (lf 3309873))) (node (node (lf 15944730714125) (lf 136352864600136) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570650179) (lf 1026943867054456918) (lf 5570650179) (lf 5570650179)) (node (lf 15504023753) (lf 138004682096710) (lf 15504023753) (lf 15504023753)) (node (lf 3440993) (lf 828755799991205910) (lf 3440993) (lf 3440993))) (node (node (lf 6778363941) (lf 954848888949997596) (lf 6778363941) (lf 6778363941)) (node (lf 5033730061) (lf 137997836664840) (lf 5033730061) (lf 5033730061)) (node (lf 2023603) (lf 8191093033839028895752) (lf 2023603) (lf 2023603)) (node (lf 13422878792) (lf 118759604551712) (lf 13422878792) (lf 13422878792))))) (node (node (node (node (lf 548883) (lf 868363) (lf 792723699739787300) (lf 548883)) (node (lf 2617548809) (lf 1026906484061798428) (lf 2617548809) (lf 2617548809)) (node (lf 14966972619) (lf 1130507969470382092) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 101164197216264) (lf 7986798647) (lf 7986798647))) (node (node (lf 1400971) (lf 1144019867529101376) (lf 7453340383171314171946) (lf 1400971)) (node (lf 16040452263) (lf 900819987072614454) (lf 16040452263) (lf 16040452263)) (node (lf 136903762026697) (lf 138000520839200) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244301) (lf 6125057699778824273932) (lf 3244301) (lf 3244301))) (node (node (lf 7748434236364146507923) (lf 126454307012636) (lf 1071967769371164742) (lf 7748434236364146507923)) (node (lf 4362592303) (lf 1144024264971305032) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738332016672) (lf 1130507971886301232) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3440961) (lf 7969732111551181389844) (lf 3440961) (lf 3440961))) (node (node (lf 6375612447) (lf 868442) (lf 6375612447) (lf 6375612447)) (node (lf 1026930679425286276) (lf 126450951569498) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13355929156955920744490) (lf 5534689829625983565832) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3309935) (lf 972859988790345750) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597603) (lf 85771235835932) (lf 7969876235535350530084) (lf 1597603)) (node (lf 95668988559498) (lf 8412580083304722071596) (lf 95668988559498) (lf 95668988559498)) (node (lf 1744981) (lf 1103486372243030036) (lf 1744981) (lf 1744981)) (node (lf 2089211) (lf 8191264170624869285896) (lf 2089211) (lf 2089211))) (node (node (lf 647199) (lf 9060434006) (lf 96762392526896) (lf 647199)) (node (lf 12282388643) (lf 1116992771199811638) (lf 12282388643) (lf 12282388643)) (node (lf 12765561280206010400794) (lf 1103475378200330276) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3277079) (lf 8781415867995595816972) (lf 3277079) (lf 3277079))) (node (node (lf 47832446984211) (lf 105565330604086) (lf 47832446984211) (lf 47832446984211)) (node (lf 140200551833759) (lf 1035944469373567060) (lf 140200551833759) (lf 140200551833759)) (node (lf 1035953273856082082) (lf 134703731900490) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490125) (lf 882786895523250196) (lf 3490125) (lf 3490125))) (node (node (lf 10625612834976808796176) (lf 17046683754) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933703852103) (lf 1144039658134257764) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438291535) (lf 675614713043927048) (lf 69826438291535) (lf 69826438291535)) (node (lf 3187075) (lf 7453232287984164061210) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 1008900880973791243) (lf 7969786164642314584102) (lf 13221568645)) (node (lf 130303739125901) (lf 9150539918246993887276) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510330671253) (lf 134702523662358) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975096895) (lf 7231790286609372577804) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1695919) (lf 125351037190155) (lf 972885284000301124) (lf 1695919)) (node (lf 135802505339063) (lf 900825485704495168) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826911) (lf 1130525563267301412) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 909804095912099852) (lf 3309863) (lf 3309863))) (node (node (lf 6107127827) (lf 125357211287616) (lf 6107127827) (lf 6107127827)) (node (lf 869299194305118384) (lf 1035944469642133588) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61029808136231) (lf 1130534361105285182) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277145) (lf 82468069965846) (lf 3277145) (lf 3277145))) (node (node (lf 11476983971) (lf 7822284264148849655836) (lf 11476983971) (lf 11476983971)) (node (lf 7181262915) (lf 1130494775062216712) (lf 7181262915) (lf 7181262915)) (node (lf 974947) (lf 74771488571400) (lf 974947) (lf 974947)) (node (lf 1105931) (lf 909817289648668704) (lf 1105931) (lf 1105931)))) (node (node (node (lf 1122313) (lf 1008906381418037302) (lf 909818389160575014) (lf 1122313)) (node (lf 4228259887) (lf 9371954890327439704108) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151126) (lf 1130494776270176282) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3219847) (lf 7231817308207136849932) (lf 3219847) (lf 3219847))) (node (node (lf 96766755176584) (lf 1117018059967332363) (lf 7453367415764194721854) (lf 96766755176584)) (node (lf 136352328261814) (lf 1008911876761583680) (lf 136352328261814) (lf 136352328261814)) (node (lf 1144037465621381278) (lf 1103503965637296166) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3473717) (lf 7969687075554907602964) (lf 3473717) (lf 3473717))) (node (node (lf 10478164980977407000588) (lf 123159530176596) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15235326147) (lf 125351439925334) (lf 15235326147) (lf 15235326147)) (node (lf 2040037) (lf 134704670638160) (lf 2040037) (lf 2040037)) (node (lf 3391845) (lf 792716003158392854) (lf 3391845) (lf 3391845))) (node (node (lf 125355869642914) (lf 85767947468828) (lf 125355869642914) (lf 125355869642914)) (node (lf 7315529797) (lf 137997836746760) (lf 7315529797) (lf 7315529797)) (node (lf 1859795) (lf 7453232278088559411208) (lf 1859795) (lf 1859795)) (node (lf 1106006) (lf 909834881834975264) (lf 1106006) (lf 1106006))))) (node (node (node (node (lf 1204357) (lf 17046683659) (lf 101166076182564) (lf 1204357)) (node (lf 162730942447624) (lf 1116978477548781596) (lf 162730942447624) (lf 162730942447624)) (node (lf 5436465225) (lf 137998105182220) (lf 5436465225) (lf 5436465225)) (node (lf 16712130743) (lf 7453340364479616499720) (lf 16712130743) (lf 16712130743))) (node (node (lf 3020005381) (lf 1008916276754251848) (lf 8191264189316566958122) (lf 3020005381)) (node (lf 4362477615) (lf 9371846809433940754486) (lf 4362477615) (lf 4362477615)) (node (lf 136354476007636) (lf 16844898336) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211535) (lf 7453223273088327909388) (lf 3211535) (lf 3211535))) (node (node (lf 5704425477) (lf 100067101294636) (lf 1071975465952673862) (lf 5704425477)) (node (lf 4228309039) (lf 1117002666804461640) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095064) (lf 1130514568956166192) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162439) (lf 747678906701889556) (lf 3162439) (lf 3162439))) (node (node (lf 4228112407) (lf 126458870415456) (lf 4228112407) (lf 4228112407)) (node (lf 43435608825923) (lf 139646433312858) (lf 43435608825923) (lf 43435608825923)) (node (lf 893035) (lf 6124985639985762959368) (lf 893035) (lf 893035)) (node (lf 3391859) (lf 101165404782618) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1409359877) (lf 85771235967004) (lf 999889283538534436) (lf 1409359877)) (node (lf 24741897609229) (lf 9371810775139363586092) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544200349672429731908) (lf 134700107169812) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2056413) (lf 8191327221019652587528) (lf 2056413) (lf 2056413))) (node (node (lf 1187975) (lf 125351037157387) (lf 7969903263730184568880) (lf 1187975)) (node (lf 2523156) (lf 9150593966940080570422) (lf 2523156) (lf 2523156)) (node (lf 6241869909) (lf 134702523777060) (lf 6241869909) (lf 6241869909)) (node (lf 3244315) (lf 7969786150348663422988) (lf 3244315) (lf 3244315))) (node (node (lf 10256777044239291965446) (lf 12214550582) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1144019871287591070) (lf 1008922871206723668) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1603336999258325028) (lf 134704671424600) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260753) (lf 8191237155624174780436) (lf 3260753) (lf 3260753))) (node (node (lf 10625756967207516209168) (lf 7822194192156302082076) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 44535120437257) (lf 1130480481410842632) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503584176538181550126) (lf 828744803935240200) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3416479) (lf 7453277323980437848090) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074183301) (lf 1116987274648551468) (lf 909828290939273254) (lf 11074183301)) (node (lf 130304007577741) (lf 94565114232876) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002017000365523092) (lf 1130511268676403222) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884563509310) (lf 7969660049559096819724) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214731789) (lf 136347495645195) (lf 118759604551750) (lf 2214731789)) (node (lf 100617327796375) (lf 9150539929242110165056) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701911) (lf 1130500274633703462) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195179) (lf 5682272796012252938260) (lf 3195179) (lf 3195179))) (node (node (lf 711654513434574986) (lf 139650862661696) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115490054320) (lf 1144030862041235540) (lf 106115490054320) (lf 106115490054320)) (node (lf 13208400238163494748198) (lf 1103512763743715396) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3473755) (lf 738672807629848598) (lf 3473755) (lf 3473755))) (node (node (lf 15235113123) (lf 900805693153017884) (lf 15235113123) (lf 15235113123)) (node (lf 13826089098) (lf 1130500272620437512) (lf 13826089098) (lf 13826089098)) (node (lf 2023669) (lf 999873890375434248) (lf 2023669) (lf 2023669)) (node (lf 10469212171) (lf 909818389160312864) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 900799099506311300) (lf 100064887128118) (lf 909818389563260966) (lf 900799099506311300)) (node (lf 7449468971) (lf 1035922479409578028) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882133) (lf 138001058578458) (lf 66526426882133) (lf 66526426882133)) (node (lf 3318163) (lf 7969687071156861091852) (lf 3318163) (lf 3318163))) (node (node (lf 5570207763) (lf 1144040757645852683) (lf 999903577189695550) (lf 5570207763)) (node (lf 16644571321) (lf 1035933474525855808) (lf 16644571321) (lf 16644571321)) (node (lf 53332690051161) (lf 134702523826218) (lf 53332690051161) (lf 53332690051161)) (node (lf 3408183) (lf 855765297221861396) (lf 3408183) (lf 3408183))) (node (node (lf 103914386137229) (lf 136353669906516) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734143692867) (lf 1117019159478976598) (lf 46734143692867) (lf 46734143692867)) (node (lf 136354878750920) (lf 1103503968992739416) (lf 136354878750920) (lf 136354878750920)) (node (lf 3539301) (lf 972878684648833046) (lf 3539301) (lf 3539301))) (node (node (lf 125355869642884) (lf 85769021210652) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695823) (lf 1130525561388253192) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 6494019600652427411464) (lf 2040053) (lf 2040053)) (node (lf 737291) (lf 111056043720736) (lf 737291) (lf 737291)))))) (node (node (node (node (node (lf 286725) (lf 15301927012) (lf 7969741127546529169444) (lf 286725)) (node (lf 88859811120685952352403462) (lf 85769021243420) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 1130488178260787212) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 7453277314084833198088) (lf 8121147495) (lf 8121147495))) (node (node (lf 1138699) (lf 105559156588555) (lf 828759099868315690) (lf 1138699)) (node (lf 11879702695) (lf 9372062976718496792620) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769429) (lf 137999044706330) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 101164465258508) (lf 3383707) (lf 3383707))) (node (node (lf 12013707411) (lf 100066027552796) (lf 107757508804676) (lf 12013707411)) (node (lf 21072527386) (lf 8265096218100487585864) (lf 21072527386) (lf 21072527386)) (node (lf 53332689952801) (lf 1130514568553513002) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440955) (lf 972858889278324756) (lf 3440955) (lf 3440955))) (node (node (lf 990895282651873420) (lf 15435874390) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 117111478853827) (lf 123152416637018) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076801099) (lf 5682227753418909384712) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391851) (lf 8191210135125922136086) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335431) (lf 900805696709787676) (lf 1071957877390688292) (lf 1335431)) (node (lf 7181017131) (lf 8264961094718503436332) (lf 7181017131) (lf 7181017131)) (node (lf 5839167571) (lf 137998641659924) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161176) (lf 882780299124572168) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 6346382602072256233604) (lf 1117002668079775816) (lf 909828291610361904) (lf 6346382602072256233604)) (node (lf 11879702701) (lf 9150539923744552026166) (lf 11879702701) (lf 11879702701)) (node (lf 51133398212635) (lf 134704670638112) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178773) (lf 747674509326467084) (lf 3178773) (lf 3178773))) (node (node (lf 954848892909928580) (lf 11543461932) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 96114251527134608588390430) (lf 1026930673317609544) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6913040483) (lf 1130525564072607792) (lf 6913040483) (lf 6913040483)) (node (lf 3342663) (lf 7453277320681902964756) (lf 3342663) (lf 3342663))) (node (node (lf 14966579355) (lf 15301689444) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 9371972933313251541088) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941733) (lf 666607516339306504) (lf 1941733) (lf 1941733)) (node (lf 3375481) (lf 84667764310042) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630618117) (lf 819749699509993516) (lf 8191327236412815376420) (lf 4630618117)) (node (lf 11068532857727317475340) (lf 900814490588217388) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311307530437) (lf 137998775877654) (lf 119311307530437) (lf 119311307530437)) (node (lf 1941725) (lf 666609712812425228) (lf 1941725) (lf 1941725))) (node (node (lf 1433739) (lf 136348502523990) (lf 104465953243198) (lf 1433739)) (node (lf 65424633159703) (lf 9150620988537844842550) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321693) (lf 134701180829732) (lf 6510321693) (lf 6510321693)) (node (lf 3211553) (lf 972878683977744396) (lf 3211553) (lf 3211553))) (node (node (lf 100066162565254) (lf 136351656640566) (lf 100066162565254) (lf 100066162565254)) (node (lf 175926223028272) (lf 8412724220483030745172) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906676933) (lf 138004682702958) (lf 15906676933) (lf 15906676933)) (node (lf 3424597) (lf 972858889278717972) (lf 3424597) (lf 3424597))) (node (node (lf 2886000675) (lf 774704904928591900) (lf 2886000675) (lf 2886000675)) (node (lf 119310502109321) (lf 1103466580228128776) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114718383) (lf 7969669054559328321544) (lf 17114718383) (lf 17114718383)) (node (lf 3359103) (lf 7453367395972985421850) (lf 3359103) (lf 3359103)))) (node (node (node (lf 73735) (lf 864791193073483830) (lf 7453340380972290916390) (lf 73735)) (node (lf 8707655931444491223180) (lf 1035922479141044268) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48934106488855) (lf 137998776270870) (lf 48934106488855) (lf 48934106488855)) (node (lf 1148555360443678942) (lf 7453160222693544607756) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 5435957257) (lf 1026943867054456843) (lf 999910180299456586) (lf 5435957257)) (node (lf 9076653869361651925158) (lf 1116998268757917760) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105785658228184424664121374) (lf 1130511269750145062) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457325) (lf 6493947549655459119124) (lf 3457325) (lf 3457325))) (node (node (lf 18143888236565) (lf 125357748158536) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 7114276950) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846502) (lf 134704670638150) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342687) (lf 7453232285785140805654) (lf 3342687) (lf 3342687))) (node (node (lf 368677) (lf 9150485866255372320796) (lf 368677) (lf 368677)) (node (lf 7315529803) (lf 1103489669972656136) (lf 7315529803) (lf 7315529803)) (node (lf 2056439) (lf 7453223270889304653832) (lf 2056439) (lf 2056439)) (node (lf 12214951990) (lf 12348604448) (lf 12214951990) (lf 12214951990))))) (node (node (node (node (lf 286731) (lf 15436177510) (lf 828759099465662500) (lf 286731)) (node (lf 1035927981061849222) (lf 1008892085552283676) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731143) (lf 1130496974353940492) (lf 7449731143) (lf 7449731143)) (node (lf 8523800663) (lf 882806691161735176) (lf 8523800663) (lf 8523800663))) (node (node (lf 614411) (lf 1035933476472012864) (lf 101166478835754) (lf 614411)) (node (lf 12819226795) (lf 9371810780636921724982) (lf 12819226795) (lf 12819226795)) (node (lf 12691900407449987498056) (lf 137999715434528) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326217) (lf 909804095509102604) (lf 3326217) (lf 3326217))) (node (node (lf 14161207443) (lf 10469720092) (lf 972885277557784644) (lf 14161207443)) (node (lf 105565801250972) (lf 1008916274136924232) (lf 105565801250972) (lf 105565801250972)) (node (lf 12986944728738600517712) (lf 1130534359763107882) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277119) (lf 7231862348601457147924) (lf 3277119) (lf 3277119))) (node (node (lf 2214846491) (lf 15033172058) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 125351439925338) (lf 125908377182341) (lf 125908377182341)) (node (lf 13355938164705535475786) (lf 6493884492663606050824) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3162479) (lf 999881586957139990) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1597579) (lf 85767678558219) (lf 8191210142822503530532) (lf 1597579)) (node (lf 783720904639398026) (lf 864785692227010604) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916739) (lf 1130500273425743892) (lf 14295916739) (lf 14295916739)) (node (lf 16712130745) (lf 972852292208869384) (lf 16712130745) (lf 16712130745))) (node (node (lf 774704907278172292) (lf 1026937269984591883) (lf 7453367408067613327408) (lf 774704907278172292)) (node (lf 11879686289) (lf 1116992771199778870) (lf 11879686289) (lf 11879686289)) (node (lf 12765570287955625001034) (lf 138004682096672) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3162391) (lf 7453250294686092181516) (lf 3162391) (lf 3162391))) (node (node (lf 116558702747780) (lf 11543593004) (lf 116558702747780) (lf 116558702747780)) (node (lf 140200686117039) (lf 9372062992111659581512) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789635) (lf 134703329247300) (lf 15369789635) (lf 15369789635)) (node (lf 3293515) (lf 101165002522644) (lf 3293515) (lf 3293515))) (node (node (lf 999903581552459926) (lf 136354877866086) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120453701) (lf 1117015860944126048) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438324327) (lf 8191020976244990836744) (lf 69826438324327) (lf 69826438324327)) (node (lf 3473785) (lf 7453223280784909303834) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9463472261) (lf 94564040146951) (lf 828759099599880230) (lf 9463472261)) (node (lf 97318390292621) (lf 954857685043019820) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510599237829) (lf 1130494776001740822) (lf 121510599237829) (lf 121510599237829)) (node (lf 2089087) (lf 6493920523659648335884) (lf 2089087) (lf 2089087))) (node (node (lf 1695879) (lf 139646433148939) (lf 107764488126532) (lf 1695879)) (node (lf 101717107957911) (lf 7822320312737077985344) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305045) (lf 137999715794980) (lf 15101305045) (lf 15101305045)) (node (lf 3326241) (lf 7969876222341210996748) (lf 3326241) (lf 3326241))) (node (node (lf 50029725442067) (lf 12885606464) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691421873) (lf 9371954912317672259668) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892455) (lf 138001460625470) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 6125012669280108625942) (lf 3359063) (lf 3359063))) (node (node (lf 11476967587) (lf 8412535038512355262492) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 1103472077786349576) (lf 1663051) (lf 1663051)) (node (lf 1958065) (lf 693629114103578632) (lf 1958065) (lf 1958065)) (node (lf 3473791) (lf 8191264180520473935898) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1122439) (lf 100064886964278) (lf 7453367402570055188518) (lf 1122439)) (node (lf 1433647) (lf 8412724198492798189612) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 1130534358420930582) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 6493947545257412608012) (lf 3162371) (lf 3162371))) (node (node (lf 9731940489) (lf 1144037459110920203) (lf 1071975470918910040) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 1116998268757950528) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139653010940110) (lf 1130514568285077542) (lf 139653010940110) (lf 139653010940110)) (node (lf 3375413) (lf 693635711173345300) (lf 3375413) (lf 3375413))) (node (node (lf 18143888187405) (lf 139651399532616) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644392003) (lf 1117015860944044118) (lf 6644392003) (lf 6644392003)) (node (lf 2040039) (lf 138002265931850) (lf 2040039) (lf 2040039)) (node (lf 3490145) (lf 7453250300183650320406) (lf 3490145) (lf 3490145))) (node (node (lf 125905692565667) (lf 8412670146501176623132) (lf 125905692565667) (lf 125905692565667)) (node (lf 6241738765) (lf 1103492968507588616) (lf 6241738765) (lf 6241738765)) (node (lf 2056419) (lf 828753600028393480) (lf 2056419) (lf 2056419)) (node (lf 14228185172) (lf 909831583300042784) (lf 14228185172) (lf 14228185172))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1138794) (lf 7969786163542802956324) (lf 77978150488493595035746308)) (node (lf 3288653833) (lf 9371972895929856196636) (lf 3288653833) (lf 3288653833)) (node (lf 16040714443) (lf 134699570216972) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 972878683709308936) (lf 7986667575) (lf 7986667575))) (node (node (lf 1663115) (lf 1144019866924613643) (lf 7453367404769078444074) (lf 1663115)) (node (lf 16040583343) (lf 8265042165009354391606) (lf 16040583343) (lf 16040583343)) (node (lf 136904298930377) (lf 16443179040) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260685) (lf 6272631652368769122316) (lf 3260685) (lf 3260685))) (node (node (lf 1220629) (lf 10469851164) (lf 118753162035270) (lf 1220629)) (node (lf 8523358271) (lf 1008916274136957000) (lf 8523358271) (lf 8523358271)) (node (lf 12986944727638820388896) (lf 134701986136112) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3506497) (lf 6494001592850987663380) (lf 3506497) (lf 3506497))) (node (node (lf 2080595991) (lf 16643981402) (lf 2080595991) (lf 2080595991)) (node (lf 8412670170696942895236) (lf 1117019159478976602) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13355938164155175485482) (lf 5682263782215928414216) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3342703) (lf 8191327228716233981974) (lf 3342703) (lf 3342703)))) (node (node (node (lf 7158066364012550996100) (lf 1008892084880637959) (lf 8191237164420267802660) (lf 7158066364012550996100)) (node (lf 1417261) (lf 8486367059599694495788) (lf 1417261) (lf 1417261)) (node (lf 48933972369429) (lf 1130507970007253012) (lf 48933972369429) (lf 48933972369429)) (node (lf 893021) (lf 8781559980984648679432) (lf 893021) (lf 893021))) (node (node (lf 647215) (lf 123154362794070) (lf 972874282441424944) (lf 647215)) (node (lf 12282388627) (lf 1144014369366687798) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287405265141786) (lf 1130496975964553252) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326231) (lf 828759097855049740) (lf 3326231) (lf 3326231))) (node (node (lf 47832447049751) (lf 109963377180726) (lf 47832447049751) (lf 47832447049751)) (node (lf 864796144030826654) (lf 116555346788436) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876069) (lf 138002266783818) (lf 1876069) (lf 1876069)) (node (lf 3457359) (lf 7453367392674450538516) (lf 3457359) (lf 3457359))) (node (node (lf 10625756950164884652048) (lf 139654620758136) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535120453641) (lf 1117019159479009382) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503584176538450182190) (lf 6051207670890045292552) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3219847) (lf 8191102050933888303130) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 1026915282100977708) (lf 855785095410728998) (lf 10000375941)) (node (lf 103915728511141) (lf 94564040491052) (lf 103915728511141) (lf 103915728511141)) (node (lf 9003002018649834406084) (lf 138001058545686) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826438225983) (lf 666609715362562060) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7600842271574581133446) (lf 126452897726554) (lf 999906881764573252) (lf 7600842271574581133446)) (node (lf 101717107859607) (lf 9150485886046581620800) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034775) (lf 1130534359360454692) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424553) (lf 7969903243938975268876) (lf 3424553) (lf 3424553))) (node (node (lf 85232590831888008332066826) (lf 126456722931776) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115624304824) (lf 9150621005030519259220) (lf 106115624304824) (lf 106115624304824)) (node (lf 65427854647335) (lf 134703328313412) (lf 65427854647335) (lf 65427854647335)) (node (lf 3359067) (lf 909809593067241494) (lf 3359067) (lf 3359067))) (node (node (lf 12013854883) (lf 864776896402423836) (lf 12013854883) (lf 12013854883)) (node (lf 7181393995) (lf 1103475376321282056) (lf 7181393995) (lf 7181393995)) (node (lf 974931) (lf 909801896485847048) (lf 974931) (lf 974931)) (node (lf 9060401163) (lf 999889283538255904) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 4899086345) (lf 1026920779659116598) (lf 91264834388006) (lf 4899086345)) (node (lf 7449485359) (lf 8486529189186280128556) (lf 7449485359) (lf 7449485359)) (node (lf 1777753) (lf 1130496975293464602) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 693631313126834188) (lf 3227907) (lf 3227907))) (node (node (lf 1204243) (lf 1144039658738401380) (lf 909831583300108350) (lf 1204243)) (node (lf 136352328261814) (lf 9150593972437638709312) (lf 136352328261814) (lf 136352328261814)) (node (lf 1144037465621381278) (lf 1130525563401519142) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3506485) (lf 738671705165398036) (lf 3506485) (lf 3506485))) (node (node (lf 86322065875085) (lf 125358553464916) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 1117018059967332438) (lf 14161633475) (lf 14161633475)) (node (lf 1876169) (lf 134705073340496) (lf 1876169) (lf 1876169)) (node (lf 3424613) (lf 8191147084731138834454) (lf 3424613) (lf 3424613))) (node (node (lf 1026915284114751620) (lf 1008892084881113116) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436383245) (lf 1103500665089097736) (lf 5436383245) (lf 5436383245)) (node (lf 1859763) (lf 747672310303211528) (lf 1859763) (lf 1859763)) (node (lf 704523) (lf 972885277557686304) (lf 704523) (lf 704523))))) (node (node (node (node (lf 1335429) (lf 17046790270) (lf 909828290805055524) (lf 1335429)) (node (lf 1400875) (lf 1144000075715657756) (lf 1400875) (lf 1400875)) (node (lf 6510223439) (lf 1130525561656688652) (lf 6510223439) (lf 6510223439)) (node (lf 17114783975) (lf 855758701360300040) (lf 17114783975) (lf 17114783975))) (node (node (lf 3020136461) (lf 1035937874518523976) (lf 8781559999676346351658) (lf 3020136461)) (node (lf 4362477613) (lf 954863182332723254) (lf 4362477613) (lf 4362477613)) (node (lf 136354006204616) (lf 134703730999328) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244303) (lf 7969732107153134878732) (lf 3244303) (lf 3244303))) (node (node (lf 10182981046450943836164) (lf 105564659515436) (lf 1071967769371213898) (lf 10182981046450943836164)) (node (lf 4228309023) (lf 1144024264971337800) (lf 4228309023) (lf 4228309023)) (node (lf 15101313244) (lf 134701986218032) (lf 15101313244) (lf 15101313244)) (node (lf 3211591) (lf 7453232284685629177876) (lf 3211591) (lf 3211591))) (node (node (lf 6375596055) (lf 15033253984) (lf 6375596055) (lf 6375596055)) (node (lf 47834058006599) (lf 1144050653250650202) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742765) (lf 6493920521460625080328) (lf 7315742765) (lf 7315742765)) (node (lf 3424627) (lf 855768595756744730) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483101701) (lf 1116978478823964700) (lf 909817290051633188) (lf 2483101701)) (node (lf 59926403964965) (lf 7822320301741961707564) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544200349672429731860) (lf 1103500665894404116) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2056381) (lf 8781623031379431981064) (lf 2056381) (lf 2056381))) (node (node (lf 1302673) (lf 126452897726550) (lf 8191264192615101841456) (lf 1302673)) (node (lf 20669825044) (lf 9371954895824997842998) (lf 20669825044) (lf 20669825044)) (node (lf 761947) (lf 138001058660388) (lf 761947) (lf 761947)) (node (lf 3277083) (lf 882806691430170636) (lf 3277083) (lf 3277083))) (node (node (lf 84023517546408279781031942) (lf 123157516910646) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9371810785588483047582) (lf 1026937269984641108) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 13134568224772871192612) (lf 138003206307928) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3293521) (lf 81369229738004) (lf 3293521) (lf 3293521))) (node (node (lf 1335331) (lf 774704903586414620) (lf 1335331) (lf 1335331)) (node (lf 48933166948361) (lf 1103463281693196296) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114718439) (lf 7231799291609604079624) (lf 17114718439) (lf 17114718439)) (node (lf 3441021) (lf 909828290133966874) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13221666949) (lf 1116987274916986924) (lf 101166210482214) (lf 13221666949)) (node (lf 103915460010125) (lf 1116987273641639980) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834291348) (lf 134700241305622) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1720444884026638398) (lf 8191020978444014092300) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 3288473613) (lf 136348770959450) (lf 122058139484230) (lf 3288473613)) (node (lf 105015642742935) (lf 105559156768832) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690001951) (lf 134702523793446) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244331) (lf 675621313334919188) (lf 3244331) (lf 3244331))) (node (node (lf 86871888846986) (lf 116561655005256) (lf 86871888846986) (lf 86871888846986)) (node (lf 1597507) (lf 9372062998708729348180) (lf 1597507) (lf 1597507)) (node (lf 16040911075) (lf 1130534361507938372) (lf 16040911075) (lf 16040911075)) (node (lf 3490139) (lf 8191093041535610290198) (lf 3490139) (lf 3490139))) (node (node (lf 8338730055520019054755) (lf 900805693421453340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624688778) (lf 134702523547656) (lf 13624688778) (lf 13624688778)) (node (lf 2056437) (lf 6272631650169745866760) (lf 2056437) (lf 2056437)) (node (lf 10470121500) (lf 909820588183601184) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 900799099506311300) (lf 900825487650652224) (lf 7969903258232626429990) (lf 900799099506311300)) (node (lf 4228243495) (lf 9150620983040286703660) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348809) (lf 1130507970409906202) (lf 53332287348809) (lf 53332287348809)) (node (lf 3350935) (lf 8191048000041778364428) (lf 3350935) (lf 3350935))) (node (node (lf 1812127763) (lf 136347495776263) (lf 909831583702794302) (lf 1812127763)) (node (lf 4228210715) (lf 9150620994035402981440) (lf 4228210715) (lf 4228210715)) (node (lf 53332690051153) (lf 138001058709546) (lf 53332690051153) (lf 53332690051153)) (node (lf 3424567) (lf 882786895388737556) (lf 3424567) (lf 3424567))) (node (node (lf 121506572181645) (lf 139652204838996) (lf 121506572181645) (lf 121506572181645)) (node (lf 5704851525) (lf 1144040757645852758) (lf 5704851525) (lf 5704851525)) (node (lf 61030211084363) (lf 1130534362850115672) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359079) (lf 999900282413105174) (lf 3359079) (lf 3359079))) (node (node (lf 1368103) (lf 1116978477548617756) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 1130534357481406472) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 7453250292487068925960) (lf 2007269) (lf 2007269)) (node (lf 1138778) (lf 1071967769371164704) (lf 1138778) (lf 1138778)))))))
set_option maxRecDepth 524288 in
private def p35591 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a48e491cf0c6a47cc05c827919f2082c16181390d5e1ac433886750d8a1aec0db815709b608a450f51df8046480c144863523bd47ee0119203051218d48fd91dfa3be0cf28fdcc21004632bc01891e7191605a49028d0f0c7e18ec13581cd19f209e4035803501ba473c04480d3035a06a41f08d8118de35cc8e480ff095647ea903c7b70d7548166108023240632bc06e91cf0512022411b8635049608d466b8031006a01148f38c8b02d2028434886710d72481419e80d3035a06a41f08d8118de35cc07f84ab02ad481601191df240718fc31d826904da025414791fea3df008c31f863b0c6a02ec05f80c1067a0aac8f78269240309b48ffc1cf046947be01180bf0c6a030419e82ab1a52470c31f80ef06ba47bc5ff51fd882a13e238ec7b50e3947ee0ab80b90d7647e63db869c8047008c6a351f78d8a06da8f9c0ff00d247ca8f2c635067a035c8e3c34307fa06d405c91cd0d89310e049815e867717cc2f3807100e60bac8e34023a3a6343c31a833b0046009403780bd019603348db8bff067a322c1a88caf188647c4694433b8c6a479419d8d2906a20cf48f5c0bf05650cee8e98d0f067608e466b823b1842016404891e5195e47ac5ff91f102ca029c8f791c2a3e3019c07491cf04e202348f881ad035206946c08c6f191647248fac0ff017247ce34d869d0d3e19c433a86790d8a1aec35981b702ae135c09d51f18c6a0d048f7c2d123db085c67c51eb80b247a6077807aa3cf06948db51e58182474c687833b051234a411c8cd7047630841498cf900b2478e10b807b17fd478635a87930da5476636386a98f6e1aa219dd1e11a8e0d4469491d9067618d40fa8cd7042633e48f182d1068147868ec863523c60cf28ecd1d923c1478e19d8293051233e4694821303ea335a8f0c1ad035236046378d6d08de295a8efc3511a8d474e04a91d2a2af025c8ab46d58cfa1b528ecc0c501a606b40d28d81191612ac8ec51dd809e01ea8edc7cb0f0f1ef43c351d987ba35ca8ebc2d30281475636a80b90cfa1a8a8e9c28f046107d60fa801f03f947461e38680a39f06340c78191191631bc8e2c093239d0cee19d91c72389473e0858162a39b1ed434d4c4382ca059c0b48c431842472e02b80a6a39310346b651c78c6a032c0668340a38b0cec8e191c705260a2467c8d29042e47145ff51c78676470c31a8339238a2ffc6a383511a52085c10c8cf910ba335a8e2c77f00f5470e31a8d5f817e03041a0485d839a082a343c2171a511a06037808086771a0419d86311a8d1a062bb86870c6a2a1c5418311149221745ff856914fe14ac3068d5f0f021a043e6865a9abf470c2ac4a6189aa147a42ec85d0efe0202343c33b08ee18d418891c10d0e1824530486186ba0cf23bfc63b0bde177c02980550a991a1e188833b08ee470431a857714962a14430863b0c4e1e9c343877f0ad22a04295855923862ffc6bd83af0ba6357c079805500fd470e1db8d7aa383181432d8d7fa266189a19dc33b0aea35fc54151bf804200d40f94d7f867615dc6bf863514922a1c2b48a7f0c1a14ac8df87cd0d021e042ac83b51af546fe31a8a870622196a8dec60d0cb646ee3e38687236b1ee431c433b867646d28dcc925090624828dbc09302c546d61888c6f1afe18d489a8a85236a292c2b68a810a56181c31487a70d0e1dfc2ac846714c146d631a8d7f2367120c53051358c0a44d28d8c2d11a8d0cee1698d4686730cec0688338a35f18d414b85cb01a60cf2380c5bf0cd11a163428700a35b0c0c38186870f4e18a28c4d1890e0546ae0eb81d90bf51a0e21f874b0c561a0c3d85187898a461a8d4c6010c99469e302865ca2fb45f438151a5857a468e3d491a18f7a1bc28cfc7a90c55467634087ab0c4d466e3d586810e2a0d1a8ccc613074211ca8c7c6390a26463c3dd51978c3a17f41788632a32b074401b51938c22197237dc7c90df546462878745231f1ef43b5518d83620d22379c6f306921a0438a518b8f8e46263e486eea2b30af431c91590de5461e210850ea30b0814164479f8f3e176a3a3c7ad0e8d1d5e3ab87c90d81460e31a86190cd146063af87710e1545fe3e48756a2fb1f243d3474f8f921d3a8bdc7ad0de545e615882a901ad17362e6864ca2ef0c2c326422d851e08b28bac28d045d1db63d587ad0ed945ce23d9171884e10f28b7c01d00660e4a8b6c06f22d703cc03d516980de0f2c0405167820e04928b2c125006207e28b1c0bf018613c28b0c63522bf0c243264001801200140008401076a119c1d2813b0e4645763c986b4a2b718e43bb91598f5a1efa0e8c1d103a617ea8abc41507c13d2e30c84ee9e87106406b4ee19e963b842338f42a2ab01bc03d51538bfa1864319515180de03cc03f514f80de0f2403f514d8f6a1ce2279cbf109562ff2277c4f301a613ba8a5c639068e1eec3de8712a2930c343265147897e0f5c2ce9145895e450e31c875722831f243dc513f852208c289ec6290a7644ee3d487758f7a1dd289cc4bf0b4a091431c86e70f321f0289bc4bf07ae12d289ac6290cb644ce3d391318f921f1a0aec11302b944be245862ca25b182c315512b885e10c401b512986260c02893c4bb09ae449621584ae95c311fc21083c295a32b44240848315a52b46568848b15c1448e5738af708fe2b5a1e1c3a10785) (ReplayFast.packedGroup 6 0x26d41928bc918fa1bfc08b82c305ae0b446228c7f033a4a0419186b50f261b849678c7303c6079c1158c7725a707541468234a59f18fc967916d06b10c9637f8c7d05e2045c31a89b5102a26cc19287bd25a31ea4959432580ce1bfc16186f10e0a0aec181830703c6079c10a8323064a08ac63a86df05ae1e9462286b325014b3e08b863f0c7a177c2f8806100b211740c492cd92f6046c48b52cb89f613ba964c25901554b1e143820aa58b18a4961c6390f521ef43dd46d98f321b628e6c0b9239a01e2960c01d009e4af60c581608dff4af437f52bf8c620be295ec635128a0c844da52bb817e032c91152b980e2040c0a252b78c7a147a42ec28710b946b631f863d01a202fc8d682b2a56b18d41a883388dff1bfc4a252b38c0a18a2958c09302c6057c31f863d0062007408281f3235b09640c547598f7a1d6237fd2b30c2246b418187030e0e1c343e487ad0e361bbc37f87d305760b240f58205256a4ac432e52b5a3264ad42b58b9509c62dea95acb8f09c62dd28d6c61123594ace31a89b4a56318d45dd8b9b09c62e02957c635136a265427189888f571eb43d552ad8d4602e2955cc7f238a3162954d1c518f94a9e3e592a58f7a1c1418147458f7a1d12951c3e11a994a8611a8d00951b0d0c5464b038c6a2a1418b8a38959b0d4463e4a8d8c6a2a34189832116052a3631a8acd062e2a3294fc60f09ba197294ac09325294a660d28340a52b08cc118803101a246da8e2c1a323894a2e049928aa51f024c01d803d182a30dc945c10502ee0582517c7c90f8e469a430cc770b1632120fec1fd250513ce029928e854313cc5e441fd854218d414b81fd0c7e0a6c43042a183fa474c14d863f0c6a06340d281a9035a483c1ae8339058628bc6998d43081a0a741508c5718fa11bc07f9266945f18d451e8a31145e138c6a1522784e209cc66c520980d234346829227033e4822932c367002d07f614d928b0ce20a5c2d68311252a4a6493282d118ea4a745ea8219196601740f9803103f94a76028928ea4cb4a2c14d8671252a0a5c94b925523a6483c31a833906820d0c06981ad0b9615946278cd924ca33dc03482710dda4a6e2068ceaa5330a5c31f863d0c6a061494c807305a2470c1a0820b018a007c053928d12094a6631f863d030a324463a8c2b02ce241294bc63503520b4c1a05295853619c414b8635034a479c1a08031003a0b449478bd503e64a4e10c8cb2a48b03bc9225291820a479a8e5c0bf018a472a946d28d2522300c0b38c06a52305bc0b48c22a51b309c638816d18114a2e9459283052e4a3c00e91e704264a32947c06f0c6a01ec04080c30ae2172a946c92700a6490c639815112094a2e31f863d251600748f3821724e62f3402c805d030e2ef45e0816f1209475e03881a923ad4a2e94591e7250616b4188821724e607f45e452258c6a24ce91285ca83fb18fc31e85df0c6a17c44998927226a054449889050c62061409581fd0a96115a945c03103e649ca944cca10322318a943c31124c1495692a8c45031e311a942c18d1926063c0c88c77238a3142941c29b0ce1485e90b927ea50304e407f80f9184549fe03586a10da602e42da8206a4fb08ac05c91f90db91b6e3da86daa2d3014c8b4527b838e155410352798f4a1b4293bc13918a149d607280df177949ce109821717a149c60d482d3028d49be364926d8f4a1a2a0a3c071028d499606c80e517aa01bc932526b8b1633ba33cc679245149a62078ceaa4cf01a405c921b027d499607280df17aa477460652638c6a11bc27c8cf6a4c30aec8c48302a4bf1f24381525d812e0f7292dc2bb24b3468c3145257812202aa92ac191032e31c2929ccef0aaa3582928c7b70d25493e63a8555190545062ed863922821e6a8ddd1bb0cb949368dd91a6a497016405352498f6e1b72923c69b0f6a1a42922c091009e029a03ec07100fa490e31f863d009e01440c452418816103c6b0523f8e4e19fe05c867f0d4948f633c923b8d3e02e291cc7a50e4148de035806d19d548d61b3846f075548ce31a84f8a46300c411a522f851e08d2916c40f1a3148ae2c5836709560f6a914c6b30271489e07b80ff23ce31da912c3fd0dd9488e028807aa443486c05c5219a43202e290fc7a50d6548762378c56a4371acc3d2869ea4331a8490bd15d02711bb605c86a3054619f633e86eca42b484c644819f1889484e0cb819b18d548462c58c62a41f022c0468c76a41b03b40728bf4a4171ed435751f580d247d28e6d1cd0d114826237813e9a8f0a4c03982d104151afe3c986be8ceb18fc31a80bf10c119c631d85d2804718fc31d80230ce2024433a91b10526351c132920583aa08d26a3d1b123c6351a8fdc343036947be0f58b6ca3c718d41a882d1067146c633a8cd70ce247bc67c821517fe013c8aa46758ce247bc011825900b234a433a80cb2362478c67c51f186860b0c19c46758ce219d40b2805923de477e04880a8a36301cc14981cd2362082a8e7c197027119d66578675019a477c8e78bfea3bf19c40118675052633e412c8686a39f19c402c91ef00f519d6338802304b234a41298d0f00b247bc31f8635067a0d748f8915517fd19c633880c523bd19c66108023240632bc06e8289011218fc31e92051a1e47ec8ef80cb035a06a40d28d8118de322c0c3816901fe)) (q (ReplayFast.packedGroup 6 0x85c10a8d151a4e325465d93170f261ad43658abf26564c82547c41123911c0e0a581e3034a085498e870301a208546529329238a06942f985e703fe0bbc0a581e3034e06340698067151e4c5c3c9932b2616069c3788abf0b9e3602995c635062e2ada985c067042a32940a581e301a2034c0c681a7265247140d285f30bce07fc1778a8f262e1e4c0e3808d018a162c98583dd1ae14c2e13f9329238a06942f985e703fe0bbc0c680670c6a104432b80b9156e1a7c3d286d1040e155464e8abf8d961ad40c680c500ce04e409e80f709ae05840b281b6951f18f431a8c8f265e18f431a8cd50b9e335c55f8cce8e074ccc10a8ca5265247140d285f30bce07fc17781a70c6a2a3c9958703191e4cc49858cd4a66708546529329238a06942f985e703fe0bbc1a1932b0e06323c9988cb7055a4a52998c1a70c7a18d4997d2e31a1a173c6878d09157f147c32b8507157d4cb63c9870e991f324c9718c8e994b038c0738ca48e0709fc994814b03c6069c0c680d301a2019c98b87930d6a1b2c38783270e064c860c680c500ce4c82995d3290296078c0d381a5031a034c06880c500ce326c66180e325c6340498b87930d6a1b2c990c139036a03dc99053298296078c0d29329058a085c10a8d15263b330c9718d0101a603142e78d550b164c72994c1a5238a4ca410b931aa65347148d68c050076069c6359323034a316413f8c4701c6063403380d1264a02e434e87b70ce61a6c3da86c50d22052c0f180bf018a08041ea816102ca06d40508343264f08dc15943d5a38a034c062803301ee0f8400b83d518c546b68e281a718d64c8c0d28c5904fe311c071818d00ce034499280b90d361ed4362928b042a312c8d6924aa64b02340448c5125fa3012991c40d18c14c860b28160a63f06940d38d53031a019c98f8c3701f204ec2378d4aa63f069464d80e3034e354c0c680d3018a019c9458c15011202e4204931d87ba353298dcd15058a314a8d6c165238a06346258c4723f646b298cc18d017e034431f863b04d6323c8fd82b2a62f09e40e3808d0c6a1a8436980b9040e153c2d885cb2392360294cc63505124a6298ac361080247e600b80b923f219ca989c7650dc532ee65d8cfb23ff02548ff531185a64ad2987cc9b06a20bf2986c10326114c1e9838c8aa5c7073c971530b8cae173c66b414580e20512984c0710356050a983c2ff1a1d4c161f08d1ca607073c13453018b9e337297fc10323ad1c9e3888726a5ef09bc97e8cd904fa4bda97ec091049e08c297dc3c5093d4be693492f78b9e33e297ad2b32347468c15d5247a48e02e2979c05904a6073c0f952f18d3a02e28a6c0b90846453434d52ef81c63242976c0fb01f231d48e28c4ea5d733ec17f8d14a5d3025496952e78cfe0d2a972c16502d2492c60952e3812a092c11952e1a4de06d26a3c1cd1a8d4b7e31282f8828301c40d48140a5bb019c06d80a100f249b434a52cd81fe04e295ec4bb0856135c25852b78c6a4ada42ec07310b94ade0d2828906794abe10d86d90f5d057e049863f0c7a0a1c15980bf01e2057c8db810503154a9614f834aa53b024c31f863d003a017402c92bca50f0c5c1a34c238c7e18ec136826b10230a1411a4703995a195c378c5cf195d078e19281e3034e06940c680d30dfe204438182f10686471431a89b5132a26cc61192870de231aa943c635136a4a1c07c92daa50f038c4ca88150c6a26d4033832501261bfc16181390d5e1ad43da87930d8a1a8494081bb02ca136c0b08d5300660c8c1f080b907a235c2611c9950c6a26d465686f189b64adc4cf41e38dfe204438182f10686019c1928093058618d40af91b702ca03dc08289b5102a26544d98c232502309c37881e302711bc60cf819d254e469a11fc7bd0e09078e01e86af0d6a1ed43c986a70dc2047c25e92b30f521ef43dd86f10e0a18e415d8303060e08fc0f1832304554a0603380e3032206d409c9205a43e1b22611c8110e060c9440a8635136a471431f8c4701c6308c629835904324a1a611c325238a311c049815f02ca1bfc1a185f30bce0d4495882ef2556312c14381930646078c0f39205036a314496686ca8e07204431f835d0be6179c19291c50dfe0ba419d828905d6479c018820d062218d44da83030e061f243d392b30ade26ca408c81112b2308c1a382192501308e9528712864b1bfc31f92af18f20c945e4821718fa31d41688c7f06b22042192d2af064a308c31d806f00a201ec060929d0ba54abe1928c23255e4b66037805122d54abe5e492af159a4abc19286ff0be6179c31a92d905d20bc44da89b325b70af437c871b0f664aca96cc3251846040c31f863d25b231d410a8c7300ba04940c3809101e24b2296cc6ff05ae31f2957c63525b20a2419e81ad255e322296ccc7f102318d440852d78dc61d9434c52d598e64b3e078825905654b363c986e10455492e04880f104b2492a33fc7ab0e29177e33f8740864b177c19292818c6a26d44ac8817862e49822efc3250c6a31f417e85df1792086410a8c7918ea478c63f8811936a0c5c4ac45df822e18f42ef85f100de2044966845908ba125402a8080902301bc31f863d0312490c8f4477f85a20d62192c3251792204463a877f18e6498418892ce8eff01bc0f58213134e31e43bf916a9023205440b88110c6a) (q (ReplayFast.packedGroup 6 0x2afc8e4cd4f076e352a673c2230c6a0b0c19c8131259606ba55fc63f0c7a088c0c3863505860ce41628c7f026206bc26a80e300ce01e401f8217157e4c6a659d2cb036d30ae1a18635062a0b0c19c831319c51af602b80a8862b0d0c0718223031a02fc0688067062a16c463a808b259a1abc35a87b50f261a4435086bd0172339c659803f0432337415992f7046e30ac6064ce7844631d4045834301c602fc068829d19ba492c1598c0d046e2a3601d8c2a8d7b4a6c67b81ad19c60d1497c8cdc8b63088c06980c5042e16c463c81e3042a31cc97185cf19160f7443045b1831a085c071806701164b3435a87930d421b4c2d8821507b116c6033818d259a1ad43c986af0f6a1a4435e8a8d0b6131062a785ca8b63038c05f80d100ce08541598237188216c414085cf184d310604580d1018a06fc0038235181e30ae0b480a08b631a84045818d01721b4c06980d10c6a081c2a785cb184e16c493f8b9d02a2287a613cd0f25c6335a546c067031a4b3435a87930dc21b4c350808b01c6034c05f80d10c6a071c13c80b9040e153c15985cb046e08ac98b85b105fe06b46aa46bd81c6063405f80d100ce2a3404592cd0d6a1e4c35086d30dc2085c10a83d925fa0acc9678237196e071c13c85cf045602e410385b119ad0f660c680d301a218d465d81c704f202e4103922d0a9e172c69443158686088c31f863d030e0c54546808b0c7e18f4111818700ce063454692cd042a085c35987a50d7a03fc0b280d107b2055c2558abf1976349c10f81ad25d52afe06892fd259e335465b81ad05fe330a546c22301a2085c10a92d518f10f6631f863d0446061c0688217042a0f5466592cf1a390f5606980c507b90c56111816501c604c40c680d3018a019c63a808b01fe4b3435a86b30f261e9435086bd02ae0c541ee8cee862b022c0c685f30bce12ac67b81ad05de338c546831507b202e2111c18d01a6034406285f30bce47140d281a707aa472498f822305de4bbc6718cf719224ccc6738cd9252a08d411b8031006a05841f0816519de023c61383452656337455f92fd0f26303434b80a0984f4ccc97781b525021b2c976879318561a5c94580a11819088e8e481a701a603149748c410d264cbc11146938c7a02346498d0508de147c68485071171088e62092e9263e47240d381a5031a019c1118d011926038c61380b90d3e1a4c3d280052451309e9748c930c7a18d428f8d091a0a141c237832316e11a4e8e492e91926038c0d28d0118824c7c0c680bf01a20314033869b0d3e1ed43d286910d8a1acc09c932101ee0d0c1a2816119f605941598c27046e0282111cca5263e47240d2818d00ce088c002928f027209ec9104223994a310498f91c9034a063406980d101960314033822302c200c401980f707c204e435a87930d421c8c05c827b041a35342a792351a95088e03a822326160694111929d02ca31040a581e3031a019c05c8c27044e1a4a94ec27b04e23452111c1651882052c0f1818d00ce088c6528c27045202e2613d31f2392063403386350d361a7c35087b50f4a1e4c36286b3027204f407c8c27157e06dc26e8998984f30249458c2684470594974814b03c60634033809901b61a4c11b8223047a02e434d87b50d8a4c640e6929d03e51a4e06d8c41263e47240d2818d00ce028434a86930f4a1edc359869d027a02e4237933784f6352a620d2e9263e47240d381a5031a02fc06880c500ce354c6568d0d01c6023413d933701721a6c34f87b50f4a1a4436286b3264204e41a1834501ee001407c8d2702c231041598165251608dc0508c1ea66f069c6b484011af14c7e98f81a705860f5467b92e91a1a052c0f180d301a2032c062820b006a46b41f08d810b1635c298fc3d5034a063406980d1018a019c98f92ef19c6324494d933319ce336494a8235046e00c401a81cf02c20f84659816519de023c99b87b70d26028460692fd0432337299bc69d0d8e02e418c81b499cf0f5494d91c9034a338c977814b03c6063406980d100ce18d4046827b01721a7c3d2872119ce33bc2c58cf90b96153c91a8ceaa66700ec01e8c0d251630aa673c3d52536472406980c500ce0f84675835f06e211bc1d283b319cd4c7e06980c5263e4cbe204840d07ba358298fd2e92392069499787210e461e943c9869f0d6a4ccc680931f04fa46b46aa5333a65e1c843d2869f25d2063403393371926038c999808f235a02e499cc2831a1d4cde99787210f4a1a7c0c68067011a09ec99acca501714cbe9979333a5d20b0c0d2818d01a6034406580c500ce082c018803502c20f840b28ca11a9a341c071808d04f602e434d87b50d8a4cc618981b4a65f4ba416191c90296078c06880cb00ce4cbc2c582110a9e48d4682532f8586472406880cb00ce08442a79235235a35b2994c3b3074d4c962a7820ca63b141c21151c9a38a0f5462792e918a2052c0f180d3018a46b4637858b07ba318a8d6c0d301a218d4381c5650b950f560a581e3034e06948e2818d01a203140338703188e316463580e304fe4c8c8e49325235a02e4602869b0d3a00ec3da87b70d2219cc10a8c4b25c631440e383d502c2059411380a0a3934714381821718a51c0e03a870323924c2e071920d192947263819329238a06942f985e703fe0bbc0a581e3034e063406980d100ce) (ReplayFast.packedGroup 6 0x2e41af836704f60f84683514d8a0e453296accb719594b2e9658422a593478c6a152a3a3c6315a94dd25d1ac149062379266a35b02a49748d010446483c06980c500ce00fc0e1801704560d7c2c592a2995349046b684071ae52bc66a981ab18b12afe34d80b8951b177c33846f18ad207d22efd1ad015105ae94e82751a0102a6111818d01a203140338ca9015206a454685df18ea32446718cf72536022c071816b19ba0d14376823704622afa0b5c5cf02d5177e2ef816b1952085c2e78d268bbf05ac2d682170de2173c07185df080634822efc22302d6335c04585ad0de22a340c680670bbe2bc266bc5cf18f11bc63788c9495e305ac2e78d191a42141c1db8422951b05ac05481a9151a09fc13985cf1a292a360b580a90352338c13a930082d702a40d4816b0ca31944140828319c5194667c827f1aa905ae05481a901a203140b58cf91aaa19446878235039e085466b465184460bfc645416b815206a4654822302d633dc6a98c890da60344062823507ab073c10a8cd482d70f5405481a9031a019c31f863508222a341ac816b2592022c05c869f0f4a1c8432892d51922338c6778cdd0cae2bc296ac0d1042e32ee10a8cba95e30d142558af0a593088c950416b951a088c0b592a198ea085c63c4a8d88220f54111818d01a603140338a8d03c631d4950920f10c202e41f0869f249e320c1af83710f4a32043909328a543088c647d2e3042a31ca546c16b151a324410a8c8e951b10441ea818d00ce022c05c869f0f4a1c840b586510d421e4c3b1869b0f6a1a4405481a90446034406292a125aa195c96484ab1a0e08c497e8237151a306a96ac08b01a20314680823125fa08dc5468c14a593063427385071a12088c068863f0c7a18d497e92e3030e282c0b4821518154a8631f863d0c6a338c6778cd90cae12ac97e8187181a05a4505527f8c6a3404683865709562e62328c0d301a2031403383e1006a0d7c1b882351a0633643288d0482d710441ea818d00ce022c05c869d0f6e1cb436e86bb015206a406980c507ba05aa328c555265105ae0458411031a18d48f982ff19c648a46a684ab0b1608ac5ce83db0ca205aa8f9c2ff19350f5605481a90446034407180e501b631c464d91f3192902a605480c501a20f546288235189e073c10a8c4a87ab02a462783d518de085c2e78c5287ab02a46278279195231ac99186af04463114045818d00ce18d41ea8c630956162c5ce8651188e038c05c869d0f6e1aec36e872d04560f6c0b5c5a5002a0db41b7914102d6055a654c0a9044606b40d58c59188a313c10b821518a6312c97183d88d5f034406281bf038e08d462843d985fe3142054c0a907b21abc65451f398124bf48e4c2ff192532a60548c9b015232dc6568ca907b1339e15691d29953088c63880ff0116063410b8215193232546478ca9256932de0d68c9a99530b0c65282790de210449338465195218c49874c138f7a1e742ed4a8987d23532357c2230d5e31c2369c2ff1a191abe10b8215192a0bfc64745b189f6108a1ecc0a919210c56189932a840318d4544832115e102a618a80a904020f642d882c3256a33822d8c315015208040d68cf7044631d4071818d00ce4b3435787b50d8a06ec2838cf087b302a40d683150402034c06886350ce2172c67b863d0ae233c428f8ceb0a0e11bc1db8b0e840306b40718223031a034c062806707b216c436986c90d961e943c986770d42304c10b8203040231e4693808b01fe02e400b840906be4c12609c0e3031a034c0338003042e080c69380b90812497468e46d38b62038c0c681bb035a085c69385071a411a2e02e81248b630f6416181ad256a350c2d88215197d16c61118c7d0116038c0c680d3018a019c97192e519fe47cc13c80b908120f7469b43d9835a038c111818d01a60344033821707b2078c10a8c7918e64b8c63b93170f261b2c63e81b506a205942d843d9831a085c0718067011603fc96692810d6a05940b487930b621a84369821507b20d44609924b197d02a618a80e30446063403380a90d16085c65b8c7f1a2a03fc96692810d5e05940b487b5239230543448079249600fc6614cb781521a2c10b831501c60344062863f04fe0854673823124fe03fc940816502d216c41ac82ff181e492c65b527f844603440628231241e06340338c7918ee071c2e78c871916101405c924f0d3e49e41034ce78d1602a410a8217062a088c31f863d19ce31e46398259030e0ab42d84ce78c7e03fc94081650b6230ae156835881530c54054868b8d16338a55fc2ff19b11a2e3458c0d044631d406880c505fe336411a92fd039e4a4c66e468b844631d4045831501c6063406880c502d206d436582ff0f26336434b8231046e00ec05040a98446038c0c680d100ce18fc31e82c518fe022c07f80a902ca06140c38abf036a015c1ac86c90d964bf43d287931a021a2c35986a104f204ec05c8c2b00f20e7c6a54c2b817e031401f92c9198502a616280a8862b18d41a1831505860ce461582c5157e02a68e48223026206bc31a80a909de13ec67340a9817e031401c803b01523052673c22318fe038c0c6806700f21a2c3d286c919ce06da914c0d1018a06fc0e392a099cf02fc062816702d230dc35e8c14957f18d41618339058a038c0c6816519ce06dc36487a50d16)))) (q (q (ReplayFast.packedGroup 6 0x3276143806701721a6c3da86c50152327403380b90d361ed439c869f0f4a1c8404b933b876e108c26b9338a66f4cdc97b46a384460f746528cd50ce23354547808b033648f49a28d5504fa019c05c869f0f4a1b443908223267a4d0c3514c91a63a3242351c08b033609f403380b902a21a8c99d5343815218d49a193479a960cf41a88d32a67b4d246b246a38d361ed436280a90d4632769a3850719394cee054863519c64cf419e46a38d461d943ca827d26754d2e1618340a69309f405480670c6a33c46a781c70aaa0d041618206a68f18d46a5833d068606e464e534585fe48f2915d22b07c14d0e03383b7012e138c99cc3a5266f0d7c1ef523d815218d499c923d25d234041498341067a0b0c16f834318a2324c07f8151250148f699c923d266e0a3c142934199c64cfe10b8d14a66f48f499b8222a67b0d446705337812e4cda6aac0231aa948f699c8cd5151e066c04580671a1e3364680828126824cf491e933ea683088c1eec09707b94cfe35980a90c6a0d04161920918a24a5c67f53398446025c99c83dd81aa0f7299cc22319aa4cf499c9331a5d22a3c045819b00ce4be405c86a30eca1e5468786570b7a153c03980972662083299ec0e501b6039c6848d2125fa307299cccd50446025c99c93370cae3354547808b03360c44328806701721a8c3b287951a0a336499dc5550b794ce604b8d0f266f08d4998c03507bd4cbe05c86a326571d943ca85bca62f0bfc683422399aa12ac11193171a0e0bfc6a6829305124c9667782171a394c5e31d82850ba5088e2558d6f01ce33546b98a8f0336022c05480670c6a088c683827d01721a7c3d286b3262e0bfc6a6834105860b7c96686bca62f02a431a8cef05fe3534980833c844702549698222a603085c69b83511a394bb61ff806706ce4bb297bc06725db0edc1d352a386a2350a1ead2d3046a0f5467b52659a3a15948f8c21719dd46b68bc8351067533560a9815102aa47c48d69265052e33546a9526598d602a431a8cd51aa60d0419e82c306864a04656522b8052035a8d6ccb3235947ce11c81fca35b46b425591f102aa054405486350d7a353414b8341067a0b0c1a19281194147c60aa815323e233546a98297252e350a66ac08b05fe343404a92d30522472c11a8cf71ae206fc0e7827f19aa00fc6bc806701ce0ffc05c869d0f6e19cc9328d68a3e312ac8d68cb31a9a0a5c94b8d36a39702541488235006a105c1f051ad85fe12ac6598cb79a0e02549698291044532ce04b841707b9088e11a8cef039e053610a8cca8153088c0a680e70152321a0d7cd8108de31ba054c14d01ca038c0548c95035e478c64c41af829a038c05492e923e6324a0a6c223029a06bc6414c5d801201e262bd1e319fd2a369748cfe8d4b1a9405c46bd98d612ac63141af835e06b40a680a90b674ba42d946bba66e4ba468245b38b6634122efd2f9196d06be2ef8a8d0152088c0d791e3029a34ca2efc0a9029a4ba468281a90b670bfc6a5414d844602a4974920f031a019c2ef92ed029a322c63b930104fa02e20a6c14d18ae1af497685df044602a4974920f031a019c62e86bb017246b431a81af0b66008a35dcc570d7a2a3411180a925d2483c0c6869d0f6e1aec0ab80ff2546316262ec14d18ae1af497685df044602a4974920f031a019c0aa8c5d017232cc8d6c1ad196f340413e8d54996702a49748223031a034c0628067035e008c13e8c511a1a11bc25593211a0e1ad41f0879306be0dc439183a50766340a62ec6bd031a18d434d87b50d8a31746598cb698bb1a7c3d286b30d361ed43628c57151a02a4111818d00ce18d40d791e3193231740da91f12599317662b92ed0152034c06880cb018a31ac2558c6307c24bdc1b88c5c98af1af497685df044602a4974920f031a019c09881a915e234046aa827d01721a743db872d18ae48ac6a64c57844602a4974920f25da063403386bd0bbe3554680827d0172034c06880cb018a30de1f092f706e235220a6c151029a30dc0d685df186e008c0d480a925d218d462b85b384fa3144686846f16ce16cc5b54c57986e06a454680a923c64bb411192e9241e063403380b90d3e1e943598c57264211bc6a14c3782ca1af497685df151a088c05492e9241e06340338d011aaa326c13e816702d202e461b8c150d3a492c8e587b7198608dc33986dd23591af697685df044602a4974920f031a019c97c80b90d7a4c02983d30705fe3144686865708de13a2980d2ed0bbe02a411180d301a2032c062931707c24bdc1b88c808d7b088c05492e9241e4bb40c680670bbe4be405c86a10f261d8c34f87a50d661a6c3da86c50d7a0bfc6878d0919264c949808d0d0cae141c273532988a6128a992c6bd044602a4974920f25da063403385df25f202e434f87a50d661a6c3da86c501a6031464993011a1a12ac1ee8d068d7b02a497486bd05fe324c0b38c2c8d7b0bfc0b280a925d202fc0628c9302d21af46075323876e01e2990c06702754c7e00f820ca63311bc631531781524ba4111930f83c64c2e4308c8aa60b162c1ed5301844602a49748c77031a019c0d58c5126624b3297cc27b26714bde34f87a50e420d7c01a806707664c941d352ef8586082a976c5df01524ba4111840f1916343c01182ff1aa94bae39d87410f4a1c4439086a5074e) (ReplayFast.packedGroup 6 0xa1c1a082df062234ec033869f0f4a1acc98f8c6301fe11bc09d531f8d3e1e9439083b7192205340548635050e0d0416f833d01860324039806706ce4bb41d2854f08de0fa498f8c0526630ab40554b618c7a147c6498c510a0e11bc5b04c91a662352c0a692e9266232429a4c65709ce0bfc2838c92a663053405493310332065c9a48c58a663053497485cf0bbe053c045806701724cc434e87b70e5a4d3c6a98d55082a35341b39362a69f053497485cf0bbe022c03380b926620bfc9748d0d0d361ed439c934ea6630edc2e7814d029e022c054806701721a7c3d28721266235549ae9349a69234b29aec63518b211bc5b5cb67075216bc5b5533189aa106c17f814d050e4cc29a4c07305ae4b1c0188148a5cb06640cd8d52864718f4283851f0c6a2e2c5c382290646340265fc69f0f4a1c8497692f7269235320a6c0a9029a32fc97285cf0046103c6b252e587fa10049199366993302a431a8289067a0d4464c4cbf829a02a431a8289067a0d4465f818f193132fe2e7814d00460a240548635067a0d4467080a90c6a0534144833d06a20d0c0458067050202e434d82150f6a326465f86c525ca06d2625c4cd228123666aa8ce30bde179c2aa856711ae23645ca80d7050a3404153822714cd05360a68c4b1a9d333e15682309897053467882ff1a124b8c10a8cce829b312c0a683fd26a105360a68ce3189602a431a84f9029e022c20c84151a9635546a6855506ce4bb49b1871f269b1edc396414d829a100420285cf1ad9053662580a90c6a053427c5339812a0a1406b4c2780ce0edc99c414d8332312c0a7808b00ce106420a865101721a743db872d029a33ac6778cf906ce4d720a6c419082a4d7c17f808b0332019c05c869f0f4a1c84613934d0aaa4b8c976814ca6cf100c6b44cc9855e035a625cc4b1992352a9b2c3e918294d8e9828d0107d24bf460a4cc9989633229b0c65709d1332667582ff1a0a4b8c10a8cc8a6bf35841f48c1925fa324617f8d049897053c04580670bde179c31a8401076e312c2e786510ace32446a98ce31aaa066c2aa80b917321a6c34f87b50f4a1ce4390842309ba4ce2648c5cf0ca2100404580670332324405c535da60a0fa49adccd925fa3032648c5cf0d3e1e94390869b0f6a1ce43449359076e100462e92f70aaa324467b535985fe309a62ec06718b94ce61d283a906be0d9c34392531ae5312e1db8401029e022c03385ef0bce18d46258d5319c6066c2e78d550ca2159c2aa80b917321a6c34f87b50f4a1ce4390842309ba0ea2983cc1525fa3402625c401011602a403381990b9e194420d80b92672312c06780c9028600cc1ef4c4b8116066403380b90d421e4c3b180d50192053c0a5930707aa4b8c2378c4b042a313a99cc69f0f4a1c8406483b70802019c99c535580ce1a7c3d28721074a4d261b382ff196d053e652814ea68f05443ef42238172486c09d414f844618d4054814f09f134ee0a58635031e495464d8c5785be0d02343c09707c1053e111863b0832174c054863501aa1a1c9a38223083218ec2e980a90c6a0354343814f1a9e0cf41a88d3a829f0ff40458687044610646aa814f04fa019c0a980b90d361ed439c83b70c6a4b2a0a7c223083218ec0a785d2981309dc1408cdc829f1a1c0a792e918ae34020a7c687044610646aa841507fa0354064808b0152019c9aa83e9029e4bf466c828126924a1491f414f829e063c60453558c6a341c6a68231055a0cf20a7c687044610646aa841507fa303c6068281029d1a1e34380e301b6039464a82ff26a94d5e039828701ad4d5664992fd1811307660e92fd1a111c0e31a8702a6a710646b651fd876e35ba381c2950e051a1e17f8686981710646bd468784461a1c31a80a923f91a1e1118cd519521a1c14181990446022c03380b90d361ed439c8c0b25d234149a7d2e90c6a4d3a9a8c0a924654d3e68483b72595302e34382830332088c9a6814f25920a0c0cc9325011602a431a8c0b19ba4d3c06a84f8a69f025411a81cf2525302e03380b90d3e1e94390855525da1a8e10b8d20829f0254045806701720a1497192fd046208d411b81bf029e358434e87b70ce61a6c3da86910116019c6648c19007e1a8a0a7c08b00ce02e434e87b70ce61a6c3da8691181600fc10a8cef181a0d9c0a74c0b8d3a1edc339869b0f6a1a4404580671996302c1b3803b029f053c050534d8506022c0cc806701721a7c3d287211a0e336468293498aaa4bb4684468784463354687809525a633e43438c279a1e02549698cf9042a309a9a2d3451ac20ffc6b25345880e10046b7534384ea09fc66e52c999d6085c68c4cd58c6a02a464ec41909f1088e66a8223193a0bfc6a992a3a5464b2264ec223193a343404b92d319ee48f404b828507a932761118c9d01ce35e297ec28525f9327666a82231ae232746a99343259333dc9648670a687088c951d23d015218d414492a3067932761118c9d25d21b4a64ec2230da6088c67b8cd51b02102c045819900ce0a0c05c8c9d247b085c6934c9d812a1a743db86730d361ed434882230116019c14292fd046208d460f8237037e00ec351c0a107a6053e0a780168447329466a867119aa2a3c91e82230d460bfc64e8d54a677025c033933aa66f025c99b4c9d8116066c13e8151193a353c99ed1e31a75)) (q (ReplayFast.packedGroup 6 0xff406a80c900ce053c5b58c3b011a00f48e6441b8b9e106c273486181aa03240548163006208d407b91c5029a078c2f985e705de106c20a8861193306746378c6311b7162c6284861a5f2039c1fe814d03c6019c4308589011a02e434f87a50d66236c033855518de323e162813890c3179c2f7856701ce0ff406a80c900ce18d40a78d7319de2dac63181c7011a218220dc0c90152058c01983df0835315e0a686bb0bce17bc2b392f900ce18d46c08d0d19ee31ac0468555038e2186162921715911626687855519b113fe31a8d0f19b2314432b82c51591139e07383fd029a078c0338c8b0506315c974920f18ee21842c48581082a1aec64480b90cae1a6c34f86a10f6a1e943c987390e421d8c99d84e726c213fc236c46d08d2450262bc14d1916078c63a8c8f10c2105462b4c8f829a323a62bc14d191631d42aa85e70bde159c14180e707fa019c31a86bb0836322432b88fd01721a7c3d28721266d30de13f8cd8983b024c6218163004a041460e80d6951b053420c86bb082e0ff406480a9151a32146b88cef238a058c63180f7058a490260ec0f10315305638e868896c305340548c7f1a02024c5b04b99829a02a46418b611a092dae0a680a9190a341c5b0d23102c52a360a683d703c51aee0ce81a118d64714644414f80ce023c91f92ec829b053407180e5192a053c0a680e319310c566718d550bde179c2b38d4b0aaa2e520a7c14d01ca036c0738d211a9e0bfc60e414d829e35940a6814f1519080618a82008b67343c04a92d323d90c8e9168d28829b053433883230b66053c0548635052e0d0435d827116d60b0c0458cf105be1c0c6338d6516c203fc0cb924096d7085c2d946bb8b66053c684809525a61aea396c31506b20802191c14f06461cb246dd26b19f11cb62d9814f0d77085c67845b3829e0534690414f829e1004202936719aa35b20a7c14d0c76174c0a780a90c6a16cc14b83410d760b4469946bb829a4b222d9c14f0b660534964814f829a18ec0a785d287ab195c2aa8b98829f0f541db814f0c6a16b435d8311052e172c2b8856f163e44d458e46bb87aa1c0c05486350d76236c0a6872d16d64d0c1398ce296d71cb41ea808b00ce18d405c8c3723960a446208cbe8e5b053468a8cfb2396335460a8d2687ab053431d85d307aa0354054863508321cb49728c5724251cb620b841907aa4ba406a83b7029a053c05480670c6a32dc19e834106860b0c16882df1a161cb41388d1304522d9a396c3b7029a022c03380b90d3e1e9439086b316d6344c6a1872d2631344e693846f18a5342e6868d0718a20d9c904846f0d6e1c9c1d24cb7882e10641db814d0116019c685929d01721a6c3da8739084632dc17f8d52996f1a7c3d28721076e053c03386350a060bfc6a88d4d06ce0f8c1d28cb71a91342e20b841907aa4ba41db814d029e022c03386351a02343467d8d0704ea02e434d93550f6a118c39c8d0b07c6108c6818cb789ba0f1458f43d5829a18ec1ea85d29813194460491b087ab053420c83d5033632da1eac419029a0f5465bd23d19ed0f560a68cb7043e0f5465dd22704f233721eaccb7015218d406a83d5067a0d0c20b83b7029a022c03380b90d3e1e943908cbb0e5a4c04677472d8116019c05c869f0f4a1c8434e87b70e5a053c1b392ed07b6153c1139224997703540338d1d06ce0e94689846f252e314a65bc0d507aa03240a6808b192208d40e78cbb196e09cc9494cb781aa053465b4cbb81aa03240548635067a0d0c6488231046e105c03380b90d3e1e943908cbb244a153c10b92ed19dd32ee06a8cb799763372648ccfb186f085c66c43d5883203540648c371aa60f543694c37882e053446d9341182b16b41db814d029e022c0338635268632dc05c83670d361a7465f93550f6a1edc23684630e721cb41ed852b0b3a108c2c884dd0f0a2c7c3e4857b0f4e189c5cf48db829a0bfc9a0414d829a236c6b288db151b0ff4203925d1add236e1fe840107fe4a6a191d2e911b50536191814d267a2a325b0c4191af12a361918d4f05fe0c8c0a692e91a11236e6a7885185fe3422191c14d050e02a419181991a751aee27c92e486470c8c546814d015218d4143833d16c2053c8d682ad11b6089c428432396c2053419186bb1922352a35dc08b00ce053419186bb0172173c60a8d4a86472d841918c3699234ba4054863509f21b4a61bc14d25d24d443698d5286472d840a6828725d201cc0a7808b00ce0c8c2ef80b90d3a1edc3968c151a02355490e8d4d012e30da60ac6a10f261d8c0a692e9029e4d249ac4323876e0534974814f0116019c648832319352a265448c1486471354191914c992305341438b610c6a172c2a792e909aa0edc0a7808b00ce18f428f91c90a0e4c7446992ea96c3053464891e31a6632440a680a90c6a0a1c1a082df067a0d0c1888d3b23c64ba40a7808b00ce4c7c0118b6125461054546827d01721a6c34e87b50f6e1b1439684ef09f648740dd8ca0a43b0d9c9824b6b874a00541b3813f18c52a360a691e315192d861db814f0116019c26a8b6104fa02e434f87a50e42487431a8b6aa63f32440a691e30832350c648814d015218d4143834105be106431e851f062234ec974814f0116019c5b0931f017208a49a7cb9d170e13745b3531f882e32440a680a90c6a) (q (ReplayFast.packedGroup 6 0x8c460821724d1218639683fd035e0c8c31a82970b964b2420392648e5b05340f18323035e19e435a828f052e23040118c910b1647c235ac0930152058c07b8031188605948e281af00ce18d419e8341046a0d0c1618cf7011a02e434d869f0f6a1e9436286b3036a04e4623467986461ad2273c3ff190d0c8e0d7814d015217cc2f3863505120cf41a0835125520baa0d7c14d01520c8c63f809302c600cc0d783df1a9906be0a68323255631fc04980a902c603dc0128031035e2d840f1808f09ce338c9748d0102d6162c6aa82950b6619e40cf8d530d471064381467980ce13fc05c45b3880e352a27fc0670d3e1e9435992ef0271139e0d7933f064706bc191841b996619c2191c72d1ac2106c191872d029a078c9748d6d0b163412191c72d09ce4714191819d18c10c8e0d7872d064647c468c4323883619440d7872d09ce024c8e28b610152058c01880f70d4613fc10f86790646102c2d94679a52a08dc04780930152058c07b8c4302ca2d848e2806701721a6c34f87b50f4a1a443598679042e4ccc0508c0d04a64a4a33cc06718a6323c66e44ff8cf24d4427f472d883606bc0a681e310c24ba45cc91c516c2230464c8b99012602a40b1810525f232a4033872d1a0e30ec046803d01721a6c3da868923fa01e2396d2f900ce023c05c869b0f6a1b14344814d03c6024c0548163020a310c0b2872d0b1632bc516c3450369236e46d8c6e9183347467d858b1a51218620d81af029a1ad446086bb16d6218460548c1835e106c32886b5012602a40b180f7006247145b086350d4613e420d8651035e1ad404991c516c202a40b1803101ee1a8c6548067118202e434f87a50d662a3c20d81af0ca21ad48e280930152058c07b8b611952085c51648c18bce17bc2b3808f1ae6318c6b8925308de2302516cd1d2636314c689808f24cd1a8e06a8235197d106e20d8703035e1a8c96444a9895212948a046a388361c0c20d8a2d16d606bc5b086a305222a349924b6b829a02a431a84f90d752d8607180e519292a361b38407011e4d0c04980a902c603dc8e2806701721a7434f87b70f4a19cc3598c91151a2a3e627926302752a3604980a902c6041407b8067038e005c01e8217185d1a8e04980a902c6009431a85cb01ae153c06c84f92686053435d9325080e053c3518cf0945b106c38181af0d6b0534950441b835e053405480670192033c06a83fd0832329435d841b238a058c01880f7046a05ac35a8d191ac2318404780b90d3e1e94359821702724bbc67546b5835e035406480a90836058c01880cf0d6a23f62b2820c82d74a740b58cfa8e5b32940338c2d1a1200f499146b5835e4d0c0a684190d76329406a80c90152106c0b18031046a471407b8b6b011a17cc2f382ef0c7e2a34396441b829a106435d8ca507fa019c63c8c85190e32246418275011e0edc05c869b0f6a1ce498e8c70835f05340f180a900ce173c0d78c7f255635540498163251e00cc20d808d04fa162c6a683e11a960ff420a8ca51a9e354c1db819f2399106e0d78b61050a34020d7c5cf0152106c0d792e9050e307492e8b98835f106c0a680a9035e1ad404b83e1190600cc0b146b5835e173c328841b015217cc2f3863509ce471460e82ef09f20a148e2814d03c618d435d84ff0cf234146b48cef18c6195c1628227054e28b233cc0930152058c07b91c5029a078c033808f0816162c66c8c51058a04e435a87930d4202e40718c9289ff053435d80930152058c07b91c500ce343c6c08cb7011a2a3c35a87930d42315c05c41af883602a431a84f90bce173c2f785670ca2106c0a680a900ce18d435d81af012e0f84019835f06e246dc6408c8b1912493c1d9840f0cae0e9c47e87210f4a1a7c99a41af8bce173c2f785670ca2106c0a681e3015217cc31a8ca9184e33548e28c1d05de0a1427f808d035e162c9298d7118c6195c33c41af812602a40b180f7238a053435d8c6f035e33e4162926718af038c6574c278b9e32a40a686bb0ca2106c0f180a900ce17cc2f380e71a66024c8e28163183a0bbc07b828509fe315c04680b90d3e1e9439086b3184e32dc23792109a67039c654814d191631d46428555029d307631f863d18392e660a6930e8837173c0a6841b18161aec5cc92e925f2359406792e919aa471406480a902c600c407b8c0b07fa4b1c1618ca51af2319c684846f1a1702349334cf798a24a046494cd5829a321a5ccc41b18162e646b24c0b81aa03240a681e30152302c20a8c871ade058c2c58031046a34225ccc5e70b9e17bc2b3841b029a18d46bd8c8719e235e42aa91c50cae319c33cc46f16fd13fe2f385ef0ace34342c484fe88370ff406780c90b9e0534054806701ce106c5cc86bb19aa4ba497c84e7238a058c01880f71a0a318404680b9258e1a7c161867899ab053420d8b990d76173c3288cd497330354064814d03c64d4c20a8b990b16358266ac0e707fa035406480a900ce139c8e28163006203dc11a8d0519d6318404682c5243132fe1fe814d03c6019c5b5808d01721a7c3d286b3196e162c6778c8f18c532de0338c6f191e33e25b5c3fd01aa03240338b6b19b2314404782c50172486c93b44e7829a320a20dc0d5019e03242e7814d03c602a427391c502c600c4082823525f22184106854f0836105464c83b701ce) (ReplayFast.packedGroup 6 0x1f40988d4d00462f9407980731a9e0f8c6a4805500f504c603e92e9262e01f42e792e910a21b4c31e851f0c6a12ac17f8d0f0646324a03ec131190a01f463f934318f231c43388c7f18ea139c04780e9032601ac1a286ed046e194463b86ad812a44fa328c227064904c6098807d1a9a19c467186ad0ca11c1614885ca8d6b01bc029807e8d5b10640118be500de18d46a7923301a202fc2e586ad26c9194664d818f01163454074806b04e6354c20480b90d421e4c3b184ab0b5a18f431a8d4f0a3e1a8c2838b8b09ca183c32d87c70f961f243de87b90e0a0c042c283e50c710c5604a863f0c764804118413180fa19c40988291012a08d40e7807d062a33bc68e821319950c5603e8131012a0a4411a81cf004e007c31a8315017e034c2e586b50cf2194235ac027003e008c33c8bdc862b18ec31f8095052208c411a81cf04da009c00f8023062a106406b80ef0ca22f7218ac63f06b20c548f48651804649cc5ea43158c7a18d464a8d270956147c690850715d20c5c5c54131a62e194409882ff06291ab602786798ae201fa328c651262d195635080b88ca7013c03791e88ca301f431f863506b232742bfc2ff0c7a147c67d8c931a1a34241a284ab0a0e2ba203ec07d190a15fc0a692fd180e0fa4643457f8536335a256ca891a9d12a6029916c87b3013c8b643d5a5764a32191c6570a0e2e2a18ac0bf0196008c8ee8bd882630bfc68483e9181d01f6045807d031a48dc2e78ca90ca20c8c6a68ce31aaa352c91483670aaa04c462c80ff062a162c680930725c6330c02280170ce61edc34e871f017248d406e92d4862b179c67185cf1aaa352c2aa802317ca17bc2b3863f0c7a0c540a88a1925760612098cce30b9e35546a585550bce17bc2b3863f0c7a04c45788c9b09560c542c58d01260e4bf40b4818714090c8e2f3807d0b9e17bc2b380d1018a17cc31a832319de35cc92983d505de318c1628ac905fe0c5c6838ccf15150f566b7863d0c6a06ac650851f1ae2141c32b8bac8647173c2f385f306460bbc1ea809925fa12a41ec82ff26b50f6616283d889530bfc254441b80460bfc5ec43d58bce17bc2b383d5083633c41f48c0c883715fc256841a87ab35ec1f48c20864701f42e780d1018a06ac1ea82ff0ca60c8c68646538b0e08d22c4c42b228d15fe162857e8837106c55944ad8aaa35941f48c1888370f5c562407d80fa02541428235004e4bf420d80f30959106e011841b17e1161e07984fe87ab179c2f78567004618d45ea8bff17da0a841ea8bfc8aff319c1f48c0489ff009c256c01f00f5106e0118bf507d22ef203ec07d0b9e05340cc8d4d1a0235542c58153062901f603e85cf029a179c01185ef0ace12b45f28d4d19c6352c6aa806f01e615542c5841b062912b62e7867900fb173c0a685f30bce01f41778d011a0e336462882c50953343c2f785e70c6a34142b3858915662b2456284ad094e194c2c3857f228106be32a84a880fb06bc2e7814d00fa13fa351cd53193618f428f8d4f0a0e2e1a33cc2ff029913fe2f385ef0ace13fc079807105fe35346718d4b1aaa23642aa858b0837054450c924300f50536985832480fb06bc33c85e70b9e17bc90781af09fe159c91b83fd0186053417f8ce31a96106c6aa83670aaa02e42c5869f062a1e940a8872114320e9c1d6807c8cf30bfc6a644ff80460bfc5f2441b9a9e03ac64d43e180462f340758bf48647343c2f785e71a0a159c2c4927e845303748ee8c0e810b015404241af80e23424683802317b20f8c1f48d03181e01548f4414d829a09ec13c8ce2829b30dc68040a98956350a011c635015206bc11483e105260cf41a0834305860b7c011814d24aa0c8c20a8c1c829b106c011c1af07c202a431a829306820b4419e863f06ba13fc0d783e1015218d4149834105be0b0c19e834325d230740a683230832008a27fc1af07c202a431a829306820b7c9748229242a1a8c5cc43e1835e02a431a84ff012e19e40b1803307c2035420a833d06820d0c161832289ff06bc05486790126058c018922f0cf247140d784ff029a008a0f1c7930d590536114814d03c64a142c5928889ff06bc0548635052e0cf41a0834305863274191c0930152058c07b8c4302ca471411483232502067c6564323988e065463542298452106c0d78229194a0c8c054863505260d0416f82c3067a0d0c97480970d6a310c0b184ff183a059407b841719ee09f401146b5815206bc6528861064708a404b80a9064619e40b1803307c203541fe841718121ad2114cca5035e1cb4054863505260d0416f92e9151a2a3c04980a902c603dc6218165035e18d41a082c3067a0d0c0a681e3045233da547c14d03c608a463b4a8d835e1cb4054863505260d04168833d0c7e2a341ae84ff812602a40b180f70062310c0b281af0c6a0a4c1a082df05860cf41a192e900e6019c60e8cf701860ff404691e5017213fc6234a8d835e1cb405488618c6a0a4c1a082d1029a31f2396c1af0be6179c3968861238a2d84460d2b725320d44175486181c60534638472d835e02a42f985e70c6a1cb4137833d06820d0c161886101264714621816305d6059401880f706a208d465d8cf690c306bc054863504de0cf40a68c7504e62b3463c472d835e02a433c809302c600c4917872d064606bc0a681e310c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1edc05cc69d01723f342008fc88bbf177c0b481671cb1177e747816d1e051396027807123d104c609884e520ce42ac7e290951f0601ac139808b032e071c7f780e90ca6139e764823b04561b743db869d017243fc20090f689cb13941f0c3e11f79139632983f109ca3eec7b78eaf01be3f7c1a2816909cd16ce84c84f387ee425a273c199094e48140da44e5838e023413a82ff1cf23e9406f823b068a08ac36e87b70dd60a8a253c19900d60b1496640ab812208dc05543258dbe1b743d287b70d661a74192813a87e3412c1eac2ff1f690c8e0b48fdc826304c419183d507df0bfc82543d587aa0f8617f908a87ab0bfc19dc2171bfd0c9627080b88647419c8558201842e3872098cfb51ba2085c7de40a98c62128203dc07d0be6179c03d91c5118101ee03e863500f60ce4673807b015201f495a82010afd02a6098832500fa0a2431a807b068206b495a863f0c7a061c19180a907aa281a054c07d0c6a0d040d680a88647008c15083e0826301f403d92b50afe04c4100c04f00fa0a2431a8341018a0ce48e19330826301f403d92b518fa01ec31f863d00fa061c09892b5051218d41a081ad067233fc28f82ad0402089c4e04201840232b40b48c1e840318d41138a6d14c605ae26e8a56826301f41448635068206b495a80a880f701f414485f30bce18d403d82eb03520cf4673813100fa0a2431a85e70be601ec17581a9067a0cec188820102d60c8c26a83250c7e18f40c380f30c6a488c9468a07143e129c15689c70b4a493450e857b01050c8e192863f0c7a061c079833b24464a340548a06840301f419d8322835f1c44398416b87ae01f403d833b026203cc31f863d030e18ec67f9223251a089c0d789c0826315fc03dc2c300fa0a24047863506a24c4419e9255018a032c05f81ad026201ec03e82890c6a0d4419e80bf019605ac8ee807d051218d41a8833d017e0804159416b858605ac03e82890c6a0d4419e81ad017e4c4492a814d011e008c5ea8bfd17b2102413c81c7056608dc11584e70db90f860118bcd064a18fc31e8187177a05a4503416b826201f4144863506a20cf40d680bf019603149889255011e05ac03dd2e325fa474c4088237003e01ec0118bc9179a0a845e88bbd01fe01140b480dd0142055c348836d8f6a1ae20b5c07d051218d41a8833d017e05ac15980cb23ba080631f863b035f12a4135416b80460f82098c07d051218d41a8833d035a034c05f931124aa053414d808f0622313c6228c470d5e31ac35e8409056608dc0b58c51026209e4576822b173a1b7c37183470f4a1d9438986d10e5e1ef410383db0f3a18341b6836f0bb505ae03e9311051218d41a8833d035a311435e8c4705360c4431f863d25fa061c602816913ae0fc41f7914a8263023c31a8c5111b609e42e58c670a9e03ac8ea820680fb05ac69b807d02d634b203ec07d029617cc2f391c502d60ba437f81310c7e0d542d9416b80fa008c328807d0046177c09884f325d205ac31f835900fa139404791c500462f749068bc5179a01a40ce8345035e2f0407c8671034e2ff420480b90d361a7c3da87a50d8a1acc0dd813902760b0c26b82008ce3008c8e28bc500d2023c31a8c4302ca06d436587930d4202e41fe840909f22ff20d7c02317b22f7431f86350c764a2c0828bbd04d246dc11d8b031462069c51e85850b1a06bc5fe465189ca2f922efc4e517e113ce03e91c50be6179c177863f02620d6417944e58bbe13cc037863f0c7a01ec8f480bf09c9177e08292bb236d057e07c8138826304c403e815f00462f94279807322d5057e03e813100e6057c9638031236e052c37f85df003e02fc03d45df82624ba40118bf107c32f642e7858b17fd057e098807300fa057c07984f300f5058e019839882bf04c403e802317e2173c5ff802325d22f642c5840b04f647145e28069179a064c047828717ea0f8405c869d0f6e1b740b1815f046e08ac0e18bd107d24b3c5de41638d421e4c387869d0f6e19cc13d8023238a2f140348bcd0326023c161809306860c9c32b8bfd034e058c9588bed01ee04145e883671782070c02480168aff008c5f0413180fa04c4011857f17c916ce1eb8200826301f48e285f30bce0bbc098857fa2da13ce02880930c7e18f496044e58316310a256c1eb22790536034806b189d04c60a586ff238a024c011863517aa2fc45e282c50b9e2ffc2c58bd9050a08d401891b707ae069c55b865717f901f603e92e90262053425692e918fe31c40c98c7704f631e40748345052a008c5e484f318f2320c036829525d231dc9078c730472159491244ad826201f497485cf02990f960e68295045301cc47e41318452353403e92e9241e04c433885b31936063c68a80e925d205ac6a5806d01721a843c987631a02353c38184191aa612ac28386a309ca16142c683e508d908a603e92e9262e04c41148670883702fc06184f8845301f4098863f06b24ba438184190afd04c60988d4d00fa008c5f280f300e6353c256804f00fe0f241f18d48826304c403e92e9262d04c603e841b02620bfc07992e900e608a4649413180fa4ba490781310b9e106c0cc82ff25d2177c6878d0908163414079863500da02e434d87b50e724b2c9748073075a0ebc03f80551a05106e974841a89cf1edc34e83e101710c8e07991dc8263) (ReplayFast.packedGroup 6 0x98412f864c951315d40fa40ab958a071c03586530d5e020405580d90426085c6f38bef1ba238cc6eb8059151236a416a80a302fa05fc0fa85490c992a260c7816701f609c40468a8904560a7c0da86c5151e1dc2578c6650b952a2636f8a89243e0b0c16981391b852ba601a839481572b140e3806b04e202343298213042e379c6e88e3300b20df40c780ed151e02aa568c5fd0c992b362828465036e481409d4ac5800e3ed255fc46f027d2ade3b891f6956710ec08f4a8f880238aa26cc18f0dc2492435f86cb25e2055c0db83fd09b213ec71a81ad09e12a2637092490d964bc40da8403080a2a22546c4031c6e199471a4a8b823e005e0f18016951338d471b8343147b199419c437d800e071c13880810426085c1be8ca1193e3a3c6eb8fd51fd208ec06f805304564c4c34c81cb05aa1a040b283c90142011c7fa437d842e0df250fc02703e502ae9569313015523f6332834091b701648ef40ab815608aa46cc05322a92306332833c8dbb0b0c179437d8ca6375a133c04f23bd072e74785df03963c0a131c7190c71072e02180a08017099c3248262800f02047ee80071bea4174074818f04e20c441be8ea5001608ec0b4803b0f3a4bfc05083ad1ece1a4434b81cb0d9641fc0db863109f612821bec0071bea086480280e919de33b413880590dba08dc14f837d1e3e07d42a480af02fa05fc326437d80ce063c046816701f600f40da82250d921b14337926d0d560d7c03c811f075a0df421a906f0f8b152c1cb46dda0ba401418886dd0f8a3c7c97f8f6701fe230483f863105f20bf41618343250123060c781cb0d8a06dc286907c8ea71d4c38747c5a0ba1f149388f6690c306a40a347c58f8a41f4428c3b720e91f1601e905d062201e4344920b03961f1495f907e8dbb016482e8cef19da05940b382d51e3d072e90581cb0e010b563cd86dd024a151408485fb05aa18bc17c4007a0ba09c407486531d4a08ec0b48045200a014c0c7808d00164bfc95d91551ece0304034907d10220284003822b24924bc42009074902303fc0c786950d2e487c3658139036a176e1618343066d002e13880e91d4a08ec0b48045031e023478f80fb0086028434a86910d2e1aac1b686db0d96047c0ab822b036e10a425e82bb00161bbc3b8917f09b212ba230c54b03e9072e07f920b0db61e5c115861708c2072c16486850bb51f2602b80ae808b01140e187c781424b5c11547c585860b4c3808f6686eb18e438c834886e70dd41b985fa8f87066c3b847c18c9a016413092568f7f0b2437d86ee8f7b01448aa47bb85fe38723dcc2ff1d911ede08181428f6b1c848bd82ba8f5b0eb405442ed82061a2a172c2e50bda0bb21f7cfb507de419a192c19f06491e960cd91f4829f101c0a747a388064c72349c4d50d251e86047921c8f3f01b493d479d81124b723cdc05d22c91e66568912282bf06440af467980de19e23cbc19126411e5620092f68543008c150479380ba07ca33ac0c10ce901e603380788457023411541578116055a1d3c06d074d028604480a0874b01b41d243ab80da0eaa1d4c06d0751081e0358206827f01a409f413b80d204ea09ec069027904e6034813887b7023c1ed478f80e2488a3c5c7ad0f3d1e063d687808ea31eb43a846d78f5a1b5a3bbc7ad0eed1cbe3de872e8cef1e9433b46ab8f4a1aaa3b8c7b5157d19be3da866e8e371ed43c747198e361c62386c71b0e191be638d86f88dd31c6c374476f8ee21dba3afc7710ebd1d4e3b887528e971dc43a547358ee21cd2395c7710e551b0e3b886c288271e6420947858f321e2a3c1c7990f051cce3cc87328e531e6439447798f321de233dc7c90cf51d9e3e487848e231c443cb47658e221d9a3a0c7110e811d8e3b287948eab1e4c3b147378f261d52365c7930d9519ce3db86728c731f1431c47318f8618e2397c7bb0c711cb63e086388e431efc31c45db8f46176a387c7a10bb519ee3cd85da88271cdc20940178cf6005a33bc677002d19ce33980168cdf19bc00b4703851e08d2380c0ff00d2473a37fc073258d1b9e31a87008dc702548ba422d812a08b236ec05d22cd02be04880ae841701cc10543df812e0f7a107c073041d0836039820c842301cc1084235812a08d2117c095045d08c604a823084670254119466d8c6a19b2334c6350cd1199e31a86668cd718d433544598c0211620a4c0710291020e0378082814f024405340ad812202b20a1c071028515362ff854c88bf180422f445b8c02116a22bc60108ad1176300845c80ff01bc03f46338bfa18ca0aec09302b9056e049815a82c3024c0b0407b879e01ea35dc1990d751b4e02991508da3008c5ff46bd80462ff235cc02317f11ace0118bf48d5f008c5f846a380462fb2350c02317d11a7e0118bdc8d3b008c5ec469b80462f52328c02317a1139e0118bcc89cb008c5e243e180462f021eac023177908060118bc88263008c5f240818262020483390ab1f8a425403582730116071c7f7818f01d2139c85584e5040102061f0808107aa0cee19d904a8b671bd41f8c7990dcd0f5604083d505fe085c6e8418386120992040c3e102620fc432884e50b6602020c0c1830c9606022d9c0530426402a040c0711d5e02041e485b28ce3100c84c465180d609d404681c709ca0bfc73c8fa501be08ec0c9822b0dba)) (q (ReplayFast.packedGroup 6 0x1d04211432581560c8c10a8279038e000419282ff20563b2401d8fef02d2104c11b824103ea152c87a85df0d9249b403c83bd21fd177e14d81b5036e452c28590fe89b3174432643a38aea0bf2192c2ff017240aa06fc05724ad02ae191800101be02ac6e880f3064a3d4c0e58fbe864b0e8c079828904f2071c046806b064a0acc11b822b0dbe492490f92f109b23f3c0d692d91f4a3bc419b82c302bd13662018fcc874706447d2432586a23efa055c0ab017e03cc6eb8e33064a370c3dd8e12864b063c1448279011a01ac1928337067a0b0c380915d0caa1014546432586a2384a055c0ab064a370c9388e1286fb492420292f0864b384c07f828904f2071c046806b06a20df46c98dd702d20c921bec35101fe0a2413c81c7011a01ac6eb837d064b1364192437d832e09e40e3808d00d60df411b822b24924bc45478e32864b0e8c15940ab85120c9404c80ab0352072c2ef878f03021a640c78fe88d3309e403781c7011a01ac7f486990d8a06d41a182b3046e08ac41e924901ae0ff49784699811a1dc41fe883d01ad177e2ef81cba3ae00748aa40ab84f2071c03583ef0396177c05581ad1ef63fa413c808d21ce436420687a4815701ac0e3827907de072c2ef804500de1a647bd801b005a0a2413c81c7203e3fa40f9823704561b7c370921f0d9602aa34cc3ef051209e40e3808d00d6035c1fe877125e21b14924822b046e1ee415991fb1ead177e0b48fe883970264144808d06a21ef415985df046e08ac370924926261b2c9788699039602840db8043083e3d12192c32507b23b0c3ddc1a905120d441698336864b09e40e3806b07de194c7338ec3051202341a882b3046e08ac36f921f0e020b0c3de85df064a1da476c47b984f2023403580d707fa48ec90f870105863fa406b91c7066d0c9637086bf01fe0c940ab43ef831e065c7ab43a3846e08aa06fc00101be03cc3dd8dd081bf0c8c13c800101be3f146e88fa507b239e41d18f530f7205bc3c78ef087470b141ec8e791f4a064c1f78279038e0234035823d04561b7c924921f24f24bc409e820707463f223dcc04507df12a47d740df8646000406f83ef0f7609e402282ff095240aa1f7c16905fe3fba06fc7bb01be1ee21cec199031e3fba1bec165248a029c6eb805702ce36a2191c00120960e747da837d1bea0fbc7528fdd031e0c8c06d803b00ce022c83e885100f21a2434687710d96107c0db4b6184fa48ea1f7c37d1bea3ed4045904b000203c47ee818f01c60fbc5b080b920092d861448067038641741a882b3046e173c840907d04fa101493e4ac58032477a3e3c4050ee11da60d683368bb7015c8ef44e181e202e602c80b886fb3ed400080df1fba3a940b4837d1d4a03748258045073b09f42e7908086fb12a480242d5861a16a413540df87b2000205cc25924ad011e0d68046815706d42ed8700800f0d841d240018002429c00080072121011e14b8f42800f00047df8007038e09cc023823b04564c4c06f808d00d600041be818f255a438c040c40121b1011e0008ec3000e000432982171c2500060408311015602e48298fbd2116347468d8ebb04f2071c7f1818f02d2037402290130002381c01d8413046e09041ce8f2725fe01747b980ff03ea152c16a90af217a0efc03c8689008e0db40ab439d84f2071c0b48413048200ec06e8045031e022c035831101f62d841b6866f0ee2055c0238079073a42ca023c0dd0d1a1b2c0da84bf2295000675d905304f23ef47f1816901ba011480984e125fe3dcc02991552176030434092bb01ba05a40c788110ed2011c85783c7217a00048594769814208dc1fb81f303ea42bc018838b0255138675d905304f23ef47f1816901ba0114793905304f2063c07d808b00d60c445b0920b06da1dc40ab876909c204ec4308f7289c30ff427090bf035a13e485d8665080a43023b4c2c305a604e47b94045847a0112209c03b01b61f1a05cc0ab0102001c0358273158a03a42098fbb1cf202340e3823b045649243b48ef125fe3d4c0c880b88ed303a40b7804316d5104e10b841289e718e438683008827104c7578dff0426402c02984f3213116de8c4830089e71a041e484f28827071c0c7808b01d209cc03582131732104c5de85b7047605a4021822b0dc2492436592f1036e107c7a292ff1f2116de01c8e6725fe2f02209c06b04e6071c1098b99000a063c04580e9173a2f1411d816904561b7c37086e52492487c35f86cb0e224bc4380813b02ae06dc0da82c3040a0c9421584bf095e0d0c20f875d22fe0ce43b4864f0a1e16dc2338412978b063c74e8ed522d23b5c0008ed0978339640258ecd07921a025ccc18f011603a45cc8d931d3a014c76a8bc51cce475c34080f717812f1676a8053031e022c07f868117830f2476693151da12ef66c98dc300864bfc6d44b9d81fe022c0748d93047605a426c822a973303a40b48b6b84761f1a562cfa506fa3f7a003cfb5000e412a055c6530156414c7de908b1c0e3f8c56290ba96c31b140da82bb23421c4c1a342d58c620bf417c82d506860b0c0b29280958b038c0c78ac4960714340db4ac5811609e40e3806b042a404c5b08b03008242bc2a581f5046e08ac9248ac525e12c0e581807896c30edc8594b038d121dc4562c40121650cee8f082068157194c055833a84c3) (q (ReplayFast.packedGroup 6 0x326c7cf4cad859618ac342c6850f6532a62cf887c994b136c2584ca182de059c73d4c07980e10f264fc64b06b9326e775816f1ce532660b381691ca532560b68e9299270a340ea820c99230a1c64444f38b3e16bc8de41dd8b3e089c27941db83b607742fd4c8f811a09c49564c89839a0832643c06b038219ba640c0ff0445068613f81a1247531fe282850d1c7531f607280e7202931e6078824f24ad31ce0d2815a98e3183432d4c6fa1aa0ef48754a2f945e1e9a635d13b0c5114fe294853e98cf0fa41f18e5498c74b0c89646978d2e0e92630c05d02552ace0258ab28b77162c2dd4c59812a0a3c06b4c578526082a629c0f901fe3912088c111236d088e0348222989f01842a581f8988f188c2fd4c458346042c0a44c3b8322488409e4c37834a0a3c19b4c2f81e2495a616c321225a44cc32e4c278a4e14ea610c42708f210fa60fc4cf0c9930762678456825f04140ad4129825e00740944c198eee1e2260ac5a70c9930362fe839b861a16a43264391872200841cd4c0b80b60dc41c94c078e961cc2602c59b0f712ffe3a287750a72176421e4bfd89c612da182c31706092fe60f082ba8b27167c8da87670b252fd61c5845e8b2b1cb43c2859497e32f145f7c70722f60af25f6c7ab0c511a0e23e868297d308fc5e24be58e8a13743b5850e97c3136c25947478116023c39a84290eb61d1c21f4bdd8c0a18aa5ecc28f06792f56298852f006d1f1e26387c697a30a9c6644bcd8ec22f263868bc5811602341834735897a1cd25e0c5c701ad2ef633f834882eb046c0ba4b9d8dd2091a5ccc47d10212dae1888348951f497c3604a8da36a497c1834851855a174a3dcc08f011a1ee2408d2c30c551f1e0458089036205ca3dcc5290b291cd621484b48e0300740f946e180b6477a36fc05d03f11b6e2ff81f88d6313440c5469980820ecc1d38697982a01e2348cedb0aaa3b42338c01d23bd129e04984eb01ae00940ad44618346042c0ad441f81e6107602a914e87df0674162813887b3016c92b43238a6a17ea12dc25b0c990116269864c8003000402280e701c63ff20e5c373072501160228000815704ac040c4d3030d0116022808101ba03ac76a40819d1e03847fe40458ca6375c0758e3280030c8c00080450102072c055909085db171433340b9885212ba055c2891f760d4410a900b259e3abc84c803b01723c9402e80ab07ee425c2a581f503f208dc01a879d075a0f041cb8453213502e6176821520160d4414492cf1d5e42647dd816d07ee425c2a580fb0172022c03581970e02080c1f7823703e90bb63dd8f6e8397011484880451f7642540cc832304fe0204045806b0002085480584e11d5e0f6402e81cb094e3dbc08182ed0256134c0c3825706a607d417e85790a9618c44b59097077e426a0e5c03b22ba1a3432a81cb00f10f6680584e11d5e3eec0cc827f011601ac79280fb02da02e42538f6f1fbe42641fb909700c2152c1f7823707b207dc0db80310a0e4c2484e43ef80761e74050841d248d0f660b680fb0076022c36486c70d8a49b435592070ee201e408f8157083a0aec25e85a506fe0fe439a86f68397107484c40b980761ac48ae92510d521a34050811f00f208dc1bf81f50a96425a055c1691fbd02060228fbb000237fc0409091051203cc1a881cb25b20f641598f6f1e4a3abc11b819701fe010c0b68fdf01421a5434886971022487c1b686cb035a04ec0ab81b709ae4272040c001008a37fc19190951f7603cc14d92d907b23c94757804302da020405c9251015602842d28325857616cc12240b9833209fc037808b00d61ac497884a707fa3dbc8aa801b0ce2035c0d5909c81033eec1ec8eaf25b23c940b6819904fe022c145909f01023abc96c8f2500d602ac9788405213102ae021925103ce0282040c4a920150116191806b0002023413c80ab008a020405c8e7900763efc7d28fcd0d3201e434487bb0b9e3d4c7e881910f8d02e60408289042a3ebc7df8351259d0206040818f1fd202043dd83ee810309e40e3808d00d602e410a83251d86407c01d8fe921c605a41fb841321a208dc030854b03ee00d4040923b24da01e41d68394864b0c4414d8461017e1b8420f86db007605a436f841300f2090434686cb064a06d2370c35105120234956923b0ec6487c3dd8337067a0b0c32787010b76173c7c946df883a173c88f840f22251b6e7fe84050b9e3ffa230c35105120234159823704561b7c924926d25e2107c01d841300f210740b48ffc883f173c76a84051db50df62018770864b06dc262914a817303c41448215064a0d4405c901e864b03c413c81c7011a01ac96782b3046e173c115903f06fa4102022c0451f8a1184055804500020c8c192841f1f891a667e683b71f91107e7d28e79007609e40e3808d00d61a6403c86890d1a1b6c3b886cb0456027c0db841f1f991a6610a8faf1cf209e40e386990dc20594209823703ea152c7e383f71f991b8602e8279038e0bb47a982c50dc208ac11b87930f4b00c409246e184f2023403586df2492487c978813d073e3f2234ccfa51cf23bc40c0816f122d11860c98fa4864b03c4192439d86a61932192c21501723eba022c0ab0646000419280f105fe3b247f790ff02d20fdc87a81c704f2104c11b804508c240aa192c39d0649177e1e080790d1e) (ReplayFast.packedGroup 6 0x3b5e76a86df8a961b7a76ad043042a420a768c8071cce108488b4ecd8cca206a764d1a105813aa62108f3f08420ecc79c8ea91d92349c7894ec980e608547904ea980e63c842a582151e253a4e86d8e8f8766434a3e2c02900321f12744c54b1a4d2b1605e8ac49cef39dc7d1816d1d1939de0b781671ced39ee6c48818982b17fc60a4e6f8c0a1962733c48b08fe231a731c317234d382e06780290d0d32060cb8c809a8701cc0378df900e2371c31086610c3e198c6a18e0b1c4138fe06780cb00de18d427a86bc9b9707ac15d4d89a34a18b26c3cd871b32360c0b48d969b0f361c6c4816d1b95361e0b781671b0d38ee01480190a8e0e526c9c3ad1ac31284403c8071ac20eb46c9863100e6416c2ba8d271a5138de70e8e109c6b0c24156835c9c6738cc1db83bd1e6938ce0378da7075e369270ec3b7077a433a705c2c510f1375e2d591609ba307e46c0c5ab0c99201e4038d618af61fb2403cd611b02201a6e1c3510b9e460a6c0c0730032009c6e183b71b0241e26e1c3ad00de38bc6c9c56f1a7536062ba821503f240ea6bdc4671eb11a661b086989af307ac4454d7380e601bc6f98d71a00608648284d6f80e601bc1da83c11be535b66b6889d08f622da6b6c479090a226a6b4c213042a382a6b2ccfb0575350e0378e3f0aaa38ba403cd431ac201bc71c8019004e201c10a8d212085201e2ba88069ac315ec6aa480780e6006401381f9100e07ac8034d5590021fb423f87f49aa701c40378e3d1b92119c718413f840e478409f4d51804a00640954d4f8e321f4a6a1c6311a8535363268d4b89a60e4a6a4c24b0565215e0f381eb10ad350e2bd856f21b634ee40587ed07421fd269bc07300de37bc8278219200134ce10b8215201d34a60378e11042a4072693c019004e07e2690c57503f132de3228cb69a3b0f2c0414d1ba2aa007c1054c5d8d1a1c8c1db8c5d0749077e2fa85f903bd34661b083b10749345626984568dcb013c3724d1380aa4742578c0c301822bc2673c3710d0d33563108668997f46ac1054ca986f217ea478c279040d04be0bb812e8dcb03bc03f45b984561b9438885b890fb0e3c02e854c90eb2ef43164873861a061c3588105236d1d763c2875c90df1d9c377486b9226046c4bb485f8fb6046c3f7475780e6083401680d682e71d5c0b948478b7e187c33347f98b421fe2411c0510d011d363a686f9057d207e2948538901f175c66a480589a2147a3ffc621065a19aa3fcc3810a711f8e2c791db0cb1037e3248647030e037c0c243fb8e5a1ccc1fd4163803a058a387c05b015d0c7e6598080810f0f8c82c408181021f8c67187df101e32fc3ff4081810e203c04b80950102217c46f831f12051b9e30f86e68a27090c75440818ff2203c289830b0102135440286190cce1c3c31940818a260c2c40780810192031440f86190c6613c4333870f8e1e17f467384d30b99207e40780c9018e03141a084f721960c8440f4805900a234c26e88e2900b135c27188f08a27032406284f1101e144c3ff84d71009144e0498fc3268e1ffa120c37f180d020612088730122024c28988230616020443a886f09ae21ac214914710f91c3e2bd849a8a27054443a84bb108e32a4437914325790906407887319c6208c0a88513108d021e40787e3010e1c3c1208d1310452e663048b989a2721cc65fc1510a270244049809f1ce1090665f880f0fc6021c38785130ffe031c0488095005a024c26081511f7239c47a882410c721c3418182c504163eca289c8350a26182c25f92c48fcf168c31c86f90fcd1fce2d6866c8e1f338c40244098e1e1d2c21e431f844e0f5c84840878fc6339c0438409063d1f9e0f682ba881310243ef45138b3e20f2204c09101260c2c2698189022e1ffc25d915909a60c2c2cc91a8863f1f9c18f84c30fe50c7e3f98487225a1ea42d2872e810f1f8c2638087195246d48bf887302a24af44374087997e203c04387e2813713c433640878c16131c04b8091010e025404985a50e621cbc3b787a90c56120446284c7044e07747dc8f6d1d52424418f831d013605a464083ff0812144a687cefb1dd205a47284d09857a1be43d9862a90b7167442d4d058122006c04a802d03f209aa681c091012a09a400585ab19353406248845699ff14ec67dc7790de932ce1848091012a0ab46594ce3861602440498ce299f33bdc0b48e4899ef398c73582c51ce533c62d2881099df468415d4ceb8a5214ea407c80f05f1339e06380c5012e18d41a0807c9993024404a809302a2027c6648e6f047239b2671c4d1030d203e407830b015533761eb858e99b30f5c2574cbb885210fa407c0c7005a082c65f8cd90fbe1f9c015801b024a1ffc0a88cbb0176006c8aa802d01263d3c6d98205042a203c7a6856b03f132ee05d801b22aa337465d82c5042a498266ec0910126361c0b78dca99b31f9c3ef802b00360494063802d041632fc04987ff057a05443778edd1dca497c162830299af0f5c8054cd5887e333e15e8ccb8df21d32055c0910056006c04980ab030133260488095012639a47d5823b1f59330e00d802d03e532fe062802b0291157e2af85fa997702440498f9b1dca05bc7354cb78db609aa659c5a904d132be39687790a71326e00d802d03f1326664c8c9a995b182c6564c9999323bf40b68e889937)))) (q (q (ReplayFast.packedGroup 6 0x305c769877309b235ca6aac023017a00646aa81650fae477c73b4d5581521f6c185830d019a02f46aa4dc1a36e06026d5c3171df5369e21088389ae7085c75c4d6da1b610844004d558566287c6394c7f819600940bc815a98e73c0c6b98a61842a404250fc019143d23ce06680bd073a0aca476c15b1ced23ae04681c70ce52336327833e8f5b148c1cfc0290032133c1c940a981520e7c267802300de384405484fb1baa38b407587ad17d61a8c1d6864d1c76382c71283e31c551eb603780711b82064407c80731be6033406580650f5a06dc364921f02be0fbc1618f271c351eb6065806f004a05940b38dce873f1fbc1d6806f005200641c9837f1c4907062fa845c815301bc0548e108203201c47640a980de0eb46aa80a91c5d008e01181c100de23341cf81010f5923367088e0f075e3852455cc731b99040601181c1020229840128019099e134409388aa916b01c40378dbf075e3712455c06f1c6636aa0e4c4d5019e032c038806f005200942728687236e11bc15088b4804701cc45588cd077a41dc0e488cd077a22ac01181c1073e436c79f8d931e3e18c40128019004e04ac17e879308a2457a0e4c8eb119a0ef40e448eb873e04041d686310c8e135428f84a0919b22ac0e0839f02020eb486787ad219e18c479a84d5093e114428f48b78f5e18b2455c3b70766070408080710fea11bc7c541c99d2607061d6802900320e540e483ad0381096e06680bd073a096c15941c9839223cc1cf47738052006422783928dbf1824315439f873e04040138c7f116e23ac36f87731156445c1de88cd221122ae1d680711ada0efc1e091071f1a115423288aa91d722dc1d6806f11d635b41dc83b508c60ec445584551c4d23ae039802711d60ecc1db8eda916f009400c84d1099e049a1cfc10109aa0e7c6d388b71bb2146c4754dd989aa0eb428d8d54916f01bc26a80711c5a38bc6e0850308ca146c45b4da79b4e1dcc6ec83c11dab085c85a4dd98ee6085c85b4da780e60ee41db9083042e430a6d1c4d50a390e7e1cf8c7f98fe368c7a083c11e7d368e1dc83b71e8d31fe0378da31b4d0e7e08084d500de009c63f851b1e220e7c36f88eb08c60ed445b85051bb10e7e039839f07720edc76a439f873e1dca6edc3b721d536c61e090da98ff0eb463f8e091dae364c1db83b30772443a6c9cd631aa30ef46ab4c7f9b261362475c07100de376c71c8dc70a0e11bc45b46df89aa01c40378dd51c5e31fc6e08465116d04061d681011aa23bf436f83b707660ee44758db1221d23ae4758d510a453c9e1a683369dbf33ec2a046df820223ac6a88efd004e1dcc76f83bf0782441c36f8f1f842a40e276fc3ad222e0ef476f91089e23095c3c94f038536085c6b94efd9aa223ac08083ad00de3bf47178e2d07763b7c7124efd80de0eb477e8e39075e3b7c7144efd80de0eb41da83b11dbe389a77dca2f25653b7e6d885229b9f056c6e74ed780de2fdc5f583b117cd3b360c881ba9cf7496415e4e098052006430085ff072d36c6014801908aa0e4a6d7d1f30d39366601280190c0204aa6c9c0cf00e601bc014868700f701ec3574d51820223ac23b8d51092639ea6b7c6091a11350e7f583b71fcd23ce2298d5091d7364c479810111d60edc1dc8d991b5d23ae4798e09100e23b406780cb00e201bc6b78e3d1b8e36c476688e9116e13dc2388d430c4e01cc3d4877511d616fc2b34ecd874222da6d8c06f1c520ebc71c4daf876636a61db910e90a70c3442948f39b2601bc4798d6f1c5d23ce4798d6f22120ef488b48f39c12201c47688f30201366603980271dad35be70488071ade23b26cac2c521f123ce4798d6f890622da479c3ad005200641c984530ee601bc0138e2f119b1b7c1cfc215073d1dce03990791ade41da1cfd03b078240e2080c10103933cfc0378da71c6601cc78e83ad005200641ca854b042a3c42080c3ad02020ecc1dc83b71c121dcc7978f470c623c1407180731e423cbc0388edf00ca1fd43ea8819074211ac238839f0c4e1e9c16381c9050209fc7a48f3323823b323ebc0cb004a46da3b9cf3d06d300a400c8395038315a469d410180de36bc704806f00e636740388d951b42033c0328d9903223aa46d68dab1c6610041d780eb0c6204041d0846b08e207041b481c9011e339c6d4436980de01cc6ce828104e636c42e78d9e8393064432a92ad0d961b541b441c180de36b46d0863100e636740e081c9058e366c3b987a70a9614f431388f286d3064410382c305f60d0c0dd42c7839219ea080c06f00e636740388d9500ca1f5c46382c706d209fc162923b24ce48e400a81010756155c2a98ef086d301bc4668db0858f1554140923b24720eac00a836b06d2499c1638ef18c4e3bae33d87a69d53119c3fa4da39b5a0ed46d548cd9b4644d433288cc91d70dec292854311ca23ac2cd85389c1301bc27d84211d5238246d54e678e4648e48ae923b001a04ea704c4fb1c1138fe01280190c9a0c2c0924e09900e399c2108ea91c1238fc03780250032009c5f98de91c723184228812503f21e4c2a491489da314a42cd853a9c133aa4210880700de38247338e389c1301bc2108e1517e60eb471f8807094611447688e091dbb1744326835305f93b460378073042637da754cd931da20ee41d98ea9084201cc0138edba21e) (ReplayFast.packedGroup 6 0x840fd46798cf21ee4044808d0b52169c0fa87c083f707ec3e0c8591d2d19e62d48679003e008411786e381aa1a1a33cc8150dc61664047808d0cf2165440646e38b521b8c01a868701aa08c2371c5a90dc6169c3dc8089045e07ec14288591b163a5410b8e988f731f046d38dbf0c8e147c40a85a90b32023c044808d0b4e364c84e90991fbe141c42a87b911cd36fe2d485a724ae0164047808d1b7e21648054dbfa4ae0164027801f0dc608bc1428859011e404c6f382172009369e6d380c324b9369e2d48da724ad21660f581e710b136d692f8bc49b4f00841ef4d738182030c1178b9d806a1a1a3e0c599011202346c287c11b4e078431c8b9d1ae5369e2e8808d011e402c0448eaf0b52422c6da80ef1b4d36d6044808d011e3abc92b804f1b4f08646ff47c18b521f046c9c0c104611f062d486e31b0a169c6c985d103ea02240478e9d0f82084c75d4d9588320a4406b4d938dc6495c00f804f00b208bc142808f1b2636546f382172025365610982151c0d364e8029053043237d26c2c41524b9165629585949aff15542b3880c9ae716a43f0424783da091a6b8c117058135b6248851a9ac3073410547b98f7207b45ce878c9aab0cb466a4d4b83d2168c6134d3b850e0842694c031003a07e264ac1cd041d31fe20c81ad0cca13d2478c1c711e131ce02e812c982f242c484848912311f663ec8c951f512ee62678458958b184c304860f1771298608991b691e70f04286842284cf03bc13348b5849622ae2a581cf03ed214e30288aa8dc7075437148399ae2085c53047ad882a13d23b9c10b23ad0e6e0f381eb13890b8e268839a85bb025c03882e305ba46ac2fd8379006d13662f485e10bde17d48d58287041911c604580ff032e47e21cfc0f31a390da62d0853884b7168489e42038a4e02a67758628804701c401183690152080c1dc83b71f29080e038806f1b8e0ed46e2402386d202a43d6806f06d201c45e1802309ca02a41d684710ee613646dd806f00e201cc6dc83ad005200641ca854b042636da011c3690152008c1bd83b31169008e1cf807100de0da405487ad1b6a36fc6e2806f06d201c4101802308423a246db825b1b76214c6c28c7f0d5636cc18681671071214e210802302de090c4298da684b7192c322864900e201bc272825b11e63614186816f10711eb60388073076e11c47b48e89042a3d721cfc3690f5a01c403780a908e20e7c7448db6873f01c41b4806f0f5a0eb410184e5015211c4704839f0c623b746dd8073042636e23d6c3ad01520da4238839f040618c41b480a900e20edc1d684711c1201bc27282030f5a3b747ba47ad86d201c405483b700e6085c7b4447180e222d41d983b71f150da63d683ad1ac21eb410183690c6220621b4c3690f5a11dc0548023022e0eb403986250fea34ec24f846f08e2133c22e86270bd617d43d38567226216b432c85bf103523b61d6849e919b12f4214843c915735fc32c4369875a0da4054480183e615323edc6010bfa12623e2c5bd06a223323e0c089011e3a923d6c3ad0f8a02a43e083b707720ecc3d6910e8fb305bc0b38e7c8faf201c40c47c581521f041db83b9019e032c3fa846f09e244823e0c7c11d5202a23e0c06f01520eb471c83af084238a43d68800894f17ac2fc82ee87df15fc32642038f8201bc70a80a90802008c0388dbd01f201cc6f780cd019602f40328dd30faa0644075842110021f1490f83ef02be04ec70682c308de386410186550d9606ec0db834302ca059c19f84a71b99080e0378073040637ba3e2c06f00e236f40c880731bde019401286c9247606dc13f816502ce22ac70647c181520edc0398e9320be085474490208dbb067c34ac46f027502a6054802300e61b747ed87c11fc21a5435582590f891aae05e801924ad1a560398fdb007a3a3406d87d70d561a540508237143e1f1610a8fd28d571f5c0388f5501f201cc7ed803d075a1aac10a811f1fa610d43e28ff3077a3fe23ebc0cb004a059447647c181521b7403982171fb51b76054807300e22b1436e87c103223d9410b8f708f8302a403987c11daa41da3e0c0a90046038c01e83ad00e601c41de8421036e1b243558c730fae085c7b287c120d91f5e03890ad1ee21f063e280f9086a047a36ecd55004601bc3518117017a01cc3ed86dd1a62416c6b684d10d621f0469446dd8fae108405483bd0fb62b146aa802301c60eb40328d7303221f641a881b70d92487c36e815e8fb335543ed80a90fae0ef46a58023075a35cc07c8ac5007a045c0668c1706861f6421a84d3023e062c35392cf24160fbc10a90288fb30eb401180a9158a1f5c1de8d550fb6352c6b980f9182e0d0c0c880e300de1a8c06680bd00ca00a400c82b30b52173c1c98d9321e6442c326827f058a1014268921908421f626a5c06f0d460eb40398029003233a46a5906c9ae701bc35180710052006462f8f891a97352c26c4c1781c600f40c89281036a0b14364821521e61aac814811f086a1f123ebc7db158a02a4011807300e2436c83b8f8d01f21f5c1a183511b2a4a023ebcc170fae3f2a60bc07320ee045c066814b03024b3c78f47db8fb62b1601180cb004a05940b38ac502b63f2a562c165004605bc05e807300322b148ef8ea2958b008c0b280a9077a0f040b78d5500de1a8c1d68ac51d96)) (q (ReplayFast.packedGroup 6 0x42ce0f3829f227105ae26d816aa15f462c15d50ad89b613744c04adf89b62b7a855c5af146d1df60f58f488dd31ba43be509f8522460a84ec2050ab5425e8c184191a011d463a8847499ff1054278475d8eba163a5b5ccff057529e626a8b6b1a0115062ce8a78870b0e144668dff0a813b3e1bf910f221a0fa47675095830a061c848c0570255422e1fc896ea0eb41d44af507da0fa2592840c0d50522026a3c4c10f0289129625287888d531aa438f507fa2fe12c283ec47b130541d623f897097cb12145f29172a0df0dfc21084852322233280ac1e7053e4052836c031006a10ca833c37f22e5414e0f38beca0a31ebc3c1855a9e8f13547a3504b82960612820cfb9191540fe3ac8ca4988f135433547338992311a1fcc42907ae12141bf8421087a0fe43998748a057182c96250298b4a1674515500b8b4a16745295005803e00d41c94c47898a12fc59e452d8bfe14b46234fb98b3a3ee2652c429194929c62ce85a514e12d2e2ce8b4aa007136c5184f51890e3d427ffc60b0c0e2a927fec1e70f692c2e5a7848b16153fce30582c895b33fcc56c4ff9853e0d1a7facb8908522d327f9c48b159d3fc64d0896d090a25f27f7cb2317622ebc5b78bab074216bc88e47ed80461fb2589cfef16263f4c4be4fef9fe23d447f74ff196662d342418b069fdf2c8c23d8b6e9fd3418470b821721513f8e302860b0c0e2b227f0c14305c93f7692e8fdb882a105c7a64fd58942115a7e9c481091625827e8c9650906260a7e7cff12202141c8814fcd87ae26227e5c0d509e13f2608f91d9036d3f1e8da917f226d3f1637c84c50c713f0e3028d08950b16742d28a849f7f12042458b149f7b16742d28a829f7316945344e3b884a38ea56fc4dd15bd3ed62128456894b4acc6bf87a7226212947b24faf822e342271dce3b08b93eb60f0925a9f5707440f94fa983ce0aea3a8c7510eb5096e293825a9f4b33ec6134e9589b63a527d1c4bf098a2e227cfc57709413e563118f938a6617ea7c8c2b30ba53e3607885d29f17138c26d8b6e9f1312fc5c24e8d8c0e18245bf4a5980be0e523c4c7891e8120062d38800948b079c53a4509948a120c52c4501899a131450844fd8636140428484fd0692353c8c94501863644b474687a70a0244c48c94f83898a13345064ba7898a2e9a1bcc5a706f121462d3925d07be105c42883789ef716a44284f75a33618a2635c59b18d6207a7b9c42b16713db62138b689ed3082c2b347158eee1c527b3c60710213d962d7860d0cb1301e2148c0697ff0e145ff4f5d9b8a49725c5c4bd09862e2a5b8c47d16e13d662d0872e999f333c2214f5789ba19627aac6150cf5156629585af0ab13d4e66788149ea311f42448b0e9e9f468c8964f4d8c32199a7a4cf490dea0aea7a4c5290ef214ea400c37910013d1e33385ad0b1d32a602c80ae86ef0ddc6544f438e5a1e147a0480190021a1a1bcc03500420de2400c0d5018620027a0c52b0b5e163a53cc5a10b4a29e279fc117101d20061598dc486f30de41b888009e7b15342bb83929e6b046c40749d5899a2752799c1b106e93c9e14d82649e3f0e141b4480f901e3422788c213068d3c0e08d91589dfb16746424eeb8c0e18a276ec657068d3b6e0f58c269daf16849624ed5823639ea765c6210cd53aee08d82bc8b2b16742ca4e2b9c562e92754c3770d0d3a8e2ce872e9d3b14a42cd915b0a753a6614b85d2951f2a3c5e2474782361d1a74bc1b11335245e0d889169d2b13745b14e938e0e18148ce48a9804622a2452c023114921fe011887e9d1b0c6c5de48a180462282744d181060d39f60a8830698bb182462e46e3806200cc3718234973b03440698b9c9c7f16bc5c6418998c246dc0c44e3b822e0af2719d2e70c5538ae23c8b769c1b0bf465e4e0b97a2174a054c52b0c0e02a22cbc52b0c1a165a704c317256645f41804e07a3021cd26ffc74b0ef537d61488b9d973a08d26c9cd930f992c4623e848916212fb68d1862c8f1318145f687889bcf1bbc15d4dd989b613745984dd58236246a6e7cec90f51373626d8efa8d07109c3414c6f98de385a6e3c02103f1371620b85d29b7f0aac136478b860e462415d45978f16165a517ca2f0c5515661d085588b2f14ac2d785969b4f0e0c8b94683823618243414bbd977a44b26c9c7ab25651e2e3c587889aff1cbc9684c3b80d230ea6b9c485090e2cb2680c6190cd52c4e242848708f22c4a65bc48508f22582655c48112e131de63b85030a1a32aa645c60510213216961862c990718244084c77994e141c6be4c7585ea34f262ec481102130b60e48e3e90e7134443946118c2230b2566c195159923ce07388f29843190465b4bfd81ce31720d0c06b0341053e073814e91d701ac4754be188562ff2530c4bb17c11e8e07587a28f43101c3d0479f84fa1e7a3cec03b0f3922d62678d0090b3018445a47ad834e1eb242ac1a702b514fe2cd853e902b130c6104747897a1d1a0afc06902bd19d607886748bcf022c0478c851906023463b92e918ea472c64585ef0bce35fa3e0c1610066310c0698687034a01f20e4c0cb00de1a8c0678635039213e435e47b9834e298226cc56109b119e60d3815c83f71ee40fd8089011e16a42d3867903ea3a7233cc5a70b5221620fdc5a90f72022404685a70cf2030c6b98687006a) (q (ReplayFast.packedGroup 6 0xc2c1a185a70bfe1934350857f0d3a0f84025900303e608dc15688510d3e01f435782711a8e0d8c34d8185241a479c15180f711d61baa801c30b030a3fde01a8031236e479c0698edd8d0e01f2382c56907f60c2c2d38705014638d42d385690e0a0ab41ac83110dca024417c83290656351c76e89a31ef63fbe58584a318fe42d46a14edd89460ab476e88a51fe2035c7bd8f8b8832350c7c5914917113b7683a8efa8e0b01642c0925687f73b741fd84d30e0a1b942d385ff1fee11747f785f50a993fde0be91989fdf01642ff8edd07f6134c382845d0be2098428f841b24ad3f562698fd49fa744ac7ea4edd8bfe1c141fd85a71dba128426984571ee717c43264edd87f6134c382817d0942117a6eccf8b16d213745c44daba0de292244fc5af113d33c623b8522844b08948fc4c81958a44721fdc3fb18e31344617c49f0a452d3e149820c967b0a5c2e54adfa146195c850415982b2061256ecc2f150d28ce2378c808b0303c47b343fb87f615a45a785810cb32b64399915115ba18145198cf10cb128ce0f3900314651606382856907f62d3c2c087330b4e1c142b483fb18e22d3a2c0c29b01e2173c15982891626035406884f5093216047f78adf09b637622c0d2b31b561ecc59e87191dba44142c0911098e3174c2d68b131ee63ef48da9131062e31c27b9cdab2382126459e85811fee0d148584b4f87f615a453acb0b169e29d45428c851fa53db618b83489ba746bc7fc4d439c7a431410b908499772c442cf8d7e95bf0c5c88145b79a86374a1fdc7050ad2169c2ff830d0b6e0fec2688e6f0bde15341ef825915be174a1fdcb1307f615141fd8531061a169c65d826509b21264372918a9977093c569c2350522174a1fdcb130b4e0fea40bcf731eda2d0a2dbc30d0dca169c2ff91991626169c29783fb8e0a15340f0830d0ad2026440b809909720fea2c0c37f15a50fee24c83fb15ba2fb415d86ef0df244c431c914f0b5a3fbc18b85b7253e16045c048178e660fec56e91ad102e052c0c2811717da0aec2db91590dee16043a58b5b19762e6a8d7ccef0e2546b65f6914f85760c5c377913118e12b7697a915087f7453c56e8bed07f51c162b48704a353188c85585faa17716745ae50b3807a01e2569c31715a535360f3878a9a6735346f18d3320013f4e6178b0521662e7a7e8cfd31fa1086e0f3821a89e712146b984f316552d3e85d8b4ea34f0bac8cec10f0bf53d9e8d285d2985f089c5dd470580b61c146178f66a2830c5c7ba50ab856a4672066c073019a450256fcadf0c993d9e2d391a70ba5292e5248a73090a29523e8ca4b150d196653a86590fa236ac54185af14fd1f468558a388cb3214c5418a7f0cb229cc7de852b0c1a1f443f14a7594ea2a1c5408a85098a3d9a8d3c70500b6495c8d2c0c10186172a51fca3f1fe1380e53984db14d535366a68e028e0b152c382519d856e00da8cdc29504192b7e8d7807c92cb257c243896495a72b7c569465f8b3a1ed232cc6590cbe183418b8afe8fa31f443b79131098a143c1f391b487f72eec1fd8b2e8e0b1c141b883dea33339bc17e857e8e0b1c14269830d0dca169c2ff82fd07dd145e26284210a2d1c1602d8705061a1b942d385ff072600d48cc919d04ca466c11a8e6f051e01f28cec2a7041a01ec326519b861a099464984a30dca2c4c17e8fe89bb313745b44b3d9bb22cf28ccc05b072600d437284d10ba60a9c106919189462c4c8c5c2fd22b7418481182151c2d0fee2ce842107f50fe62ce83f89a9b08641098dee8e0b0c342d3915b0b4e17fc1488705046a034c20b803517b201f46a65189a276256a8c0c42b09c646628bec4d3225600dc0908458a2a31ccc8a88af6a2db468c5ee4b0ba2fa45b45854add97da2b72638c65f18e22e5c26d8baa95bb2cbc1bf8b5e95b32b6456b8add090a2bda56ccad90912121c569517d965e2d7c2428bb0a2db12242438b24a2a345b48a850c9a19242a41a28feca15b0c5c1804b3d9666138c59e5075a15a263c2718982996f32dc83a4e03a09e34cc701517585720dca8b9c05f025545b657784db15ed45ae55a8aa7153641bc55e516789a22b428b2c107021217ea8b0c2b705cd16de15d83170b6d1bce37982baa2b7173c132515195de2b748378ad6a29f2fb45d8514996862c74887c421221d3a3615d86f90f663a328a1c2051755450603880cb067a0b92439c0d7014621ca7f0c2fd1fc13a3631492b31d192dfe3038b7ea27f0c5c89a510f86fe12148874e6f89a219326c9cd931cdd44f60518268a277253423e894ea27325cc23e8980a26725ec23e8988a25b44b44be4a4ba366292a526c48912e128fe51f848908fa290251fca4d090628fa588cb111612120c59b512d92da11ec4c54edf9dbe0aea891c4bf0e4144860f692f4a23f12fc4cb511d8c1a2df2889c2fd05c94436294858ea21712fc4084ccb9996233283fd07f23691ba63748248a1ff13ac3364f7388523dca87bc4d308b143d62408984a1e745e41ae4f4983da166c7a44fc7897e3f1a7dac37b1f6928be3028a2e916f22dc29d4ceb8b3633aa5ccc4c9173122de3bc88b6a197182c7784ceb8c4e44ec67550c188fa260a5c5d07f0ddd1d463a884b0969f2e2c5a750bf9a02425c27850bd812e48aa85dc4c309762d1285ac99909ae26323bdc72b0ef5) (ReplayFast.packedGroup 6 0x1f4e19287d18a62165a18dc0230636227c45046d195a609a22c9c5a704d609b42a682a70a6208d2252cac516fd0c96135826d054e08d20eec569094a0c9423b81dd0a45156e1138244894b0c9425287d10fa63efc5d686d10c0e4962252c1310ab63f44192c569026212945428593160a2a1c56e829f03ce0c922c9d053150229b4303910a894b04c4252855b8b26156a2c8c2271f5221bc2c845938b260c5c53a459396022bfc57782270b5e0f5c25f8592894b04c40258a37094928e68ec811e946f2f74452c7a923423ea2252cbdd0f5208fc4528a37146228e42ce84a483fb1a7c0fe83d4914b4b6c452870494eb079c6e947d39762079c3e94a4b898a1ed2522c347057608e41804a3b884240523e9c2bb0b4a3f123e6c21f1c111e0632b90188cb70c5c6e9455b947629fc54183170c1a14ac2d7865b0f961f343e991a10f021c6415d8f110ab524ce18b8ff891d707843da45978b4e165a452c14b022e0602289d0870a2640221b1c09706c51e4e3c9908d1d7a08f480b47938f2608e41218eb08f273a7c11d900c8e0b0c5c18146518d3e01f449986508e03169c2e946d1948a0aea366c0530d011aee02e818a8cfb02ec06382b28cb30a14118418981aa06220eec4d309a22c4c268813109a612e42b481dc89eb015434041dd94ea196418b81dc863722a443f88a5004644d418d8868854303448f5418981860aca098c04b0b4e0c2c09884d1030e062c1509291185504c618583430096169c2ff818909a6193433e8237055a0fe4901826903e207bc03e92e9046a472c3718681173a371491b826f0da246dc34f81310d4613d420785e724ea1aec376467d8b4e134c15044f386f21a1a0fed1d303fa08ec34e42a18bfe0c2c32685ef09e61b342a641898616012c2d385ff054219f432686cd055a480c134807d173a1b8c0c446eb839e08ca366c30b030e062c7fb87928cfb0a84185804b0b4e19f415681ef0d9a09a233ecb13054219d463082a10cea12e40f0830b009606040a591b7034a069c1ac86eb0cfa2a144d189b512fe422c4cc46eb936624c4113878a8cfb128c97185690b9e1bac0ee467580621c022c0cb6907ae2e02150c30b0096169c2ff82a10c9a17bc2a684f38392061c0c580931fee0414948805f00fa0d8e1b8803685470f7c29783710a990a8625c85a700960c2c1fc85690b020d5c18882a3161619f433a8a4b054213cc5a142a386c607760ee8a7119162ebc1518a7283bb23ac0ee8c088b032c4c2c0467d94e235fc5258baf05473fd45d58b89044e0a8a33ac487201635fa2c0c04b0b02169c18583f909720d8e5428c8516be0d8c5d845818b4e012c18583f90ad2160425186750b5a469404185cf06b20c4463f82d1226a350c7018c8103ce19f233ac5a700960c2c1fc84b90cea128c3828fbd1ffa3022382c8eb06220d64277870491d73bec26d90408e0b0aa41a882311f9e1bae6058ade8b2f007c01a8f3c8b03169c025830b07f212e42b48675097216042cb8c8b0296402c79f81808ceb1c1447586ea8b2f16049598c8b0f52402c81f8fb88b0330242c081dd854207745cd45818b02136c190916a8b030c8455a43fb827600343b843f9855a09b21b1cbbb165e0fe45cf42a387ae165a0dcc2f91c69012e1fd804b037221441fd85ff0b4e0c2c269864d00fa17bc2a6805b054638d433a925685470fec2ff85a70616134c32686e50d5e023c03e86510ad20d0c1a8869f241a24cc11b8265194a0d8c6498ff7252e1a6c92a814d04e64d1437641b987f617fc2d3830b0096134c3268acd054606e433a8bb683731b941fd85ff0b4e0c2c269864d09ce13ec979869d011a17c41a1816506a2351c34f869b244e483403581c70b0205dc97f82f924aa0b0c194928303721b2436292790ee2081c1fe8c40976f016471a9256959b0fec2ff85a70616012c269864d0dca05942bf82a306a21a7c273920d176e08040c284a125fe1ae494184e518fe03fc56686bc976f17c426981770b03152c22e42a38bfe169c18584d30c9a214403e42a19f7a302426d91bb0c1a07745db404b87f60c2c2d3804b0ad20a84268817b0546016c1c98035194a160233ed0af0cb516062d3858107b10a8e25c85a70ad21b942a68531194a0a8c1ae84d9093219f48ad4ca5855a28fe13286cd8e060d62151c4b90dca08cc1518b1306a21b942e983510622466c59e84990d9a3fbc4d146cd8b5a47047c542a386b21364151867d961628fc65d8ff08547128c151867d0d9a32945428c8515b9329660588eb03ce3022605c70525661ea43ac86051022402c7dc82ff194930265358a551c0636aa475c1e714e51c165388c8a8d9b388410a90688cfb380410a904c854740347d882ff20590a862d3856906160d0c372809102ca17fc32685ef039215fc328854d181601f41a8869f09ce4834382818504024bfc0c784e501fe23ac27d81b90d8e1b34903867d02ae0a84499823701460994151804719263022499d1d31b5d23ae99488ea8e0b302c03e916f23cd012e1fd830b06861b942d385ff00b24bcc38284d11cde152c273857f0d3a15a4025808d02ee08040c782f918c200c408181f309ca08dc15680690d3e0d64138920d25060ca4499422b8b1608aa382c54b0e0923ae58986b88dd72d345918b8906fe332c15d4363852e3dea025d2f300b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fee028812a89b31364648854c8fd30dc48ab42cd80d201ac16641838b52060a3ebc29504211f3e92d85d516d518ae08d84cb101d16d62678d6c8acf44ac22b45158c961162216c7830f9d0dbe1848c2a84b7133464241c5a356083a09bc40d1a3104d620084671a31033e20383670749032e0cf8abe8047008c3fa40a7865a0be2011c8070202032c01180a71031032e24088188047032c01182c300e20be47be40cb900e11dc40c842d014f008c09a813704b6040436f87b10ede1e9c3a786fb0f521d6411f91a10faa185c05380cf019601942788bc10ff619ac25d842b224e0c4415d850f0a22304c239840706de3fcc1808d6f038a03ac13c804923f110b612d84771032008c05380cf019632b418884f10cd5078e1888c468047008c06580cf09e106ce26281eb0b421ed208fc57b10fd008e0808bc10046096c080807100de201c40c87e50902182436f87ff0f521e9c3d887e923421d3c3b781b31a120aec3e98611009210b424e8435023e1a9c0f1920b0d1a01e46ee815f1b9110b60398d5306770854842425b885a029c12d87d70fea0cec23b81010dbe1e9c89887a923421894039807109420be428a84dd253e214c18885ad05de17dc2b3880a8a2b23ec15d81eb0ada23da216c51504b61f5c3fa8101019e032c27b881b08ee1b7c3d3874f2262182403884dd253e214c2d682830b6a18ac2aa8c071f1e11cc0ce842d2232039c3ea8adc8a2b096c3eb87f50a2a0cea315c07300e241ec7b5855108d619ea28ac7d705864b7a19dc47702021b7c3d39131019e032c27b85150676206a28ac4770202033c06584f710361b7c3d39131004601cc03884dd253e437c8318311175a0b9443c857110d10cee03984dd0c564a7a163c2c305f1096e28a80cf019613dc080807300e2206c3eb860510622f743d391310fea137494f911b210a3e5c770825b04fe11ac5d680f9033a04e4163833a8a2b145440d462b9756418a28ac515100e040440c860f09023eba28ac807022e231c4168fc2814f201c053882d10310d2e6a78f6c814f1f5c44d80a683671ecc38c87b10ede06cc28a80ed0695184607c842d08e9029e30880a70fd20c5c51746118fea1844310881a8c23206c3018625014e18ac3d386fb05ee187c3f4880b0fca18443308663062622748668555218d184603980711efe437c831846b10162edc3f240a7814e206c418889b0fae1844311880b10a616bc40946118c221f92418c7d7105b2ff4080425b80e601c484282c51f2d029e44d87d70202096c05386610c06187c310862b0f621dbc3d48775098a143c4168f4f1ef6008c0f3884b0aee215a416c879084221a47bd8577108a352c43b4821898a1cba053c7d70202096c44d86030c4218ac3d48759017a006443d83090616029c416886d10e220840a892bc905b008c301862b0f621dbc45f85110a1e03ac0658025236e1e9c3a783431e9e342402488bb0622064c46b8831105a10ac23a82c517c9235e039807102ce05bc67b48bf8976131c41848bb8c06187c310862b0f4e1bec3d8876f0f52235c25d850f01d622fa43dc6030c3e188431587b10ede1e9c37d87a911760c44262850f0a2203ac46b88bf0eb208fc301886d0856449c1808c130b1a21ea45fc74f0df61d6411f91a100ca0b241658205117e10ac89392bd057a0aec1808473058e0d9c203804904f211c2603c06f1c62155472048d790e2461446b48bb917619b25f2c07300de37ec7db807902ce4b8212dc61f0202120412d88be9177173c1ac489b97ca040212dc0231136180c2bb88bb03d6096a5fec4810fe92f963fa8bc189ae1fea5dbc55321952eb62aa8852975701c41628f7e96ff038c0da8b0ba4de01e2582c4d322ed110e265844291d301cc82d846f20c523962fb85e905d512b68d0867b0e5e12e471d4101895a040244ec313059112b6011889d0aee239458288e90a4e181c2d084ac960b008c2b8889c838307042a64aff8b36443256fc6351829207e2cd881e95bb01a490c4ad980d2399a3cbc3bd008201e234bcbfd076e45743cb8015000a1a5a155c05323290a9615582a501ad2b4e02f916f024d2b3630c8667052e3402562c49f1a79172630f85c90cd12a06264906694ff19242e94a7580be0e4a536c4ed0a3d28de2e28bc091530a2474c42ed89d60bb244fc331065e035a3e9c1b1098e1442358c26d04d60a9411a459389b6464a261c0a31b7d11060498091030d104e2618be487df03bc92b431b897a301a0f8c48912c1077618586b0826310a4220404b8ad2012a066c431236d012e0ee830d0262012c2d385ff0826164c0f882fd019a39bc340857e819b012c09881dd061a0fbc20982fd0b2607bc0f884d301560c6c0668fd2863704c418d81dd00960c34209859303de0fbc05581f109a63f4a209c1dd061a0fbc02584d30712169c2ff854b04d609b43268c93083e0f7c03d431b863622a21f7c56902620bf40ee830d0096169c2ff8413113e07c434083ee8da3062c0c3810518c1104e09882fd03ba0c3411b804b0b4e059426887d303e207bc34086d10496324451b829b0946173c2098ad916163fc43029140946f0f7c92e803318c228da3e9c30d0b4e1f4a51bc0d31b81104e84990e520c23b1c70b90ef04f2071c2c584129143497403e489f8b26169c13580950bfe150c2cb8c230c99) (ReplayFast.packedGroup 6 0xab415345e185fa34ba153c5fd05fa34e212cc5ff0c0201841cc416385861e7a0acc05f0259039e15680e6822b0ab412c80e78bfa3832059c5fd055a0bf45d280b301c6325a059c025005604545e883fd0166040c62a810518f6065c0458ba50bfe34a465e80f70062190c3228601054e0ab40738129030e093c67e833d066e17141618d4504fa2b7208ac0b3020617fc6948cbd174a00c415380e7035a35040ac81151a5d05662ff860102c504565d280b30206325c0718c5501ee0454344920b0dba34c208ac7971a71039e2ee85e505d2082c10a8cde8167009401580310c8617742f286450bfa178c15782a7055a0bf464c85e1022a315405980d702b206941748d2b041632ec1628cde816717845d282ad0bfa0bf42ff8d29197a30f469c80e701ee00cc00e80310c020a9c6268397016517862fe82ad05fa17fc6948cbd1932042c2ff8601157e07ac43540b387fa17fc2fe85cf0afa316c059868905b21e5c1db8d56816717f42ff857d07fa482c38d8c5f0a9e17842ee8f69058604e4059819f033a16f45178b29076e3542594c5ff0bfa07ac5944c5f8a9e357434c8d6a98b7153c62d4c4d974a00fc1fe80f70066007401885ff0c020a9c1d680790d12482c1cc85cf0ae208346728c6d18be31342aa8c5a99cb08546748ce50dba0f8c67a841519d931d62fe8c74993317f417e8c30987b0ab423b86430a4630f22efc0e70bbd080e10181f0987b17fc69485fd187a080c7064ba5803a0abc1568dfc840717fc2fe8c99040611f40f58ba4993317fc2fe860108f2120464c4c3d8bfe07c46148c3d184a14348f74dfda2aa377a6fdcc93192209aa6f4c3911ab1377e2fe82fd17bd308601a8021184137762ff86010721374e07382d90f2e33122ddc27d0b75373e1118ad91b9300541d24935862e24d26e2c0f3010522fe2ce8fc68fb31f6445f4835899a12fc41a482b899a13244154dc18922148a6dfc4d11a3d234e267849117e91d7625f84c511a50b56048809505a912be1eb859d0eba12ba6d9c4c71e6533e667c8ee29b1f3a0c7cc816d1ded363606480c5092613c26c5c42b096133260b68e84913739dc44d48e39b1a238c6c582391b1d238e11d823d1bc1219606380c501020cda421c8e310ca33244214daf805e006c1ca4daba4720e9a6c6cd8d1bbe090c6fe4d9783d6373c9594d77806a00cc15c4d6f8b522b426b6c4d306162b7a6a9c59d099a1cba3bec59b0ef9350e31a861f1f2518de31b8bc09a3f18d43264cf784d6336607891de98c317fc6304cbb8c0224e408d890698cb0edc6b34c5b98ca317c62d80e70d3132b62d087ce9947039c0728d1e993307ac5a94c838c16496a640c1eb03ce29ba630c25903e9261e1fb8d38840717fc30081eb168d07c62fe898b0c0225c4630843703e215c4101898698c317fc4c24bfd8b462ff2101c6070405141623b8c77194614142868d76988f039c3cb4c4183da26a2615c39117cd268e83a90b513450c1e11383069847185484e4c0b862644a41a3821f1e4d3026051826c808b18041868044980f0b9c17581a9234e050a5fec1ed0f9d2f966f483b920712ba600f8ae8978307ac3e74bb78b42266a342c3210c16461434292b28ca318fc31d82650ca12eb607c81911f912eae268815a96d7191c32582688acf134c2b343ef809e0fba51cc05f08ad21b62158cd8906328e4418886c9607134c22e4abf8c8a190c0c24a3982de21b247dc16f02ce39aa47bc19301d61a9246bc2910469227630a82051139231e463816d02ce3a2a463ce7502de3e8244dc89b1cad21de43b8e4a917f397477a81691e0d22ee77681691dfd226e78081691ddd21de77281691df121b674381671ce120c60b68f9c8d8f07ac0f38a288cf3162c45142d9807e01e2163c211041a0b648d540438086114c41641bda2ca049207fc0ff02ad028618581868087037443682c70132077443b8043086a13ec1a18831113619e448681bd12321b1c92880a1105a124443c8908905b133c29146798686133c27d84350926465c28e867910e236cc0c780fb1059226e27d834301ba21dc021809903ba0b1c267890d037a1b24363926d24a200ec0508879123221ee249852290f3120c30488a50c4d21de16384cf0a46124c04c81dd0a4611dc4868d6f1231212e0ea82288cf3133c28e867908b11f061ca803302491d463e08200807700ec03c43e1961606ea163c86d099e180429184910926114c16383e10ea216a404f8a488ea31804267886d0a4612442498453058e0f8428f816f02d2059443c81a70ea216ac4254751899e148c24982c70ea10f860b783e122be1d4604f8930858f21b40b784cf0a46114c1f084930a3e180443b87510c9a0b1c0b28327834e310a163c16f02d2037404c808906863bbc7798ee900da10041a9834d1dce326413a81930caa4cb416383268ea321dc267852308a6124423b851f10da1d42425c15b003a212a3a8c59902e21d44641898c8ea313540b7817102d2059406e834309f621ec6cb88790076258403c89630c121a3421587510d963b3243dc4ed188521e67778ef3076e365a43bc16f25b521c60d5814690db133c02a852309221a02434c08d011639b2418c0f91061212e0198394908b00d40199174906306440b78043105b28e40dd48139aaa0202405c0eb1605201e0ea828d0415)) (q (ReplayFast.packedGroup 6 0x153c1d48e430286051c15b810f165214b46948e48845709f411541d795b20e920d1c9871c9d06360758e4680ef395c72d80771c9601ac0c681d71c8606a40d181ab1ca6391472f8e4704fe022c07584f71b060edc62d44f789ee1a52003c3af000d13de72d81d71c86068c722808b031a01dc725806b1c8e03ac0d48e5304fe06ac72f83ad18b5075e72d840100ee392c0c68e4701d6075c2378e5f035a069c7298e4518a609fc1628c8e83af396c723840101d61a5c6c181d71cba02fc68e41d79c8e396c07584f700ee392c36e81d709fd1a5605f808283b7076c11a44ff858a394a20ec0e91c8d075e0c681a9034a06b47218c530d2a397a09ecba51ca501de05f80d100ee346c42581d7027a01da0ebc0d10416007c05f915500ed04f609e854f0aca398472b80bf083a39541618e471cb6103c1b080eb075e30ec1d38e530e4606940d6915d18a6032c72f413d817e034427f820c80ef03446c18077191208447248b291c863944168813c80ef360c033818d0a9e15947308e57081e01dc72181a9034606ac7298e451cbe391c14186570116038c99740778aca398472b840f1b06075c03b8e5f035a04f20ebc0d1041607347248e5103ae15bc17a41d79b06394410c8e4f06a204f60eb8e4680ef395c2378e610a9e0634161813d0d6e1c9c1d483ab00ee004400a8add050609f45f78e52875311bc1d441d79b06038c729818d01a2019c0eb82c31ac2201c1088e491c9a159472b8e61081e308493682d9076e396a0ebcd8301c6394c0eb8e490432393c2e78e611cae30ee0c68283081e30ec2378e5f034e39146298c8f81162b7261dcad91876023463dc0111c9a0eac2a78c9283af360c07180d1039a322472b854f0aca39842078699189e39520eac2c3041504ce0ea8e4d011a07347248e4318f60a4c2378e5f035a06fc2a78c01191e075c72c81331cb5075e061820903ae0a4c0d68ea91a860d02647ce491c8611bc72f81bf005a009c00f80d7082a396c72c81330ce745546c1413386ce01b401f92ed029e1c7c099867298f7075472681cd1c9200b4013827d1cc231ec0238e5f08de395a63dc2710b62393a5f7cbef1c9919de1538e4689ef0a9c3a086b682930a1c648821116523922026c04d06c203ac200806d0e761d0491c81351a320e9c72184630a9e397c64981ab1c9a02340e1827d0cee1a9407b82df0291081e2a7828d1c9a02341438e4f052a3984034826f191e1dc43b186c50b7a0354068864f0cae397c27b84fb1c8e0d140dd413f833a01a4162800f2476499c93c8013040d003e006800f027d31b614989651c9531961a287710d8a0b0c16b82ff1c86391456e81b501ee30f216fc1910326390c16f8e5298bf04348ce45b19cb6317c72b8e4701e6360c0c8808d00ce396c06c80c3017e0edc34b846f05b2397c344868f24da1dc43a08c2104fa394c73086650b6213da62fc4011cad28f61a88a3c98b7100c8a643fb8e761ce490f83fa98ab025c72c8e5b0f22395a626c06f01e6035a61ec16502b530de0c982750ee13086046827b24752ca610a8e5105ae392a425ce5105ae390a3c8c84b0f22393a4c3c5cf1cc1212e20f8c668f231e440c8818f1c861eb68e28e448f231c6c036808f07fe03ac3b887390f2203ac1538e5c8f23344c633471b84de09c413982771c9a392c4258e6089bf0ebc72a8055075a1a021afc35f1c960734076871b0e721e4491c8763081e01b41db842309be153c6498c891c9a0a4c6478e53033a390c10785b985ae394226fc3b7081e1e5497683a9130e396426f87ad1cbd161e13e85b885670a14159824b1652392c7248235042a161c6c14c11882a3aa25f7c807174b0b447284b29992615bc17e8e50958b0b0c7268c371c8925961098e491cb60d7e2aa840f01da085c6c191691cba391c15383b50e7648e41d383a906be0d9c2318964957f100472d47ad88021eb43c89239157e0e9a3d6c18d04ee03b420085bd0c9e2afc1d392390e76108c27d91570f5a00cc7228199032e394c72182df02912afe1af9156930f0d9c72c83611caa004413b80ed080201b43528741130e1fa472f4a2f992639324c3c7a31c8d259672c91571cbd25760c681468ac72fbc181455f8ac6157a4a4ca370ba524d649a8da91c5124d61d783b31c7124464b28f5111db122c4ba48319216244424389188f3f20c4687479d8bc60c4c4ae45e3926a25220dac0e3036917866ea897e8b2f248c08d89048407319c79c41d983b23d141f68e5a83b30fdc1f18e5881cf00d40ec8597073102ce05980e7055a17846ef40b381660ab42f186010ff6190c2fe82fd0952326469e8523040632f22f0c79d0ca6344c2f0898718211e762fe82fc8dbb0644233813c8bc7039c1568dde854f100428683b50845039e2fe82ad05fa039a08acc651ae9039e2f186430a46180405981150bfa325c07385e309f6190c157851f261231540c888ed01c60b6434686cb036e059415345e3822a039c0598601055a424464c82031a7a17f4300849c854f1b848ef8d2f004234e41ef83e31a69045615685e3022a0ab411b879d02ca17f430082fd025232640b78c96822b17fc30083ad022a09666b183b31bd104562fe83ad0c020ab41e082fd1589039e08a82ad0bc60a9c08a80e704963084156825907ee17862fe85e08bc717f417e8c10854f) (q (ReplayFast.packedGroup 6 0x3e0198e57001e0ff42038468801f391c06581af17de003c0358e43027a03dc0c882228197003c0658e4b1cae01ac721813d17de033c7308555027e394c1448c6d1c9d033e00780cb1c9601ac721813d01ee0a5c1488e531c9a06741628d0a801f2fbc0358e4305a6032c7258e57028e394c0078289052e393c4b28e60801f043c0358e430196392c0678e510586051c7298e5708ce39740078e5f00d204f403b86a50e2208140898e4f147a0d4436e8e608227084c10b8112819f01ac721813d01ee033a0a3c06b1c86032c725813d01ee0b14067c0cf035e2b72089c4df1c91043e0078e5f0066023c8ab8e58819f033c72780c10196392c00e810e819f032c7258e5700d6390c034813d05160a147308e4d0aaa02348ea88f08197003c72f80cb051a3934046813d050e393c20e806b1c8601a41498e53033a1dc436280d500ee391c1a2819d09e213ec0dd40cb828e39140898033003a0094015803118063004105820d0ac246a2007c031001e392c065829303aa003c725806b1c86067c72b846f027a03dc5f79267011a0f6a065ce531cae03dc0358e43019e032c35b8727243e003c725819f08de01a409e8bef24ce308463d40cf801e392c1148e4f083a0b0c0358e43033e00c410782070415003e0358e43001e0b140678e52801f395c0cb8e610aaa01ac721819f08de04f407b8bef001e499a067c0cf1c9e395c0cb8e610aaa0a0c26a8077058639441a8833f1e9a0bea141ce5700d6390c07b82850512393472982c50506032a0cbc0cf1c9e0a2c0cb81af8062023456c419797de065a067c06b1c86067c72b846f027a03dc20e80cf1cc2088c018808d11ae39320cbc06b1c8604f40cf8e5708de03dc11141479cae01ac7218069027a022c0cb846d1c9612ac7278341083a153c0a38e5f08de1034352872707520eac1d683611caa085c27a8d82828f395c55f81471cc2103c7298665035e01dc9a5808b08da392c0358e43032e12ac727841d0426392472b813d01ee499c23382171cba137e8b48d828957051c730846d1c9601ac72181970116395c09e80f717de396c2008e5114662b7472f82c3058a28f47294341828e39840358e43032e022c72b8069027a393c20e85850d4a1c9c1a084170832396472f8e5b06ce11bc26f83a48683393c20e806b1c86065c09e808b00d21614352876508da392c2ab82c51ca60b0c0d781471cc201dc47e8e5f0682395c0358e4308de065c019864f09d212ac234458580d6390c2368e4b0aae0b1472982c3035e051c7308e5700ee103447e8e5e8aaf395c55f8e4f081e394c20e81471cc201ac72181970116395c09e80f7004a00ac933846f1cbe2bc4023440f8b7206be0a381af1cc1051e2368e4b1cae155c0a38bef1cae11b4725840f0aaf2594727440f80d6390c2368e4b0b0a39441628e531cae103c0cb813d011601a495687630aae155403b87c48b0b395c207806b1c86065c09e808b01ee2b722abce57081e01ac7218197011604f407b82c317de2b72236c03108da0a4c5d2820a8aa7199420d446d9ca60bfc1edd2e91c990b4e0c88e46850747844784229850e00c40ea410f842e19ca035c06b021e39840858e45035f0a5c72982910505043e0858e4500d6043c72781478512394c1428282821f033c7258e5105ae051a067c9651cad01ae72b89871ca608a4725806b0f763982035ca2f0066042c086810f019e00ac012807701ae300c60082291c96157c61d80d9130e394c0358e45011604f407b82d30cca397c0cd86550d4a1afc3aa81af07b611a63438e5885a701dc1a082d31ca10f6e0cd836709560f6c0ab858d0b0a133459e864f08da13a2067c9871ca608a4725806b02163914045813d01ee00741fe8bef1096393472b87bb1cc2106420b8e5b1cbe39640cd84ab09be0d9c32a923b0d4a1afc91c81af02ae314c06783db0aa6155c23447bb92ca39443dd8e4e88d311a42c28c4a98b7105472c4c5387fa030c1d387951b060eb403f4c3b957e395a5f7c18d1cb52b6611a8e4c930f042c72285b9806208d4141c2ff1c9908a62dc8228828f01dc0a342298062082a09ec98704de00c4105898704523984141813c89bf0edc26f8d828453261c1378031045128be4258e4c930f392c13c8e4d04de212e01882348f5b065462d46dd867e193c2de46999c961594649452d833a01a40c6852d0d2a1a24936871d241604e400a8e5708021e54610854f145d1a560c685b180f20edc72b452d833a0024002803f0272392435b8c910e4e153c27fc7951cad13de202828324750666729819d1c8606643d642dd80ee050a026ce57075a0b742a785551c960f2c6488e5d1c9201343d142dd9cae0d8420083ad074e48e439d87a2856f395472b8361080201b404b83ad031a01dc20a85cf1cc2391c15b806f01e631349ab93390512392c7268e530aaa064c6d58c20856f025c20a85cf1cc2395c72a8077180630046c1827f0a9e15547258c91050e4d5c7248063192634ec1068e4d006216c475482dd1c8509fe200818d0d31058e0718078829305240ca8e4682930edc0c6840f00da09f404686550d4a4574393827f02c615547258d3b05860524721846f1b92032a0b1c08d04fa103c13f806d031a4ab436a86a50e4e0edc03b83a91c8605247258163028d09fe036818d0d4a1c9c1db80771806) (ReplayFast.packedGroup 6 0x3602159c3130606059c5de42958c6238d2148c5a922bd0a363008c1e812f025c88b40b7861202da142c11b08850a0e299823485030a042418a4c8503257c23e896084ff32dc83e897484f7023493e42798cea31ca11dc2e905d60a4c089422b83d61ed2114c1ed19dd088e18b929e840f45e400641d583ea07e42d49302835f0f1c1c841a3852e06b433281a3035e075418592910315075e248812a83ab0a5c0d688c0838f199420c8b3c836b06440db41af81420cf20d1c4d118fd06662b287d68133026411d8512832f245408d8978831b202c8ec8ab2829f16842ce8bb4829337645d8410f83d6043c16040df8b52037a0a3c6e90a7504fe5c98e3f171d04ce304860716ca04cc2b48b62826718245e0859b16cd043e67d853c81ef00cc01081248197032c4d0897d08f2262a067c1a719fd032e06590c112e9032e2438caa816f0ab41aa4097926a0ef471740778996046c667406b8b561532026c5f70bd20b9a01cc06f078e45f2008c0e90099003e2f183210f3900361858358801303ac1be4005800a002472582730502068a004c005016e00446c180091ca609d47278e5b01ee032a004c005016e0022002cc3b007200147258009974a01ac721800f01b203040088d830416084472d8e471cae04cc34b4005807201ac721800f01b200446c18067042e08547278e491ca20d4472d8e47032200343b8923b0d1248e403b8009000a2b7410284fe801b01ac7218e47032202340458ac5001901de00780d9002216c46c1403980d6390c00780d90022360c0338e53033a025c7278e5b00ee392c16282150072392203bc0971c9e01dc72980cb8022360c42e8e49007e003c0358e431cb6067406c8067100e3934610926d0d29025e03b80111b06086410b80971c9207347254097801e03040088d83042e082c725407780ee392c72d8011001e03d400880f71b0501de161806b1c86394c0ce800f01b200446c18067042a085c7248e4f1cb600e6006877115ba1a2400285b0801b003c72d806b1c8603640088d83011a0034726813910b2457472a868d0f2d003e04b800f1c96004410b8d82801f025c72b80cf1caa00446c1809701960a3472682931ca608647248e5b06c2003c01c8c94801f00446c18067001e01dc2a78795028648e40878e42819f00446c182191c92073462740398072391a065ce5b012e00446c180771cae1004065854f0aca398413b82191c9239441af8d471ac20b5c2de8e531c86195c0ce8e5f029e396420a90bc8197025c0088d831912086472440979c9e033c0088d8300ee396c04b8e590196393404a93571c96319c42c82151c91032e72b813f0022360c72d80971cb24bb439286d50292032c725827911e2051c0a782c312ba390a065ce57027e00446c18e5b012e3964976871f269a033c03b80cb26ae3984049827d0f4239140a9814e8293025c72c8e570022360c72d83b7019e01dc0a48e4b050e1d5c06593570ae219e47304149827e00446c192ed0e3e49240e38279029e173c730819904560a249934147880200446c1818d00ce39441a88e5303320b14610927911e1025e0678077012e4d5c7258e570022360c10a8e49028e0ab450f9178828f173c7308e5b0022360c10a8e49028e39340a48e5f027e1fa413f8e54828f0a146a440cf9cae04fc0088d83028e191c32580cf035e173c7308e5b032e392c6fd85710ad206d472c84151cbe05241598e4c836b00446c1818d25da48e439d83e31caa0e4422786771cb9065e11b83fd0022360c10a8e49049639340a481c7032d06be15680cf827e173c73080111b06396c1db818d03120ff403381b51c9606bc7248e5106a2391c72980cf0326201c72682d924da30820dac0111b060edc1fe82811ca20d447238e530326053c72c84151cbe1e8c32b932b0e7d06be3788c90828f395c6018c01035e06242e88146835f174411b813f07fa00446c18c031802173c7308e5b0c9a093412b8e4d1c92070c0a481978b0e397c2c58c5a828f0e74728413f8b9e398409f8e4b0aaa395a09fce5b0a9e324c72680770b9e398413e82870eae395c0088d8307fa06340a48e5f082a39641b380111b063244724803f050e08340df8d3b00ce300c6008b291c86394423882c70f723912089d1ab0419013613b923a8023395c09f8e61009a393c38d8e5b031a391c0358e43032201a420080111cba0f2c8b48e49028e48ec91c81130426392a0a3c08d1c9a084c34c4011880206441da8467028e00446e7413f809a393c38d8e5b031a391c0358e43032201a42028e57027e3974153846707f504fe72b813f1cb5051e1da8146809b391c62a8197009a39820cbce5b1c8e01dc0cb8e570f223962026cdc5083e395472d8e471cae01343c88e5f056e39620cbc417051631320a3c19108ce075a09fc3cb1c8e1e4472c80830d02030c09ec0210d0d044e20080831a261a040608e55003e0ebc1b0820d0a9e0e9a087c18d05260a3414a8e531c9a39840ce808d09ed00e672880391c9e033c72d403984f6023416f80e300e6019c0078077043239447248c65039a043c01c807902263954030813c807301cc00780390082395409ec3631cb2101c72b410f868a043a089c3b31cad043e00780770d1a1b2c17f81b5187a391207bce51019f0b0c16b82d11c8614b472940cb852a15943ab406b85ba)))) (q (q (ReplayFast.packedGroup 6 0x19aa355c32d10ca1aaa40dd1e7236e2066276866a814f0034053835c8a1314242408a408ff347140c247f5988a06123f7c4ed06b21fb615881f708ea43fa3f2c9e708fa27723eac60925891e7607880ac8eaf33ec1b4401980321e72378c0190de10eae00c83aa840f0064103473f8032252236fc01917a9159e00c8566854b006415246ab8032227a23ac019146d0d8e00c836288e700648be4469803242aa206c01910e50dae00c90f28677006462c42c180322f42023c019008d07de00c917881af006406b4037803200da0e4cf8d015904ae39088110eee175478f41278582467a08fc1eb0a4e3d546f340bd80320bb47054073871e21f422e407198be050a00cc757003101be2d0912280cb0c2c1ae401980321fb2014c59d19b9009e823833b1c7900961098bd2804717441ce4019804601940e4807300e2009418482ad0b520a3400c840d08d2457c08f806f0bca177417c885f05de2014188832d09aa11ca00cc0650aee0c2405e801909a2477c19f40258aee04ac26784d10d5600640148399004e07dc012812710be215c7878f1307ee0012037c07300de0dac23a8d9d0426367a23ac21504323c5a095c12b08ea00640128125004e07cc03281c90aee174442b87bb10be30a41ce8f0c88eb0064012812b024a009c0f9857710ae0dac3dd885e8257019405e802500321eec095925703b911ce40c8efb1035103603283090392006401386db1ba10dae039806f1e12366c10b8f0a86931804162c4cf1a3d0686171925682bf08547b040658fda15ec032411d88020e9208cc5ab0089019617e806482030c3413240e58b3a4b1205ac73f1f0d01963f680650fde1eec01140658fda1d5c08087f90046046408e811b075a01cc03884fb10b211dc40c87f50c121b7c21387b30e32019426a815f01ca02d44748f62816b01e434686cb0faa01c40d080b5081a06dc7bc82c50691039607180e51c65068603c868d24da1b2c0d08349063306540db415f80e201bc6de846f1c21019623b86df0f661c643d3874f0c121f5427d807300de11cc23a806506920d1c0c880e9036e1b24362926d243e01e40af8def1e9e432c1b58c8680cb1f5427d807300e201bc0328311033a0b141728def0fca0c647ec905f01c6100455b485989f60eb440c88590fe90b16039807106220b1417287e490b301c4037860908fa3df470b88590322038c58581b690b301cc0378e3305363fa23fcc4350eae009400c87f910b21fd4095847d1e6121663ab88188ff311dc40c84c9101d186e30d86328eaf15ec3f6411f80e601bc699410190fe04042b8888e8203047c03981010eae1fe480e90010aaa409a3fcc87f0aee35e23abc019004e1d5c43f41018ff201c408f807302020c4417288670b5a181c43f857711160814775852720a104062d687f90c0e047c039807110b2219c172885d0cca224429588830046040443f87f90b6a22042138ef082031fe423b848108fa040444084cf0a3521763fc91351129216643f811f040a15dc2e78d271a6d1fe643f857b11251f1610c8df88f871cfc7c2411f823e0bf23ddc4cf1b8114ce14785328f43134c22f479d8c02459422683aa8f2f306457f4791844e2e8a0b6c79119f105a63cb816d02d23c123cbc00502ce3a423caca0313ee138c50947919b1e05bc0b38e688ef7133c2194765817601fa11cc2391d351d8e044808f1cf11d5e2bb81f88eab119c23290b88e7f1cfc237846521f51cfe87e846722051c9e33484f88e4b0234047909a880b100420283ff22291c7e20284228e3716845464715882e1a1a378c0951b291ba604587c286d3149c1b446dd89b6135c58a46d5a346189a35fd30905dd1ade49c894708fa24ea358d1e703011a66046827124751a5e7e8896c83d302340448eac828f168c14f81e9028d1a5623184651f0119fe0d38415236e00cc343467983d63e946e546778b4207ac76f46738a4e1fe232ec30d123110261c184088be719ac3b784d50fa516ee18b85ba8bdb16744f845e38122002a2dec8a906790a5e14b833c8b770d2433f92b28b7300cc010812c8533325414c45b182a22e2c15e458d823625ca2c3c97d023624622c2d1b524be1c122b0c1b11ed9156e4bb859b12f5155e749870486c30d844cf453d82ce3db2299c5ed0bca17cc2fc81da828304340a0452d8856138c23944ff9bb22e7a160c5a10581102e20585ba854f03ac15344f78c1e3d5a274c59f0ab5137e25f886c89870c2c261446d81a211b20bac4cb02e90b7e26782de800f100400341fda40607f201dc0db0075060e1568182826f118c09b44438c4a110a1fcc5a907f112ae0448868855701bc15544a58b52329223cc3090d610c962d4832488e3169c79e43858b420e12123c5a3048d11b6197908088d3366461644438c0a12921fcc30907f11076140912c881f0ad47ca43fb961a2c7c26e8b1687b707d40fc81cf16d50eae02e91948753016c1b88394869f0d3c3264097812e24d41dc83b50762389a04bc09707520efc1dd8e2c8753441c1e08e24812f025c884437d9c6e436a149c29304210d8648b895886bf1dec57043458b5201121a0c5bf1aa90cfe2d482ad03aa0fe2175cd4b0e2a4a92173c60f062e4a1c6a7865c85bf124c22c42dd8982054483f42d389a2148a161c11720950b062648bfe8483132412042b78bfe) (ReplayFast.packedGroup 6 0x14ac2d78c228873167444a44378b5234121b2c4c525890bde16a82c11812035a0e0c64b0c920702166c4c514050ace372841f04d90796266902a80df14a429c8fb50cf5005e26e9186801f003c4a2800f05662624240899f165225ac899860b0c521ea48d087ab057a045c469899500de269a007c2b30c4a003c35b8017001e0acc49d84830aee24da00bc00f128224ec3048017120e166c96284c11279005e00782b31282166c23b8017097e24f2054c5771525005e56c915906f6045c3d0400f801e0acc00b860b0c521eac2bb91b90b3e02a42419123130102a68918962802f003c159860b0c521eac2a0801722462642007c00f0566079417b860b0c521ea48d082bd002e21ac6a98625182e242c2b684370152245200bc60b0c521ea48d082bd19061e9c37d82cd1aa6005a17bc60b0c521ea43ba84cf08ee39ec08b845f06f6207c17b88d31aa60bee486848312110bde6a9891283cb1894007860b056618a43d491a103ca24444188ebb12ea131c81585770ab5079617b84b903c9003e159800f05f6182c31487b30e321e9c37d87a9047e4684186816505760af416681e1002e0d942d58c0a86cb25dc21c81e58b3a40aa00bc0490c521ea43c38529180a31ac0f28c1301fa0d9400b8ab285f7182c31487a9234211dc26982f70c020af408b8bb90be20b8a17bc60b0c521ea48d0877508ee0af408b845f1fa22b741c58ac4801f189415991890c4a0bdc17d86010ec60b8c19c800f1a590bee4a98481129d0ace15989450566256430586270f4e1bec3d491a106261762159c2b305f6414c48e42fb856618b43d482fb1aa6241a17dc2b30c4a0bec44e894111ae2e9c5208efc913b14a42cd81eb116d176630582bb1eea084c7f9455d8dca208c0c542b3916a0acc5d8855d0c16189c3d386fb0f5215a46a9889d1229157630586270f4e1ebc3c18569129e252c5b889570bb208141d0855c916b189415982fb116a235c2b4860b0c4e1e9c37d87a923422e4c7d4889d12592e4e30586270f5246847d4891e91af13442ff830d174a0b8c5de8a1e916b2e4c45a46df8246048436f48b5856615dc31285690b4e0bec46b9023116a41845e9cd3b17a31f5c2e948d7856615dc46b4bb18aee0aca5d3c30d09fb134c27e4b9383c2320a45ac2150426385c6e290a889fb15dc50f42b397262ec427e860b0c4e1ea48d082bd047e0acc48944fd89fa2ec4305859d155a204227ecbb11726182c31387a9234213f47d4892a89fb189417d830d0b521d8c27e88b5174a0a34689857e89fb3bf45d384fd13352ef61e5857e9763182c31387a90eea07ac76848b589a60c342d488b4974b31d469f82e2916b0a342f8857f08ba22d44114b938efa25525a0d12316812e2e262902a96e3255c2958f548ec718d41a2471f92263a5c4aa452d81da1c7a0e6c60f0a59039e0e680e6835311340d442db81161d8a0a0c2db02812d9e31f863d009e01440c5403980aa00e2252c3090949026614d809896cb03a461b4009832a0022073c01f01cd12be25f84ae8feb4ae43fa4add8b36207c56e837b0972117a59ec37f150223345b14b2989062622593c4c51f112c563998c84961f17ec1b9844d14e92c363ae8c849617120c4c64b0588ee148c0654aff899a12fc5034adda58a1824305893a941f13345074ad98e424b143bb85d50c12182c29c8aaa814313440ee810501412b1687a899a85bb10ac27182dc91d3133447449f1899a13244f848e9899223a2560c6090c162aaa55fc4cd12252ade7f58e8707ee3f924bfc60b0c0e2b024a3c97f090e2dc247dc3090b52251c0c1487790ee23ec6648f9a955b132425f8b3e9543132455047ef8cca1fba519c60714652a8626689ee951b2aec2438aa490bf10a442f4a4f8b4e17fc8bb4a4d9f5228d2520c4c509922a8251ec2f906a9273626689cc9473133426489f293ab13244ea49cd898a2732507c4c5141d28de26484cd139528ce304860b155928be4a38264943f2b7c02549f78b4a167452349e183ce3d3a4efc0d11f95277626484bf149d276e18682b692f3324c4bc49878c421afc3ff4965854a0c241ac46bb80b21aea199c3330b8e335211dc4d122ed06a60849172828717a42fb85ef0bea17fc11d8103028603440d4896492f703043704979841a0a1c132434d869a19324b2c531041a01324aec59d1681252648a81b113390a5e0d28296928f236c1344935850e0b1a40cc621066a20623a6c74d1309245e2ce83d71e8523f63e981e3231923c64cd848712ed20862d0882091d312fc4f6433f86120cfa46bc6250941230630085fb0c7a116245fc07b03f922a60d591128d6316742d08b26814b007405286b0913f208c2bf48959aa6448c4f6489394721162448c5410e5d223e2718e6291171ffc20c8d548b6313042d8474d88fa25da112c4cb0d050886110822486570cac06b443f884e046c3a6843e910711a42fd4881899a12fc4ef45938642164c0a892a690ff0c441b7487387f6136c2718b0e8fcb1f944ed486d85e20cb46aa85cf06b5219e260822710cd216642c8966823f10ac08f48698c022c12433c3d70856054474484b482e705cc25a486582a210ac45f485f82a244da42ec4cd098a278242bc7b910ad21663be896a87db0fb442c83e907c63afa42cd0d107ee3b0a1f6cec521c60fb48694857a3ce)) (q (ReplayFast.packedGroup 6 0x11e40578333248a15b223ccc09015f1e4c2cb8d8880c7189428485a708f215342988063061228fa031c4790a9a14c4119812900c600740578681090d15b610687c480c711e4035854d0bee14c40318333065a083435f406382521534297853118123d9c0418063006e20ac42d8c8b108511e631284790a130c2c03944798b4e4014284830908f20992284d00500d618942848333041a127c27a87c48a131c3c56985a7200a3d9c0428233090f189424f8486891718145ee87a90e8a27c2243c7930b2e3ca46d682191e290bee26682fa88db15dc20e443d90ee246a142c32d06ad02a61e2852280d7189403580a9001e0a0618584fc815302a4035800f0c4a1f44140828503050a061408569015229048148a8c850301ac3128281061a13f40078281062b1f44252428180d6003c140830b0c4a13f2147c62518150a16605846d04690a0605487330502167418a8c62850302a42d3873320561ccc305900b14e21694314848714d21ea42148745219615b421e40a980d61894039830b001d01ce2d385ff1b7e302a035c57700e601ac1404073801e02a41fc82670ad201ac3e882ad041e189403940a98ad201ac0548fff0c4e1ea48d089bd099a189c80592c281530a1423e8489051e02a2142c06b0ad21f44107800f0c4a0a1415683f904ce01ca142c06b051e28dc2b482850aee203c08d837f13910a1614287a90c4e181c03b89d0850b46843a282851f5226e218ac625056715dc589428f80d6003c14785770c16189c3d491a11d761d143e889e1094a198a147c62509120a3c2bb87e4851f182c76a406b8aee01aa0f2c0f304d901ce17c8d3280d7003c0358625037101ae03581e50ad20a3c24589f700e50a3e2b481e500d629c403941e5a0a6247482981e517160a3a0f2d05303ca01ac53889210ad234ec30586270f52468415e879d08421db42ce8a7d138e08140b78ea683cb01ac2b481e5056601ce03982b70c0e182c4e68a98856f229431442b383ca414c14784c503ca3212147c56900d6270c14784cd10210a3e303860b1575079603581e50b4a1424035848b14e107964fb85a50b3a28ac31687af0e52003c2d281e50b3a1e9c37d85690c1639ec08b8a7d040a3fcc188835914ba07041bd8ae083cb01ac538407380e6122c42e902b144501ce4e181e5144d01ae2bb84cf001e16dc18485ab056e17c42f782a300e601ac03e8b410566470c403828f0dc201ec18a45b797a237142b48bd10f3a003c31285a70bfe133c0408d3b05f215fc1a785230fda11dc5408fe30c4e1ea48d08faf099e117448885b712b2010c54982ba8fdb29b43f64bd18ad2003c31282f91832169c5e88d32983f174c53689ba983313d441181c106b92a668158abb09162a62166c7ab22461ea46a982cd0e5d305e325826c9827217464249bd9f5226f24bdc5771fa111e623c897b0469302e2bb804a9643279456a85611641302605691a5039127c64f885a5201623342ce8a6898072a14642492f8b3a24ba600d00b1d9e27da4ddc5cf13751afe31086bf1d952ffe3dd882297df1edc17742698ca612a41344bd587ae265a540c5f50a9a111c97d49bf907237cc1098e04937703d423a4663937a26fc54089ba817b16a4331866501790c8e0e88322977b34ec00642f78b520bda546ca8d1909172619785c8951b2a3496249ed977a27ac21589ec96a738ac5a94bbd8852109c4fa4b7d96fa2abc3098ac696fb185430b8b7c8407080c4834b5f8f3e1f7a463c18b16be061245dc3a112d920565b4881517110ba631082e9261219aa002c8c7117600125dcc6ad23a619a25d8d271174f21c43354ba5988606940d3866a93e32044313843993e213243d487ab08710e16304860702662cd41c28b72906320c44b34b938c12181c5b94a8d8c0e182c5464b5f80b62d7a5b8cb2d07ae2c725afc18b24ae02fc8db4b5796b62d5c2d78b5e964b16845924b4199ee0992592c5a514a1216e2d2885a927f440471083b721f513fe23f893e829337640a484ff09ae2e0a56ec5a70a992b661bf8b46952708546c849c18a9615f2439c9c110e508060c78191040247142724a5388a62b4a523c321123521de43b8d868407081448a41d983b2080c79b4a0580660e5a4dbc4d30721258e2d385310a9921de0b6821510ed227644e896292b325646f748b59316265c27189b68d2f1a5c7e888b492af13bc4ab49c1938237dc1df907093830f041dd8df092eb41e483983af2105258e86e8ddb1c2d256682d83b720bd255e1fd90ec92a7081443b47c58f8a35a46f58217202d1f1682a87c5200d253e6f59043076e40ea4a2c54b012d24464b4896d126e1a144b7490ba03a0edc81048d791ae37dc1da8df291af0ee41e0907690e721cc6fc48d39bf241e41db9082916f2c445c08b5b08f62cb2439d073076641e236eca55221e29ca1fdc87307f61b7459247978f2e3b42440c0e303751ace35986a1075e1a8a1bec37d11023a3c70a48b5934211fc4c5489d913a38541da8e10913b0ee46d844098a521022440ce1d075e383a3c3c8810f0e227242bc43110ad227625f84cd141627d42ac8a04912b131425f84cd140520c62418984903f133425f89c08f0f12fc099453d8e0a14f415e476d8916145c3b6912e8d6f13245a045d994a629745408a468adb0dec292854c8ab70254048826a8a73) (q (ReplayFast.packedGroup 6 0x13431a80170002010c31285a7007e0c341a287d112f2128c17e83250dca2c4c8ad403f8b4e005c000862500e613f401f854d038208cc08b875d10b6456201fc5a700d6013403982a3002e0ccc1188fd10c4a010c17e838f0d020e240268435002e000403586210c6a05942ff814308d2128439290231c2e439484990dd0a86019c01f81c306ce17ec58788571e623f0407d8a8a8287216c5864073802e1894589862d02c21894589859d162901360268000802f15dc000801700d6189402181cd00e6050c19984d10c6a276c27a82fd04b600b433e820d1a65096e1c4838f0c4218d42ff82d308d2111c15441cd8002189463841618f521d142ec85a50f561ea435b872e802f0a3c000c017000225ea05ec6090c0e230a00bc0bd039a000603580430002005c2d386210bfe18941628143071e2e9418782fd02c200ac048812516bd05861c4838f0c420bb440c84cf0666169c06b82c108d20b342e98431088e146c2a982e8817b05842bb8fd102c200042bb825b002e01ac23b8599008617fc31284cf10320b140a1838f071211a428e82b3017a0b3417e843105d1096e2ce88c50906228a0b0c62d0f661c643d8876f00d6005c31080430aee058400b80010b3201ac02185ff0c4a0b140a182fd0c422e941c4838f0b320a8c2ce825b088e114c16680910f3e20f2166c6210c6a17fc23482a98a8617ea12dd0e507ce43aa0e6c62d059a283c64241618b3a0d844cf851715aa23f44f24017802e15dc0b0804325661ea43d391310f661c6411f91a10aee005c0e682fb1afd07362ce81cd09062b544478b1a839b0d3c1a94017802e073412d891a839b16744da40178886189c3d987190f621dbc3d3874f0f5208fc8d0857700860b94154859d1642005c1a783d50742073418a42e5878617bc00085a7008601ac31282e5051a050e17e81428787169c172854c802f16741a9801715e90c565038b87269e1f4a172c4430c4e1ebc3c18577062a0b946bf43158aee169c021862505460bf41bd86270f661c643d3874f0f5e1ca43d4823f2342167418a834f07aa0f0c4b543d58f661c643d4823f234214f450c43c387860e841f390d8869f14f44fe431586a62bf456a918115d90b963c38afe856716948dc42a9912a322a000c8e900020b942ce85771621000617282b30c5a1ea420e87af0e5201ac1a782a90fa20ccc10682350c4216ac1518ba50b3a0c541f58000862b16745aa800107ce15dc1e18b088567132415982e508fa0c5437786f922fe1ecc314860702662dec42f89fa862b167475d89fc856732141a785ab0c5a1ea43d3874507aa1824213917106f61534292867a8553189415482b3062910764f58d53166d0f562ce8f3513f90aa62218043062a18a43d487a7047e44c420e88e9055225741ea8439111e44ea1eac95d07aa2cec5ae85830879107618a847d0886010c31487b30e321e9c89887a9234211dc1a7846108f21074325846c88f33aec500446d8b564a1c14d87cd04c911864ea83530e5d10766d18e6286a716745724315869e110c2d5804311d20c5420e895d06a605442f6441d91d2189c3d48745083a0dec2a685250c4e1e9c79a89ed0cf50d4e40883530aae42ea21ec42b0cf510e659a8b31122e2cda20ec8cd22e23cd44fa43d5968a39f44f943578b1a243a1a9c59d13b23cd456d434f8c4a11b447482c719090c56316843919090b9696286090c0e27ec7818b3485530aa430286071472286c7818b58855318a421c92c485030e8441c89bf1bc908ce2fa86df1605010e2bb804280c711dc312882d0839010e0218fd100c6133c678804282c32c2c4b740638c4a1074021c06b00860a04031404380860136312804a808715a403182ad00c601ac14080630086013415880830c4a12840b0404d8b4e17fc1a8835310a201f432684b9009a1814601404d858e2042021c04d099e018c15880830b4e1e742ff8233069e17bc1ea84e700861532119c06b00c6013426782330a46110c3ce835714a60b941548c43034e147a172cbdd114a0b92154c79f062a280443c89e884670d441a9823282c3437470b8ddb0ad9013603182ad00d6018c0b08479050204a43ce85ff0c4a169c3e882b10552153410680830bde0134472834f08c212e4151843c86af0d5c324854d09b2013223cc62502c201ac56e85e900c60d442f785ff0bea24d42fb82ef08c214bc09483530f3a0ac460a808307be173c25c8cd5087b127c3ec8c011916025c4f442c78b4a24ba0b0d16f200a2b4c1bd806309ea1e7403582a902c20834245843d0503173c6aa40638ad21894031828100d60b1c18486630b560c2413684a5003e3d9c8ef42c780d60b1c23c832d06b50b9640f892f1915050e56e814303810b1e03580630bfe18942d384870b6e142431a83330c421ffc5d284a122c602b404187930f8a0b94163820d089a258a331c32d06b114262d384870b6e189460485088b6f1ab42e9456d93ee304a284c4a108861e4c18a44878b4e01ac03185ff0c4a133c23c863506660cb431088191886148c54082c7090e13d42918a530e1e307c43b87de890f2b7422e85f717dd11e622186270f5246847d48315903e24bc96242e58fb22412119c5a7051a0a8c03e406380c601ac312804b065a0032031c31500c502be8b0930905c9018e2d3862500c601ac25187d10466) (ReplayFast.packedGroup 6 0x841a588588ab318d403f80c31abe22821a5c63f0c7a15d458e8a1f13ce05441a545578c7e18f4010862510b2287c1a5862510b218fc31e8a1f0c6a155c0a889c913d21a142b489e28aaf216431a8a95163e1a142b48b18869717bc31a8751081e01fc2b491a4850b0bc414242238696088a29ec59f0b2114ee0f0804c81cb181c07244e9853e13a2297c52705761bd43bc85a10a7513a60f384e90b663ea2239c56b10b111764a78be507820ed46f2444d9bc240441dc90168883006c3b2442f8b3a3d0220fca47120d103e2bb85a707aa153420f85d287ab1b4c2e9436b96562cbc2d78b2c820b062c0c381050ff50d060f581e714690b962bd882284130f2427a40398a5e188c01c412189a643dc3d08431118d00e601c837b0c6e16841a0403982420c342d4803909a618047b9845c824307ac29b85410f9d00e629b8039061a0b9201cc209089a180429786250a6e048417e853d081e00e42298571113a1ac45e040398246455434080bb0071048609081230c0214c42e185c106d5082629784d30a6e18942ab84570be20824026834503e908262698457085e17c4091860105fa0f54104844108e5155e23b81171b1114f62b8889e8a6301347bd81f486d7013464d81f506d60c0c19f8edd01460caa297c1cd001d14965cb8205156911b625f8916873f1d5c6e5425f955e2b1c54d83a106120bd4324857d04be0e7c80e846d17a6416a236c2150426384420f90a4873f2abc56383a106120bd412f901d0c961924236854d219e083c2fa837f20b62a9c10a821308ae38441cf90a484bf097c2a58ec1219e0fdc86d4517844e24c2125c24b03e9142631084f889fb41b40e844ada18a1d547bb84631ee1057e0af84ad09fa084c4df84671b7113f66f284671b6d12b641c8219042e35ea0afc4ad08ce3d6c0af8dba816b1a5405a43c3828a1e2400e80330785138e70d83b51c3d136e2d481e4899b40bc711821520d5130e00e8a0486ef0ddc3434337818202fc19b90be83cb194c0f2808284873b4c81d8243216d12be1449182895b26fc80844a585261f5c8c144a38d2e128486e869709423fb44ad898b11762522245cc4112610f562f583d4890f3cbc79583af1e590016002889b075e05a60b48fa702d232847794483969e466c8c14481800a1f641d8889a88f316ac649820d09b20304517431389b60c4a236c5ab0a6207bc2a644698e561cc2174c6210c6a17fc2a182e888c3135c25744478542062427c40e78b4e1364073820c887f14ac257442d8c1e3d942168558850b0c2c1424389841a41b408942e9871e111c1c48882856b00c415a82e8887b1edc3fc443986ee0f7a20ec88b09e21ffa209c493232d0f562fa85f9180d0d7e1c0835f0ce50f0e1ca845a870f1084209438581a2034c2e54375812a178a1b5c3030755040e0819094860700d46e342c3857a0b0c1814185a5fe1dcc0c241cd8c4a0dac15681cd04c50dae29b836583ea0132147c28f0c510d3e17c80b6862713744fa42cb9f5a0122131c04903c232b2024c36b00d600040248f830faa0004026806b06d601247c182cb04c635fc5b689f916f2463418892c50dce2e4a165cae318ba2bca024c06b00022afc024836b0faa0dac6bf806b00022de45ba91b5258a1d9c2ea834e80930124000806b099a0dac56092c480930d94024800100d62afa024c06b0002273c4fc8ac109f60dac3da831322962e64397915900920dd407486fd175a0b2a1b5c00100d616744d34365809a0004035895486a7138c159434f8bae188409983d71e8e451a1a0d2c50baa32ba192c3811dbd0c5622c88930f82115a154c63510d10a8e05d896482e713040b9423181d61eb2103c2ad11f5070e196898680c7132c21f4039870e00e2026c1c300c601346aa832d0b9e0032026c1c300c6189410385a9055a32cc261804d06621cfa103c00105ca070c1518001040e171c11885410b7e17144bf925d06290a8e00082e50002070c10382a923a6150456082a3108e361418ac365190229bc5c28ba30f22335a154c5410dce19a43018bc10547150415184c5158a320436a42078386018c67182a9065a222c40c82068553070c03186250552338c18587ef10090aa667182a906620c2c40284eb05f20daa17dc4891e69018e03181c305f60c1e196836e85f718940dc806285cb15045e0406380d6018a166c2f906b50aa633684eb09da07dc53f8a3c80c7070c000806305520d047c18541258a18e430386f91f5229da154c06300023e0c154860b14521b1c2d287b4855300042a08f8325890a8e4bf92c480c700040e182a306820aa45c9892b03ce1b543dd8062858b14ac159c42b095d0aa600081c305462afc1a082a903ce0004435874d070a3422154c2b313890a8e00082a312563ea4377917f24be0aa443c88590b6a13544d384df13210aa64fc8b7516c6054418342a395420aa415182b30e9a2782159ca5b0d062942154c9cf15461a0c55542a3938a27bc4fc847d13c10a3e63587a90f4e0dec25641c380d6070c00089aa84b72fdc691821919a1070e0e18183043e4acc3d4823f10fe0c02119c99f090226220e6c2f900c9070e03580011356000449588a52565058664082ba8287132439740738ba221a2035c5a1178101361858a3c80870e0456c403f90d607b42cb40179aee0dda000c5690aee))))) (q (q (q (ReplayFast.packedGroup 6 0x33c3b8826f0022035c827841920ca0d2c63c904881b71b947504057878a013e82c803b80ae002600a8f191fb2002401d8ea080133f6406d905920be03ac92e841520b6418c02783af032a141c0db816504ce0022027c0db20b21b249368c471bde08c402740db802a3c6406d81631d41036e02783c500b6033c8ef83d906e233841c981190751013e0b78ea1026e013c06791df027a418c830905b08c604dc00a8f19026a3ecc07d816501b6416482f85c101b904de09e813720c504f620a813d0fd241640b78ea1019e477c0b28fd9002a3c6483081351f6603ec0c7818d20bd04d60b78ea1019e05f4831813502ca19c442a4135a0be41840be9063082a339c82c80151e3247147b180f915661a9c38e813520b505f682f90610a0605f47ec819501d606dc36787410b821e8a0bec16f1d4204dc0b2826682df005478c816380763f620a0c0151e3200ee0b7803a826f418400a8f191bde00f41fa905e81c3133c1c8403ba0be09c401d906120be416c1f4905d06e23f641f4905d01c21434153873d0d9606dc0ca817e8077417c138803b019e0f1c042403ba0be37bc1fb905912b200ec34783e90e82417409b87e920c504de3d18fd881ff03a451640db826e1aa455940578b6e417a00ac01500ae416407f905e80af417c82d814102fa015c83083b500be005406f84fb06da37bc06d81631d42417401d83990d1a1cdc2a58049091e118c0bfd15720c505f600a85b882c7036c2e14141802a033c0a0837120ba1b842e14141886a416c0a08def00ae41841da80db07c63a820a0d05b00ae41841da83f301bb0f244b040db819e00542ed405781b6417c02b905908a6015c82c8015019e1b8453a81411d41036e06f8015092204a202bc0ff002b338466f80df002a3a8406780570341005606f816509f616d482c80151bde3f6482f895901b600ec129868d20c61b2c18c40159fb2417c06f85b520b20374067816320c2059427d905b076a100400a878f1ec500560c881b508ce005436240dd81ba3f6209dc6d70e41037e82f80df08a2418200ac71d24160e9400a813a801337bc3d1819501d61cec39e800924da1b2c01d82d911023a8414e90012496413a008c0cf002209d4832804720ad037e82f80df091903fe06783f70bb63a8206fc46b20b203fc0678ce107ee3a840be817702fe037c24e446b878a11aa246c0ff0251037e06f8ad088d711ac07f827f20c111ae24d80ff81fe418482f8451a0b63f6428683f313050f8e1f1846320c60fa48ab905c87c700ec346873707c612321fac4030a06177a1f9c46308ce418c9868f6287c714347ec40ff88a203fc229905908ee417c067849513160fcc1fb83f51d42015c2ed92570ec6322c4c640ff81fe417a1b6c0cf0f7903fe229905920b6033c1f983f707c60fd475080570bb63f640b281771f6603fc8aa8dee81ff063c0758c470d121a341b686cb036e141c831930d1ec611ac8a280fe88a3114c82c845120be033c67084a107ee3a8402b85db181a495a296cfcd1301042609481250212115a1f0d0610463344c82c905f07ee194c7504163878e208a0a0c3e906e24172097c1930322415c0a08f6281df14341f040cf819e41840778def0a663a847ec905f0a1a03c482780670abe036405f905b0802058c83282770a5a177c39c8003007a1dc478c818f025e3eca0b1d05f20b610042998ea1019e41840778def1fb203c482782310abe172c0b180030b4a154c82b45a580ce2d942d245cba0be416c20080cf20c203bc6f78fd90d1e1d0447945338a6608c2138c3f720b103be0778ea10462417c13880ef1d4216d61fb905e819f08c40678ea10a67417c1fb8271a0b2094e1f487e920b9033e11880cf20b203c4077855f078a21642a58d32819f03bc6f7905b0abe036402080790d121a3c936874120be3f64078904f080201b42af80d919be33841f1842320ba13ec0678fb30116063c5b280110d32415c8328533209108c6118905f20c6141c7ec4231a0c6416c1188ea104a6417c1f483f720ba41641b8871484a74194129904f01e637bc7ec855f20be1e8c39d926d0075094e044806d20be100c2af80d904ee14b439c87710dd2067c2da4231a0b6418c138905d20be418c1f1905920ba023c7ec80f1209e01b482f855f04a608c4824425380b603c40778d3304a622aa138d05f0806157c06c84231fb203bc6f7905f0abe036400480f1209e030c13b827120ca37d482445c387d23a82004c0670e761ce49368009000601e22e0c3b520b516de1f1905c8abf417c4ac905b075e416407785b71d4114ce2998c110abe2bc22dbd05f01860fa4673905c8b6b3ecc8e28f628b6718647a687690cd1169639c88f28a7714ec15d459f86761bc4393459180fa22fc6a3857e8b1b2e748db45598c721c343da81e122960c0414d821f020108c61388230867f134418583f90d760cfa271cacf0ab2274a103c93f040e138a2c1c54b072115b60af87c4816b02d43e1412d803600ac41f88b1025a156608d81d88aaf00f42ef41018b520402230c42b08c10d8e00f87a4869702345b0420787820ee487c41a391ae234a03dc0470122068a019c021006a18d42ac834b0aae00cc03e807b0672470c3818651060646fc31f863d0aea287c1034033804200cc01a83630d65155e31d8c570dfe3d7403e434b8aae) (ReplayFast.packedGroup 6 0x205c864843f116d027e4d7820504bd02762ba809f017a025402784d5018e15a427689af019203ac23a80d9013a29ac2748b9a813b15a44d780f508563ef425f843f120223fc54181e7053e042c89284b107a20f4c7d486f507e20914124809d02a60554110410b8eb645ec7d440f59f7a16045c08a5f0a56163c4378fa881d702f404f804f1b0a03ac2c082fd21d103ae26a804f017a027c2b489af019203ac29582b309d229aa075c5690aee013c05e809f135e2cb4073c3a105fa4382064cb0115de0b1457340c7813e169c223856901760e142e940bb993a174a04fc575017a15a44d7804f0176169c6058c09018e0c9c04f852b027a14f452f835314d5031e05d8c9d0ad20e1205dc5ff0b4e15a404a81630176347c27680c901ce03ac4dd85231a26031a075c09502c61c02073c0950aea15a40b180bb0aee30ba064c09502c617fc2d38635047615dc2ba85690176347c65485230e1e1f240e0849e818f45a45ff81c0817b02540638569019202f40b180ba819315a406384b9009e13540078d930192110c54292c48193000406384d1195218f404a85ff09d613b4199862101ae19d48df877b055603d44dd817c818f361431280c91816106c05680010aee1ad42c88c15018e0c3a064c0c7001e15a40008625012a169c27584ed0666035c64480c915e205f42e940c98cea3f82063c569000202542d385ff0dd602f431a84eb09da058c11d8ca9018e03d48b48522818f11d435580d71aaa0a6205ec5770ad2000431280950836302c05686b5026a05bc3808385193902ee2d3864b06b2071c2e9409f97362874541809f02a23a0204ac0c9018a13e405d80951aaa0c7a04ac5770aea15a400d802d012a19f40f980c6812b15d42bb856909aa02540638d0303c202f204ac5770ad2135407385ff0192031427c863505c615dc0178091003602546c285a70c9a0a345a08519072606340968961104e089444c40bb8192031427c8575005a15a405d801b09aa042c0f081f30b9e15dc05e8d02809f15d402780c9018a13e40a08569012202542d6857709aa169c09c80eb03c2039c1354139902619f2075c04f0192031427c81410ad218d42bb801b012a13542d385ff05c620d4073864d168214640c6865f1145039e12b800101cd02f607380bd24b5039e048809311f2237c46588a70cba10ac1d08e770b61031e063802d041a02ec00d807f000223e44658281114d013e0d085ad028205f42ba85a70ad226bc6c2804f0c9e13ac27682c10272148c0758555001213645e9828705d2039a075c5ad21b63f9c86c840501d6023c32c908f04fa162c20588ff17362a0c38881e711ee1a940a99260827315a44d784d1099e1e740c780090aaa436c86c83e91d81013e2d685690aee06840a0817d02fe04e42ba89af1b0a13541b581190742111c02784cf0a322d5c23d90dc809f0a6c60a824d211e43642c5804e834304e41d1418f850e039a09cc5750b5a05040be81630b4e15a44d785ff02fe08ec1568138831b1b4c4a2417f8b5a15dc6c285a70c6a01f40d685750b7a15a44d7804b1ef604e20bec5771b0a00040be84e10da616420bec0010c4a17fc0be8257055a0b8c0f7800f0ad2152c23c817f035a22a20bfc00103c20b042758e8c82fb000436984e1053636142ff816f0312003c15085090a9619d48df84f90cd20c448f3817d0a323054187818107561124219417d8a46025c16984b9099e27dc13c914b09c505be00081630da636142a5816f0972146404b89f71afe25ba0b7c0010a9617fc2d384e1073a0fb20b1c4eb09da07da0a0c5ad0e0104e67de8139027b2eec5c18b9f1442219c54341398b5e2e6c5c082dd1439046608c8b80826f0de48ab413590a21642097cb2d149214ac29e411d85361354023804f023210b42c48b9e823314ac08c8b830b0216742d787e2823318343098b82809f013c5c0404792c2011c597410b8ad216b423a8001135e240c46f82c5119503f63c0902481f7133c28f40f983d6079c53d401583d6005206ec861174d036e3728104810f06c443a862d062217cc3d8405b840a0022027cbbb05ce2c02023c2e715ad00de01b804f168d00de0238b07006e15bc5a48381073d015e36681e4809f15d401b40478af600de5a68733169600da01dd2b30f52468429d4037a58a1824599401583ce24aa008c2110c3e32fa004cfd9019e00440ca905f028203ac2838ea1007641643708165036e1b2401b81411d42416c00486e512b10026004905d06ce49b491c905f01d6005478c811d008e42cc6f74037a0b60eb40a08ea10022417c0ca800920ba033c1b3803b20b20f148308463023a1c8c36580371015011e008846307c10046004905d00220ffc82f403782ca1b82008c01120c2005478c905f0a1a00dc2ab8dee806f417c004905d010e0f240a080da8023015c008814101b62562008c0151e32418c1188def007a038c03c8689241649b4027800920ba416c203806d011e0504750805b006e3d8c07c819102721dc400881ad063a415a01bd063009e0504750805b0122015c4b0905b001241742038367002a3c641188def007a038c03c86890e3a0e9c309926d00da11dc04780cf19be33840d58011031e04bc0c98fb320ae042c622804705c241941b98551006e06fc33780fd0ea61842008c09100124174203806d011e)) (q (ReplayFast.packedGroup 6 0x6fc8b784f5200a083c02581a30b06080c291887702de14820dfc57b0096025c29180831b8a191c325852106b2154c2e9416f834e2eaa0aec6b909ca119c35141418ada0012013c9a3004d043e35e86b908ca1392086c129020b194c08240fd8ade083a073c4ff0095033632992bb019a061a067d1d30cb20032002c56f000900ce81d9035075e410a002c57b232e24ec0738615040a00140b780cf12c200cc439882301f9033e49d84a5021d00ce01991971276001415e86f50f061de40738615040a05bc1bd8369130a033c252898d0a722622067c0ad09ea465c49d89610d3604340678d9d07723c72067c12908aa033c087c321131904362fe810d1e450016073919712760814019890d12c2045c08d8971000a465c49d896103461294149898d0642081a002c4f50dca020c22d80bf02ba0012086c62f00bd03f67908f2307763c6a019c0330ade15ec073c9610aea04645b940df83d606fa06cc293177900ce2bd8032816f194c46c826c806702dc05680210d02465c01989610bfa037c5278c0d012e0e4406c862f01cd037e010868109a6025c064c575072102de064854f12c200cc05b84d309a209fc18591971b8a13d4372812d02821a043668293003e25d4102822d0f262892064c57512c200cc05b89b7012d02de1858a4f0aba303404b839114b20362019c30b232e18f401983df0aba14b435740ad821e18cc2f5861b22a6465c2bd8575016e02b413f845b08ae03f468a879b0c9613bc08680df113a0fea05bc0b703d615d42bd810f019218cc2f5915303b20b4c60e8e35025207d478a41d992ae3cc44118c6e816f15d405b410f8aea043c05bc57b12ce02dc71a898503ea0e8400a901c838f0c246b7410f816e149c1bd80c9021d03f66e28c9f08ad02de2ba80ad0192186c0e381eb057e1bd43bc8ed11752186c8a989b1038e07ac0648ec90f960afc37a87791da207640568633253e13dc18880b703ea3d2c07e41d98c362dea0e3c0ad0c66186c8a98ba116e62ecc26e81c71e9643b20e3cb73174211fc2bd896682ff15ec1c840df81be409410a8e18815b18cc2f580ad099e0b4c2bd8575062902b671a817f05a604a42ba81f50af6032430d91970722071c05685211b0a07620e3c0c105620844699417f8af6371464f85228193032430d857b0aea05f64b48119134904361498d3b06a90326064861b232e081400482931a760d6a064c5750af6045c31985eb0c36465c06482df02fe250c49d894106be012a064c575232e0324551857b1522186c5528a9f06be00dc16981c7139503262ba857b232e0e4449d85750af603248cb8937023605f44e782d3021a2ae20bec47b07064352064c633022e17ac30d9153232e2ac4564857b0aea2a74561817d01922aa20bec1eb05be0d7c0be41c7a32e046c49c41bf83ce296a037c1c700de25ec562406f837e01bc23b859d11d60b4c02441c780de071c3048ed6838f1df44c441bf846644cc59487bb009506de2648b3a80df12fc0db8133038e265431487a90eea11dc25c806f0f4d06de0e381b7132204cc31487a9234212e423b800103c206fc6b88bf4838f12fc89c41bf808e20c20dbc4c5097e263a0dac4d71415068614584ae832f269448989531281063e482891f036224a20c6c5cf23060a242d9417f8aea2ae40f5817d8b423b7c2978381157615cc54b416f8f7e0af2084c10908bd04c6178857e81cb012c07281310ade24b40f589250a6e07d41d085230c624072098c4d1099e0e042cb8923124e04c43a487790ce615bc49640e581ca133c43d40e58bfa039417184d1061a14dc02583810722157435040e5809607ac29b8391070204a40728f2b1e1e18c43668f3b1b4a0f0479c40e58ade012c1c0839f032d012e4b5804b0efa259a025c575009621644b6856901ca25a2025c16f097205f4023804b143e1ccc3b1830b124213a44a5417d92da18dc4b3416f921225b442c856912d2181c31481639aa61ea207bc38110d5017e02f80f7024a29642a1916482bf168c3da40ff832603fa086c37f070d027e086809e817312f405c4131897a04c20aaca3316f9054e0d2811080df166c0374151861a0bda0a2c11b085205442d881e30ac505066e2800c827b450c55e41398a961b841fc41358e660bec01b40298a5600a2096c6cd09b504864858de2823b07840244119870219da085c311069d041e2c3826310d503ee0f58b90818b031420e831e81eb20843d440eb80d6266a073c84514b1033e6b680ce81b30c2c09040cf819e0e2c06c84770c02375c06780e708b217ac387863522a6465c2b58209094a152c2a38bb1073a2e9443b815f1219039e1c5838f0c0218d4092810701ce18642a18b0e81cf0e2c06cc0470d2d033e23b845f08ae04242fa85a710f903262648da71bfe19ca063c86106b102f62ba8c0a817715a41f287d12335011e02385210aee15d424f804701f5027e1678144813b28741eb8a08812b2f544d9404f92123cd44af404789aa169c0278095013a15d42bb8569013e06b4276838506de174c14d817d135e011c0738118813f027c64e809d1ef615a42d380bb012a05f42ba89af0aee047204fc5690aee15d404e8095009e169c2ff84eb0582174c23a86610cca0a8c04f82fd056a466c057409f8cca135400782f50fae26bc06780c90a4a027c68f83490a32) (q (ReplayFast.packedGroup 6 0x23c04680e701fb2ee47dd40e7a3063404018807d0c6a17f40b280b10006023c046817902f605dc0d3864d03f61ab43998f251fbe10d421e8f6f01a742642858bac80fb18640478089011a2ee47574031811e0224046807d0062034c75782db01ce3404566884b23cd039e03e8089011e034c01889a31db1034e07380d501a63f6c20b833d021203f2073c03100fa17f4044808d021e303c25580fd01ce1864680815306ed039e2558089011a0a5c755808d011212ac8e28e651d6607a423780e681fb01f42558089011a303c01885fd1e9a03f419c81530c3a10e207ec08900fa023475a80311e9a3acc07e8eaa821f00c48e58f4d173a2f64084c11f00623d3403e808b011239fc7408e7301fb195c07388ef09ae2382018c07d011602240468031034e06b416d8e6d2396460c277403180fa33fc7a585fd011e022460d82db236e04443dc80310bf613c4044808f011a3abc06a841905062034348820d1d49039e4428317119d01f6073807d0bce022c047808d01fa042402282551fba3eea084c7330116023438d40fd80fa179c045808f0aea239c46a84c5178a07ec38580450ebe1cd445740e780fa179c1a2808b011e039c47088b3179a1cd2073c07d0bce0d1439980fd1b6a039c8da85a10aea2352073c08b011e039a07ec08b011e023444488d1006e381c182407d82f601f206ec4d101ba01f660685e71fee03f4381823507ba01f207ec5e7238a023c0468c511a0e1a4c33f8d0c81bb022404687e1178a1c241f88247008e202206cc0dd01de001424b849301b2042418584d101b6043c07e884c821f023c046810f0bce1a74357811f8dc61632087c4d1181904260778109000a11dc3ee87470ff9042606e80ef000a124c3f840d9800a124c06c8109008e22ba084c08b011a07b43c540d9800a125c06c823709261f7418584d101b603f607e84c903f6459a07ec08d0bce4a5434e40f1811602240ba40ef81ba03bc4808c0517921e32077c04711e9037606e880281cf2f3453040dd81161ff43fb8bcd257903660458089151e05d2067c3290655033619880c7855a16a439f409d8f3e02744f38a110842438a056c2f507d902ae32381f90ab5027e1be804a80e70834644896280c30ed43ec405f85a22272011c12f135d00663bf835c802330c4619864c800b15bc2bd91970022194c00280f109ea1a04366827f0096007c107897500320fe42ba8015206a0fdc74f40199b8a410c10990c2802315d4002817f004500162b780190022017c68a87a102460c2c0558567232e03640ef85f110d2001426987f5019a033c128856c80bf00448cb80050616134c3fa820900be151c0ae886880bf465c02f801100c215cc06c4061a32e017c57480fc80bf082400c8011232e001418584d30fea0574039856c80330044269801900be152c22b405f803200442f8854910d1006600881f5003234542f88344803302b464d830303ea00448cb80050616134c3fa85fd00c207e40e9862f0412057400c826103150046008805f0ca61b3402984a90af20f6c104810880bf0044013c02300c2152c181857b0729008e2bd81a2802300440788005232e0d0c01180271346017c95c82e5018e15d404f40c79ebe411c81b8fd71bda038c0c88041077e03bc822405f9346117c22d86470bea1e242a6805f013f07ac4a0899b122626442c989aa80bf3d7c82384672079009e01180f1015a004400291970bfa082402f8351013e009c1c68cd9018e043c06e811708aa0e742cc889522b10376104919700be027c013838d19b20014011856f0af203c406e88770296268c1bd8895023e1d6c07386f50ef2362c4c883691325047e8bd80e79f52372c156892a81bb244c4878915023e241a063cc45257221dc05a841f099902d63ca84dd0369009e2b7919700be027c1048023002203c40029197004e268c02580e708fe26741d0820520f5027e69d86ff0ad615cc574405f8412008c0568011013e017c317856f232e001408780f10bfa071410882930352030406880b518861b844d184ad083e361c10c816c813f465c3c492b90a2a031a02fc0ad041218bc00291970af615b43c492b9013e0f0c2a188c08047004400280ad232e18646808f4d01ba0d440cc856d041202b40088d0106a200148cb861901ba3d340cc856d0046191c22f80510211008e05680111a020d4400291970c3203747a68199174a15ec2b686531046116c2fa854d10b212040df401181e2465c2fe80230c7a13bc4ef814100be1294008820b0ae611cc225801f02bf1a0404b414181e2008c056916309de370c46c88db03c2192c1ac831105761bbc92f8301043e2dac0fa8579016f152c0d1405f8046191c078916309de3d2c25c864b232e21c402f8ba50282194c3de8083016e15cc2bc8015032e05b40af890480bf03c40568dc309dd008e05685fd00be17c4011816e837f0464489416f81e2277c277919702de358410581bf06c6117a0b7c0f100be13bc8b184310be207640e3816e83b300148cb8871037e15b43de845e837f00148cb8871041215b4252856b0ae61724574820a82df07d4345854b08bd017e22c845701e217f47a584ef0c6a15ec02f40f1905a0b4c8cb80f110e21482078c56f0af600148cb816f0ca603c40d1c097009503c632990050dc2083c07885830ad905be094857b232e) (ReplayFast.packedGroup 6 0x25425f808a80bf169c2b4808100b615d402380010a9a17d47ea82fd0945016e04088010b4e15a42ba809d00b6011c4e08001135e027c06283ef07b202b42e98fa322c61f5c2d6808b00be19aa062c569138200042a1837b1002011c062840f0b5a008c4d780d501a22bdc5b781e701f903460688a3b15cd03461d0847f048503160008fbd135e0dec05681ff1926031406880d59f7a297c53984c508d22b82068c79311c61e641dc829f1d72422411e9010818b2b5c5248b23053e086c262813a815b00040568ad714920a7c0f38b71202502b61408a5f15ce079c14f844c813f15d402384a0813b016c04080470b9e062415084f10ccd022e4b089f70faa00c44d7405b8102200430f85e90aee188430c82f5001e17ac023809d0c3e18644d786210b5a19843eb803100b600241d0808b21bd02762bb82f5001e011c207809d0a963f5465480ac813b26bc04e901f21b243a470985550432002469d90a6813b26bc2c08b710742407470882150432002469d90a480632584596852b006102062ba8081071615a44e0809b800201f202ec05d026d020602380810b8a031404d833103ee0cb42ba809d05f2327a04ec09b065a15a404085c5008e169c2ba815509e618d404f85ff0aee0aa45d28adf069a03440e081e11952496c04e40d18136169c0408047018a0cc415485770f92208c4dd409b8102011c04d85c5013e19ac27881ab0ad201cc06885750a8a173c1ac864b01aa3e7c22f40d58b4e0aa404f86350bfe21f40de40d18b4e15342fb85750b9e0bbc166409f8b4e02042d685690bd2180c30c857715ba078492d8023023e011c7cf80968103011c2d3813315ba3554040857501aa15dc04f85eb055219d409280d0813f0f5433486670662458c04f873e826f18d47d540d581aa04ce2f48667026e19a41988d550102011c2d382a922c61cfc1a881c907d903562d3857715ba0f5406a85d3013f0d4404f40d5808e169c43e85750cd217ac068cf9f08b5026e06880d5065e171c04d412f8002048e0f08098823f1b3427a854c822301bc316400380061952087c00325e1042e00187708213000c37640d9849e327a022c4eb0b3d00a62b489af170200a406c8b768053011c3108b690aee05144b08b390c6a16a402289ff16de10845c081b1097616746d9872d231e0c443c284d50fe600a207ec29f07424042078c63106f903be40c82f2816315bc327809503d6359405840e783b641b411a40dd8c620012058c5a1070214fc6138b94811f0bc4196808e812b266404a80b110b215ec03e40d98b3619e2058c5770161034e4d78a0916d22d0c40b8613023619ec3a18814816315d458e40958c4a025405880d30ad22c6430380d91dd61e9c37d8307152a081408582c881b302c42b48b190c0e0adc52140d3812a15dc058c0b1015e0132058c1cd132102be18381f4812b025442c8001008e078458b84c50f6a167458d4095812a02bc0998047171e16749628aad157e124416940af812a02bc0f08001170a13145c7859d258a181c2b88b8c815f0aec37c87b3026618a204cc06f17d9025604c8bfd0b421f3c0f08049012a1d8c3998133258902665fe81330c521ea48d082bb03c2012400785a1012a1884199881905aa0bb4206409594d202543ea8a56812b14a44ee8133051d023e30c866b056a120c057408d8a26026411e900e811726bc292813d09ae016e02d8aae8113011c4d485a103d60aec37a87791db626bc2b88325009501f604589b3011226a4294859b00fa265c25f91230e621ddc3af808d1e3e25f2046c9970ec6262c45a84de811726cc4cb891910ca262a044c997008e268425d89b30b3a0f5c398875f224e262a03ec095223e26cc28b807d0b2a26a42b489ae80fb24c47a489b280632c7459684611645000e018800317d21ea431486090116023403e88bc8063000c5f487a9006101f60f5878a806315a4775880c8007000c0478089006220cc41d882f179a449a018c08901b201f44688031110d01f606c87eb00fa022407788030982022c04787c703621b04361917f0e2e29e425940898006022405880d3106612f441440d38982132c45640b181de022425c84930a3a1354077808b011e2f145f8870b022e1d7c16f8425096e1ff2044c0ef0116023c04484cf0926147426a8bc90ec212cc3fe4089951e000c3ee80f10fe101f640e80890162022c468808f00fa2f8445c407d81de0224058807d11a213043af87310aea168447340b1808e0364045808d0162221c46a83050e0e45ec6e540b180fa034c05888bd0982022c2d0858481a7022c0478bcd17c102c606c888480fb000c419807d0116023c5f0882e8113000c045808f011221044198a6100fb1d84386807c81130364045808f011202c44708897036205cc21588ce816300c426380ef01b2022c047888714c21d7c39885a10aea223203ec00301b2022c0468305104900c654787c68007000c5e2870b0ebe2374001808b011e232421584bf0969000e06c80dd00fa000c018808b011a02c41828317047e1c4c1a3829f0fc102c6045808d1a9a218a03ec0311092022c0468d4c802f005c34340039fba18d401885fd02ca02c4001808f011a01f407380fd02f205ec0bb81a50c9a07ec3998435087a474c7b78f2501a63f7a07ec0310c32022c047808d01f9039e01886190116)))) (q (q (ReplayFast.packedGroup 6 0x2fec692821719e9009623780111a2e2fac10b8ce8800f022c00886410ba616b42ff86450bfa180400380250aca324c13280690916020407c885308de345c10c8bea80d3334c2378cc6800f004432085d3000e15940124007802217f42ff857d00d2022c3208645004a324c132809f078a02945e78ccd19a632e465a8cc7198a328c0cf84030d3248e400340a58bfe037a04fc01104b502760088ca301da2f6a045c64308ee146c2fe8601019501e623e81f0804b01e40128bcf042e32c2012c219004901e60088bdb1972085466d4041893e2fda008c0111b8a17fc0208011009618045f98beb075e30aa020c0410022012c2ff860104b10106008804b0bfa18041db83c1093e359a01ec8f116a5004632186450c0200440828011008205941d6829b0bba17942fe807905fa0be41a18351011632345e78cc10326027c5bf81ff007a0bbc0538c28811700442fe85ff014a01042fe8079009a0bf203cc5ff197a02cc00a40418c8619143008c610da1004602080a90c0204a42ff85dd0bca17f403c801105fa0d4417791c50156161c0458bcb17c62f1c0b382ff17ae02745e780b3073502ae32185fd0c022efc0798d1d160a30fa054c5fd00fa07fc14d81110f5e1b6410e40118c0204a432186450bfa19040088bdf0b0e022e254804880f317f417c808a8083180409483ad0c8619142fe864100fa02ac27d80a9015a30940088c3901c6010403c82fd0d1a0d0c1a886cb0376064c61a40ad8c0202042ff886b0bc244840598596815718042fe81290bfe12740658107187d029e32186450c02471408140a58166122a04fc07d255e0442045c6430bfe19142fe86010c8204a4045409d8bfe092a04dc48b1851022e0838010810f0c5c16140858252406c07b8f0c8103021404081110f521ccc7ac40818102003e00780290045020608887a900b60214399808b010201bc3154081805a02140408037129a01bc0434091826a2832045cea31429016e007805b0052022a046c48911d9016e08887b10ede1ea43ac80850e6601bc02d83351d96135404e850f01221cbc1f3859d16a202e45c7405b81160c3421b802d010a16a41998081011a0544061805b0e7e0c4414d809a813b2edc397409b8e6604443d487b30e3201ac39783470127167457c409181ea0442046c08b061a10dc19980810c6a47fc04680b3058234a418184fd00b610cc0fc83ab014902362d4830d227a1cfa045c0850e6604443d480231121021602a800f02221ea4042833310320204176804709a218d4186815105c610dc05980d70d76028c0ea4085810a011c2a08142810b011c592872f155a08a44ee40818c321884007807c80e71eac891400f805a003a038c5a10cf1017e289808d04723ada016c12f005a0cc41b78364805b00b41b2405b8cd61064334402d80be00b402d80c3018d00b61858093005a006c04880ab030d016e152805f0c4a016a02fc05f00e207344bf82ca80e302bc024405f8b7e14c200bc635002d016e18580a680af00a402d4031816a1e541898a008053017c0f0809900ae15d402f81e10aee00a402780470e6600c40388b2d16b62e6c15d8d7306fe332a038c0470e66197a018c65f175d00a602f8047005615a42ba8071008e15d4280802b00be07843da8031005216745d740318b3a2c02014c0470aea140402f81e10f6a00a40d8859d143900a62ba805f03c20aec37b876f00ae188402385010ad226bc2bb86f3062219a476580290b5a1354288847f006101c628089af03c2325417a8009040a197c5654057808e00ac2ba80bd00be07842b48057079e01c44d7850105761bd437c91a10f0a18e4389808100e610bc5d740818b3a2eea039c42f143a15845804057817a017c02385750a9607842b4889509de015c03990d721ce0fac3da40739d1a0522038c1e11d1900a601589ff00522b9a02fc5750135015e2ba82fd0057011c2d5802b0aea15dc05e805f02720c2402b84a10345017e2b4802b0b560ab47b3405d84e60422015c02b0aea06e202ac1230091013e3b1805a80570c1c0114003832609d407f86cb0005008e2ba808b0c42016c31a85ff00ba008c2a28675237e10cc2fd4023808e0ccc02d8577162615a402e80230056013c31086350bfe015402f832d1aaa01cc2a1807101760bba02fc04f00ba011c199805b0aee2c4c2b480230056169c02c80c300bd01ce03987c480ab169c02c80c303ee017a015c02d0056330c10681c30cfa1f12011c577088201542bb86e5009e18845dc80470ad2016c58985a700b203cc2e985ad010215143c980010dba008a040c5a70aee047a02ac57700ba188402d86350bfe01540e5405d8aee169c2fb811f0aee02dc2d3804f008e016c2bb8b130bf217dc31a85ff0ad21884199811300ba0164061805f05621f1202ec05b003600bc661847080b30ccc06b873f11160622027c621008e15dc2b4805b16260ccc39986350bfe02fc19a8cd51d96173c0d381ab07120bbc25385f7010a1f142a5813700ba025c04080590302013a042c6b5010a2b72045c04700b61272040c5ad012e008a02fc0bf0182016c2bb80470aea2c4c24c85690fa20004106822f1f7a46441f78c4d0f26297c52a8a49084e090202dc577013a15d42d380470ad2016c02f85d30b5a0204045801f0942057a045c1f300a6128404b40818c9e) (q (ReplayFast.packedGroup 6 0x9941ba80ef00da018c275852080db0084323864b099e099406080698c32019e31a804e80c7035c19d909e8077008426784d10a322b342b782670c3218d401d86311a650086291849700961b9424980118aea0e440784007803e00740108007057210cc008405b8c8e305a00bc0e10a45000e0018016809f000c073404980061732023c00309f9010600182908077000c1c4403980060c8a018c003108900b6001915e804b000c130401380060742008c0030bf5001e00f80210a6900060098951000e00040028477005a012c4c78011132202c40f589a319de1dac8c340078002001423b802d000e012c249893d12e6260430b84c9084e26542048024800f00042ba8001005a00c400284770096011c02082bb0dee1d2c0038b3d167d001e00180070062000414289990076153c016803905e20c2c26984130b9a2e142778e95027e43c2020c02d000200c4003803905e207840f3804114c9011e0168119009501060c183f901b2071a01dc001002200b4025856f02322e3201cc13116ce1a02018c01312a100b62bd8000802700040188013005a249c0f6865a805b08dc493802d000e00044ca859d0aea26442bd831701ca1564262898e805b00c40004013932200462ba8001800e01f4000899900b6013c4c880110002025403e86070c521ea43ba86728023001c000899900fa016c3b1801100722ff45334011800e00044cc807d00b61d8c027802d15d629945c681110dce1ea43d98311234208fc38c8a44800301f400091210c9e001c60580010026089c03e802d1c122baa000c03b000e0104186807d02221ea411f91a1005a0aec0f0800115d6004426880868077001c020830d002601f408887a90b3608fc8d080070e5e12e4043803a808300b4518807d02221e9c8988e6302d601f4531804700822992009c07d02221ecc38c87a722621ea411f802d000e059402480631462213c2dd9287227e398c0ca827701d21044856810f04f6481c00981570e09018e03e81110092001c3278c0b22421ea48d08fa914c9012603e81110f661c643d4823f2342001c0249287053642b410f8bf9020101260168aec80772544016c07d005a00ec4cc404182221ea43ba853703d63b44020401180fa2e3c95987a9164e3a8a003c055002202240128055002202240038951121e15ec2b780e513261f9c29382eb02e2051a008c0110091015e2bd804a8093001c0248aef000e275c02b8aec809301245018b89170e015e0b18110809301240f0809900ad0126024806300af140402b87b51722166c5cd4063809203ec02bca090ad226bc0318999173614ac02b80d280c706c41118b68808329a48908b8e800f001c03e804903c200b497a8998807b047497a40359b4208242434007800a00442498007009611dc01a89f5166215d403b838316c500d60028011000e11dc01a890f0aea018c4c881ed01c900d60028011092625ca018c999016200962ba89908023263c2ba81b31321001e0028495092e26044c783571ea625ca001c035000e17fc32286410006014c0fa86db039e09a2001c03d000e0f2c0188011022e000c01285fd0c02161c06580070bfa194c0ee82fc8023000c00380110bfe19142fe864119a2122c329826c8063001c32186450c02043432080110c8a00c413680030bfe17f404d403d8006001c00886430bfe19142fe86010c821b3437280db04da161c020809a8007180404085ad000613540338d93007a1782033c067000e190c32286010d9a036c024406780ce00f40208c3f0006135430080810b5a190c6c98523128d019e1e580068007000c01ec601000e190c32281048063194c003400380ce17f4300849d008200c40338601010216b40088069007a01b46918ca71afa35d4076840318ee00dc08d88371426000c8e0406d8c0210ec2828036807b010430080810bfe17f461f803d1b2e251a034c60100d2141401b806d00f230e2036c3c9000d01a600383c91ab500c60338601010217fc025808d0fb635f46ba806918ee356c01b84c302b230fc08d803080d3180404685ff1aea31dc01b83830121019e321851e804b009403380070bfa18041e580cb1a79019e6988d39009637741d78d2e804b34c400380690796012c69c85ff0c020ebc0d78d2e800f001c00886410ba6009433281ad1939009600885fd0c8a0d640128ddf05fa344410b8008806b004432085d2804b00941d6800709aa00442ff86450c0219042e9857107ca16b48cd8bd31926099400f803500da2f3c6668cb9198e31f465a8cbd00ce100416b82d1189233040ce869924da0e646e9406d8bfe17f4300848b0102364c07c40698c86148a012c02517d6012c6ee8be7075e2fca012c04b004a0ef41d98d62804b012c2ff860107220092020c6010251001e0088041000e022c2fe80691a4634f463482f905ae085c67940698c8617f4300851f093901060088041075a001c04585fd0c022f6c5f98bfb17862fdc04e840317d601b424e91c517be13ec5e392710846066c5f1873904ea042a020c08b0bfa1804020804b0bfa180424f8114804b355c6ac83b717cd001e04580110c82174c2d6800703c2009403485fd0bfe2ddc5c085810f2d01a62ff8601010201a48b68b7880d31804034860519d6049c59b40698b4218040408b3b036e04aa012c0110c82174c00383e5004a) (ReplayFast.packedGroup 5 0x2c006857b00960d84006899f135a2624003c3a108fe3f9c3188ffa800b24ac27489548007003430c800b000618d40078575000a001c19b857b009601fc0088635003d0016005800d00060cdc00291531a3a003430c8027001e129400491530aea18d469981f500261d8c2248445174a080c012879e80270c0c694803900260ae2013c003031a0032002c2f30007003430c857b063e00ac00180050c62012c2ba8295004e0df432983ec804f07d40258209004d00ae00286310af6012c2ba80c3212e347406681f5004f0054090401f80620e5a00cc57b001900460788096801f15bc006400b8016003603e812f001e0034008806f00d62de430486270f52285c6a98bb4802300f4006c019001a01ac0078019003e0c3408887a9047e46842688011029e021c049401f80d6000408887b30e321e9c89887a92342009c00f888f1266296a013cbb514f613a457d401f80d6293200cc0eb0246003c0268111098a1ea403580191d462be200cc1110f521cbc0a783171b9a0002007c00f010201543b181110f5600042a09122801b00341b24011800201cc088400d80561344008800d0ca602840ee852300a2075a006c4d1055a010400681fd0d3e028c941807b1009004618584d10032157419f80dd00210066268830b0aba0cfc00880a319c608dc1a182f9055a003400c8185019e0ff402084e704021a7c34d814d01d20172008c4d100ca15fc12e802c8017004424b804b005e03c401984eb09da004424b844100160684626400b8022125c372800b0c6245a401380830d02017c060801f045d009e00886310022125c372802f0096124c00586811046121c00e8597004e0602019c011092e124c06485750022125c0258493001607d4318837d00ea208c01a8805007e0212017c011092e124c064401782d2018444d40118af600442ba80168023004401040278c32206a008c52309a21484008800b07de15ec4118327004d004600580110aea0e6a008c0110036015a013c48100ad006e019801b20660ec481c401b876a0eec81840119512002e00d800b0022009a010c097079a012a00dc00b0022186431a80530a46133c0238d208023002c24b86cd0926125c008804a8017002c157800b0c320084002915301de15d42bd82ed058236bc025801b00fe025a010c00b092e124c01084d10c8e192c0d086190c6a00bc027826a805f012c37286e101e1008601084eb0a3d008624b804b0926008400d802f08820e4c0784021834229b406b400b8042016c30c800b0076011428e8493159a019a022c4ed008900ee010805b0a46124c060802100d2002a010c03b22a6001401086470c96))) (q (ReplayFast.packedGroup 3 0x21b42be4005801218d40028049000e0c3a002c0070046002c2a08895000a08ac4d34005800e008c6aa80050016001c0118cd51aaa22542a083111d3a32041a08db30735002600c8647000e008c1998621001e012c004857d002233546aa8667066a004c1c88f910ba603cc07840138c8e002c6c6916300b1004600386210012003c011857d0c622ee40fa804b0016173c24d808f089e03c4922805f031e2ada004c0070046012c0fa80090412491404186811046006c05f801d0736056c00b400983ea005422e400780060034004800b060e15ec0258029001e1df4008899b134a001c4c240118efa1c7a004c307001e) (q (ReplayFast.packedGroup 2 0x342ba8003001e002c31a8005000e00dc1a28c8102c21bd43bc899b184e2672003c005001a15d40018635000e30343b184b9045625da003c00d0aea00545254005801a15ec0258005090a00042148240800b002c00685750af6000421a87330096010c18d87b508f647ba001c003000e003c0118019000a) (ReplayFast.packedGroup 1 0xc8005001e05f4002800300e226ac4d3846d000100162ba800c8007000c1638004800700342bd80030ec615d41c8830d001604b424d8020800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35591 : (runProg 6 (evenMask 217) (s35591,get4 s35591 0) p35591).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h20 h26 h28 h29 h30 h38 h64 h76 h80 h84 h90 h93 h99 h102 h104 h107 h109 h116 h117 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s35591 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4022 u12 12) u76 76),(R Z7491 u28 28),(R u1 Z3 1)⟩,⟨(R u20 Z919 20),(R Z5028 u107 107),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u7 Z1984 7),Z6030,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6825,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4430,Z7622,(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),Z5306,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2248,Z6264,Z2248,Z2248⟩,⟨Z3333,Z6931,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z402 1),(R Z4715 u117 117),(R Z7787 u104 104),(R u1 Z402 1)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z5648 u117 117),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨Z2458,Z6460,Z2458,Z2458⟩,⟨Z3579,(R (R Z7075 u80 80) u99 99),Z3579,Z3579⟩⟩,⟨⟨(R Z699 u80 80),(R (R (R (R Z4868 u12 12) u76 76) u107 107) u109 109),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u38 Z1724 38),(R (R Z5812 u107 107) u117 117),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2723,Z6708,Z2723,Z2723⟩,⟨Z3787,(R Z7258 u99 99),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4062,(R (R Z7526 u28 28) u104 104),(R u65 Z23 65)⟩,⟨(R u29 Z1025 29),Z5056,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u38 Z2041 38),Z6100,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u121 Z3057 121),Z6852,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z268,(R Z4498 u117 117),Z7682,Z268⟩,⟨(R u20 Z1199 20),Z5466,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6328 u80 80),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3386,(R Z6961 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z473,(R (R Z4772 u12 12) u76 76),(R Z7843 u104 104),Z473⟩,⟨(R u29 Z1566 29),(R Z5689 u117 117),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z6516 u104 104),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3645,(R Z7102 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4887 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1773,Z5838,Z1773,Z1773⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6738 u28 28),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3840,(R Z7299 u80 80),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4119,Z7556,(R u1 Z39 1)⟩,⟨Z1086,(R Z5249 u107 107),Z1086,Z1086⟩,⟨(R Z2161 u58 58),Z6160,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 Z3204 126),Z6882,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4603 u107 107),Z7722,(R u71 Z321 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5494,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2358 62),Z6366,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3451,(R (R Z6994 u28 28) u99 99),Z3451,Z3451⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4807 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1605 u93 93),(R (R Z5764 u109 109) u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6558 u28 28),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3696,(R Z7154 u99 99),Z3696,Z3696⟩⟩,⟨⟨(R u1 Z814 1),(R Z4929 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1836,Z5960,Z1836,Z1836⟩,⟨(R u120 Z2857 120),(R Z6757 u99 99),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3877,(R Z7358 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4250,(R Z7593 u28 28),(R u65 Z71 65)⟩,⟨Z1121,(R Z5284 u107 107),Z1121,Z1121⟩,⟨Z2193,(R Z6208 u99 99),Z2193,Z2193⟩,⟨Z3254,Z6900,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z338 7),(R Z4647 u109 109),(R (R Z7753 u28 28) u99 99),(R u7 Z338 7)⟩,⟨Z1386,(R Z5618 u107 107),Z1386,Z1386⟩,⟨Z2412,(R Z6412 u28 28),Z2412,Z2412⟩,⟨Z3522,Z7050,Z3522,Z3522⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z4840 u12 12) u76 76) u107 107),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u1 Z1663 1),(R (R Z5789 u107 107) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2643 116),(R Z6632 u99 99),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3741,Z7216,Z3741,Z3741⟩⟩,⟨⟨Z864,Z4995,Z864,Z864⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5992 u28 28),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2951 121),Z6795,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z3983 u12 12) u76 76),(R (R Z7437 u80 80) u99 99),(R (R Z3983 u12 12) u76 76),(R (R Z3983 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4027 u12 12) u76 76),(R Z7502 u28 28),(R u1 Z7 1)⟩,⟨Z958,(R Z5034 u109 109),Z958,Z958⟩,⟨(R u7 Z1992 7),(R Z6044 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),(R Z6834 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4443,(R Z7636 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5435 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2256,Z6284,Z2256,Z2256⟩,⟨Z3351,(R Z6937 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4739 u12 12) u76 76),(R Z7799 u99 99),(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),(R Z5668 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2467,(R Z6476 u104 104),Z2467,Z2467⟩,⟨Z3594,Z7082,Z3594,Z3594⟩⟩,⟨⟨Z703,(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),Z703,Z703⟩,⟨Z1746,(R Z5821 u109 109),Z1746,Z1746⟩,⟨Z2732,(R Z6716 u80 80),Z2732,Z2732⟩,⟨Z3805,(R Z7265 u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4083,(R Z7532 u99 99),(R u65 Z27 65)⟩,⟨(R u29 Z1038 29),Z5216,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u57 Z2089 57),Z6114,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6859,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z295 u102 102),Z4510,(R Z7693 u28 28),(R Z295 u102 102)⟩,⟨(R u120 Z1217 120),Z5472,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2306,(R Z6336 u80 80),Z2306,Z2306⟩,⟨Z3413,(R Z6972 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4777 u12 12) u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1584,Z5696,Z1584,Z1584⟩,⟨(R u57 Z2512 57),Z6532,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3656,Z7124,Z3656,Z3656⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4892 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1790,(R Z5843 u117 117),Z1790,Z1790⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6742,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3859,(R Z7303 u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4203,(R Z7568 u28 28),(R u1 Z43 1)⟩,⟨(R Z1102 u30 30),Z5256,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2166,Z6178,Z2166,Z2166⟩,⟨(R u126 Z3208 126),Z6887,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4615 u107 107),(R Z7737 u28 28),(R u71 Z326 71)⟩,⟨(R (R Z1363 u25 25) u28 28),Z5502,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6376 u99 99),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3471,Z7003,Z3471,Z3471⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4812 u12 12) u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5769,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2599 116),Z6572,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3712,(R Z7166 u104 104),Z3712,Z3712⟩⟩,⟨⟨(R u1 Z827 1),Z4954,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 Z1860 116),Z5968,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2869,Z6761,Z2869,Z2869⟩,⟨Z3881,(R Z7377 u99 99),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4322,Z7601,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1126,(R (R Z5288 u109 109) u117 117),Z1126,Z1126⟩,⟨Z2200,Z6218,Z2200,Z2200⟩,⟨(R Z3259 u128 128),Z6918,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4654,(R Z7758 u28 28),(R u7 Z342 7)⟩,⟨Z1390,(R Z5625 u109 109),Z1390,Z1390⟩,⟨Z2427,(R Z6422 u99 99),Z2427,Z2427⟩,⟨Z3534,(R Z7058 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z654,(R (R Z4844 u12 12) u76 76),Z654,Z654⟩,⟨(R u1 Z1674 1),(R (R Z5794 u107 107) u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6644 u99 99),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3758,(R Z7222 u104 104),Z3758,Z3758⟩⟩,⟨⟨(R u20 Z877 20),Z5001,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u38 Z1928 38),Z6000,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u121 Z2955 121),(R Z6801 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z3998 u12 12) u76 76),(R (R Z7447 u28 28) u80 80),(R (R Z3998 u12 12) u76 76),(R (R Z3998 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4033 u12 12) u76 76) u117 117),(R Z7515 u99 99),(R u1 Z14 1)⟩,⟨(R Z968 u84 84),Z5040,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1997 7),(R Z6062 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3031 57),(R (R Z6841 u28 28) u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4454 u117 117),(R Z7646 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),Z5444,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2279,(R Z6300 u80 80),Z2279,Z2279⟩,⟨Z3372,(R (R Z6941 u80 80) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4744 u12 12) u76 76),Z7814,(R u65 Z430 65)⟩,⟨Z1553,(R (R Z5676 u107 107) u117 117),Z1553,Z1553⟩,⟨(R Z2477 u64 64),(R Z6494 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3613,(R Z7088 u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4877 u12 12) u76 76) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1759 u102 102),(R Z5826 u109 109),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2741 u61 61),(R Z6721 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3821,(R Z7278 u104 104),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4090 u109 109),(R Z7539 u99 99),(R u65 Z31 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5239 u109 109),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2119 121),(R Z6130 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 Z3117 116),(R Z6866 u99 99),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z302 7),Z4584,Z7708,(R u7 Z302 7)⟩,⟨(R u120 Z1228 120),(R Z5480 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2318 u61 61),Z6350,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3424,Z6978,Z3424,Z3424⟩⟩,⟨⟨Z493,(R (R Z4782 u12 12) u76 76),Z493,Z493⟩,⟨Z1589,(R (R Z5753 u107 107) u109 109),Z1589,Z1589⟩,⟨(R u121 Z2542 121),(R (R Z6542 u28 28) u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3670,(R Z7133 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z774,(R (R Z4897 u12 12) u76 76),Z774,Z774⟩,⟨Z1820,Z5852,Z1820,Z1820⟩,⟨Z2837,Z6747,Z2837,Z2837⟩,⟨Z3863,Z7316,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4224 u109 109),(R Z7581 u99 99),(R u65 Z63 65)⟩,⟨Z1106,Z5271,Z1106,Z1106⟩,⟨Z2175,Z6188,Z2175,Z2175⟩,⟨Z3228,(R Z6891 u28 28),Z3228,Z3228⟩⟩,⟨⟨(R u71 Z330 71),(R Z4623 u109 109),(R Z7742 u28 28),(R u71 Z330 71)⟩,⟨Z1372,(R Z5589 u107 107),Z1372,Z1372⟩,⟨(R u126 Z2390 126),Z6386,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3501,(R Z7016 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u29 Z609 29),(R (R (R Z4830 u12 12) u76 76) u109 109),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1637,(R Z5775 u117 117),Z1637,Z1637⟩,⟨Z2625,Z6588,Z2625,Z2625⟩,⟨Z3719,(R Z7178 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z845 65),Z4961,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z1873 38),Z5976,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6773,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3885,Z7387,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4338 u109 109),(R Z7607 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5294 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2209,(R Z6236 u80 80),Z2209,Z2209⟩,⟨Z3318,(R Z6922 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z363 71),Z4672,(R Z7767 u28 28),(R u71 Z363 71)⟩,⟨Z1427,(R Z5631 u109 109),Z1427,Z1427⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6432 u104 104),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3564,Z7062,Z3564,Z3564⟩⟩,⟨⟨Z667,(R (R (R Z4859 u12 12) u76 76) u107 107),Z667,Z667⟩,⟨(R u65 Z1692 65),(R Z5801 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6664,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3763,(R Z7241 u99 99),Z3763,Z3763⟩⟩,⟨⟨Z909,(R Z5017 u117 117),Z909,Z909⟩,⟨(R u38 Z1934 38),Z6008,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u121 Z2959 121),Z6810,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4011 u12 12) u76 76),(R Z7457 u80 80),(R (R Z4011 u12 12) u76 76),(R (R Z4011 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4042 u12 12) u76 76),(R Z7522 u28 28),(R u65 Z19 65)⟩,⟨(R u20 Z982 20),(R Z5047 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2023 71),(R Z6076 u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3045 121),(R Z6845 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z247,Z4476,(R Z7673 u104 104),Z247⟩,⟨Z1177,Z5449,Z1177,Z1177⟩,⟨(R Z2289 u107 107),(R (R Z6312 u28 28) u80 80),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3378,Z6948,Z3378,Z3378⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4749 u12 12) u76 76),(R (R Z7824 u99 99) u104 104),(R u26 Z450 26)⟩,⟨Z1558,(R Z5682 u109 109),Z1558,Z1558⟩,⟨Z2481,(R Z6508 u99 99),Z2481,Z2481⟩,⟨Z3619,(R Z7097 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4882 u12 12) u76 76) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1763 u102 102),(R Z5831 u109 109),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2772,(R Z6733 u80 80),Z2772,Z2772⟩,⟨Z3830,(R Z7293 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z35,Z4094,(R (R Z7547 u99 99) u104 104),Z35⟩,⟨Z1077,(R Z5243 u117 117),Z1077,Z1077⟩,⟨Z2149,Z6138,Z2149,Z2149⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z6874 u104 104),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4595 u107 107),(R Z7715 u99 99),(R u7 Z317 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5488,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2348,Z6358,Z2348,Z2348⟩,⟨Z3441,(R Z6985 u99 99),Z3441,Z3441⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4803 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1601 u93 93),(R Z5759 u107 107),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R Z2581 u52 52) u58 58),(R (R Z6550 u28 28) u104 104),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3689,(R Z7147 u104 104),Z3689,Z3689⟩⟩,⟨⟨Z782,Z4922,Z782,Z782⟩,⟨Z1827,Z5868,Z1827,Z1827⟩,⟨(R Z2848 u56 56),Z6751,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3873,(R Z7333 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4231,(R Z7589 u28 28),(R u65 Z67 65)⟩,⟨Z1114,(R Z5278 u107 107),Z1114,Z1114⟩,⟨Z2185,Z6200,Z2185,Z2185⟩,⟨(R (R Z3232 u61 61) u64 64),Z6895,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z334,(R Z4632 u109 109),(R (R Z7748 u28 28) u99 99),Z334⟩,⟨Z1376,Z5610,Z1376,Z1376⟩,⟨Z2403,Z6404,Z2403,Z2403⟩,⟨Z3512,Z7024,Z3512,Z3512⟩⟩,⟨⟨Z626,(R (R (R Z4834 u12 12) u76 76) u117 117),Z626,Z626⟩,⟨(R (R Z1656 u80 80) u128 128),Z5782,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2634 u52 52),(R Z6610 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3735,Z7202,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z853 65),(R Z4987 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1885,Z5984,Z1885,Z1885⟩,⟨(R u57 Z2945 57),(R (R Z6788 u80 80) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3947,(R (R Z7413 u28 28) u80 80),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4350,(R Z7614 u99 99),(R Z163 u12 12)⟩,⟨(R u7 Z1141 7),(R Z5299 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2243,Z6252,Z2243,Z2243⟩,⟨Z3322,Z6926,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z389 1),Z4704,(R (R Z7777 u99 99) u104 104),(R u1 Z389 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5639 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2453 u107 107) u109 109),Z6448,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3570,(R Z7069 u80 80),Z3570,Z3570⟩⟩,⟨⟨Z686,(R (R Z4863 u12 12) u76 76),Z686,Z686⟩,⟨(R u65 Z1704 65),(R Z5806 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2706 116),(R Z6680 u104 104),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3780,(R (R Z7250 u28 28) u99 99),Z3780,Z3780⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5023 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1945 38),Z6016,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u121 Z2963 121),Z6814,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R (R Z4016 u12 12) u76 76) u107 107),(R (R (R Z7469 u80 80) u99 99) u104 104),(R (R (R Z4016 u12 12) u76 76) u107 107),(R (R (R Z4016 u12 12) u76 76) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4023 u12 12) u76 76),(R Z7494 u99 99),(R u1 Z4 1)⟩,⟨(R u20 Z922 20),(R Z5029 u109 109),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u7 Z1986 7),Z6032,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,(R Z6829 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4434 u107 107),(R Z7623 u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R Z5308 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2250,(R Z6268 u99 99),Z2250,Z2250⟩,⟨Z3337,(R Z6932 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z415 65),(R Z4716 u117 117),Z7791,(R u65 Z415 65)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z5649 u117 117),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨Z2459,Z6464,Z2459,Z2459⟩,⟨Z3589,(R Z7076 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R Z700 u80 80),(R (R (R Z4869 u12 12) u76 76) u107 107),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1726,(R Z5816 u107 107),Z1726,Z1726⟩,⟨Z2726,Z6713,Z2726,Z2726⟩,⟨Z3789,Z7259,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4064,(R Z7527 u28 28),(R u65 Z24 65)⟩,⟨Z1027,Z5210,Z1027,Z1027⟩,⟨(R Z2055 u56 56),Z6108,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3059 121),Z6853,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z287,(R Z4500 u117 117),Z7684,Z287⟩,⟨(R Z1206 u56 56),Z5467,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2294 u76 76),(R (R Z6330 u80 80) u104 104),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3388,(R Z6964 u99 99),Z3388,Z3388⟩⟩,⟨⟨Z484,(R (R Z4774 u12 12) u76 76),Z484,Z484⟩,⟨(R u29 Z1568 29),Z5691,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6518,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3647,Z7103,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4888 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1782,(R Z5839 u117 117),Z1782,Z1782⟩,⟨(R u62 Z2790 62),Z6739,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3841,(R (R Z7300 u80 80) u99 99),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4120,(R Z7557 u104 104),(R u1 Z40 1)⟩,⟨Z1088,(R Z5250 u109 109),Z1088,Z1088⟩,⟨(R Z2162 u58 58),Z6168,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 Z3205 126),Z6884,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4604 u107 107),(R Z7723 u104 104),(R u71 Z322 71)⟩,⟨Z1341,Z5498,Z1341,Z1341⟩,⟨(R u62 Z2360 62),Z6368,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3456,(R Z6995 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4808 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1606,(R Z5766 u109 109),Z1606,Z1606⟩,⟨(R u116 Z2589 116),(R Z6560 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3707,(R Z7155 u99 99),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z817 1),Z4930,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1839 u52 52),Z5962,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u120 Z2858 120),Z6758,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3878,(R Z7359 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z87,Z4251,(R Z7594 u28 28),Z87⟩,⟨Z1123,(R Z5285 u109 109),Z1123,Z1123⟩,⟨Z2194,Z6212,Z2194,Z2194⟩,⟨Z3256,Z6901,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z339 7),(R Z4648 u109 109),(R (R Z7754 u28 28) u104 104),(R u7 Z339 7)⟩,⟨Z1387,(R Z5619 u107 107),Z1387,Z1387⟩,⟨Z2413,Z6416,Z2413,Z2413⟩,⟨Z3524,Z7054,Z3524,Z3524⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R Z4841 u12 12) u76 76) u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u1 Z1666 1),(R (R Z5790 u107 107) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2644 116),(R (R Z6634 u99 99) u104 104),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3754,(R Z7217 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z4997,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u38 Z1925 38),Z5994,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u121 Z2952 121),(R Z6796 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z3984 u12 12) u76 76),(R Z7438 u80 80),(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4030 u12 12) u76 76),Z7506,(R u1 Z10 1)⟩,⟨(R Z964 u84 84),(R Z5035 u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1993 7),Z6048,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),Z6835,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4446,Z7637,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),Z5438,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2259,Z6292,Z2259,Z2259⟩,⟨Z3353,(R Z6938 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4741 u12 12) u76 76),(R Z7802 u99 99),(R u65 Z424 65)⟩,⟨(R u126 Z1542 126),Z5671,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2469,Z6480,Z2469,Z2469⟩,⟨Z3595,Z7084,Z3595,Z3595⟩⟩,⟨⟨(R Z704 u80 80),(R (R (R Z4874 u12 12) u76 76) u107 107),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1752,(R Z5822 u109 109),Z1752,Z1752⟩,⟨Z2735,Z6717,Z2735,Z2735⟩,⟨Z3806,(R Z7267 u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4084,Z7533,(R u65 Z28 65)⟩,⟨Z1046,(R Z5218 u117 117),Z1046,Z1046⟩,⟨(R u57 Z2095 57),Z6120,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6863 u99 99),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4554 u107 107),Z7699,(R Z296 u102 102)⟩,⟨Z1222,(R Z5475 u107 107),Z1222,Z1222⟩,⟨Z2310,(R Z6338 u80 80),Z2310,Z2310⟩,⟨Z3415,Z6973,Z3415,Z3415⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4778 u12 12) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1585,Z5700,Z1585,Z1585⟩,⟨(R u57 Z2518 57),(R Z6534 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3658,(R Z7129 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4893 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,Z5845,Z1791,Z1791⟩,⟨(R u126 Z2816 126),(R Z6743 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3860,Z7308,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4206,Z7572,(R u1 Z44 1)⟩,⟨Z1103,Z5257,Z1103,Z1103⟩,⟨Z2167,Z6180,Z2167,Z2167⟩,⟨(R u126 Z3209 126),Z6888,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4616 u107 107),(R Z7738 u28 28),(R u71 Z327 71)⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5504 u117 117),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R u62 Z2367 62),Z6380,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3472,(R Z7009 u99 99),Z3472,Z3472⟩⟩,⟨⟨Z599,(R (R Z4826 u12 12) u76 76),Z599,Z599⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5770 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2602 116),(R Z6576 u99 99),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3713,Z7167,Z3713,Z3713⟩⟩,⟨⟨(R u1 Z830 1),Z4956,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u116 Z1864 116),(R Z5970 u80 80),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2877 u117 117),(R Z6764 u80 80),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3882,(R (R Z7378 u99 99) u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4332,Z7602,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1127,(R Z5290 u109 109),Z1127,Z1127⟩,⟨Z2204,Z6224,Z2204,Z2204⟩,⟨(R Z3260 u128 128),Z6919,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4658 u117 117),(R (R Z7759 u28 28) u104 104),(R u7 Z343 7)⟩,⟨Z1391,(R Z5626 u109 109),Z1391,Z1391⟩,⟨Z2435,(R Z6424 u99 99),Z2435,Z2435⟩,⟨Z3546,Z7059,Z3546,Z3546⟩⟩,⟨⟨Z656,(R (R (R Z4845 u12 12) u76 76) u117 117),Z656,Z656⟩,⟨(R u1 Z1675 1),(R (R Z5795 u107 107) u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2694 116),(R Z6650 u99 99),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3759,Z7224,Z3759,Z3759⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z5012 u107 107),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u38 Z1930 38),(R Z6002 u99 99),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u121 Z2956 121),Z6802,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z3999 u12 12) u76 76),(R (R (R Z7448 u28 28) u80 80) u104 104),(R (R Z3999 u12 12) u76 76),(R (R Z3999 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4034 u12 12) u76 76) u117 117),Z7516,(R u1 Z15 1)⟩,⟨(R u20 Z971 20),Z5041,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1998,(R Z6064 u28 28),Z1998,Z1998⟩,⟨(R u57 Z3032 57),(R Z6842 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4462,(R Z7648 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5445 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2280,(R Z6304 u80 80),Z2280,Z2280⟩,⟨Z3373,(R Z6942 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4745 u12 12) u76 76),(R (R Z7818 u99 99) u104 104),(R u65 Z431 65)⟩,⟨(R u29 Z1554 29),(R Z5678 u107 107),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2478 u64 64),(R Z6496 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3615,(R Z7090 u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4878 u12 12) u76 76) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1760 u102 102),(R Z5827 u109 109),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2743 u61 61),Z6725,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3823,Z7282,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4091 u109 109),(R Z7541 u104 104),(R u65 Z32 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5240,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6132 u28 28),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R Z3120 u128 128),(R Z6869 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z4587,(R Z7712 u99 99),(R u7 Z314 7)⟩,⟨(R Z1229 u84 84),(R Z5483 u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2319 u61 61),Z6352,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3425,Z6979,Z3425,Z3425⟩⟩,⟨⟨Z506,(R (R Z4783 u12 12) u76 76),Z506,Z506⟩,⟨Z1597,(R Z5754 u107 107),Z1597,Z1597⟩,⟨(R u121 Z2548 121),(R (R Z6544 u28 28) u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3675,(R Z7140 u104 104),Z3675,Z3675⟩⟩,⟨⟨Z778,(R (R (R Z4899 u12 12) u76 76) u117 117),Z778,Z778⟩,⟨Z1822,Z5856,Z1822,Z1822⟩,⟨Z2840,Z6748,Z2840,Z2840⟩,⟨Z3864,(R Z7322 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4226,Z7582,(R u65 Z64 65)⟩,⟨Z1108,(R Z5273 u117 117),Z1108,Z1108⟩,⟨Z2177,Z6192,Z2177,Z2177⟩,⟨Z3229,Z6892,Z3229,Z3229⟩⟩,⟨⟨(R u71 Z331 71),(R Z4624 u109 109),(R (R Z7743 u28 28) u104 104),(R u71 Z331 71)⟩,⟨Z1373,Z5591,Z1373,Z1373⟩,⟨(R u126 Z2393 126),Z6390,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3503,(R Z7018 u99 99),Z3503,Z3503⟩⟩,⟨⟨(R u29 Z615 29),(R (R Z4831 u12 12) u76 76),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1643,Z5777,Z1643,Z1643⟩,⟨Z2629,Z6592,Z2629,Z2629⟩,⟨Z3722,Z7182,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z847 65),Z4979,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u38 Z1876 38),Z5978,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R Z6783 u28 28) u80 80),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨Z3886,(R (R Z7404 u80 80) u99 99),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4340 u109 109),Z7608,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),Z5296,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2210,Z6240,Z2210,Z2210⟩,⟨Z3319,Z6923,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z366 71),Z4686,(R Z7769 u99 99),(R u71 Z366 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5632,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2450 u107 107) u109 109),Z6434,(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3566,(R Z7063 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R Z676 u30 30),(R (R (R Z4860 u12 12) u76 76) u109 109),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1694 65),(R Z5802 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2700 116),Z6672,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3775,Z7242,Z3775,Z3775⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5020,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1935 38),(R Z6010 u104 104),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u121 Z2960 121),(R Z6811 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4012 u12 12) u76 76),(R (R Z7461 u80 80) u99 99),(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4046 u12 12) u76 76),(R Z7523 u28 28),(R u65 Z20 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5050,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6080,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z3046 121),(R Z6849 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z261,(R Z4478 u107 107),Z7674,Z261⟩,⟨Z1182,Z5452,Z1182,Z1182⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6316 u80 80),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3382,(R Z6949 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4750 u12 12) u76 76),(R Z7827 u99 99),(R u26 Z459 26)⟩,⟨Z1560,(R (R Z5683 u109 109) u117 117),Z1560,Z1560⟩,⟨(R (R Z2501 u104 104) u128 128),Z6510,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3620,Z7099,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4883 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1764 u102 102),(R (R Z5833 u109 109) u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u62 Z2777 62),Z6734,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3833,(R Z7294 u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4095,(R Z7548 u99 99),(R u1 Z36 1)⟩,⟨Z1079,Z5245,Z1079,Z1079⟩,⟨Z2151,Z6148,Z2151,Z2151⟩,⟨(R u126 Z3197 126),(R Z6875 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4598 u107 107),(R Z7718 u104 104),(R u71 Z318 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5489,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2351 62),Z6360,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3443,Z6986,Z3443,Z3443⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4804 u12 12) u76 76) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1602 u93 93),(R Z5760 u107 107),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R Z2582 u52 52) u58 58),(R (R Z6552 u28 28) u104 104),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3691,Z7148,Z3691,Z3691⟩⟩,⟨⟨(R Z783 u12 12),Z4925,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1829,(R Z5871 u117 117),Z1829,Z1829⟩,⟨(R Z2849 u56 56),Z6753,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3874,Z7337,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4240 u117 117),(R (R Z7590 u28 28) u99 99),(R u65 Z68 65)⟩,⟨Z1116,(R Z5279 u107 107),Z1116,Z1116⟩,⟨Z2186,Z6202,Z2186,Z2186⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6896 u104 104),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4636 u109 109) u117 117),(R (R (R Z7749 u28 28) u99 99) u104 104),(R u7 Z335 7)⟩,⟨Z1379,(R Z5613 u117 117),Z1379,Z1379⟩,⟨Z2404,Z6406,Z2404,Z2404⟩,⟨Z3517,Z7026,Z3517,Z3517⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4836 u12 12) u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5784 u117 117),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2635 u52 52),Z6614,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3737,Z7204,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z854 65),Z4992,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,Z5986,Z1897,Z1897⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z6789 u80 80),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,⟨(R (R Z3974 u12 12) u76 76),(R (R Z7416 u80 80) u99 99),(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4354 u117 117),(R Z7615 u99 99),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),Z5302,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2244,(R Z6254 u28 28),Z2244,Z2244⟩,⟨Z3323,(R Z6927 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z392 1),Z4706,(R Z7778 u99 99),(R u1 Z392 1)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5642,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2454,Z6452,Z2454,Z2454⟩,⟨Z3572,(R (R Z7072 u28 28) u80 80),Z3572,Z3572⟩⟩,⟨⟨Z687,(R (R (R Z4864 u12 12) u76 76) u117 117),Z687,Z687⟩,⟨Z1712,(R (R Z5807 u107 107) u117 117),Z1712,Z1712⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6688 u104 104),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3782,(R Z7251 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R Z915 u90 90),(R Z5024 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1950 38),Z6018,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u121 Z2964 121),Z6815,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R (R Z4018 u12 12) u76 76) u109 109),(R (R Z7470 u80 80) u99 99),(R (R (R Z4018 u12 12) u76 76) u109 109),(R (R (R Z4018 u12 12) u76 76) u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4024 u12 12) u76 76),Z7495,(R u1 Z5 1)⟩,⟨(R u20 Z926 20),(R Z5031 u109 109),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1987 7),Z6036,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),(R Z6832 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4435 u107 107),Z7627,(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1158 71),(R Z5309 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2253,Z6272,Z2253,Z2253⟩,⟨Z3339,(R Z6933 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4734 u12 12) u76 76),Z7793,(R u65 Z418 65)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5652,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2461,(R Z6468 u99 99),Z2461,Z2461⟩,⟨Z3591,(R (R Z7077 u80 80) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R Z701 u80 80),(R (R (R Z4870 u12 12) u76 76) u107 107),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u38 Z1729 38),(R Z5817 u109 109),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2729,Z6714,Z2729,Z2729⟩,⟨Z3801,Z7261,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4071,(R Z7528 u28 28),(R u65 Z25 65)⟩,⟨(R u29 Z1028 29),(R Z5213 u107 107),(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨Z2083,(R Z6110 u80 80),Z2083,Z2083⟩,⟨Z3071,(R Z6856 u99 99),Z3071,Z3071⟩⟩,⟨⟨Z290,Z4506,(R (R Z7690 u28 28) u99 99),Z290⟩,⟨Z1210,Z5468,Z1210,Z1210⟩,⟨Z2297,(R (R Z6332 u80 80) u104 104),Z2297,Z2297⟩,⟨Z3390,Z6965,Z3390,Z3390⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4775 u12 12) u76 76) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u29 Z1569 29),Z5692,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2507,Z6522,Z2507,Z2507⟩,⟨Z3649,Z7112,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4889 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1787,Z5841,Z1787,Z1787⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6740,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3854,(R Z7301 u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4194,(R Z7558 u104 104),(R u1 Z41 1)⟩,⟨(R Z1098 u30 30),Z5251,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2163,Z6172,Z2163,Z2163⟩,⟨(R u126 Z3206 126),Z6885,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4608 u107 107) u117 117),Z7727,(R u71 Z324 71)⟩,⟨Z1358,(R Z5499 u117 117),Z1358,Z1358⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6370,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3469,(R (R Z6996 u28 28) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4809 u12 12) u76 76) u117 117),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1614,(R Z5767 u109 109),Z1614,Z1614⟩,⟨(R u116 Z2590 116),(R Z6566 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3708,(R Z7158 u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z821 1),Z4931,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u116 Z1858 116),Z5964,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u120 Z2859 120),(R Z6759 u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3879,Z7364,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z88,Z4252,(R Z7596 u28 28),Z88⟩,⟨Z1124,(R Z5286 u109 109),Z1124,Z1124⟩,⟨Z2196,(R Z6214 u104 104),Z2196,Z2196⟩,⟨Z3257,Z6905,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z340 7),Z4650,(R Z7755 u28 28),(R u7 Z340 7)⟩,⟨Z1388,(R (R Z5621 u107 107) u117 117),Z1388,Z1388⟩,⟨Z2423,Z6418,Z2423,Z2423⟩,⟨Z3525,Z7055,Z3525,Z3525⟩⟩,⟨⟨Z652,(R (R Z4842 u12 12) u76 76),Z652,Z652⟩,⟨(R u1 Z1668 1),(R (R Z5791 u107 107) u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2646 116),(R (R Z6636 u99 99) u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3756,(R Z7220 u99 99),Z3756,Z3756⟩⟩,⟨⟨(R u26 Z873 26),(R Z4998 u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u38 Z1926 38),Z5996,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u121 Z2953 121),(R Z6799 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z3990 u12 12) u76 76),(R (R Z7445 u28 28) u80 80),(R (R Z3990 u12 12) u76 76),(R (R Z3990 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4031 u12 12) u76 76),Z7508,(R u1 Z12 1)⟩,⟨(R Z966 u84 84),Z5036,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1995 7),Z6052,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),(R Z6839 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4447,Z7639,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5439 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2264 u12 12),(R Z6294 u80 80),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3355,(R (R Z6939 u80 80) u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4742 u12 12) u76 76) u107 107),Z7804,(R u65 Z427 65)⟩,⟨(R u126 Z1546 126),(R (R Z5672 u107 107) u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2472,Z6484,Z2472,Z2472⟩,⟨Z3596,(R Z7085 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z705,(R (R (R Z4875 u12 12) u76 76) u107 107),Z705,Z705⟩,⟨Z1753,(R Z5823 u109 109),Z1753,Z1753⟩,⟨Z2738,Z6719,Z2738,Z2738⟩,⟨Z3809,(R (R Z7273 u99 99) u104 104),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4086 u107 107),Z7535,(R u65 Z29 65)⟩,⟨(R Z1070 u93 93),Z5221,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2099 57),Z6124,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6864 u99 99) u104 104),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4559 u109 109),(R Z7705 u99 99),(R Z297 u102 102)⟩,⟨(R u120 Z1223 120),(R Z5476 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2313,(R Z6340 u80 80),Z2313,Z2313⟩,⟨Z3417,(R Z6975 u99 99),Z3417,Z3417⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4779 u12 12) u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1586,(R Z5703 u117 117),Z1586,Z1586⟩,⟨(R u121 Z2535 121),(R Z6536 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,(R (R Z7130 u28 28) u99 99),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,Z5846,Z1818,Z1818⟩,⟨Z2825,Z6744,Z2825,Z2825⟩,⟨Z3861,Z7309,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4215,Z7574,(R u1 Z45 1)⟩,⟨Z1104,(R Z5268 u107 107),Z1104,Z1104⟩,⟨Z2171,Z6182,Z2171,Z2171⟩,⟨(R (R u126 Z3210 126) u128 128),Z6889,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4618 u107 107),(R Z7740 u28 28),(R u71 Z328 71)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5505 u117 117),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z6382 u104 104),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3473,Z7010,Z3473,Z3473⟩⟩,⟨⟨(R u29 Z605 29),(R (R Z4828 u12 12) u76 76),(R u29 Z605 29),(R u29 Z605 29)⟩,⟨Z1633,Z5772,Z1633,Z1633⟩,⟨Z2611,Z6580,Z2611,Z2611⟩,⟨Z3715,Z7174,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z840 65),Z4959,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5972 u80 80),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6769 u28 28),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3883,(R Z7383 u104 104),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4334 u107 107),(R Z7605 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1128,(R Z5291 u109 109),Z1128,Z1128⟩,⟨Z2206,Z6230,Z2206,Z2206⟩,⟨(R Z3261 u128 128),Z6920,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4666,(R Z7763 u28 28),(R u7 Z344 7)⟩,⟨Z1392,(R (R Z5628 u109 109) u117 117),Z1392,Z1392⟩,⟨Z2437,Z6426,Z2437,Z2437⟩,⟨Z3550,Z7060,Z3550,Z3550⟩⟩,⟨⟨Z657,(R (R Z4847 u12 12) u76 76),Z657,Z657⟩,⟨(R u1 Z1677 1),(R Z5796 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 Z2695 116),(R Z6652 u99 99),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3760,(R Z7228 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u26 Z882 26),(R Z5013 u109 109),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u38 Z1931 38),(R Z6004 u99 99),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z2957 121),Z6803,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4002 u12 12) u76 76),(R (R Z7449 u28 28) u80 80),(R (R Z4002 u12 12) u76 76),(R (R Z4002 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4035 u12 12) u76 76) u117 117),(R Z7517 u104 104),(R u1 Z16 1)⟩,⟨(R u20 Z973 20),(R Z5043 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2018 71),Z6068,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),(R (R Z6843 u28 28) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4466,Z7654,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5446 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2282,(R Z6308 u80 80),Z2282,Z2282⟩,⟨Z3375,Z6946,Z3375,Z3375⟩⟩,⟨⟨Z436,(R (R Z4746 u12 12) u76 76),(R Z7822 u99 99),Z436⟩,⟨(R u29 Z1555 29),(R Z5679 u107 107),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2479 u64 64),Z6500,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3616,Z7091,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1761 u102 102),(R (R Z5828 u109 109) u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2744 u61 61),Z6731,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3824,(R Z7283 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4092 u109 109),Z7542,(R u65 Z33 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5241,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2136,Z6134,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6871,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4590 u107 107) u109 109),(R (R Z7713 u99 99) u104 104),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R Z5486 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2320 u61 61),Z6354,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3427,Z6981,Z3427,Z3427⟩⟩,⟨⟨Z509,(R (R Z4800 u12 12) u76 76),Z509,Z509⟩,⟨Z1598,(R Z5756 u107 107),Z1598,Z1598⟩,⟨(R Z2556 u117 117),(R Z6546 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3677,(R Z7145 u99 99),Z3677,Z3677⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4900 u12 12) u76 76) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1823,(R Z5859 u117 117),Z1823,Z1823⟩,⟨Z2842,(R Z6749 u80 80),Z2842,Z2842⟩,⟨Z3866,Z7326,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4227,Z7584,(R u65 Z65 65)⟩,⟨Z1112,Z5275,Z1112,Z1112⟩,⟨Z2180,(R Z6194 u28 28),Z2180,Z2180⟩,⟨Z3230,Z6893,Z3230,Z3230⟩⟩,⟨⟨(R u71 Z332 71),(R Z4627 u109 109),(R Z7744 u28 28),(R u71 Z332 71)⟩,⟨Z1374,(R Z5594 u117 117),Z1374,Z1374⟩,⟨Z2401,Z6392,Z2401,Z2401⟩,⟨Z3505,(R Z7022 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u29 Z618 29),(R (R Z4832 u12 12) u76 76),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R Z1654 u128 128),(R Z5779 u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2632,Z6600,Z2632,Z2632⟩,⟨Z3729,(R (R Z7195 u80 80) u99 99),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z849 65),Z4981,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1877 38),Z5980,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u57 Z2939 57),(R (R Z6786 u80 80) u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z3895 u12 12) u76 76),(R Z7405 u80 80),(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z141,Z4344,(R Z7612 u99 99),Z141⟩,⟨(R u7 Z1137 7),Z5297,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2212,Z6244,Z2212,Z2212⟩,⟨Z3320,Z6924,Z3320,Z3320⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4687,Z7770,(R (R Z386 u80 80) u104 104)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5634 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2451 u109 109),Z6438,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3568,Z7064,Z3568,Z3568⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4861 u12 12) u76 76),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1695 65),(R (R Z5803 u107 107) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6674 u104 104),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3776,(R Z7243 u104 104),Z3776,Z3776⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5021 u107 107) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u38 Z1936 38),(R Z6012 u104 104),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u121 Z2961 121),Z6812,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R (R Z4014 u12 12) u76 76) u107 107),(R Z7462 u80 80),(R (R (R Z4014 u12 12) u76 76) u107 107),(R (R (R Z4014 u12 12) u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4047 u12 12) u76 76),(R (R Z7524 u28 28) u99 99),(R u65 Z21 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z5052 u117 117),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u38 Z2031 38),(R Z6084 u104 104),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u121 Z3048 121),Z6850,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u38 Z266 38),Z4486,Z7675,(R u38 Z266 38)⟩,⟨(R u20 Z1187 20),Z5453,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z6324 u80 80) u99 99),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3384,Z6953,Z3384,Z3384⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4769 u12 12) u76 76),(R Z7829 u99 99),(R u26 Z460 26)⟩,⟨(R u29 Z1564 29),(R Z5685 u109 109),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6512,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3642,(R Z7100 u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4884 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1766,(R (R Z5834 u109 109) u117 117),Z1766,Z1766⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6735,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3835,(R (R Z7297 u28 28) u80 80),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4108 u117 117),(R Z7549 u99 99),(R u1 Z37 1)⟩,⟨Z1082,Z5246,Z1082,Z1082⟩,⟨(R Z2157 u58 58),(R Z6150 u104 104),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3198 126),Z6878,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4599 u107 107),Z7719,(R u71 Z319 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5492,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2354 62),(R Z6362 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3445,Z6988,Z3445,Z3445⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4805 u12 12) u76 76) u109 109),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1603 u93 93),(R Z5761 u109 109),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6554 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3692,Z7149,Z3692,Z3692⟩⟩,⟨⟨(R Z784 u12 12),Z4927,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1831,Z5956,Z1831,Z1831⟩,⟨(R Z2850 u56 56),(R Z6754 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3875,Z7347,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4246,(R Z7591 u28 28),(R u65 Z69 65)⟩,⟨Z1118,(R (R Z5281 u107 107) u117 117),Z1118,Z1118⟩,⟨Z2187,Z6204,Z2187,Z2187⟩,⟨(R (R Z3234 u61 61) u64 64),Z6897,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4643 u109 109),(R (R Z7750 u28 28) u99 99),(R u7 Z336 7)⟩,⟨Z1381,Z5615,Z1381,Z1381⟩,⟨Z2407,Z6408,Z2407,Z2407⟩,⟨Z3519,Z7037,Z3519,Z3519⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4837 u12 12) u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5785 u117 117),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2637 u52 52),Z6626,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3738,(R Z7210 u104 104),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z856 65),(R Z4993 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z5988,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2949 121),(R Z6790 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z3975 u12 12) u76 76),(R Z7417 u80 80),(R (R Z3975 u12 12) u76 76),(R (R Z3975 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4356 u117 117),(R Z7618 u104 104),(R Z189 u76 76)⟩,⟨(R u7 Z1145 7),(R Z5303 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2245,(R Z6256 u28 28),Z2245,Z2245⟩,⟨Z3326,Z6928,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z396 1),Z4707,(R Z7779 u99 99),(R u1 Z396 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5643 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2455,(R Z6454 u28 28),Z2455,Z2455⟩,⟨Z3574,(R Z7073 u80 80),Z3574,Z3574⟩⟩,⟨⟨Z695,(R (R Z4866 u12 12) u76 76),Z695,Z695⟩,⟨Z1714,(R Z5809 u107 107),Z1714,Z1714⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6690,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3783,(R Z7253 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5025 u107 107) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1977,Z6020,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6818,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R (R Z4019 u12 12) u76 76) u109 109),(R (R Z7474 u80 80) u104 104),(R (R (R Z4019 u12 12) u76 76) u109 109),(R (R (R Z4019 u12 12) u76 76) u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4026 u12 12) u76 76),Z7497,(R u1 Z6 1)⟩,⟨Z943,(R (R Z5032 u109 109) u117 117),Z943,Z943⟩,⟨(R u7 Z1990 7),Z6040,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),Z6833,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z194,(R Z4439 u109 109),(R Z7633 u28 28),Z194⟩,⟨(R u71 Z1161 71),Z5312,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2254,(R Z6276 u104 104),Z2254,Z2254⟩,⟨Z3341,(R (R Z6936 u28 28) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4736 u12 12) u76 76),(R (R Z7798 u99 99) u104 104),(R u65 Z421 65)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z5665,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2463,Z6472,Z2463,Z2463⟩,⟨Z3593,(R Z7078 u80 80),Z3593,Z3593⟩⟩,⟨⟨(R Z702 u80 80),(R (R (R Z4871 u12 12) u76 76) u107 107),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1740,(R (R Z5819 u109 109) u117 117),Z1740,Z1740⟩,⟨Z2731,Z6715,Z2731,Z2731⟩,⟨Z3803,Z7262,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4076,(R Z7530 u28 28),(R u65 Z26 65)⟩,⟨(R u29 Z1032 29),Z5215,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u57 Z2086 57),(R Z6112 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6858 u104 104),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z294,Z4508,(R Z7691 u28 28),Z294⟩,⟨(R u120 Z1212 120),Z5471,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2304,(R Z6334 u80 80),Z2304,Z2304⟩,⟨Z3412,(R Z6966 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4776 u12 12) u76 76) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1578,(R Z5694 u117 117),Z1578,Z1578⟩,⟨(R u57 Z2509 57),Z6524,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3651,Z7122,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,Z5842,Z1788,Z1788⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6741 u99 99),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3858,(R (R Z7302 u80 80) u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4196,Z7561,(R u1 Z42 1)⟩,⟨(R Z1101 u30 30),(R Z5254 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2164,(R Z6176 u80 80),Z2164,Z2164⟩,⟨(R u126 Z3207 126),(R Z6886 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4614 u107 107),(R (R Z7734 u28 28) u99 99),(R u71 Z325 71)⟩,⟨Z1361,Z5501,Z1361,Z1361⟩,⟨(R u62 Z2364 62),(R Z6374 u99 99),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3470,(R Z6997 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4811 u12 12) u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5768,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2598 116),(R Z6568 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3710,(R Z7163 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u1 Z823 1),(R Z4933 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1859,Z5966,Z1859,Z1859⟩,⟨(R u120 Z2860 120),Z6760,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3880,Z7371,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4318,Z7599,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1125,(R Z5287 u109 109),Z1125,Z1125⟩,⟨Z2198,(R Z6216 u104 104),Z2198,Z2198⟩,⟨(R Z3258 u128 128),Z6911,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4651,(R Z7756 u28 28),(R u7 Z341 7)⟩,⟨Z1389,(R Z5623 u107 107),Z1389,Z1389⟩,⟨Z2425,Z6420,Z2425,Z2425⟩,⟨Z3531,Z7057,Z3531,Z3531⟩⟩,⟨⟨Z653,(R (R Z4843 u12 12) u76 76),Z653,Z653⟩,⟨(R u1 Z1672 1),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2665 u99 99),(R Z6638 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3757,Z7221,Z3757,Z3757⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z5000,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u38 Z1927 38),Z5998,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u121 Z2954 121),Z6800,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z3992 u12 12) u76 76),(R (R (R Z7446 u28 28) u80 80) u99 99),(R (R Z3992 u12 12) u76 76),(R (R Z3992 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4032 u12 12) u76 76),(R Z7512 u28 28),(R u1 Z13 1)⟩,⟨(R Z967 u84 84),(R Z5038 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1996 7),Z6056,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3030 57),(R Z6840 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4450,(R (R Z7645 u28 28) u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),Z5442,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2267 u12 12),(R Z6296 u80 80),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3359,(R Z6940 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4743 u12 12) u76 76) u109 109),(R Z7808 u104 104),(R u65 Z428 65)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5673 u107 107),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2475 u64 64),Z6492,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3610,Z7087,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4876 u12 12) u76 76) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,(R (R Z5824 u109 109) u117 117),Z1758,Z1758⟩,⟨(R Z2740 u61 61),Z6720,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3818,(R Z7275 u99 99),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4087 u107 107),Z7536,(R u65 Z30 65)⟩,⟨(R Z1072 u117 117),(R Z5238 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2117 121),Z6128,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z3106 116),(R Z6865 u99 99),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z298 u102 102),Z4567,Z7706,(R Z298 u102 102)⟩,⟨(R u120 Z1224 120),(R Z5479 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2316 u61 61),(R Z6348 u80 80),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3422,Z6976,Z3422,Z3422⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4780 u12 12) u76 76) u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1588,Z5707,Z1588,Z1588⟩,⟨(R u121 Z2541 121),(R Z6538 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3668,(R (R Z7132 u28 28) u104 104),Z3668,Z3668⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4896 u12 12) u76 76),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1819,(R Z5848 u117 117),Z1819,Z1819⟩,⟨Z2836,Z6745,Z2836,Z2836⟩,⟨Z3862,Z7314,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4221 u109 109),(R Z7578 u28 28),(R u65 Z62 65)⟩,⟨Z1105,(R Z5269 u109 109),Z1105,Z1105⟩,⟨Z2173,Z6184,Z2173,Z2173⟩,⟨Z3211,Z6890,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z329 71),(R Z4619 u107 107),(R (R Z7741 u28 28) u99 99),(R u71 Z329 71)⟩,⟨Z1370,Z5588,Z1370,Z1370⟩,⟨(R u126 Z2386 126),(R Z6384 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3475,Z7012,Z3475,Z3475⟩⟩,⟨⟨Z606,(R (R (R Z4829 u12 12) u76 76) u107 107),Z606,Z606⟩,⟨Z1634,Z5773,Z1634,Z1634⟩,⟨Z2613,(R Z6584 u104 104),Z2613,Z2613⟩,⟨Z3716,Z7175,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z843 65),Z4960,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z5974,Z1871,Z1871⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6772 u99 99),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3884,Z7385,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4336 u107 107),Z7606,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,Z5292,Z1129,Z1129⟩,⟨Z2207,Z6232,Z2207,Z2207⟩,⟨Z3317,Z6921,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z361 71),Z4671,(R Z7765 u28 28),(R u71 Z361 71)⟩,⟨Z1393,(R Z5630 u109 109),Z1393,Z1393⟩,⟨(R (R Z2448 u107 107) u109 109),Z6428,(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3563,(R Z7061 u99 99),Z3563,Z3563⟩⟩,⟨⟨Z663,(R (R Z4848 u12 12) u76 76),Z663,Z663⟩,⟨(R u1 Z1678 1),(R Z5800 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6656 u104 104),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3762,Z7232,Z3762,Z3762⟩⟩,⟨⟨Z897,Z5015,Z897,Z897⟩,⟨(R u38 Z1933 38),Z6006,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u121 Z2958 121),(R Z6808 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4010 u12 12) u76 76),(R Z7455 u80 80),(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4036 u12 12) u76 76) u117 117),Z7518,(R u1 Z18 1)⟩,⟨(R u20 Z976 20),Z5046,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2019 71),(R Z6074 u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),(R Z6844 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4467,Z7661,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),Z5447,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2285,(R (R Z6310 u28 28) u80 80),Z2285,Z2285⟩,⟨Z3376,Z6947,Z3376,Z3376⟩⟩,⟨⟨Z440,(R (R (R Z4747 u12 12) u76 76) u117 117),(R (R Z7823 u99 99) u104 104),Z440⟩,⟨(R u29 Z1557 29),(R Z5680 u109 109),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2480 u64 64),(R Z6506 u99 99),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3618,Z7096,Z3618,Z3618⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4881 u12 12) u76 76) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1762,(R Z5830 u109 109),Z1762,Z1762⟩,⟨(R Z2745 u61 61),Z6732,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3825,Z7287,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4093,Z7543,(R u65 Z34 65)⟩,⟨Z1076,Z5242,Z1076,Z1076⟩,⟨Z2140,Z6136,Z2140,Z2140⟩,⟨(R u62 Z3191 62),Z6873,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4594 u107 107),(R Z7714 u99 99),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),(R Z5487 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2321 u61 61),Z6356,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3430,(R Z6982 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z512,(R (R Z4801 u12 12) u76 76),Z512,Z512⟩,⟨(R Z1600 u93 93),(R (R Z5757 u107 107) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2560,(R Z6548 u28 28),Z2560,Z2560⟩,⟨Z3684,Z7146,Z3684,Z3684⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4903 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1825,(R Z5864 u117 117),Z1825,Z1825⟩,⟨(R Z2847 u56 56),Z6750,(R Z2847 u56 56),(R Z2847 u56 56)⟩,⟨Z3868,Z7329,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4230,(R Z7588 u28 28),(R u65 Z66 65)⟩,⟨Z1113,(R (R Z5277 u107 107) u109 109),Z1113,Z1113⟩,⟨Z2183,(R Z6196 u28 28),Z2183,Z2183⟩,⟨Z3231,(R Z6894 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z333 71),(R Z4630 u109 109),(R Z7745 u28 28),(R u71 Z333 71)⟩,⟨Z1375,Z5596,Z1375,Z1375⟩,⟨Z2402,Z6400,Z2402,Z2402⟩,⟨Z3510,Z7023,Z3510,Z3510⟩⟩,⟨⟨Z621,(R (R Z4833 u12 12) u76 76),Z621,Z621⟩,⟨(R (R Z1655 u80 80) u128 128),Z5781,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2633,(R Z6602 u99 99),Z2633,Z2633⟩,⟨Z3733,(R Z7196 u80 80),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z851 65),(R Z4983 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1879 38),Z5982,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u57 Z2940 57),(R Z6787 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z3939 u107 107),(R Z7408 u80 80),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4346,(R (R Z7613 u99 99) u104 104),(R u20 Z160 20)⟩,⟨(R u7 Z1139 7),Z5298,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2242,Z6248,Z2242,Z2242⟩,⟨Z3321,(R Z6925 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z387,Z4690,(R Z7776 u99 99),Z387⟩,⟨(R (R Z1443 u76 76) u90 90),Z5636,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2452 u107 107),Z6440,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3569,(R Z7068 u80 80),Z3569,Z3569⟩⟩,⟨⟨Z683,(R (R Z4862 u12 12) u76 76),Z683,Z683⟩,⟨(R u65 Z1703 65),(R Z5805 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6678 u104 104),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3778,Z7245,Z3778,Z3778⟩⟩,⟨⟨(R Z913 u84 84),(R Z5022 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1937 38),Z6014,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u121 Z2962 121),(R Z6813 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R (R Z4015 u12 12) u76 76) u107 107),(R Z7464 u80 80),(R (R (R Z4015 u12 12) u76 76) u107 107),(R (R (R Z4015 u12 12) u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4048 u12 12) u76 76),(R Z7525 u28 28),(R u65 Z22 65)⟩,⟨Z1023,(R Z5053 u117 117),Z1023,Z1023⟩,⟨(R u38 Z2032 38),Z6092,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u121 Z3055 121),(R Z6851 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u38 Z267 38),Z4494,Z7677,(R u38 Z267 38)⟩,⟨(R u20 Z1193 20),(R Z5464 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6326 u80 80),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3385,Z6955,Z3385,Z3385⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4771 u12 12) u76 76),(R Z7836 u104 104),(R Z462 u12 12)⟩,⟨(R u29 Z1565 29),(R Z5686 u109 109),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6514 u104 104),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3644,Z7101,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1770,(R Z5837 u109 109),Z1770,Z1770⟩,⟨(R u62 Z2781 62),Z6737,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3837,(R Z7298 u80 80),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4116,(R Z7552 u104 104),(R u1 Z38 1)⟩,⟨Z1083,Z5248,Z1083,Z1083⟩,⟨(R Z2159 u58 58),Z6154,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 Z3199 126),Z6880,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4602 u107 107),Z7720,(R u71 Z320 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5493,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6364 u28 28),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3446,(R Z6993 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z519,(R (R Z4806 u12 12) u76 76),Z519,Z519⟩,⟨Z1604,(R Z5762 u109 109),Z1604,Z1604⟩,⟨(R Z2585 u58 58),(R Z6556 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3694,(R (R Z7153 u99 99) u104 104),Z3694,Z3694⟩⟩,⟨⟨Z811,(R Z4928 u107 107),Z811,Z811⟩,⟨Z1833,Z5958,Z1833,Z1833⟩,⟨(R u120 Z2856 120),Z6756,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3876,(R Z7356 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4248,(R (R Z7592 u28 28) u104 104),(R u65 Z70 65)⟩,⟨Z1119,(R Z5283 u107 107),Z1119,Z1119⟩,⟨Z2188,(R Z6206 u99 99),Z2188,Z2188⟩,⟨(R (R Z3235 u61 61) u64 64),Z6898,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4644 u109 109),(R (R Z7751 u28 28) u99 99),(R u7 Z337 7)⟩,⟨Z1384,(R (R Z5617 u107 107) u109 109),Z1384,Z1384⟩,⟨Z2408,(R Z6410 u28 28),Z2408,Z2408⟩,⟨Z3521,(R Z7048 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4839 u12 12) u76 76),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1659,Z5788,Z1659,Z1659⟩,⟨(R u116 Z2640 116),Z6628,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3739,Z7212,Z3739,Z3739⟩⟩,⟨⟨Z859,(R Z4994 u109 109),Z859,Z859⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5990 u28 28),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2950 121),Z6794,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z3976 u12 12) u76 76),(R Z7428 u80 80),(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4422,Z7619,(R Z190 u84 84)⟩,⟨(R u7 Z1146 7),Z5305,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2247,Z6260,Z2247,Z2247⟩,⟨Z3328,Z6929,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z398 1),(R Z4713 u117 117),(R Z7782 u104 104),(R u1 Z398 1)⟩,⟨(R u29 Z1461 29),Z5645,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2456,(R Z6456 u28 28),Z2456,Z2456⟩,⟨Z3575,(R Z7074 u80 80),Z3575,Z3575⟩⟩,⟨⟨Z696,(R (R Z4867 u12 12) u76 76),Z696,Z696⟩,⟨(R u38 Z1723 38),(R Z5810 u107 107),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2722,Z6700,Z2722,Z2722⟩,⟨Z3784,(R Z7254 u28 28),Z3784,Z3784⟩⟩,⟨⟨Z917,(R Z5027 u107 107),Z917,Z917⟩,⟨(R u7 Z1981 7),Z6028,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6823,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R (R Z4020 u12 12) u76 76) u109 109),(R Z7478 u80 80),(R (R (R Z4020 u12 12) u76 76) u109 109),(R (R (R Z4020 u12 12) u76 76) u109 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35591 ok35591)
