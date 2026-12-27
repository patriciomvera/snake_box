import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s36124 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026922978950807610) (lf 936842186350477348) (lf 57349)) (node (lf 12416589991) (lf 1116991671687970868) (lf 12416589991) (lf 12416589991)) (node (lf 129207314768067) (lf 1035953265466703958) (lf 129207314768067) (lf 129207314768067)) (node (lf 129207784521898) (lf 7453340366678639755276) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1155085) (lf 1035947770391609434) (lf 7453277332776530870314) (lf 1155085)) (node (lf 12819226791) (lf 1144016568389730362) (lf 12819226791) (lf 12819226791)) (node (lf 1080978823360118928) (lf 720657313366704136) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023543) (lf 8191246162823429537812) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 1144000075715313692) (lf 7453367415764194721854) (lf 5570207763)) (node (lf 69823350956091) (lf 131948912230464) (lf 69823350956091) (lf 69823350956091)) (node (lf 136354006204616) (lf 7305658325498614562824) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260687) (lf 891795196571336726) (lf 3260687) (lf 3260687))) (node (node (lf 1286173) (lf 94563771875372) (lf 1071975465952804952) (lf 1286173)) (node (lf 8412670172896167501956) (lf 9372062992111659581512) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8634112179769926238370) (lf 7010429357724455305228) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3219847) (lf 882798996190953514) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204359) (lf 136348770959424) (lf 999903577189629988) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 8486421107193269551156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027432139) (lf 8634103167064992415834) (lf 14027432139) (lf 14027432139)) (node (lf 132507192090831) (lf 7010438369321756573716) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7526974222789667537028) (lf 1117018060974129252) (lf 7969903260431649685546) (lf 7526974222789667537028)) (node (lf 1080961229026328720) (lf 9371900854828492554298) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 46734814781461) (lf 828744803935240200) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528373178456) (lf 7453178242589612261398) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 5704491029) (lf 8412670146501176623132) (lf 7969930293024530235454) (lf 5704491029)) (node (lf 532528) (lf 1117019159478976576) (lf 532528) (lf 532528)) (node (lf 122610245066907) (lf 8191147077034557440008) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309863) (lf 101165808435226) (lf 3309863) (lf 3309863))) (node (node (lf 720662262378037388) (lf 8855355984270085161004) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1035941177416278150) (lf 9150566957436944203852) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 65427989127239) (lf 7674521151578461880332) (lf 65427989127239) (lf 65427989127239)) (node (lf 981870490002604060) (lf 108864000491590) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 4630618117) (lf 1117004867103031372) (lf 882806693175001126) (lf 4630618117)) (node (lf 1417261) (lf 1053941275965440052) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 9150621013826612281444) (lf 7449731147) (lf 7449731147)) (node (lf 9372026984762365821102) (lf 972865490375082004) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1433745) (lf 1144050653854679160) (lf 8191327243009885143088) (lf 1433745)) (node (lf 3557064724) (lf 9371999934020294885434) (lf 3557064724) (lf 3557064724)) (node (lf 52232775721031) (lf 7231817306008113594376) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826371108926) (lf 909809593067274262) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 1237015) (lf 9371927859933582409756) (lf 8191291225207982391364) (lf 1237015)) (node (lf 8338874188302428700867) (lf 8043735289215570313288) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6376054815) (lf 855758702970912776) (lf 6376054815) (lf 6376054815)) (node (lf 3162439) (lf 7010555466210603302938) (lf 3162439) (lf 3162439))) (node (node (lf 14966579351) (lf 1144008871808516140) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745221) (lf 1035944469373567060) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108016365720617126) (lf 972865489838211084) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 981879286095626284) (lf 972885282389688388) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 1630343) (lf 1144030862645379156) (lf 7674737338654227218470) (lf 1630343)) (node (lf 3288719399) (lf 8855473082258443518004) (lf 3288719399) (lf 3288719399)) (node (lf 5436448841) (lf 9372063014101892137072) (lf 5436448841) (lf 5436448841)) (node (lf 132507124760752) (lf 7453277320681902964756) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 3288473609) (lf 8486313007608072929308) (lf 936857586492899398) (lf 3288473609)) (node (lf 32439015923739) (lf 1026932871938015296) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973401673) (lf 999887087334047752) (lf 5973401673) (lf 5973401673)) (node (lf 3293443) (lf 891813891356016662) (lf 3293443) (lf 3293443))) (node (node (lf 85231410240267290920763402) (lf 810742495222071340) (lf 8781623065464292442182) (lf 85231410240267290920763402)) (node (lf 125907840311491) (lf 9150566955237920948296) (lf 125907840311491) (lf 125907840311491)) (node (lf 6308954192) (lf 8191264170624869285896) (lf 6308954192) (lf 6308954192)) (node (lf 3244383) (lf 111061412429860) (lf 3244383) (lf 3244383))) (node (node (lf 12013887651) (lf 9372062976718496792620) (lf 12013887651) (lf 12013887651)) (node (lf 119311039013001) (lf 8634112170965712289876) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282196226605860028488) (lf 7453250294686092181516) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 98961818288139) (lf 114359947558992) (lf 98961818288139) (lf 98961818288139))))) (node (node (node (node (lf 548869) (lf 1116994971498381370) (lf 855780690384781348) (lf 548869)) (node (lf 12349472934) (lf 900818887292551220) (lf 12349472934) (lf 12349472934)) (node (lf 8634058123378647646346) (lf 1144039658134208598) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826572574827) (lf 7453367388276404027404) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 42334217805837) (lf 1080983766665396314) (lf 936849888971980842) (lf 42334217805837)) (node (lf 62126769446957) (lf 8412616119798322495546) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 7305577260705321746440) (lf 5839167571) (lf 5839167571)) (node (lf 991351) (lf 909808495569223700) (lf 991351) (lf 991351))) (node (node (lf 12013707411) (lf 8486403079600620503068) (lf 882809987549134910) (lf 12013707411)) (node (lf 8523341883) (lf 1035947767908483136) (lf 8523341883) (lf 8523341883)) (node (lf 16644776136) (lf 8781397851398063046664) (lf 16644776136) (lf 16644776136)) (node (lf 3244315) (lf 909809595080851478) (lf 3244315) (lf 3244315))) (node (node (lf 15944663597068) (lf 1116987273641459756) (lf 15944663597068) (lf 15944663597068)) (node (lf 56630687899719) (lf 8486457149184428113996) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731139018789) (lf 7674512144379207122956) (lf 57731139018789) (lf 57731139018789)) (node (lf 810733698323546123) (lf 93469226631210) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 1335435) (lf 981894679258415176) (lf 936857579513495588) (lf 1335435)) (node (lf 129204361732267) (lf 9371864822732938641460) (lf 129204361732267) (lf 129204361732267)) (node (lf 13758980237) (lf 8634112174264247173210) (lf 13758980237) (lf 13758980237)) (node (lf 132507192058031) (lf 720660612706942996) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 139275) (lf 1080990363735162982) (lf 972870984980430890) (lf 139275)) (node (lf 3557187619) (lf 1144016568389910586) (lf 3557187619) (lf 3557187619)) (node (lf 46734747664404) (lf 7453160220494521352200) (lf 46734747664404) (lf 46734747664404)) (node (lf 136905775325369) (lf 101165808402454) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 99516339626131) (lf 9150539909450900865052) (lf 8191327250706466537534) (lf 99516339626131)) (node (lf 5033746499) (lf 1144042956669141056) (lf 5033746499) (lf 5033746499)) (node (lf 1794261) (lf 891813890416492552) (lf 1794261) (lf 1794261)) (node (lf 3244331) (lf 909815095994433562) (lf 3244331) (lf 3244331))) (node (node (lf 6375596059) (lf 8043735273822407524396) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964805) (lf 8855464088253328293964) (lf 48933166964805) (lf 48933166964805)) (node (lf 4353927054535982596134) (lf 7453178237092054122508) (lf 4353927054535982596134) (lf 4353927054535982596134)) (node (lf 1035913685531148316) (lf 122058140024926) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 10000343173) (lf 981901276059746388) (lf 972878685722574886) (lf 10000343173)) (node (lf 26941055082509) (lf 8412697181293080428596) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 9371999957110039068772) (lf 14027448523) (lf 14027448523)) (node (lf 62129856913489) (lf 765693303332306964) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1695883) (lf 7822194192156302082076) (lf 882809992917844030) (lf 1695883)) (node (lf 12148162708) (lf 954873077803057216) (lf 12148162708) (lf 12148162708)) (node (lf 52232641470487) (lf 693629116385280008) (lf 52232641470487) (lf 52232641470487)) (node (lf 140203773386943) (lf 7453232285785140805654) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 86871553228934) (lf 9150611967044938924060) (lf 8781623064364780814404) (lf 86871553228934)) (node (lf 55530505150531) (lf 8855392028460266979400) (lf 55530505150531) (lf 55530505150531)) (node (lf 140202699612367) (lf 7674728314962298044424) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293511) (lf 7453340374375221149722) (lf 3293511) (lf 3293511))) (node (node (lf 88521290514576) (lf 9150566939844758159404) (lf 88521290514576) (lf 88521290514576)) (node (lf 48933703852041) (lf 1144030862041071700) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731273498697) (lf 855760899175383052) (lf 57731273498697) (lf 57731273498697)) (node (lf 1080958477897957420) (lf 936857584882286662) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 13490004101) (lf 119856096297046) (lf 7674755353052736733222) (lf 13490004101)) (node (lf 4228243499) (lf 9150639001836842729524) (lf 4228243499) (lf 4228243499)) (node (lf 7583965201) (lf 720652915320127496) (lf 7583965201) (lf 7583965201)) (node (lf 974899) (lf 7453340371076686266388) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 9371756723147742019612) (lf 936859785516154954) (lf 10805715085)) (node (lf 32438948806682) (lf 1144026463994478656) (lf 32438948806682) (lf 32438948806682)) (node (lf 5973401673) (lf 792708304429416456) (lf 5973401673) (lf 5973401673)) (node (lf 3211529) (lf 999900282413105174) (lf 3211529) (lf 3211529))) (node (node (lf 102815008792731) (lf 810742496698466348) (lf 936859780147445834) (lf 102815008792731)) (node (lf 112713432342661) (lf 8855464086054305038408) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181475939) (lf 936823496263729160) (lf 7181475939) (lf 7181475939)) (node (lf 3178857) (lf 765703206855852070) (lf 3178857) (lf 3178857))) (node (node (lf 55528894275619) (lf 8633913994989921583156) (lf 55528894275619) (lf 55528894275619)) (node (lf 972891882211819656) (lf 8855491114249139077204) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 60480320979018) (lf 8781415867995595816972) (lf 60480320979018) (lf 60480320979018)) (node (lf 1035926879670681652) (lf 122056528953438) (lf 1035926879670681652) (lf 1035926879670681652))))) (node (node (node (node (lf 548899) (lf 116557561364544) (lf 96764002959396) (lf 548899)) (node (lf 12349472904) (lf 8633977045384704884788) (lf 12349472904) (lf 12349472904)) (node (lf 44535388921869) (lf 1144040757645852758) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856897071) (lf 7674755338759085572108) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 81000834017453136398098442) (lf 1117012563684425818) (lf 7969849217236121141290) (lf 81000834017453136398098442)) (node (lf 11216124835161333678096) (lf 7822338323837052616762) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698586323) (lf 8191020976244990836744) (lf 14698586323) (lf 14698586323)) (node (lf 7986798679) (lf 936830093333495828) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 8412634117704157593628) (lf 7969885257028256448574) (lf 14161207443)) (node (lf 139650796044462) (lf 1144034160575987776) (lf 139650796044462) (lf 139650796044462)) (node (lf 50033349713947) (lf 7305676339897124077576) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178789) (lf 8191327228716233981974) (lf 3178789) (lf 3178789))) (node (node (lf 10805813403) (lf 8633977040986658373676) (lf 10805813403) (lf 10805813403)) (node (lf 98531217821735768226848774) (lf 9371900864724097204300) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369781444) (lf 8781316788803793485836) (lf 15369781444) (lf 15369781444)) (node (lf 918820095219302428) (lf 909823892490108976) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 1597603) (lf 954875276826345483) (lf 999917870841004068) (lf 1597603)) (node (lf 129204361715875) (lf 8486457135990288580660) (lf 129204361715875) (lf 129204361715875)) (node (lf 936861435992506508) (lf 8855491117547673960538) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411994831) (lf 747685509006147604) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 385035) (lf 1144040758518464614) (lf 7969849220534656024624) (lf 385035)) (node (lf 12148170915) (lf 8486529196882861523002) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530389) (lf 8781325793804024987656) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905708208312) (lf 909815095725998102) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 117110136348821) (lf 1035913683047989276) (lf 8781650082664010203198) (lf 117110136348821)) (node (lf 13624713411) (lf 7822338331533634011208) (lf 13624713411) (lf 13624713411)) (node (lf 1745053) (lf 101164197412872) (lf 1745053) (lf 1745053)) (node (lf 3178801) (lf 87971265839130) (lf 3178801) (lf 3178801))) (node (node (lf 10805829787) (lf 8855392013067104190508) (lf 10805829787) (lf 10805829787)) (node (lf 57729796874311) (lf 9150621000632472748108) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726941383) (lf 747685508469276684) (lf 135805726941383) (lf 135805726941383)) (node (lf 1116978478823964700) (lf 936853186835775550) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 13221666949) (lf 1035944469373550603) (lf 7305766428382346068006) (lf 13221666949)) (node (lf 97318390292621) (lf 9150566944242804670516) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 9150639029324633423974) (lf 13893198023) (lf 13893198023)) (node (lf 62129789796432) (lf 81370840072212) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 1433759) (lf 8855211860285916020764) (lf 972881985465417790) (lf 1433759)) (node (lf 64875347197990) (lf 1035937872303685696) (lf 64875347197990) (lf 64875347197990)) (node (lf 4353827965996922093590) (lf 792721504474628104) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 140203706269886) (lf 6494019608349008805910) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1543675913) (lf 9150620974244193681436) (lf 909835983359918150) (lf 1543675913)) (node (lf 55531042086981) (lf 1026930672914841672) (lf 55531042086981) (lf 55531042086981)) (node (lf 139652943790238) (lf 7453376393276635529224) (lf 139652943790238) (lf 139652943790238)) (node (lf 3260747) (lf 882790196339834906) (lf 3260747) (lf 3260747))) (node (node (lf 10805805200) (lf 8855464070661142249516) (lf 10805805200) (lf 10805805200)) (node (lf 119310502125765) (lf 8855419056655101018196) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642341) (lf 76972793561100) (lf 66528037642341) (lf 66528037642341)) (node (lf 837768496066019380) (lf 1071965573703647302) (lf 837768496066019380) (lf 837768496066019380)))) (node (node (node (lf 106507) (lf 136348502523990) (lf 936839988938145830) (lf 106507)) (node (lf 7449600047) (lf 9372062981116543303732) (lf 7449600047) (lf 7449600047)) (node (lf 132505178595529) (lf 6493884492663606050824) (lf 132505178595529) (lf 132505178595529)) (node (lf 64877763379250) (lf 7305793440084505690132) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 11879456905) (lf 9371783744745506291740) (lf 999913478834339920) (lf 11879456905)) (node (lf 102816351084699) (lf 1035944469373550656) (lf 102816351084699) (lf 102816351084699)) (node (lf 729173) (lf 936823494652755976) (lf 729173) (lf 729173)) (node (lf 3178765) (lf 8191210135125922136086) (lf 3178765) (lf 3178765))) (node (node (lf 102815008776339) (lf 8633886968994110799916) (lf 8191327260602071187536) (lf 102815008776339)) (node (lf 125908377247941) (lf 8855473093253559795784) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772459235) (lf 5534689831825006821388) (lf 15772459235) (lf 15772459235)) (node (lf 3342697) (lf 882796797167697958) (lf 3342697) (lf 3342697))) (node (node (lf 10773348923200854310916) (lf 918833285130879028) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 9372026969911710318676) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 495454789460115498) (lf 7453277316283856453644) (lf 495454789460115498) (lf 495454789460115498)) (node (lf 1144013270459334708) (lf 855775192826560548) (lf 1144013270459334708) (lf 1144013270459334708))))) (node (node (node (node (lf 1204357) (lf 119852807749643) (lf 114361557975076) (lf 1204357)) (node (lf 58827831877675) (lf 7822338320538517733428) (lf 58827831877675) (lf 58827831877675)) (node (lf 43985633099788) (lf 1117024657037197398) (lf 43985633099788) (lf 43985633099788)) (node (lf 110621361578709332299202606) (lf 972854492306014220) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 95118293049477) (lf 1035953267949748324) (lf 7453367404769078444074) (lf 95118293049477)) (node (lf 11879686289) (lf 954865381355978810) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 675614713312362504) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 8781650059574266019860) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 9150503880653881835548) (lf 7674755366246876266558) (lf 1220629)) (node (lf 1144019321196232862) (lf 1117018059967332416) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 50033282596890) (lf 8781415865796572561416) (lf 50033282596890) (lf 50033282596890)) (node (lf 3326245) (lf 1071939182069088278) (lf 3326245) (lf 3326245))) (node (node (lf 88521223348365) (lf 918828887755554860) (lf 88521223348365) (lf 88521223348365)) (node (lf 127007486189767) (lf 1117004865827684428) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876164) (lf 6493929530858903093260) (lf 1876164) (lf 1876164)) (node (lf 85770967367708) (lf 96767761514544) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 1409359877) (lf 1035940073810214988) (lf 7010528451209908797478) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 9371900851529957670964) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6376005711) (lf 9372026973210245202010) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452495) (lf 882793497827508244) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 81605370723245044590002182) (lf 1117024658043895920) (lf 8191246178216592326704) (lf 81605370723245044590002182)) (node (lf 837768498751226002) (lf 8855473085556978401338) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14564368533) (lf 6272586614173472079880) (lf 14564368533) (lf 14564368533)) (node (lf 69826438225983) (lf 87970997403670) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954862087519248530) (lf 8486484144393913319452) (lf 891820485338775620) (lf 954862087519248530)) (node (lf 14161600707) (lf 8855355999663247949896) (lf 14161600707) (lf 14161600707)) (node (lf 6376087639) (lf 7453340364479616499720) (lf 6376087639) (lf 6376087639)) (node (lf 3326257) (lf 7010510430214329516058) (lf 3326257) (lf 3326257))) (node (node (lf 10671579287) (lf 1026915279752052780) (lf 10671579287) (lf 10671579287)) (node (lf 57729259986953) (lf 9150666036628746534988) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720846534) (lf 882793497290637324) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 94567328645164) (lf 1071961175657136190) (lf 94567328645164) (lf 94567328645164)))) (node (node (node (lf 581639) (lf 1080980466318344203) (lf 855775195645329446) (lf 581639)) (node (lf 11611226252) (lf 8855464075059188760628) (lf 11611226252) (lf 11611226252)) (node (lf 16040714439) (lf 9372063008604333998182) (lf 16040714439) (lf 16040714439)) (node (lf 132507191877809) (lf 6494019607249497178132) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1187857) (lf 7822230220953321111580) (lf 891820490707484740) (lf 1187857)) (node (lf 16711622837) (lf 1144024264971190336) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 891800696276959240) (lf 5973401685) (lf 5973401685)) (node (lf 3195139) (lf 7453277321781414592534) (lf 3195139) (lf 3195139))) (node (node (lf 5905760276) (lf 9371999917527620468764) (lf 936857581124190278) (lf 5905760276)) (node (lf 97926681115943860034904068) (lf 1117002666804428872) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6376071249) (lf 891787499989942280) (lf 6376071249) (lf 6376071249)) (node (lf 3211601) (lf 936833391868379162) (lf 3211601) (lf 3211601))) (node (node (lf 2886000675) (lf 9150638997438796218412) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125705) (lf 8634103163766457532500) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282196226605860044900) (lf 8191102043237306908684) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 954862086109429812) (lf 111061412675658) (lf 954862086109429812) (lf 954862086109429812)))) (node (node (node (lf 1155211) (lf 139647305891926) (lf 999890383721447462) (lf 1155211)) (node (lf 16040468655) (lf 102260353269818) (lf 16040468655) (lf 16040468655)) (node (lf 132505178546321) (lf 7453115184498247565320) (lf 132505178546321) (lf 132505178546321)) (node (lf 1859795) (lf 8191237155624174780436) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 981870486714056732) (lf 118759604682840) (lf 14027202705)) (node (lf 102816283967642) (lf 1144030862041055296) (lf 102816283967642) (lf 102816283967642)) (node (lf 729161) (lf 6494001586253917896712) (lf 729161) (lf 729161)) (node (lf 3293453) (lf 882787997316579350) (lf 3293453) (lf 3293453))) (node (node (lf 8043492070650799079562) (lf 9371783753541599313964) (lf 8781650092559614853200) (lf 8043492070650799079562)) (node (lf 7822338331541218279556) (lf 9150639012831959007304) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007363) (lf 6124985642184786214924) (lf 15504007363) (lf 15504007363)) (node (lf 3309935) (lf 999890387479543846) (lf 3309935) (lf 3309935))) (node (node (lf 11745419427) (lf 1026919677798383668) (lf 11745419427) (lf 11745419427)) (node (lf 129206375243971) (lf 1053962166686400598) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207851638955) (lf 909828289194442764) (lf 129207851638955) (lf 129207851638955)) (node (lf 954865384912748602) (lf 101166478606372) (lf 954865384912748602) (lf 954865384912748602)))))) (node (node (node (node (node (lf 90117) (lf 1035930178205564986) (lf 972870983906312228) (lf 90117)) (node (lf 11879637129) (lf 1144013269854847028) (lf 11879637129) (lf 11879637129)) (node (lf 8043708269824413548682) (lf 1053967664244621398) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1071985919098699946) (lf 7969849200743446724620) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 24740957921293) (lf 1053962168632688730) (lf 7969786166841337839658) (lf 24740957921293)) (node (lf 16040452263) (lf 7527172404258653405242) (lf 16040452263) (lf 16040452263)) (node (lf 1080978823360086160) (lf 6124985639985762959368) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8523817079) (lf 891794097059708948) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 900805693153017884) (lf 7674728344649111994430) (lf 1812127763)) (node (lf 8523358271) (lf 136347495612480) (lf 8523358271) (lf 8523358271)) (node (lf 14564360392) (lf 7453232278088559411208) (lf 14564360392) (lf 14564360392)) (node (lf 3293455) (lf 8781541974282720559126) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 981879282807078956) (lf 1071978764487688286) (lf 15944730714125)) (node (lf 1630279) (lf 954875276960628812) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 7231790286609372577804) (lf 1876069) (lf 1876069)) (node (lf 136348770959367) (lf 891806195445710890) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1335431) (lf 139647037456448) (lf 104460584468516) (lf 1335431)) (node (lf 90068884532267570048622602) (lf 8633995059783214399540) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724082829) (lf 8855464095949909688410) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192090799) (lf 7453160227091591118868) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7527046280383705464964) (lf 1117018061242564708) (lf 8191264189316566958122) (lf 7527046280383705464964)) (node (lf 1466419) (lf 1053944574500323386) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 7010438362724686807048) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121139304) (lf 8191048005539336503318) (lf 8121139304) (lf 8121139304))) (node (node (lf 5704687637) (lf 8486457122796149047324) (lf 8191291221909447508030) (lf 5704687637)) (node (lf 1597507) (lf 1144040757645852736) (lf 1597507) (lf 1597507)) (node (lf 122610245001371) (lf 8781442887394336833544) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326247) (lf 855771900465889306) (lf 3326247) (lf 3326247))) (node (node (lf 1302559) (lf 9150503889449974857772) (lf 1302559) (lf 1302559)) (node (lf 1035941177349128326) (lf 9371927886321861476428) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273252903) (lf 8781325796003048243212) (lf 57731273252903) (lf 57731273252903)) (node (lf 1026906486276390940) (lf 111063023747146) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 2483200005) (lf 1144026464598868044) (lf 891813892429758502) (lf 2483200005)) (node (lf 26941055131685) (lf 1080962874132316212) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 9371981942711529554020) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762097385646) (lf 999887088139354132) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1695889) (lf 1144050654123114616) (lf 972874283515314224) (lf 1695889)) (node (lf 101716973740181) (lf 9150666026733141884986) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775720983) (lf 7305604282303086018568) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204310388959) (lf 828753600967917590) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 188435) (lf 8486529180390187106332) (lf 936856481612562500) (lf 188435)) (node (lf 1613893) (lf 8412670170690432434248) (lf 1613893) (lf 1613893)) (node (lf 8523603999) (lf 8781505937789120135176) (lf 8523603999) (lf 8523603999)) (node (lf 3211591) (lf 7453277323980437848090) (lf 3211591) (lf 3211591))) (node (node (lf 14966841503) (lf 8486484153190006341676) (lf 14966841503) (lf 14966841503)) (node (lf 48933166948361) (lf 1053958868151484500) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870067985174806694) (lf 999887087602483212) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1026915282369413164) (lf 999906880153960516) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 1122313) (lf 1144030862041055243) (lf 7969885243834116915238) (lf 1122313)) (node (lf 4228259887) (lf 9150620987438333214772) (lf 4228259887) (lf 4228259887)) (node (lf 62127843418185) (lf 5460866824533992112136) (lf 62127843418185) (lf 62127843418185)) (node (lf 16174940336) (lf 7674638249566820237332) (lf 16174940336) (lf 16174940336))) (node (node (lf 5435957257) (lf 8633886960198017777692) (lf 999907981276201030) (lf 5435957257)) (node (lf 34088820293674) (lf 1035940071326974016) (lf 34088820293674) (lf 34088820293674)) (node (lf 8120901719) (lf 87970057879560) (lf 8120901719) (lf 8120901719)) (node (lf 3318163) (lf 909828289865531414) (lf 3318163) (lf 3318163))) (node (node (lf 85232590831888008332066826) (lf 7379508371979579588652) (lf 999907975907491910) (lf 85232590831888008332066826)) (node (lf 125908377182403) (lf 9371927884122838220872) (lf 125908377182403) (lf 125908377182403)) (node (lf 720976) (lf 909801898499457032) (lf 720976) (lf 720976)) (node (lf 3277151) (lf 114359947362340) (lf 3277151) (lf 3277151))) (node (node (lf 15235113123) (lf 837768491032854580) (lf 15235113123) (lf 15235113123)) (node (lf 972891882211819716) (lf 8855473099850629562452) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1925227) (lf 7969759128750899150860) (lf 1925227) (lf 1925227)) (node (lf 98965375336500) (lf 1071971071261786192) (lf 98965375336500) (lf 98965375336500))))) (node (node (node (node (lf 286731) (lf 1144016568389681163) (lf 891809487940616228) (lf 286731)) (node (lf 11812520072) (lf 8043681235024925491252) (lf 11812520072) (lf 11812520072)) (node (lf 8634058124478159274122) (lf 1053968763756265558) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929871) (lf 7453376395475658784780) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 80999653353768227677749252) (lf 1117012562409111559) (lf 7231979454286396899370) (lf 80999653353768227677749252)) (node (lf 62126769446929) (lf 8855337977568157040698) (lf 62126769446929) (lf 62126769446929)) (node (lf 6107603027) (lf 7453151213295266594824) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 8781559987581718446100) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 8855337961075482624028) (lf 8781532989073698357310) (lf 14161191059)) (node (lf 140200551866543) (lf 1053962166686400576) (lf 140200551866543) (lf 140200551866543)) (node (lf 136354006204616) (lf 6494019600652427411464) (lf 136354006204616) (lf 136354006204616)) (node (lf 3277083) (lf 8781559988681230073878) (lf 3277083) (lf 3277083))) (node (node (lf 1946320908) (lf 1144008871808335916) (lf 1946320908) (lf 1946320908)) (node (lf 98530627489893313900199942) (lf 8634031101774372962380) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57181383442500) (lf 7969660049559096819724) (lf 57181383442500) (lf 57181383442500)) (node (lf 810733704162213916) (lf 855780696961564720) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 1597579) (lf 1080973871060746312) (lf 999907975236206628) (lf 1597579)) (node (lf 102815948431523) (lf 954862082821095476) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027432133) (lf 8855473103149164445786) (lf 14027432133) (lf 14027432133)) (node (lf 140203907735759) (lf 7453178241490100633620) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 253969) (lf 1117019159478976519) (lf 936849889374634032) (lf 253969)) (node (lf 3557187603) (lf 8486484160886587736122) (lf 3557187603) (lf 3557187603)) (node (lf 48384216432660) (lf 7674521149379438624776) (lf 48384216432660) (lf 48384216432660)) (node (lf 16712122584) (lf 855771900197453846) (lf 16712122584) (lf 16712122584))) (node (node (lf 117108525670547) (lf 9371900838335818137628) (lf 972881980096708670) (lf 117108525670547)) (node (lf 6644359235) (lf 1117024657037197376) (lf 6644359235) (lf 6644359235)) (node (lf 1794253) (lf 909828288926007304) (lf 1794253) (lf 1794253)) (node (lf 3260715) (lf 936836693758705690) (lf 3260715) (lf 3260715))) (node (node (lf 4228112407) (lf 8412670155297269645356) (lf 4228112407) (lf 4228112407)) (node (lf 57729259987013) (lf 9150611993433217990732) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526599) (lf 8191048000041778364428) (lf 131407143526599) (lf 131407143526599)) (node (lf 1080949679992307723) (lf 12349341800) (lf 1080949679992307723) (lf 1080949679992307723)))) (node (node (node (lf 13221568645) (lf 981901273039798283) (lf 999900283486847014) (lf 13221568645)) (node (lf 26391299309580) (lf 8486484157588052852788) (lf 26391299309580) (lf 26391299309580)) (node (lf 14027448519) (lf 9150666049822886068324) (lf 14027448519) (lf 14027448519)) (node (lf 62129856913457) (lf 792714901499183124) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1302663) (lf 8043555121041219354652) (lf 891817192172601406) (lf 1302663)) (node (lf 12349513876) (lf 109956934729792) (lf 12349513876) (lf 12349513876)) (node (lf 52232641372183) (lf 87970057322504) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204243271902) (lf 7969741119849947774998) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 86871553228934) (lf 9371972895929856196636) (lf 999906876395864132) (lf 86871553228934)) (node (lf 46734412161093) (lf 9150539933640156676168) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202699612319) (lf 7969876220142187741192) (lf 140202699612319) (lf 140202699612319)) (node (lf 3342663) (lf 8191210137324945391642) (lf 3342663) (lf 3342663))) (node (node (lf 10805821596) (lf 9371927868729675431980) (lf 10805821596) (lf 10805821596)) (node (lf 57729796874249) (lf 8412697198885266473044) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642343) (lf 891789696731217932) (lf 66528037642343) (lf 66528037642343)) (node (lf 1116987273641295879) (lf 972886381901316166) (lf 1116987273641295879) (lf 1116987273641295879)))) (node (node (node (lf 13490069641) (lf 126452897726550) (lf 8191264187117543702566) (lf 13490069641)) (node (lf 7449468971) (lf 9371999930721760002100) (lf 7449468971) (lf 7449468971)) (node (lf 101553901283135817486237712) (lf 630578717038575624) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811091) (lf 7674701299961603538964) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 837755296893321244) (lf 972888582535184458) (lf 11879456909)) (node (lf 105015911276715) (lf 116554004594752) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901719) (lf 855758700152127496) (lf 8120901719) (lf 8120901719)) (node (lf 3227913) (lf 7305766419586253045782) (lf 3227913) (lf 3227913))) (node (node (lf 102814874558611) (lf 8043591158634331406380) (lf 8191327257303536304202) (lf 102814874558611)) (node (lf 125908377215173) (lf 9150611991234194735176) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778806339) (lf 8191327221019652587528) (lf 6778806339) (lf 6778806339)) (node (lf 3211625) (lf 792724804620124198) (lf 3211625) (lf 3211625))) (node (node (lf 55528894341157) (lf 9150422829054728552500) (lf 55528894341157) (lf 55528894341157)) (node (lf 972891882211803272) (lf 9150639019429028773972) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 60480320978986) (lf 828759097855049740) (lf 60480320978986) (lf 60480320978986)) (node (lf 1080962875944468532) (lf 1071978767843180638) (lf 1080962875944468532) (lf 1080962875944468532))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060401216) (lf 104465953177636) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 8855337974269622157364) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1080992560946430038) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574767) (lf 909804097522712588) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95117487743109) (lf 1144034161180262490) (lf 8191210146121038413866) (lf 95117487743109)) (node (lf 11879702701) (lf 8855355991966666555450) (lf 11879702701) (lf 11879702701)) (node (lf 14295916739) (lf 666607518621007880) (lf 14295916739) (lf 14295916739)) (node (lf 974951) (lf 8781587009179482718228) (lf 974951) (lf 974951))) (node (node (lf 12013756563) (lf 8486421093999130017820) (lf 8191246185913173721150) (lf 12013756563)) (node (lf 139650796044446) (lf 1035953265466703936) (lf 139650796044446) (lf 139650796044446)) (node (lf 51683154083914) (lf 7453250292487068925960) (lf 51683154083914) (lf 51683154083914)) (node (lf 3195173) (lf 972859989864153110) (lf 3195173) (lf 3195173))) (node (node (lf 86322065875085) (lf 9150485875051465343020) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768159698950) (lf 981896874993303628) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876194) (lf 720658413146783756) (lf 1876194) (lf 1876194)) (node (lf 954848891969896476) (lf 936845490254381104) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 7158066364012550996100) (lf 112159514869836) (lf 118754235842596) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 8634031088580233429044) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 9150639022727563657306) (lf 1695823) (lf 1695823)) (node (lf 131407411994799) (lf 765699907515662356) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 385031) (lf 1080992562758418538) (lf 7453367408067613327408) (lf 385031)) (node (lf 12148170899) (lf 8855464078357723643962) (lf 12148170899) (lf 12148170899)) (node (lf 14295916693) (lf 720660611901636616) (lf 14295916693) (lf 14295916693)) (node (lf 16711876792) (lf 936836693490270230) (lf 16711876792) (lf 16711876792))) (node (node (lf 117110136283269) (lf 1053928081825906716) (lf 1071961172301643838) (lf 117110136283269)) (node (lf 14161584323) (lf 918844280918343752) (lf 14161584323) (lf 14161584323)) (node (lf 1679517) (lf 1071957875511640072) (lf 1679517) (lf 1679517)) (node (lf 3211569) (lf 891797393312612378) (lf 3211569) (lf 3211569))) (node (node (lf 10805829783) (lf 9150539918246993887276) (lf 10805829783) (lf 10805829783)) (node (lf 44535120453641) (lf 9371981929517390020684) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941351) (lf 765699906978791436) (lf 135805726941351) (lf 135805726941351)) (node (lf 1144000075715018763) (lf 972881983854805054) (lf 1144000075715018763) (lf 1144000075715018763)))) (node (node (node (lf 73735) (lf 1053958868151468039) (lf 7453340380972290916390) (lf 73735)) (node (lf 11812577450) (lf 9371927873127721943092) (lf 11812577450) (lf 11812577450)) (node (lf 14966972619) (lf 9371999958209550696550) (lf 14966972619) (lf 14966972619)) (node (lf 62129789796400) (lf 828753600833699860) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1695903) (lf 9150359765465805717532) (lf 999903583229689918) (lf 1695903)) (node (lf 64875347197974) (lf 1053952271081603136) (lf 64875347197974) (lf 64875347197974)) (node (lf 4353854988144777674774) (lf 101165808287752) (lf 4353854988144777674774) (lf 4353854988144777674774)) (node (lf 1148553160883421374) (lf 7453250300183650320406) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 5972877333) (lf 9371981903129110954012) (lf 8781560015069509140550) (lf 5972877333)) (node (lf 97926090784102505085681668) (lf 1035937872303800392) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1144036915530023070) (lf 7674737322161552801800) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3293515) (lf 7453376403172240179226) (lf 3293515) (lf 3293515))) (node (node (lf 1335331) (lf 9150611975841031946284) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 9150566961834990714964) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454227529) (lf 828753600296828940) (lf 62129454227529) (lf 62129454227529)) (node (lf 98965106720820) (lf 936859783905542218) (lf 98965106720820) (lf 98965106720820)))) (node (node (node (lf 221195) (lf 136348770959446) (lf 8781587019075087368230) (lf 221195)) (node (lf 11879702699) (lf 900822184887844922) (lf 11879702699) (lf 11879702699)) (node (lf 132505178579145) (lf 7010393326728413020168) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023651) (lf 7453367392674450538516) (lf 2023651) (lf 2023651))) (node (node (lf 14026940553) (lf 900805692213428252) (lf 114361558171728) (lf 14026940553)) (node (lf 104466155454634) (lf 1053958868151468096) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526426865737) (lf 999873890375467016) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195149) (lf 855766399552307222) (lf 3195149) (lf 3195149))) (node (node (lf 120407194820755) (lf 9150395803058917769260) (lf 972891875701358672) (lf 120407194820755)) (node (lf 125907840311429) (lf 9150620998433449492552) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789635) (lf 5682263784414951669772) (lf 15369789635) (lf 15369789635)) (node (lf 3162479) (lf 891803996422455334) (lf 3162479) (lf 3162479))) (node (node (lf 10773348927598900822020) (lf 954862082686713908) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291179273090748661770) (lf 9372062998708729348180) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962059) (lf 7969786150348663422988) (lf 131407411962059) (lf 131407411962059)) (node (lf 102263910039610) (lf 891803990382395428) (lf 102263910039610) (lf 102263910039610))))) (node (node (node (node (lf 1335429) (lf 119856096297024) (lf 882809985133166628) (lf 1335429)) (node (lf 58827831894059) (lf 918833285802065972) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336164282380) (lf 1144046255204073558) (lf 42336164282380) (lf 42336164282380)) (node (lf 110621361574202983892762670) (lf 8781650055176219508748) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 112711552835717) (lf 1053967664244621323) (lf 7453376411968333201450) (lf 112711552835717)) (node (lf 16174686381) (lf 8634031091878768312378) (lf 16174686381) (lf 16174686381)) (node (lf 981901281160872082) (lf 6124994647185017716744) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17114783975) (lf 1071938082557460500) (lf 17114783975) (lf 17114783975))) (node (node (lf 29139004465171) (lf 9371864809538799108124) (lf 7969903271426765963326) (lf 29139004465171)) (node (lf 4362584112) (lf 1144039658134208576) (lf 4362584112) (lf 4362584112)) (node (lf 14698569931) (lf 7010555456314998652936) (lf 14698569931) (lf 14698569931)) (node (lf 3162407) (lf 87971265282074) (lf 3162407) (lf 3162407))) (node (node (lf 10805813397) (lf 8412634126500250615852) (lf 10805813397) (lf 10805813397)) (node (lf 927851487757353094) (lf 1144026463994560588) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1892455) (lf 7010438364923710062604) (lf 1892455) (lf 1892455)) (node (lf 85767678558219) (lf 1071953479075741744) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 2483101701) (lf 1053954470104891403) (lf 7453250308979743342630) (lf 2483101701)) (node (lf 8633913991695816810634) (lf 981883680853770292) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449747535) (lf 9372063002007264231514) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762366017742) (lf 891800697082265620) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1187979) (lf 1117024658312331376) (lf 909823888732012592) (lf 1187979)) (node (lf 1482805) (lf 9150620990736868098106) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 6493947543058389352456) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826908110942) (lf 765694402843934742) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 954862087049461892) (lf 8634058096983858167836) (lf 7674755369545411149892) (lf 954862087049461892)) (node (lf 15235342531) (lf 9150503904843137646664) (lf 15235342531) (lf 15235342531)) (node (lf 8523604059) (lf 7674701293364533772296) (lf 8523604059) (lf 8523604059)) (node (lf 3350935) (lf 7453232287984164061210) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 1053936877918928940) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852101) (lf 9372062994310682837068) (lf 48933703852101) (lf 48933703852101)) (node (lf 1108016365720846502) (lf 891800696545394700) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 954857684640038923) (lf 891820489096872004) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 1122439) (lf 1117009264881107028) (lf 8781505954281794551846) (lf 1122439)) (node (lf 11812577420) (lf 9150611980239078457396) (lf 11812577420) (lf 11812577420)) (node (lf 16040845519) (lf 9150666053121420951658) (lf 16040845519) (lf 16040845519)) (node (lf 16175186128) (lf 7453250299084138692628) (lf 16175186128) (lf 16175186128))) (node (node (lf 1140957193) (lf 810733700605444124) (lf 936856486981271620) (lf 1140957193)) (node (lf 16644513972) (lf 954875276826345536) (lf 16644513972) (lf 16644513972)) (node (lf 48934106603593) (lf 909815094786473992) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227907) (lf 8191147084731138834454) (lf 3227907) (lf 3227907))) (node (node (lf 5905743880) (lf 9150666010240467468316) (lf 8781587036667273412678) (lf 5905743880)) (node (lf 112713432342723) (lf 1144024264971305032) (lf 112713432342723) (lf 112713432342723)) (node (lf 6308954192) (lf 8781541966586139164680) (lf 6308954192) (lf 6308954192)) (node (lf 3244369) (lf 91270202834980) (lf 3244369) (lf 3244369))) (node (node (lf 11476983971) (lf 9371999926323713490988) (lf 11476983971) (lf 11476983971)) (node (lf 119311039013061) (lf 8855464092651374805076) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282160193960349040712) (lf 7010528436916257636364) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 954862082686615563) (lf 1071967772726902858) (lf 954862082686615563) (lf 954862082686615563)))) (node (node (node (lf 1269899) (lf 1026940568519524363) (lf 8781650069469870669862) (lf 1269899)) (node (lf 11745452199) (lf 1026922976333267002) (lf 11745452199) (lf 11745452199)) (node (lf 1080978823360118984) (lf 7674476113383164837896) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1859763) (lf 882786897804951572) (lf 1859763) (lf 1859763))) (node (node (lf 7674638256168252833928) (lf 1026906483658850332) (lf 122058139566174) (lf 7674638256168252833928)) (node (lf 855786745484361882) (lf 119852807929920) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 991321) (lf 828753600028393480) (lf 991321) (lf 991321)) (node (lf 3162383) (lf 7453376400973216923670) (lf 3162383) (lf 3162383))) (node (node (lf 8043618172539944263818) (lf 900814488306450476) (lf 1071971067906293840) (lf 8043618172539944263818)) (node (lf 8412634141899923931268) (lf 9371999941716876279880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007331) (lf 6272559594774731063308) (lf 15504007331) (lf 15504007331)) (node (lf 3342703) (lf 91270203375654) (lf 3342703) (lf 3342703))) (node (node (lf 15503515811) (lf 1035926877187342388) (lf 15503515811) (lf 15503515811)) (node (lf 129207314784459) (lf 1080983764853276758) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857656139978) (lf 936849886958714892) (lf 130857656139978) (lf 130857656139978)) (node (lf 102260353220619) (lf 855777391849848868) (lf 102260353220619) (lf 102260353220619)))))) (node (node (node (node (node (lf 155653) (lf 1080966174479351866) (lf 93465468026916) (lf 155653)) (node (lf 12416508041) (lf 7527172400960118521908) (lf 12416508041) (lf 12416508041)) (node (lf 8634004080183119200394) (lf 1080989262411497558) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 8191210129628363997196) (lf 1957999) (lf 1957999))) (node (node (lf 42333143965709) (lf 1053962166686400523) (lf 792726999885283370) (lf 42333143965709)) (node (lf 16040583343) (lf 900822185827434554) (lf 16040583343) (lf 16040583343)) (node (lf 1080978823225868432) (lf 7010429355525432049672) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8121147495) (lf 7674755343157132083220) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 8043681221830785957916) (lf 7969876249829001691198) (lf 10134659219)) (node (lf 69823350956079) (lf 139646433148992) (lf 69823350956079) (lf 69823350956079)) (node (lf 16644776148) (lf 7674593206973476683784) (lf 16644776148) (lf 16644776148)) (node (lf 3326223) (lf 7674755344256643710998) (lf 3326223) (lf 3326223))) (node (node (lf 1946370068) (lf 1035922479140831276) (lf 1946370068) (lf 1946370068)) (node (lf 43435608825923) (lf 8043735291414593568844) (lf 43435608825923) (lf 43435608825923)) (node (lf 57731139264581) (lf 7305577262904345001996) (lf 57731139264581) (lf 57731139264581)) (node (lf 774704907143184412) (lf 909820593955225642) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1597575) (lf 954873081494143048) (lf 1071961172301299748) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 8855355988668131672116) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13758980293) (lf 9150612001129799385178) (lf 13758980293) (lf 13758980293)) (node (lf 140203907735783) (lf 7674521155976508391444) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7527046286980976582794) (lf 1144039659006836836) (lf 909820590197129258) (lf 7527046286980976582794)) (node (lf 434227) (lf 1080966172667199546) (lf 434227) (lf 434227)) (node (lf 48384216547396) (lf 7231799291609604079624) (lf 48384216547396) (lf 48384216547396)) (node (lf 8121139288) (lf 747685509140365334) (lf 8121139288) (lf 8121139288))) (node (node (lf 46732801187861) (lf 8634031075386093895708) (lf 936853183077679166) (lf 46732801187861)) (node (lf 4765294659) (lf 1080992560946430016) (lf 4765294659) (lf 4765294659)) (node (lf 120410684874907) (lf 855785093397463048) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162411) (lf 882793498230161434) (lf 3162411) (lf 3162411))) (node (node (lf 2080595991) (lf 9371864818334892130348) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 8486529206778466173004) (lf 1646665) (lf 1646665)) (node (lf 61029808136231) (lf 6272586616372495335436) (lf 61029808136231) (lf 61029808136231)) (node (lf 1035913685262712860) (lf 114361558630480) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 4630814725) (lf 1144026463994478603) (lf 909828290939273254) (lf 4630814725)) (node (lf 26941055131661) (lf 1116991671688151092) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 8855491123045232099428) (lf 7449731143) (lf 7449731143)) (node (lf 9372022478413690945710) (lf 87970863185940) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1302667) (lf 6641602571436743295004) (lf 8781623053369664536624) (lf 1302667)) (node (lf 12349513906) (lf 9372062984415078187066) (lf 12349513906) (lf 12349513906)) (node (lf 48934106488855) (lf 7453178234893030866952) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310388927) (lf 7010510428015306260502) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 253975) (lf 8634103132980131954716) (lf 8191327254005001420868) (lf 253975)) (node (lf 42336097181763) (lf 8486457146985404858440) (lf 42336097181763) (lf 42336097181763)) (node (lf 69825364451415) (lf 7305793433487435923464) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227975) (lf 909828290133966874) (lf 3227975) (lf 3227975))) (node (node (lf 8191210140627843104918) (lf 8634058105779951190060) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 1080980466318360660) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454243941) (lf 87970326315020) (lf 62129454243941) (lf 62129454243941)) (node (lf 1035922481624170540) (lf 107762877792324) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 1140924421) (lf 119855827861590) (lf 8191246172719034187814) (lf 1140924421)) (node (lf 7449485359) (lf 9371981916323250487348) (lf 7449485359) (lf 7449485359)) (node (lf 7583965261) (lf 5534653800828964536328) (lf 7583965261) (lf 7583965261)) (node (lf 974947) (lf 909828289731313684) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 8855247889082935050268) (lf 108864000032838) (lf 5436219409)) (node (lf 34088820293658) (lf 1053954470104891456) (lf 34088820293658) (lf 34088820293658)) (node (lf 729175) (lf 747672307484622856) (lf 729175) (lf 729175)) (node (lf 3326211) (lf 936849887629803542) (lf 3326211) (lf 3326211))) (node (node (lf 85232590957989897477251082) (lf 7527082324569524437036) (lf 8781650087062056714310) (lf 85232590957989897477251082)) (node (lf 117111747322053) (lf 8486529204579442917448) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859683) (lf 7969930263337716285448) (lf 1859683) (lf 1859683)) (node (lf 3318163) (lf 118757993938980) (lf 3318163) (lf 3318163))) (node (node (lf 1017911383730471075) (lf 8043618184630142189620) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 936859236700815496) (lf 9150621005030519259220) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 61030076801099) (lf 8191120057635816423436) (lf 61030076801099) (lf 61030076801099)) (node (lf 981883680853491723) (lf 999917875270238296) (lf 981883680853491723) (lf 981883680853491723))))) (node (node (node (node (lf 548875) (lf 1144016569262653498) (lf 909823886718533668) (lf 548875)) (node (lf 12349390984) (lf 8412616116499787612212) (lf 12349390984) (lf 12349390984)) (node (lf 1679437) (lf 1080990361923141718) (lf 1679437) (lf 1679437)) (node (lf 62129856929839) (lf 8191246158425383026700) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 81000833945388945089052676) (lf 1117012563415990362) (lf 7305766430581369323562) (lf 81000833945388945089052676)) (node (lf 11215908654132681342992) (lf 9150485882748046737466) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5704933395) (lf 7674512142180183867400) (lf 5704933395) (lf 5704933395)) (node (lf 8523800663) (lf 7969930269934786052116) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 9150485866255372320796) (lf 7453376422963449479230) (lf 10403111059)) (node (lf 140200551866527) (lf 1080983764853276736) (lf 140200551866527) (lf 140200551866527)) (node (lf 1794139) (lf 828755799051681800) (lf 1794139) (lf 1794139)) (node (lf 3293467) (lf 7969930271034297679894) (lf 3293467) (lf 3293467))) (node (node (lf 88521223397525) (lf 7527172396562072010796) (lf 88521223397525) (lf 88521223397525)) (node (lf 98531217785703672605851654) (lf 8855392030659290234956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57181383442468) (lf 8191020978444014092300) (lf 57181383442468) (lf 57181383442468)) (node (lf 85766202163211) (lf 882802294725836848) (lf 85766202163211) (lf 85766202163211)))) (node (node (node (lf 1335443) (lf 1117002668079775816) (lf 108858631045156) (lf 1335443)) (node (lf 129204227498147) (lf 8043735278220454035508) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724033677) (lf 9150621008329054142554) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735727) (lf 693635713455046676) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 385041) (lf 1117019160485757030) (lf 7305766433879904206896) (lf 385041)) (node (lf 483379) (lf 8634058113476532584506) (lf 483379) (lf 483379)) (node (lf 14564368595) (lf 8191029983444245594120) (lf 14564368595) (lf 14564368595)) (node (lf 16712122552) (lf 882793497961725974) (lf 16712122552) (lf 16712122552))) (node (node (lf 117110136283283) (lf 981870486714236956) (lf 8781623061066245931070) (lf 117110136283283)) (node (lf 5570650179) (lf 1144046255204073536) (lf 5570650179) (lf 5570650179)) (node (lf 1794205) (lf 936849886690279432) (lf 1794205) (lf 1794205)) (node (lf 3309867) (lf 972865490777735194) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 8486457131592242069548) (lf 6375596055) (lf 6375596055)) (node (lf 40136939708425) (lf 9371972922318135263308) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526567) (lf 8781343810401557757964) (lf 131407143526567) (lf 131407143526567)) (node (lf 1116978478555529244) (lf 882809991307231294) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 10000375941) (lf 1026937269984591883) (lf 101166210678822) (lf 10000375941)) (node (lf 24741830492172) (lf 8634058110177997701172) (lf 24741830492172) (lf 24741830492172)) (node (lf 14966989007) (lf 9372026978707803340900) (lf 14966989007) (lf 14966989007)) (node (lf 62129856716849) (lf 909808493555646484) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433735) (lf 8412490002516081475612) (lf 909831590682116158) (lf 1433735)) (node (lf 4228177943) (lf 981894675969933376) (lf 4228177943) (lf 4228177943)) (node (lf 4353854988144777773126) (lf 747685508200841224) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 140204243271870) (lf 8191102048734865047574) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10134634630) (lf 8634112140179386712092) (lf 7674755370644922777670) (lf 10134634630)) (node (lf 55530505183301) (lf 9371900862525073948744) (lf 55530505183301) (lf 55530505183301)) (node (lf 139652943790286) (lf 8191237149027105013768) (lf 139652943790286) (lf 139652943790286)) (node (lf 3195211) (lf 7453367395972985421850) (lf 3195211) (lf 3195211))) (node (node (lf 88521290514576) (lf 8486529189186280128556) (lf 88521290514576) (lf 88521290514576)) (node (lf 57730333745161) (lf 8486484175180238897236) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454243913) (lf 909804095509135372) (lf 62129454243913) (lf 62129454243913)) (node (lf 1116987274916986924) (lf 999907979665588294) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 900799099506311300) (lf 126453166162006) (lf 909818391173873702) (lf 900799099506311300)) (node (lf 4228243495) (lf 9150666023434607001652) (lf 4228243495) (lf 4228243495)) (node (lf 114912858317001) (lf 6124949611188743929864) (lf 114912858317001) (lf 114912858317001)) (node (lf 811059) (lf 7969849205141493235732) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 8633913981795782049820) (lf 111063023288394) (lf 14026940557)) (node (lf 105015911276699) (lf 981901273039798336) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973385289) (lf 891787497707962376) (lf 5973385289) (lf 5973385289)) (node (lf 3293449) (lf 7453340372176197894166) (lf 3293449) (lf 3293449))) (node (node (lf 120407060603027) (lf 8412526040109193527340) (lf 8781650089261079969866) (lf 120407060603027)) (node (lf 117111478853765) (lf 9371972920119112007752) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181492323) (lf 972852293282758664) (lf 7181492323) (lf 7181492323)) (node (lf 3228009) (lf 101166211137574) (lf 3228009) (lf 3228009))) (node (node (lf 55528894275589) (lf 9371783757939645825076) (lf 55528894275589) (lf 55528894275589)) (node (lf 1663051) (lf 9371999948313946046548) (lf 1663051) (lf 1663051)) (node (lf 60480320782378) (lf 7010555458514021908492) (lf 60480320782378) (lf 60480320782378)) (node (lf 1116991672695062580) (lf 130852622024808) (lf 1116991672695062580) (lf 1116991672695062580))))) (node (node (node (node (lf 1106053) (lf 5771886603) (lf 108863999754276) (lf 1106053)) (node (lf 32438747504683) (lf 9150485879449511854132) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388872717) (lf 1117021358502264918) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324327) (lf 8781559983183671934988) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 95118293082253) (lf 1144034160575987723) (lf 855777394668585002) (lf 95118293082253)) (node (lf 132503030849709) (lf 9150503897146556252218) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 5682272789415183171592) (lf 14295916691) (lf 14295916691)) (node (lf 974935) (lf 8191327227616722354196) (lf 974935) (lf 974935))) (node (node (lf 14161240211) (lf 8633995046589074866204) (lf 891817186803892286) (lf 14161240211)) (node (lf 1144019321196232862) (lf 1053967664244621376) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 51683154083866) (lf 7674611221371986198536) (lf 51683154083866) (lf 51683154083866)) (node (lf 3227941) (lf 8781623039076013375510) (lf 3227941) (lf 3227941))) (node (node (lf 10537361557) (lf 9371846803936382615596) (lf 10537361557) (lf 10537361557)) (node (lf 113812943986883) (lf 1053954470104973388) (lf 113812943986883) (lf 113812943986883)) (node (lf 15369781444) (lf 675616912335618060) (lf 15369781444) (lf 15369781444)) (node (lf 954848888546885643) (lf 972874287273410608) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 1089541) (lf 981896874993221643) (lf 1071975465952673828) (lf 1089541)) (node (lf 129205167022243) (lf 8855392017465150701620) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465227) (lf 9371999951612480929882) (lf 5436465227) (lf 5436465227)) (node (lf 140203773485263) (lf 101165808386068) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 647199) (lf 1117021359777448042) (lf 7453376415266868084784) (lf 647199)) (node (lf 12550824099) (lf 9150611983537613340730) (lf 12550824099) (lf 12550824099)) (node (lf 117112149942421) (lf 693629111821877256) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089087) (lf 972865490509299734) (lf 2089087) (lf 2089087))) (node (node (lf 810733704834072708) (lf 1116978477548617756) (lf 7674737355146901635140) (lf 810733704834072708)) (node (lf 15235326147) (lf 8043699260418551283784) (lf 15235326147) (lf 15235326147)) (node (lf 119860996178076) (lf 7231979435594699227144) (lf 119860996178076) (lf 119860996178076)) (node (lf 3244337) (lf 909811792090529818) (lf 3244337) (lf 3244337))) (node (node (lf 12819112095) (lf 9371900847131911159852) (lf 12819112095) (lf 12819112095)) (node (lf 57730333745223) (lf 9150639015030982262860) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143297191) (lf 101165808320524) (lf 131407143297191) (lf 131407143297191)) (node (lf 810742500255236140) (lf 999903581619077182) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 188423) (lf 1053958870097805396) (lf 7969849215037097885734) (lf 188423)) (node (lf 96768634470540) (lf 8486529193584326639668) (lf 96768634470540) (lf 96768634470540)) (node (lf 16040714443) (lf 9150666050922397696102) (lf 16040714443) (lf 16040714443)) (node (lf 62129789599792) (lf 7453232284685629177876) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1695919) (lf 810733699129049116) (lf 104465953521726) (lf 1695919)) (node (lf 64874541793302) (lf 1080973869248479296) (lf 64874541793302) (lf 64874541793302)) (node (lf 4353854987594686316566) (lf 855771899257929736) (lf 4353854987594686316566) (lf 4353854987594686316566)) (node (lf 3162371) (lf 7010555464011580047382) (lf 3162371) (lf 3162371))) (node (node (lf 5972877321) (lf 8855491083462813499420) (lf 7969930297422576746566) (lf 5972877321)) (node (lf 97926681079912863791333380) (lf 1053952271081717832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139652943691934) (lf 7969885227341442498568) (lf 139652943691934) (lf 139652943691934)) (node (lf 3342667) (lf 7674755346455666966554) (lf 3342667) (lf 3342667))) (node (node (lf 2617548835) (lf 9150620983040286703660) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013063) (lf 9371927890719907987540) (lf 119311039013063) (lf 119311039013063)) (node (lf 66527500738633) (lf 7010510422517748121612) (lf 66527500738633) (lf 66527500738633)) (node (lf 98965375156276) (lf 972888580924571722) (lf 98965375156276) (lf 98965375156276)))) (node (node (node (lf 352267) (lf 139647037456470) (lf 8191327237512327004198) (lf 352267)) (node (lf 11879702695) (lf 918836583665762362) (lf 11879702695) (lf 11879702695)) (node (lf 114912724066449) (lf 7231754255613330292744) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023635) (lf 7674728321559367811092) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 954848888547180572) (lf 1071971072872398928) (lf 11879587985)) (node (lf 104466155454618) (lf 1080980466318344256) (lf 104466155454618) (lf 104466155454618)) (node (lf 8120901717) (lf 1071931485487136776) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 7453367393773962166294) (lf 3244301) (lf 3244301))) (node (node (lf 120409073901723) (lf 837764092986343468) (lf 8781623070961850581072) (lf 120409073901723)) (node (lf 125908377182341) (lf 9371981927318366765128) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 720657313635139596) (lf 15369789603) (lf 15369789603)) (node (lf 3244399) (lf 909818394931970086) (lf 3244399) (lf 3244399))) (node (node (lf 1368103) (lf 98961818386484) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 1026940568519524438) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962027) (lf 792710507210866700) (lf 131407411962027) (lf 131407411962027)) (node (lf 900822189384204346) (lf 909818389160312868) (lf 900822189384204346) (lf 900822189384204346))))) (node (node (node (node (lf 1597573) (lf 126453166161984) (lf 909831583300042788) (lf 1597573)) (node (lf 58827831861283) (lf 8043699249423435006004) (lf 58827831861283) (lf 58827831861283)) (node (lf 43985633050636) (lf 1144050653250650198) (lf 43985633050636) (lf 43985633050636)) (node (lf 132507192090855) (lf 720658413683654676) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 112711552966797) (lf 1053967666459263076) (lf 891806191687614506) (lf 112711552966797)) (node (lf 132503030833297) (lf 8855392020763685584954) (lf 132503030833297) (lf 132503030833297)) (node (lf 1744981) (lf 6272568599774962565128) (lf 1744981) (lf 1744981)) (node (lf 139654621749478) (lf 720660612841160726) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 46732801122323) (lf 954848888681562140) (lf 8191264200311683235902) (lf 46732801122323)) (node (lf 532542) (lf 1053968763756265536) (lf 532542) (lf 532542)) (node (lf 14698504347) (lf 7453277314084833198088) (lf 14698504347) (lf 14698504347)) (node (lf 3211559) (lf 747685509408800794) (lf 3211559) (lf 3211559))) (node (node (lf 10805813389) (lf 8486421102795223040044) (lf 10805813389) (lf 10805813389)) (node (lf 8486430125394151096454) (lf 8412697194487219961932) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029942616135) (lf 7231799293808627335180) (lf 61029942616135) (lf 61029942616135)) (node (lf 85771235803164) (lf 104465953980478) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 4630585349) (lf 1080976070084001868) (lf 7453277330577507614758) (lf 4630585349)) (node (lf 8633913990596238000266) (lf 1026919677798563892) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302214727) (lf 8634112179761805312100) (lf 5302214727) (lf 5302214727)) (node (lf 9372026984762366017710) (lf 909815095591780372) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1187975) (lf 1144046255204073483) (lf 7969930285327948841008) (lf 1187975)) (node (lf 3557179428) (lf 9371981919621785370682) (lf 3557179428) (lf 3557179428)) (node (lf 14295802005) (lf 828747002958528520) (lf 14295802005) (lf 14295802005)) (node (lf 69826908110910) (lf 792716001010810902) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 7822230220957683957892) (lf 8855419025868775440412) (lf 909834883848290372) (lf 7822230220957683957892)) (node (lf 14161633475) (lf 9371864833728054919240) (lf 14161633475) (lf 14161633475)) (node (lf 6376087583) (lf 7969849198544423469064) (lf 6376087583) (lf 6376087583)) (node (lf 3195205) (lf 7453250302382673575962) (lf 3195205) (lf 3195205))) (node (node (lf 14966579355) (lf 1080958476085805100) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874309) (lf 981901273039814740) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071983720075411622) (lf 909815095054909452) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 954857688331354156) (lf 909834887606386756) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 1237127) (lf 1117009263874179083) (lf 7453367402570055188518) (lf 1237127)) (node (lf 1433647) (lf 9371972909123995729972) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 9372026982006338224234) (lf 1712209) (lf 1712209)) (node (lf 16175186096) (lf 7674611227969055965204) (lf 16175186096) (lf 16175186096))) (node (node (lf 3288473613) (lf 8043591149838238384156) (lf 107764488405060) (lf 3288473613)) (node (lf 1531963) (lf 112155958018112) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 936836692550746120) (lf 66526426882133) (lf 66526426882133)) (node (lf 3252619) (lf 855785094336987158) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 9372026939125384740892) (lf 8191327255104513048646) (lf 1269787)) (node (lf 117111478853827) (lf 8412697192288196706376) (lf 117111478853827) (lf 117111478853827)) (node (lf 770136) (lf 7674755336560062316552) (lf 770136) (lf 770136)) (node (lf 3342673) (lf 107762877497380) (lf 3342673) (lf 3342673))) (node (node (lf 12013854883) (lf 9150666019036560490540) (lf 12013854883) (lf 12013854883)) (node (lf 114912455598217) (lf 9150611997831264501844) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196222757368004680) (lf 7231889365801174908940) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 954862086377865268) (lf 972891879459455056) (lf 954862086377865268) (lf 954862086377865268)))) (node (node (node (lf 1400971) (lf 1026940571136852058) (lf 7010555475006696325162) (lf 1400971)) (node (lf 12819226795) (lf 1035930175722225722) (lf 12819226795) (lf 12819226795)) (node (lf 941365585509941392) (lf 8190984947447971807240) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1728691) (lf 7674737328758622568468) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 1035913683047809052) (lf 130854232637544) (lf 1204243)) (node (lf 1564735) (lf 125351037157440) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 7010510420318724866056) (lf 8120901705) (lf 8120901705)) (node (lf 3211535) (lf 7674737329858134196246) (lf 3211535) (lf 3211535))) (node (node (lf 8043618171440365453450) (lf 918828887084367916) (lf 999917871512141912) (lf 8043618171440365453450)) (node (lf 8412670170696942895236) (lf 9150666034429723279432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772442819) (lf 6493920523659648335884) (lf 15772442819) (lf 15772442819)) (node (lf 3252619) (lf 792727003643379754) (lf 3252619) (lf 3252619))) (node (node (lf 15503581351) (lf 1053941275965259828) (lf 15503581351) (lf 15503581351)) (node (lf 129206509461699) (lf 1117012562409111638) (lf 129206509461699) (lf 129206509461699)) (node (lf 130857656139946) (lf 7231979437793722482700) (lf 130857656139946) (lf 130857656139946)) (node (lf 102263910219834) (lf 891806189405683748) (lf 102263910219834) (lf 102263910219834)))))) (node (node (node (node (node (lf 286725) (lf 1116994970222804999) (lf 101166881308708) (lf 286725)) (node (lf 12416589961) (lf 7822320306140008218676) (lf 12416589961) (lf 12416589961)) (node (lf 8634058124478226456714) (lf 1117018059967332438) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856929895) (lf 855760901994168332) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 42333143932933) (lf 1080983764853276683) (lf 909828291207708714) (lf 42333143932933)) (node (lf 1450033) (lf 8043681238323460374586) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 7231790284410349322248) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 8191264177221939052564) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 8412616103305648078876) (lf 8191237178713918963774) (lf 10403094675)) (node (lf 69823350956063) (lf 1026940568519524416) (lf 69823350956063) (lf 69823350956063)) (node (lf 136354006204616) (lf 8191102041038283653128) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195163) (lf 8191264178321450680342) (lf 3195163) (lf 3195163))) (node (node (lf 1946370060) (lf 1053936877918748716) (lf 1946370060) (lf 1946370060)) (node (lf 56629748359235) (lf 8412670172889455689804) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731139264549) (lf 7453151215494289850380) (lf 57731139264549) (lf 57731139264549)) (node (lf 810733703893778460) (lf 936842191719497770) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 1204363) (lf 109960223178824) (lf 909835981346619428) (lf 1204363)) (node (lf 102816082665643) (lf 9150503893848021368884) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 9371972930014716657754) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058063) (lf 8191029990041315360788) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7527046286980775231620) (lf 1053968765970890854) (lf 8781559999676346351658) (lf 7527046286980775231620)) (node (lf 3959857203) (lf 1116994970223034426) (lf 3959857203) (lf 3959857203)) (node (lf 48384216547348) (lf 7305586267904576503816) (lf 48384216547348) (lf 48384216547348)) (node (lf 8121024600) (lf 792721505414152214) (lf 8121024600) (lf 8121024600))) (node (node (lf 46732801122309) (lf 8855392004271011168284) (lf 8781587032269226901566) (lf 46732801122309)) (node (lf 5033730115) (lf 1117021358502264896) (lf 5033730115) (lf 5033730115)) (node (lf 999919527894007962) (lf 882806691161735176) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195179) (lf 891800697484918810) (lf 3195179) (lf 3195179))) (node (node (lf 4228112411) (lf 954857684774584364) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 8634103159368411021388) (lf 44535120453701) (lf 44535120453701)) (node (lf 4353927054535982596166) (lf 7010456379322219577356) (lf 4353927054535982596166) (lf 4353927054535982596166)) (node (lf 1035913683047514123) (lf 118759605141592) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 9463472261) (lf 116557292945492) (lf 936849888703545382) (lf 9463472261)) (node (lf 24741897609229) (lf 1144013269855027252) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 9150639028225121796196) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 1071944682177413140) (lf 1974385) (lf 1974385))) (node (node (lf 1433739) (lf 7527046286976412385308) (lf 999895881279586352) (lf 1433739)) (node (lf 101167217918100) (lf 918844280247222336) (lf 101167217918100) (lf 101167217918100)) (node (lf 52232641470535) (lf 7674539163777948139528) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204310257855) (lf 7305658333195195957270) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 712727) (lf 8855464061865049227292) (lf 972885278631592004) (lf 712727)) (node (lf 46734412128323) (lf 8634031099575349706824) (lf 46734412128323) (lf 46734412128323)) (node (lf 105785658223678075989245982) (lf 7453367386077380771848) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260743) (lf 936849887898239002) (lf 3260743) (lf 3260743))) (node (node (lf 88521290514576) (lf 8855419034664868462636) (lf 88521290514576) (lf 88521290514576)) (node (lf 57730333810761) (lf 1117009263874195540) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500755045) (lf 101164465291276) (lf 66527500755045) (lf 66527500755045)) (node (lf 1053936880133685292) (lf 909835987118014534) (lf 1053936880133685292) (lf 1053936880133685292)))) (node (node (node (lf 9740205138888510980100) (lf 119852807929867) (lf 891803992664358950) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 8855491096656953032756) (lf 3154468903) (lf 3154468903)) (node (lf 7583965257) (lf 5682227753418909384712) (lf 7583965257) (lf 7583965257)) (node (lf 974931) (lf 936849887495585812) (lf 974931) (lf 974931))) (node (node (lf 9731940489) (lf 9150395794262824747036) (lf 1071965575314260038) (lf 9731940489)) (node (lf 34088820228122) (lf 1117004865827602496) (lf 34088820228122) (lf 34088820228122)) (node (lf 66526426882121) (lf 765686706262540296) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178761) (lf 972878684648833046) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897410068490) (lf 7822230229749414133804) (lf 8191291228506517274698) (lf 85232590957989897410068490)) (node (lf 125907840344261) (lf 8634103157169387765832) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913040483) (lf 8191291192222633558024) (lf 6913040483) (lf 6913040483)) (node (lf 3342687) (lf 10738270244) (lf 3342687) (lf 3342687))) (node (node (lf 29140078338083) (lf 8412553066105004310580) (lf 29140078338083) (lf 29140078338083)) (node (lf 972888033719779464) (lf 9371981933915436531796) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 61030076604459) (lf 765688909446594572) (lf 61030076604459) (lf 61030076604459)) (node (lf 981883684142137396) (lf 118757994070104) (lf 981883684142137396) (lf 981883684142137396))))) (node (node (node (node (lf 286739) (lf 116553870213131) (lf 972874282441244708) (lf 286739)) (node (lf 101166882275464) (lf 8486403092794760036404) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535388921925) (lf 1117019159478976598) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574823) (lf 8781541968785162420236) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81000834017446539126980612) (lf 1117012562409111563) (lf 7453340383171314171946) (lf 81000834017446539126980612)) (node (lf 11216124826914795126800) (lf 9371846811632964010042) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107619411) (lf 7969660047360073564168) (lf 6107619411) (lf 6107619411)) (node (lf 1040503) (lf 8191291198819703324692) (lf 1040503) (lf 1040503))) (node (node (lf 12013723795) (lf 9371846795140289593372) (lf 7674737351848366751806) (lf 12013723795)) (node (lf 105015844126878) (lf 1117012562409111616) (lf 105015844126878) (lf 105015844126878)) (node (lf 52232909840411) (lf 7010528434717234380808) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326235) (lf 936831192845123606) (lf 3326235) (lf 3326235))) (node (node (lf 88521223397517) (lf 900814489246040108) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217821732469624815622) (lf 9150539935839179931724) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 55531914428452) (lf 666609717644263436) (lf 55531914428452) (lf 55531914428452)) (node (lf 918820090991050763) (lf 891809493980594224) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 1597587) (lf 1144024265575612488) (lf 114356189265956) (lf 1597587)) (node (lf 129205167038635) (lf 8412670159695316156468) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027432077) (lf 9371981937213971415130) (lf 14027432077) (lf 14027432077)) (node (lf 140203773485287) (lf 87970862628884) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 647185) (lf 1117019160754192486) (lf 7453340386469849055280) (lf 647185)) (node (lf 12550840499) (lf 9150566947541339553850) (lf 12550840499) (lf 12550840499)) (node (lf 119311307530437) (lf 675614717875765256) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905708208312) (lf 891800697216483350) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 99516339626117) (lf 1026906483659030556) (lf 999903577860980798) (lf 99516339626117)) (node (lf 13356277955) (lf 1144050653250650176) (lf 13356277955) (lf 13356277955)) (node (lf 1745101) (lf 999900281473581064) (lf 1745101) (lf 1745101)) (node (lf 3326251) (lf 999887088542007322) (lf 3326251) (lf 3326251))) (node (node (lf 6375858207) (lf 8634031084182186917932) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852103) (lf 8855473095452583051340) (lf 48933703852103) (lf 48933703852103)) (node (lf 127008828350631) (lf 87970325757964) (lf 127008828350631) (lf 127008828350631)) (node (lf 1116978477548142603) (lf 909831589071503422) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 13221601413) (lf 1035944471588290644) (lf 1071957877524906022) (lf 13221601413)) (node (lf 26391299260428) (lf 8855419039062914973748) (lf 26391299260428) (lf 26391299260428)) (node (lf 16040730831) (lf 9372063007504822370404) (lf 16040730831) (lf 16040730831)) (node (lf 62129454063665) (lf 936830091722522644) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695879) (lf 8633850931400998748188) (lf 936853188446388286) (lf 1695879)) (node (lf 34088216215574) (lf 1026930672914726976) (lf 34088216215574) (lf 34088216215574)) (node (lf 4353854988144777773078) (lf 765699906710355976) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 140204243140798) (lf 747680008495218710) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10604437638) (lf 8855473069064303984668) (lf 8191264204709729747014) (lf 10604437638)) (node (lf 55531042054213) (lf 981894675970048072) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610177917086) (lf 882780300735184904) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244363) (lf 7674728324857902694426) (lf 3244363) (lf 3244363))) (node (node (lf 10805821584) (lf 8634103141776224976940) (lf 10805821584) (lf 10805821584)) (node (lf 114912455614661) (lf 8634058127770183745620) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500755017) (lf 972854491231846412) (lf 66527500755017) (lf 66527500755017)) (node (lf 1144008872681259052) (lf 108862389420102) (lf 1144008872681259052) (lf 1144008872681259052)))) (node (node (node (lf 1138699) (lf 128651921014870) (lf 8781559997477323096102) (lf 1138699)) (node (lf 7449468967) (lf 9372026952319524274228) (lf 7449468967) (lf 7449468967)) (node (lf 132505178595533) (lf 6272523563778688778248) (lf 132505178595533) (lf 132505178595533)) (node (lf 679987) (lf 8191210134026410508308) (lf 679987) (lf 679987))) (node (node (lf 10805715081) (lf 9150422815860589019164) (lf 972891881070067792) (lf 10805715081)) (node (lf 105015911211163) (lf 1026937269984591936) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901717) (lf 909801896485879816) (lf 8120901717) (lf 8120901717)) (node (lf 3326217) (lf 7969849206241004863510) (lf 3326217) (lf 3326217))) (node (node (lf 120409073885339) (lf 8486313016404165951532) (lf 1071967769371410506) (lf 120409073885339)) (node (lf 125907571875973) (lf 8634112164368642523208) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504023779) (lf 999873891047030792) (lf 15504023779) (lf 15504023779)) (node (lf 3309929) (lf 855775199403425830) (lf 3309929) (lf 3309929))) (node (node (lf 10773132750418740527108) (lf 900818886352961588) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979623499) (lf 9150666041026793046100) (lf 58829979623499) (lf 58829979623499)) (node (lf 58830449360938) (lf 7305703363693911605260) (lf 58830449360938) (lf 58830449360938)) (node (lf 1116991672963498036) (lf 101166210138148) (lf 1116991672963498036) (lf 1116991672963498036))))) (node (node (node (node (lf 1138821) (lf 9328836672) (lf 111063023042596) (lf 1138821)) (node (lf 32438613270563) (lf 9371846808334429126708) (lf 32438613270563) (lf 32438613270563)) (node (lf 43985633099844) (lf 1144042956669141078) (lf 43985633099844) (lf 43985633099844)) (node (lf 110620845065368920025317422) (lf 8191327223218675843084) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112711552868493) (lf 1035953267681312868) (lf 8781505956480817807402) (lf 112711552868493)) (node (lf 16174686383) (lf 9371864826031473524794) (lf 16174686383) (lf 16174686383)) (node (lf 14698569923) (lf 720658412878348296) (lf 14698569923) (lf 14698569923)) (node (lf 17114800375) (lf 999880488116797460) (lf 17114800375) (lf 17114800375))) (node (node (lf 7748434236364146507923) (lf 8855355975473992138780) (lf 8781541996272953114686) (lf 7748434236364146507923)) (node (lf 139650795946142) (lf 1080989262411497536) (lf 139650795946142) (lf 139650795946142)) (node (lf 51683154018330) (lf 8191120055436793167880) (lf 51683154018330) (lf 51683154018330)) (node (lf 3309861) (lf 999881587628425238) (lf 3309861) (lf 3309861))) (node (node (lf 10537361549) (lf 7822338316140471222316) (lf 10537361549) (lf 10537361549)) (node (lf 127007083520195) (lf 1080976068271849548) (lf 127007083520195) (lf 127007083520195)) (node (lf 15369781444) (lf 6272568601973985820684) (lf 15369781444) (lf 15369781444)) (node (lf 954848892238331932) (lf 999895885037682736) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 872488965) (lf 1026932874555457612) (lf 828755801064947750) (lf 872488965)) (node (lf 6862972516324592599178) (lf 9150539922645040398388) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 9150666044325327929434) (lf 5436465223) (lf 5436465223)) (node (lf 140203773485231) (lf 855771900063236116) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 647215) (lf 1144042957273284714) (lf 7969885249331675054128) (lf 647215)) (node (lf 12550824083) (lf 9371972912422530613306) (lf 12550824083) (lf 12550824083)) (node (lf 14564368581) (lf 6125012661583527231496) (lf 14564368581) (lf 14564368581)) (node (lf 69826975227999) (lf 999887088273571862) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 954848892909928580) (lf 8412697168098940895260) (lf 7969885260326791331908) (lf 954848892909928580)) (node (lf 13624729795) (lf 8633995070778330677320) (lf 13624729795) (lf 13624729795)) (node (lf 1826911) (lf 7305766411889671651336) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 828753601236353050) (lf 3309873) (lf 3309873))) (node (node (lf 14966595743) (lf 981879282807259180) (lf 14966595743) (lf 14966595743)) (node (lf 48933166964745) (lf 9371999943915899535436) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805189808295) (lf 855771899526365196) (lf 135805189808295) (lf 135805189808295)) (node (lf 837764098019508268) (lf 104464342908990) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 319495) (lf 1053958868151468043) (lf 8191210143922015158310) (lf 319495)) (node (lf 96768634470540) (lf 8634103146174271488052) (lf 96768634470540) (lf 96768634470540)) (node (lf 14966972615) (lf 9372026979807314968678) (lf 14966972615) (lf 14966972615)) (node (lf 62129386946608) (lf 7674593213570546450452) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 7600842271574581133446) (lf 7527082315773431414812) (lf 1071961177267748926) (lf 7600842271574581133446)) (node (lf 64875347099670) (lf 1117002666804314176) (lf 64875347099670) (lf 64875347099670)) (node (lf 1777753) (lf 882793497022201864) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 7305703369191469744150) (lf 3187075) (lf 3187075))) (node (node (lf 5972860937) (lf 9150638988642703196188) (lf 8191291226307494019142) (lf 5972860937)) (node (lf 97926681115941660810297348) (lf 1080973869248593992) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1144036915530023070) (lf 8191246156226359771144) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178833) (lf 909811794104107034) (lf 3178833) (lf 3178833))) (node (node (lf 2885984291) (lf 9371981911925203976236) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614601) (lf 8486529211176512684116) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642313) (lf 7453232280287582666764) (lf 66528037642313) (lf 66528037642313)) (node (lf 918833289358835764) (lf 999910178688843850) (lf 918833289358835764) (lf 918833289358835764)))) (node (node (node (lf 614411) (lf 139646433148939) (lf 972868785957175334) (lf 614411)) (node (lf 12819243183) (lf 954865381221597242) (lf 12819243183) (lf 12819243183)) (node (lf 132505178579089) (lf 7305541231908302716936) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 7969876226739257507860) (lf 2023603) (lf 2023603))) (node (node (lf 14027071633) (lf 85767678853148) (lf 999917876880851032) (lf 14027071633)) (node (lf 104466155389082) (lf 1117009263874179136) (lf 104466155389082) (lf 104466155389082)) (node (lf 8120901705) (lf 6272640657369000624136) (lf 8120901705) (lf 8120901705)) (node (lf 3260685) (lf 7674728322658879438870) (lf 3260685) (lf 3260685))) (node (node (lf 120409073868947) (lf 9150422824656682041388) (lf 999913473465630800) (lf 120409073868947)) (node (lf 8412670172896167502018) (lf 8855491107652069310536) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772475619) (lf 666609713080860684) (lf 15772475619) (lf 15772475619)) (node (lf 3285391) (lf 936839992696242214) (lf 3285391) (lf 3285391))) (node (node (lf 10847144907794593103878) (lf 981883680853590068) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206509478091) (lf 1035947767908483158) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411765419) (lf 855785093665898508) (lf 131407411765419) (lf 131407411765419)) (node (lf 954865381221548043) (lf 936839987327189028) (lf 954865381221548043) (lf 954865381221548043))))) (node (node (node (node (lf 1138823) (lf 136348502523968) (lf 972881979022753828) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 8412634130898297126964) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 8486529214475047567450) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203907735787) (lf 675621310382129172) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 6346382602072256233604) (lf 1080989264223535204) (lf 7674755355251759988778) (lf 6346382602072256233604)) (node (lf 16174686353) (lf 9150539925943575281722) (lf 16174686353) (lf 16174686353)) (node (lf 48933972369429) (lf 6493929528659879837704) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 7010456384819777716246) (lf 2039929) (lf 2039929))) (node (node (lf 3557007381) (lf 8043735265026314502172) (lf 909831585313407038) (lf 3557007381)) (node (lf 4362584112) (lf 1080990361923141696) (lf 4362584112) (lf 4362584112)) (node (lf 122610245066955) (lf 7674638242969750470664) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227943) (lf 765699907918315546) (lf 3227943) (lf 3227943))) (node (node (lf 10537312397) (lf 8633995055385167888428) (lf 10537312397) (lf 10537312397)) (node (lf 1035937878814244998) (lf 8855419052257054507084) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61029942616103) (lf 7453160222693544607756) (lf 61029942616103) (lf 61029942616103)) (node (lf 981870486713761803) (lf 107764488863812) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 2483134469) (lf 1117004866834595916) (lf 855785095410728998) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 1035926877187522612) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989323) (lf 8855473108646722584676) (lf 6375989323) (lf 6375989323)) (node (lf 8855513644349823500462) (lf 936836693356052500) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1302673) (lf 1144046256076603504) (lf 8191291214212866113584) (lf 1302673)) (node (lf 3557179412) (lf 9150639005135377612858) (lf 3557179412) (lf 3557179412)) (node (lf 972894631594852500) (lf 7010456377123196321800) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 69826907979838) (lf 101165136379926) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 954862087519248516) (lf 9150566931048665137180) (lf 7969930296323065118788) (lf 954862087519248516)) (node (lf 15235375299) (lf 954873077937373256) (lf 15235375299) (lf 15235375299)) (node (lf 8523604055) (lf 8191210127429340741640) (lf 8523604055) (lf 8523604055)) (node (lf 3227973) (lf 765696606027989018) (lf 3227973) (lf 3227973))) (node (node (lf 12819095703) (lf 1116987273641639980) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 1026937269984608340) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108012517094375590) (lf 936836692819181580) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 94567328825388) (lf 936856485370658884) (lf 94567328825388) (lf 94567328825388)))) (node (node (node (lf 1368199) (lf 1117009265149542484) (lf 7453376409769309945894) (lf 1368199)) (node (lf 3288719403) (lf 8634112153373526245428) (lf 3288719403) (lf 3288719403)) (node (lf 62127843434569) (lf 9372063010803357253738) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507124760752) (lf 765693307493105684) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5435957261) (lf 8412526031313100505116) (lf 909835988728627270) (lf 5435957261)) (node (lf 34638576050203) (lf 981896874993221696) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401685) (lf 972865489569775624) (lf 5973401685) (lf 5973401685)) (node (lf 3260675) (lf 882806692101259286) (lf 3260675) (lf 3260675))) (node (node (lf 50031738724379) (lf 9372062967922403770396) (lf 972886378143219782) (lf 50031738724379)) (node (lf 125907571876035) (lf 8634058121173113978952) (lf 125907571876035) (lf 125907571876035)) (node (lf 770128) (lf 7969903241739952013320) (lf 770128) (lf 770128)) (node (lf 3211615) (lf 108862389141540) (lf 3211615) (lf 3211615))) (node (node (lf 15235080355) (lf 9372026947921477763116) (lf 15235080355) (lf 15235080355)) (node (lf 119310502109321) (lf 9371972926716181774420) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282196226605860044872) (lf 7305676342096147333132) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 98965106901044) (lf 999913477223727184) (lf 98965106901044) (lf 98965106901044)))) (node (node (node (lf 1663115) (lf 1035947767908483083) (lf 7305703380186586021930) (lf 1663115)) (node (lf 16040452267) (lf 1116994970222854202) (lf 16040452267) (lf 16040452267)) (node (lf 8855378520966094717072) (lf 8781280757807751200776) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 135255098540210) (lf 7969885233938512265236) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1812111379) (lf 1116978477548437532) (lf 7305793463174249873470) (lf 1812111379)) (node (lf 4362592315) (lf 128649974693952) (lf 4362592315) (lf 4362592315)) (node (lf 136903762026697) (lf 7231871349203642138632) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244303) (lf 8191246163922941165590) (lf 3244303) (lf 3244303))) (node (node (lf 8043618172539877081226) (lf 954857684640202796) (lf 8781650096957661364312) (lf 8043618172539877081226)) (node (lf 8412670172895966150788) (lf 9372026963314640552008) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442787) (lf 828743704692031500) (lf 15772442787) (lf 15772442787)) (node (lf 3187075) (lf 855777398426681386) (lf 3187075) (lf 3187075))) (node (node (lf 1035923583015338118) (lf 1080962874132135988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314800843) (lf 1144034160575987798) (lf 129207314800843) (lf 129207314800843)) (node (lf 130857655943338) (lf 7305766414088694906892) (lf 130857655943338) (lf 130857655943338)) (node (lf 981886979388424203) (lf 909820588183601188) (lf 981886979388424203) (lf 981886979388424203)))))))
set_option maxRecDepth 524288 in
private def p36124 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b5616f807504c61c2c3bb872b044605441208f7524523952968c34500ae09b41668ea11db232a47698073034e0b7c0ec82250e521c9c396877d0f021d94375871f0dfa1c340fb859b25a23c1c75881a701d206dc0e392d380e606040cc816101fe388a968c0e101724ab42218f051df6154477a803d00ce0f1478443a38ce618021a2c345074640f481d8d031e76375c131807505be038401b824504461cb43b286f901164b160c0845f83963dd21d1c2cd258a3a821c2c06107450d1682990af1e92423c69c8eed1c02015c130807303b203840d28103006e091411092450e521c9c396859b0efa1e043b286db0dd61bf439986f90026019c05c828f011e0d141c2845f220244342a89118a59f059c966d26904494b2e0db8554a593187c36852c7859a3a82934d2690e154b160d3807300ae09b41668ed919523b4c6cf80e105be076401b8245044a1ca4393872d0efa1e043b286eb0dfa1ccc37c806701720a3c04783a50866191c22f840d1d623c1407b847ea58741141668ee28eab1cec3aa52c180e20374124803f01154afe3be87810e2a1c7c39981f103ee171414752bd805e0dfa95dc07b037a4a9a95cc2a70ce14ade0d98148a56b06cc06b52438762490a928d2510449467e03e919ea357012c8d552b38d1e19c2958c27f0c8914462888670a55f015c0fb52ad81ca10e405c47018e0202e2955c0f90896035a954c48f23414a9e07c92a5889a035a390c721011d23ae18188eaa5470a5c06b52a18c9a11aa94fc7410dcd4a763838742a53706040e3528586524a1294bc0f9252d4a663a1874d8f021d3294bc07d04e6035a203c07f080d4a5607580d68df7014c05c86fb0efe1b9c033800724314a4e14e80d6a52303d40e4440b80fe102a947c05f04ea035a946c5e50ce14a2e34a8670a51300dc04747578eae11aa382c70501714a1e05c86fb0efe1b9c03352858bce0fd293fc0bf018a49fa941d24b0eb51b761dc80530db9262e37d80b892eb25d4184898aa43348640fb5281a4961cd293fc42d0141488e00980b924461b6293ec7650e5949ee0829276a4f309e4322527780ba07040a5473f8efa1cfa93ac10524ad1d2e39d874a8e431c8405c52738dfa02e2938c2790cb549be92586f4843f0b7c10f526d891e14e428a526b80ea087a934c7770e55499e39687650df149969318a330242238a931c11f02462492381c7030171475e15382be8e4b03b4331428d8e4a475c14652618d1a14fc35f525f87b6198a92ec2ad06120b92914c0e92451496e22780d6a4b3039c3715211817e0314908525780ba06fc0a4525581de071a929c2a70579494605c92230e4d493e3bf8724a49b1df438f524b8efa1baa924c0f7039d48be393922f051d491e02491ce8de71e043795213a4260a3a922c07500ae076491e82210e3a48ae3c087268e8b015c91e47218df61dfc378471b81ba092414746e380f2011c04f46d78e361c8436b86e30dce1d2491546ff8dfe02e236ec0b90df61bfc36b86dd0dce1d14915d22b00cd490e05c838d0dfe49063be8744a47f1c843b28748a47b07640fb523b837e48e602e814ea46f06640e352358652132c1c9523381ae009c0a552318de648be3c08732a45b01fc22480d68e6f1b8c39b522b80120e32914c07903324842913c7770e15487e90f871aa44b1dfc38d47078f021c1a3a0c77f0e81488e3c086fc82f701ec0bd5221820a052290fc77f0dcd485e03e9216a43b1b8c390521b8ad217a290cc72101721b8c381521784fa08ea0bfc07b021a05fa90ac28d242702e4398877f0df54846026809ea41f1a2c35e520d80f605fa189c6830d450c4618980d10621482e31286cca41313dc2eb86a0a40f07740ef867e9e073c0c763859f1e01481627f86aaa407057c0c252018d061afa8ffc287063547f624484a6a3f71a441c484cca3f303542aa51f78d1e1afa8fac45d0cb547ce24491e6a3e3051c16951ef8d2e1b328f6c2f505ee0ad411c51eb805a00bc2c051e983c609fc11c51e78d2a13948f2c147099d478e13e823685170a2c190448584f608e223dc47b018612128f0c68f06060b428efc4890949477600c802f06f146be19b91ae975301fc228833708152e965d28ba90b8a17445d84ba99772171c5d74ba597562ea42e58ba4a3b7476c6b283b11aa9476e8e88d69076a354a000c007000209840fb91d9851e1c6c8ebc77f0e61475605f80c30a9d474e06180d3039147461e383af1ab10e6e030839aa39f016c077806ca39b0abc16251cb8192033c01951c980c211441cd51c78d2e15328e2c05b01ee0f8403651c38cb6198c13c91c188b6035a8dfc10b0935389e74a8e27098a3a028dec1b70a9d1ac634c86b0a37714ec2af51b981de06cc0e451b781de016c1ef806ca36b041409b41d1817a032c0e641cb83a202fc0e551b3889a120a8d8c2790c8546be03f8451080546b60db81c8a35301fc19891a88aa3112c03083cf065e0e722a6c55101a615328d3c44b234d46ae02d80f307ba01b28d4c41f0892100a8d3c3d70905469634491a389f61a928d0c3ef0a25467e13f823aa33b076c11b519b87de14628ccc5b52311465e343919589d61a928c9c11502f1464627184ef1789463e34486a4892b124c24a8032a31b1a9433482bca3170ab417f82e2a313076c13d81fea30f14e48c2c48f0a25) (ReplayFast.packedGroup 6 0xa3611180b9255a0a3407280dd18f238448d58e0903b2097c3718dcd04420114394871503e21624709428d85fa0a32956c22304be4b5466d80e7008e01b41d292ad015e03947e991ab07ae3ef47ec8fc7064a168c9108744a55b039c0ec8f611fb2090c3bd922f255a193c7e950ed850a1b2a86fd0ed0b46437a96ad2d501714b960ec807521d239948768ee3034a054c87583d921be168c21b9218a55b011c956806ca5c7112c1c252e181aa0c3a955cdbd25130914944428d83b20c7403a92ab051a09146e652df88e6198a917c25f245e088296ed2bf1fb14b6e3648554a5af1b241428316a5ab03a4969c1b5039d088e1118f74a58b00fc0eb808b24ce0882955c0750486075c14642238172088c17e8dd71fea0374122807503ae4a2618e828c866b0cd4199867e8447088c68180b9036a4a241a28e54a51306d40a892391d91088e05c81b5068a088c72a528583de417638a87288447016c0748079036a097c7fa906d0486075c021822304421ca491587150e6607c4147858901ca41748d59068a4ff060c91a524588c6105a91ec3a50a1148d607f845ea44348fc1c6428d84be0a32390c0710e41486602b92188daf016436b445f84d2117a10fc075043d474603b9284931710fc91a47818a62072a3bfc06125551df603892888ef7099c922477987924742033c05300cd05860398160811f01c4047422180ea08820b1c07302c5059e0398166871f01641c7438d80b20e32045c07101150fce03b83f2871701641c5439380b20e4a1c8c05907210596039816487e301dc1f8408d80e20232048c07101211dde2328416844b01d411243f580ee0fd236dc77d0db51db63be876c8e2b1df438a47738efe262a36ac77f0da91dc63bf87728e771cec3bd476f8e761dc23b3c73b0ecd1d7639d875c8ecb1d943bc47638eca1dba38bc7650e2d1cf63bb87628db31e0436c47138f021cf2372c7810e25004e37280128dc31b8400946df8dbe004a36dc6db00251b6636c80128dab1b5400951e9809e49fa8f1c1b524a9472634c9204a36f01f48f4448580fa12128d3c07d23c5467607991a6880701fc20140a780f2029a051c0790145466602f9198880b01fc202440980fe10220ffc05f03fd08fe03e823e846f01f411b423980fa08e211dc07d0475464e03e919c847b01f411e439d80c20e72036c05b00d9028603c80a0813f01e404f40a580f202920a5c05d0295462603d919282f301ec0bc417d80f605f21cfc061073d0e8603083a09be31a64355472d866e4722393c04b236d1c7e02f9188868b06641a242238c96193c8379069050a496a05cc2230172053c7d7428d851a08820a6c6930ce102e611180b9029a3d0c81e90811be201cc0d3826d05be0764112872d0eca1c34969414d829e3ca47ba8f8504c601740ec92cd02991bf60d9814980ba488205cc22301723d0c81e908104da07647c8805d0366052407e92d68173088c05c92c48dd715f40194105820a07de02e814c817307dc11192d51eea3ca402e80b925b638f205cc26300ea076416f82250e4e1e0437e87290efa1c7c37586db034e015c07f8cdb01c200e405c923d0026019c219859b06460e1c1d2839d1f8d4b6e082814ca5af03a494d845ea5ab053c111434581d207220fbc22303ee3d0c1a2903ca5a74b4c7c892b780ba4ada969c07301fa04140b081831cc10d16840826d03b23e4402e81b3237205240c080fd08bd07de111834503ee4b160a78f84a57f015c39492bf0e4d07de0a781f7258a3ca2966c0fd020a117c963cdbd030638f2962c1d90dc6098c03a82df044a1ca43be87151b7a03749638183258a012471e52c780ea0b7c112872d0eca1be422f800501154b160c08dbd030638f4082813505763d8401f81ee83ef4b140ec807504c63cd412181f704414b160ec807504c60b7c11281d903ee41ae1218f6083ef1c9c3c087330e521df438f804701ce015c131805d00da07dc83580e51fa64ab67ec83d70b463f1a835c263051e3f642d1864f1f8e0f5c7e9470b84421cb43b286f92536022a371c245048637320a7c05d0366053a22fc075034e0b7c9668160868b098c81d8f3b034e0b7c7ba805d0366052407e91b900ea1c2a111c3450446414c8578f49211e3ebc039845f1c024074130807303b2091411087270f021ccc394877d0e2a037401f9245051e07c42e2911e88bf03bc130805b008e117c80e806d223e03941219119248a0f5c2d1910c88bf011c07781d904c2016c80e806d223e090c92285a30442443439383d70f024464399864f051d088e111903d059a3b62111c45f04464b14131807503b20b347508d9f05be089439487270efa1e0438a871f0e66091406e81d900ae3b0401f923d051e07c42e28f088447098c81d8f3b1d92375c03a81a705be015408180dd048a088c393872d0f021d9437e870d017205840c081831eea39540779247038e06dc83592ad088641a41eb905e88bf117c37192c5859a3b4a371d2c703b201d413182df044a1cb43b2870d05be069c1668eb125a6039c12986e288bf3cec7648103034e40ec16f807504c6117c385c18102c21c2c3bb872b25ad0d161a292c51a723bb40a88faf1cd24b460cc81caa59f01cc96752c5868a4b4481e903b1a063cec764807505be069c08192d5258a058296cc18103954b5e11281d71fe9)) (q (ReplayFast.packedGroup 6 0x91c80e510183b2015c92882cd22014b6607a8267038e06040cc8ec904ce076422f81030dfa4b566cf87131d8139a607a92d3258a07640d98e6901fe054477692d908bd39a673482cd1c454b1607a81cea58703440e74e8788723a1a880cf0508723c1a86fc10302a2117c734477b8ef6395672a8cdaa1473f647e38fd70b46405e0d490a29ea7099c0ec90df219a1d1416f93250e39395605c82071f451dee6eb8267017203d43bd8e551e9a405c7a9505d84ee0a8280bc1b5036634e41668ca89e9b375c05c924723563d340cc8f571feb4b548804f5781ea4b4a7a6c26725a247646d48f351e9a3d5c01f8247262d395607a81d91caa33140e5818125a64c3a72ad2dd01ea072c0c0820725a64b123bdc0b901ea375c13381d900ae39543bd8cc51aba3fd47a9c1c70302066497e8c788ef7375c1339247202e3cd47ab92d11b5200fc123905d0ef616242d18f4d07a63d4a80bc0b9040e375c13391d9030206646fc8713202d4766923820701ea4b4496191d92203099c700901d223e00fc123905d0ef616242d1910107a64432961d3032585395605c8dd71caa34ac05c8dd71caa3d1405c8dd71caa03d497292d326014b9605c8dd71caa03d4133804700da4cac97250a5a58a375a72ace5520d3081c6624e559caa03d40ec8057040e073c7fac1a3036a06dc69c93291ac13b267008713203939566ae820721d1375e6eb8f7486730cec19c867e9baf429468180b91fea038c06d90691bae3b248408e549d9303d40a88ec9265706cc0e7532780ea09a4928870500221d2c1c54ff58172429468193271caa03d49688dd7039606047fa92d320a53fd613487131fe94ca621c9250a64f05440a78ec8a4a301d413482df24a14c9691582248e2f1c5c3705323a43e4aba990c6fd1b3d4c7e120859b0ef54c7696190cca3d301e41e283b91f7a3f1c8f4877ea4d30604934531b866a0de298cc44b07394c5e2c4905ca62b14c409d531387aa0e8291bc1b5246d4b5637e92d4a60343340ec9300a623081c987cd39246a322a986c62b0d954c2e2458512a6130f640365087840e421a983c14f1d414c16937808ca6034c046fc530383b237e437e9301a4fe399297fc6350d954bf63898ceea5f715c42c852f9837e09dc18752f78c3e17fa97ac1a51d614bce13b81b5061e4adc978c10f05f143b613381d900ea015c87652ef83b20694974c10324d34bac93452dd840e3d1296ac20725854b1686681d908be03fc73252b580ba4ad2955c1a71f5d4a9e2b3858ea45f035423e51e383860c3a8ecc1b5038d42968529044a38309dc0e192a69f23070c7c8505d83ae088482e81f0a17704dc09f8109058942d63218641216715dc30050a78c42035a852c2070171428e2219218a1430cd41be509f88ae0e127c8c2852381398622b83a08e1715c430042238aee16fa05cc0b904461c2c7c84713848e4b12385c70b1a3a1c4c7308ed98336072a389c1b502a248e476c470b836a1be607781ce86af0a9c1714345882a0232146c0c1017e0c3a111c22304c20d1405c828d1e7a36a479481d9048a03740da82210e5249f492586f906ae331401b80670efa48bc231870b01ee3d521abd1e31e6a0604962428d8446098402b834501720a346f08f8501ba06d41ab8d130e2606d403981a52492378401b909f21461dcc37390a100cd428e0da8433087610e485392db21451c4e91c8ed286af037413091e31ffe06040ea8249007e022c37a86f90e2a493439b81f1255e0a3c2e290a48447088c81d434581720d5c3898d1d068a3e4284cc44b07350d1684c83451db20544730509b889611f2389c35701721c4c689909b1cb60d147c25081809a4202850c3cb21490d160da8344a1373e1484c81511da542660da9238a10303b40cf842f014141ae15682e4a07b0cbc1cd4f3b80620dea389c35701720a346628f29036a0d14715923902a23a821abcf3b06ae40f48408267008e039c03691ab074a0f5c85990bb201a42d42c480450b460c943bd874504821c740518713081a0d521abcf3b008e039c835903b04c20d5a1c7c2610b3e192c8ec92ae86af01b48d583a507c20f5c84c90a51ffe428484d80450b1207542d18325255e1c7439187130e961dbc1ab838f09ba1772835cf3b008e039c111828d00da0f5c7ab8f351ea6090c2d1877a9e7702e479d8f9101ce4b4a79dc0b91e76039c9698f848eaf1dcc3ab4f3b851a3cec7aa81d901ca3d5c79a864f20d54a261428642a1db1c0c93e92eca0d7090c9174e11a1da0c3a395c32f07090a3611181d900ea02e417e828d01c238449558e11051a088c05c906b018203dc96a80e103b2097c03a82fd24ea4a240da81d91b3e069408192eb044a1cac91392d902c14b560da81d904be4b5496e8d8702a248e46cf52dd8dce1bc40708245006e1df4045922f00ce060c2318e84a5ab076492792eca0d74b4c05c470b81c2097c03a8245006e1c2a708c28d01c2088c05c92d525d238f496e80c1017e03b47e992751d6206948358e10a5db0894975c2dd061d38460ec805704be01d4110922f245619349398e11062d4b7696a80b904460a349748e3d033e013407081d904be027c1208f61044200ec96e52e982a248ec75852e78d92155a934c16124d20892956cfd30876384621c8fdb0d923f5a704d24b00cd1b8e22c832f0739) (q (ReplayFast.packedGroup 6 0x4832979c6d90dd14bc665885e719514bbe0eb824724d54ba612f81d704860882972c4450b3a0e3296ec4110492023c96cd231051d4b563268290a5a306e4086814aa59f06ec177827d061d4b3617791a6a56f17ac956c2fd04260bca955c6650d754a9610c8609212d4a7e22d91b0a52b103c2ad52938ace163293fc48909b2129a09fc2d9058d04e609f8019027149ee30486bc90a30d9c2c847a790a23b243d3526984fa0c5a1c0c0ed09010dde1bb801d0701494607680a2a46f1aac91ac6730b2548a615282bca3d319ec2cb51d98a7615728e2c2af05f10b9e18082e6a3730a0c322516789ea1a928a7c22f05f1453626e84a6a23b18242f650ed8ae217ea875c36b0b21437e15182bea14b15d401950a38a76145a843c07300ee3a82840c66f05d141a634186a49feb129c33386a49fb715d42b980329faf0a549494fd58c5a035a7d7c13105913e8e144824a831304940c44f8585fa0c727b0c22f0bf93d562b885929ea708bc1794f4da3ea106243fc61f0cb5214603980770a6214b44288ea110fd3d2e15382e89e8b01dc0388ee29e0f01dc03a8ea29ddb1a043524ee388ca1062764c07300e2061a751c5690bdd3a8624585189d3f015c3a49241243a1bfc00592ae9d170cbc1e8839a9d0f013c0504e699d0e06947344e879d0e3a7c0d68f4a9d0f06ac0d381af1d4539a60d481a71de1399637987429cb70ca41dc8e55871a38ae94f80669c4706dc07b92a49c0300f40708df9878a019a6ebc5770bf5357e66d80db1b79322e02380a08ef709e432c844f0c7d1c4e08692b68dfb14848c4445f8186030494480b98aee1902055c6490b3a185a032c0b900ca40ec7c280ab08be1bf4769445f815603d4166908f036a08960cd81c68157421c6898e5b02a23b4c07a932a80cb02e46eb871301b202ac071806501b61dec7e98dbd04ce07648408f291cd238f41128faf24ae4bc497c422581fe0b7c22f82250302047c39487151ec207bc120809f003207da3bdc77b1b524b44715815126563a823bdc1d90ef64b449908103039e072c0da818108be38023bdc1d92656073c0e581b50302437c71192351dd902ae72a87130ef602ac66292d11e9a36a406f8f5481571dec0558c8b1e9a34aa645c0b91bae1dec0558fd7036a0524645477b81563d14055871301b2375c3bd8d5f265639926afd2d31a56471402393008ef702e464592f3015634ac64591b903024292055c0b920d202ac37e80b90e26375c05581b324763a1a055cc8b0e2602ac06c8dd704ce076405c877b1e9a32a40818f0704ee06d493481c68ef7073c0e581b50ef5322e05c8e8b19161c4c06c8dd71faa02e2645cd5f01723a2c38980ab01b2375c13381d90172322c6fc82771dc606d40e3818125d137e669580d91bf2011c03683d91ea5322e7648c8b036a081c7834c8b991603fc05580d904ce076474381c704ee49a26afc7131bae02e46af8fdb1d173a2c7d14fdb81b23f567ea8fd7036a071c0cc8df9a1d2037c6fc4fd79a56476492381991fe93f5606c82071952357406f8c79246e3c1e1668d389abf39946458ec902a6081c6af4ec9840e32a2645c20719153a2e1038cda9d0f03640ec8e869ccb43ac73281531dc53a1e0e3877b83024c42389c7131e521c4c3bd8dd701723a1c7458ec91e0e49d487680d325ea099c0ec80751d623f5c0aa8fd51fb2428c88e8fdb088e167c90c511d87aa03e4880c659090543b697a827701f2099c0ec80751d623f5c0aa8fd521da428c21984470efe0f547ed802b0cb20e7498f82a09e0f49ec97a81c31d6244040aa8fd5089a070c2aa86c91fb611147e383d50972140a764c0b91bae1dec3898e871d923c1c08281c4a23300ec0334ec98e2602e46eb877b1d0e3c1c0e08ec88447190c11186408dd715fc375501d8a1a153a760c44d0aa93a2e1338057203a3b040d181c300ea3f4c74586ff24963d847ec803b0796019a760d01d1d0e3b040a492f504ee3a2c8764ec19d0e49ec80e826703b24bd4760910184ee43b2760c43325ea09dc75892ad02060c542ab82dd1d81407674381051d913d267a48439088645327a4d167086e453a785c02f0212042c1c285b18b5616c433f4f0782923b267d782cd1d613a1e7348e872476099c0ec80571f5e0b7c112872924963b240688e3d01fe00e493f845f1fb236f40c091e900cd3b269558faf24a210cc16f80f91cd2017471e927f1b7a3b2403c8fd701ae111c13c8fda9d9349dc2a780fd1d8314349674e8780ae07641338e69247639a49558faf24a23a1c0e08e8b9fa610e47eb4e87886639a402e8e8724fe3f4c6de843b00f203ac7ed827901ad3a1e2198e6900ba3a14743843b1d1649dc13c8027252a4b32743ce871d0939a675881511c791c4e3bd8dd704ce02e47348ec11c563b247a481b50e253b261338713059a06cc750471381ea071c0c081991b521c4c79a4ec182a24c1a734c0b901ea4b4c05c8dd70ef639a480e80f504ce4b1406881a3036606dc76081cb030206647644ec184ce076402b82df24a20894394924d059a3c1c784844708863c2c77d87450cb2166c150855104823bd4760803d262d407605c8dd70ef639a480e8e69036a09dc13380f5038e06040cc927525de4b5280ec26703b2015c03a92d9034606cc0db91012232447421c870324fa088412092291c02) (ReplayFast.packedGroup 6 0x22b46468c8f08fa14bc28048ada84215842e083a500c2016c45685091aa950661d58d48915b170445654158ade164a456c3a5115a4fc606780bd08fa14bc740c021002a4fc2456d23d0ac2016c45694191ac922b602d923d074a1584a0a8d49075635a22e0c5c1247a0e9406780bd00c222b4a1283cd078a3a0489b889722a93a062b08e80a84b0e942b0941900c215848af8e818972142a456c3a50ac20eb41dc83b7115a14248a348ad876e0ee42e0923d074a158406780bd282a225c8b945c1a47a0e9406780bd0b820eb41dc8e911cf6225e215847c8b8348f41d28561019e032c05e80611cfa3a04741848308fa0f341e28e7f1ce2225c2e093e90aa9225e1d285c90b9e22841b8850a8b8322b42ea889706e24dac42745bd8b8219cc2de5423819602f40e754218ac25062a0bc00d07253c9e79381831b7548f6a0b83cb079248f41d2856100c214248af541f80c20174a0eceaf02a238eaa0dc3fb0bf5505e2b09417283313dc2708870a82f018491e805b1aaa0e942b08508a47b158491e54158976142a91ec05b07620ecc1d7923d1ad94fa634d93e8a8270ca41f854119902503e63481831965004e009874b07254fee0e793fa9cab018402d8d29076234c22b0c56109ae1572003c011000e3952a06c06100ba016c65783b1194d502e1d98fcea813018402d8ce307623362a03c5670b1539960a2814324450236732808ca80b0ecc1d88d6ea7fb051c78853f5824612aa2b0d4050ac24fd49fe806100b635ac1d9915ca7fb4ff4355540380c20ecc7e553f58ac21174a019405019602f402e81cf27ea3ad2a02c56108ba5004a01c06100b60fa2940c4d909da209a8b2d281051d15868b293fd0ac21aaaa00c4e509f2209a9fec0cf01964ff29f9c06100ba016c6b58cad098a355a8b2d3f30196459205cc5bf017217029f9d401019602f402e93f2a803158406580bd039e05547f24ecda0ea131476653ff8d16183c35d53fd8d2e15529fdc05d27f2016c66953f99c6a054475447a58a661e929fbc1511dc94fd60a38826a7e7073c75b53f18a6604da8b2c0bd00b641ee0e78ce0a0cb459483c90650b3a41ea8b2d3f122c6167c8b253f18b4616948c153ef860647da2b0c4d70ac14fb61668fb6a7d714bc23e53e980c2017c31285c0a3d347a416253e780c2017c9f2c56f0b7d4f8e08f8e1ca7c3048c93f53df84c2486236bc6d7255d4f7633c867d03c94f6e0ea93d984de4aba9ebc13b0a6204d2704ce090eb54f5602380e700d91d3e00e8025005600c424a84be86a710d420783f106a61cfc3a753d388b20e729e8c5770c054f3e06980c3039d4f3631885770b714f2e06180c10d921912213c42726070cc420145218a42483237bc2df048a1bdc0b08005001e4c0a37bc70d244e49f437b821f000e022a9e4c50f02cd4c0e12f9302a78f01540d68702a78b0cfc33f53c380a20dec1bf84bb07d14f06088814aa77f19fc3ecc4550be60cfc20247938f26047c09189208f27237c0908a2e8f0f1f643c381230f251f66090811f0fb148ce02e9232a77b057c28a53bb8112062a9dcc6970d554ede31293b58d361b2a9d9c6850d414b8e1f392e307d54ec61a793af8ad2162a9d6c667094d4eae1a685d50b154ea60da92f8a74f4e7433585e8a74b19ac250858ea74715bc2c853a1811210729cfc2b3025a0b229cec53b0a254e6e30393998ada17a29cbc09d04ad4e561af836f00654af600c92bca7270c0c18e5391809e029a859c07f00fa42ca9c7c5cb0d454c8e9918066a71b14dc2af43a380fe01f41d1538b824249fa9c4c6930ada19c2905c69b24154e1e17e86cc9def0ab418493469b43118c32848798ace19c2434c8690a7621e26cecef71b42103c6ce4ef78822104c77b53858d2e1ab29c1c6990d594e06232855aa6ff1744351537d86a2162a9bdc3ef230d4de630286bca6ef187432e5375868616529b9c123057d4dc6152936ca6df0a9415f536d823e0afa9acc6190eca1c0a929c1eb24a5408e70382472045402612382431bd937266e48245201138ce2b4858c9b6701f49ac8db3030638ca6d9c07900fa36ca9b5c4ef1fe94da61f785e8a6cf13c49a647978f2e048408f87dc8f2f1e2c0918796a3e31a548f85365855a4d8e09282bea077009c00b81369da708641f7908f1da60b3481d5361891613c49afc123094d4c5603c8027002e01ec98a81a0a6bb01e403e8256a6b701e403e8258a6b301f403d8f1e9cb710f472d4f2380fe01f497b4db79b6e3c8a9abc68905a536de71b81831b6d4d5629d8514a6a70bfc18e5351804e03140a5534f89de463a9a6c48b094d4d2e02780a2a6931854907534784320b8a0f0c1e103c619fa9a2c67f03c60be29a1c07504be1c0a9a0c555017e120299fc43d06520e4c94c83f4a67b03e4240533b84da06bc37f533981ba31a299bcfc10ab23f0a99ac0f5266706d406b533181ea06dc06b532f88b20e82996c5d50ba22dc2994c5cb0b9e171c5b4532589161452990c5690b1d4c7e97c80d700f60be298bc411081e360a988c28906354c3e6c581551ae138ae07b80e91b110b5e21b83b31c560e42167c2cf0cd20b5a983c24324d54c0e12293028e5f1cec39753038116499c93553018b6a07fa97ec1a50206058296ec03f25b94a0e941846aa4df49bc04552f980fa09f406b52f58226)))) (q (q (ReplayFast.packedGroup 6 0x52be57e94af11f5524e75194930bd952be092927ea94b256409294a496df2dbc5bb4c5d98ba119c5bd54ad824a45329b5c12526d523b61ab88eca95352245ec54a3a94652a4a55c4dd115952a67518c4f223a312aa53cc151806522460954a5982e453462f54a39d46301488e8c08a94313b426c8b54a93f0c74579549d9d464d3c4a4949b824a4dbaa4cc31d164d525e9308c06a92b498460a549394ba182452c459786e6165aa48c66d057d523e4ad812517dd5236307920ea91706c406b54898ba20c4aa43c6050cb9521626c8c14a90744749cd8a648be318542b685f0a9033a8c5ef911d17b551fe48685d1121551f609284aaa8f7119c2b1547989121e92a3bc27f0cb9076e0ed827b047d51d636886cf0d361b5aa39c6970d9d51c627684ef09b22d62a37c1b1039951b614d8662a8d70a6412d5469945e3a8c5195467894e519633782bea8c741a44ac533784fe1902804c4d72012156499b84a31c8540268048fbe85d317bc336856905d2279aa30c4ed09de2852a2fca7114da4474534543f89124e22804c4a31c7d1bde13186f69927171c6494353864e0d4a6e4d0091b914b5607292d4a677015c99d5341889a4d0216bc0e305ad02ae22280aa9e171164785541f88ba507a047c03f011d321e02b8c86a47b0ee491e5425a87e50929d3c609274d4f260d493c8a65b171c996434581be0d1299ac2772669087e134821ea3a310f48e8498b80b2262a9f3c1bd27cd4ce60709338a8bb1714949530185064c0296bc1c325ad1df606d877ca8b70abc1794521837a148237ec1bd0df946de2fa91b6a32709ec8c95459847209fc1398660a8af081c33054558b4a001aa29c66b0a31514613f80d6a89f15b42f7544d806207faa25c67705e551261a8841aa88f1aac2dc84571d161652a22c68d0d75510e33a86aaa87b19ec2df5439855e0bd2a1ac0ed01491b5e22a827f0bee18fa003c0070dad50b617f8e36a8530d4499054278d221a1c3468c58a843174c2e685d71881507e1d98e80a8332dbc5ba860716f52dbe307860916dd476ea0c91da8ef350646b487791ad95066a1c9420a81b2f941a88bb096e717142e985d116e54ca65b5932916c9148608a85209917039c64551b5809246d2a04c8c7119a0d4446454038af600ca9fbc2f9063112160ed84848a4b0454292920c86ab01141de858906a94f9e22985230aa54f662be83f90bf518f60df83168c7718ec06a863ca68708bc1294edf8c1e1af273bc04f013d32860398103034a488a649c6850d45323e27784e3108d1e9615286708b8316949ec422580ba016c1128c93074a1e9464b85c1191d1e961d283b900ba1e942e08eb8991f503465547a580ba0ecc1dc8f0e844b08940a887a519260e9402d941908ba170476f83ab19ad213e24584a48f4b39dc1d28c8f1942324c1128151096e009400a837d06f21e949f386a90a0d1e9602f805b1dbe1e942d18d050b8233323d2c84f02421e9276fc05b1ad217046714e7f8e3a4aba73bcc8f192612dc1d983a5004a00541bc80cb017a14cc0e494089cab49ac93e93429a4f126c33f4c8f844a0544112815300b6324c1d28cdf191e352c1d385c11ac9323e64983a5191e50d2650c22500b6324c1d2805d1a4e32841d683b31dbe323c9fb4d27844a0544693805b044a05441d28c8f1caa34b2649c3a5044a324c73f85c102a2018402e8e769dfb0a2419045c1819e032c05e85c103913a06a1383bf078a456273fc2250232507c6494e779dfa0f2c7804c9380c2016ca118cd8990f01d40ec86d88b8314cc23e4225874a033c05e806100b6170473b8e7f280611f41128e811911089602d8c93190e089466b4c93874a033c05e847d00b60eac7408c929a4f018402d8d26a80739dc73f806100b65064a018d44a83348f46a783a71ad1500e6a983bd1ab1349e6938d28a47b0ec4a0c4e838042005409a4e7fa8520e94a0183c51cfe1704030923d1d0550a6a0183c5077e39fc0309158811f092404754039cfe39dc0309403284f50a489a540380c239dc73f85c11ce20e9491ec0cf017a11f4740c4b91d0139fe1dc83ad1cee39ec1128fc49cef170473b83a5004a005425b83789cef1704a168e7f1cee48f41dc842b1d2148f602d842b191939fe73b805b07660ec46494e7780c2016c73b8e7f1cfa48f46444e7f8b820e9473f54018432462a9f8c60f25030c0c9074e7f8976509a73bc3a5191f033c05e8896915b1a1c35245c18b820e9406780bd08fa10ac456940100c2016c6478e7f075a39da456c3a527e217062e08061115a0894a1a943d2502500c8aa5281874a018402e928107860f2489a8efd097a130c4234225819602f41125441876a0f046a248ad80c222b4a208e7f079239f2a20c3b707663a32456c06100b622b4644543580c2016ca1c9434a84b509489b83cd227150961e19424a87f0eb41dc83b7228d50f6030805b19b150ee0ec9218a8730edc1dc83b322e550de2cf93da8e8b099c3a25435a3b635b4030805b23b60ebc6b447338dca1ccaa19cd590752353aa18cd551a960eac6b6542f8c5e1b32a16c4bb1d0150ae6ae841318f550a61e59138a84f009400a8e8106f1349e69883ab1a4d50961e2915ea84350841e483cb22bd50868aa83cd22b148f61e58e82915b323c1d78c8c8b830e9406780bd00b648f42e085612842) (ReplayFast.packedGroup 6 0x1afaa51ca2d13e628dc51c853b06064802a4ecb11230e2c12a41c605243551de17981bb02f151d614d8256a41302fc904545f8a8a144aa29c0d3062d48260bc80c3005e102a88ec53f17e921be437853f116d0ba629982e8983f00b4017823f01aa102a26dc0d101a6136a609c27d03760c525f4c47501ad11a6012846895830a1c1904aad89c62efa551c68718112a6e26c8c0693cf3a8c62748ed8536096a2f8c68f0b870c0c35e44e7805e007409d4469819e102a174c52b08d2084c1f68be905d2139c2e189e71d4617c4a71911d13d2057c55b45c389ce2d1c0ed8ba904260fb44f38ea30be227a42f685ef0c0e15942e194b702be250a2f8cbdb128e17c455944e784260fb427389e71d46308c88e8c2689cf2d1c0ed8ba904260fb44f38ea3184617b42f786070aca170c60f42e98a5611a41748be907da2ab427388ed124a2564245945f0a2523b65f484e704260fb49048ac11536122c28985451545139e273821311da0bf4a3a44e789ce084c609920982be3d2a609ca9b157e122c09284a709ba2a8a556c52b08d20ba4556893b26ca2f3a5f4cb470cba196c139844909b52d1e22a827f09b527a6a2985ee85d314ac23489e705d1170e34d85c293cf1b5c11f80d50816257619f8c3092ab09cca3b46d783c6164a174c21307da51a436b8ea305d2279c524815f11bd1b5e4f48a4d11c617c60af8ea089cf1a5ca3986cb04fa115426dc23f0062102a234d4c50a5611a44aa86d704260fb426d84e70be2257488e94b50bde520c3329209169925765f68bcf0d0614ec9048b4729064ffc5f045f197d644745f944e784260fb45f48bf117de17c45f19483169241a42738bc489b7304ca62852b08d2255436b821307da136c4ae949d223a17b42f786070aca19ac336949f09e6528ca419363121d528e9b18952a93b3174a52545f8a8a24ca8a6c5cb0625214e151885292bb257462ec4ef20d1257661c895d091604948a68c1a89b7084c1f684db299644742f7895f0aca19ac092949c89b70fb462d8c61186e256c24581250be23154253948316fa136c60c4c138a56531423489550dae084c1f68c13146628e488e8a3498270fb410994c508d214ac4aa86d728be3174609548386ce4e8a62ecc5d290617bc2b7866b09de527e9ba84a498bb29bca688a4e98270fb4a7086d798262ea410983ed0dae527c2f685ef0c0a181c2b28c5d179a461c5e0549f87da2f448c38bc48daf304c10983ed0dae527c2f746d798262ea410983ed0dae256c2f685ef0c0a181c2b28c5d12a11b5e1f6821318261b5c09285ef0aca19aca4ed37509511b5e6098ba904260fb4a4e86d7146a17b42f786050c0e159462e8a308daf1b5c3409166a93b17bc2f685650ada18145318c5d8d3616e2609c3ed293a0fb460994a318ba19dc17a815d2979528e4ab82fd0d122d7a609d49b18251b5e36584550dae102c2b7833d2991520629c855c98bb1b4c22a86d7081615bc618c3310b21304e1f694c692ab11a4a62852b04260fb462e8955294652024aac955182652a4a6594a7299a30c2a53c5d106265292618cc211892122c8a694a6982729ac534948914ad25565338be91862255462d848b229a304aa71cea3223a252aa67d4cf0bdd536626e8932a99f19ac25354a997da52a45f554cb98be534461954c19d4617bc4a4949f8cca459aa4ecbcf230e2f0aa49c5d10d4d317610983ed28ea0bf462e831d29853176a498c5d04260fb4a4e549398ba084c1f694c098bb51d417e949f28ea0bf462e84550d8a102c19e833f29913176365868116bd2dde2b387a496bf459ca4c485382ba0bd2390c1251299184e2b385c50b1511a662e8455089210cc06980c30a56532ca628ba907da103421484250b32084c234948129263a8ca6c8c4d299e2db2234c1cd0482538c5af8be9179e2bcc429853b1fbe3fac7e18dc308d2184c32680410e420c1c18f4b5f8426538c0e6949316ee53445af94cf89da51ea5bbcc4516ee533c61854938272524aa71cc35230e305aa6fd4df14d553865358a3329bf534452654d9a23a3a8ca688c22a9ab122c8bcc567029b0a940a64e99a9b22fa262ec52b081600bc00e813d06620cfca6594c5266e2ea410983ed085210842c8949329ba3a648bc8c5d1cf3140c3594c5da9b6072c9318c5d1c8e39e45b794d508ce3a42a6ec6990b71524e1f294db0d5a1a6474c86ad0d32072ca4992631c69536e103825aa9632c943078b1ca92751a45208a5714be299c53588e30a7e04842e28e969d33524ca588ea3290244746118c3f128e14ec30a81251d3139e66228b7717d230c44aa8e78a9b3183c5f0495592aa04945f454d7860627ba62ecc5d1c7d2dc6304861516e1535691e8e8119112ef629d853f1779534e304861514c145e65338a6b14be2934508860f0a76119c8bc54cb8d2e1b2c22a840b067a0cfca6544cd894a13341d3855aa3b71a5c9864779a3b61de2a68c48b2739533e29d834f1f85529661a848b294953360928944a9971a5ca64c67f05d61b3aa63ca4d230e2902a62c29b2975530ea618af2a95b1224a5654c39d462bba73cc53b069e39e2a60cea3297f29248c38a3ca97b3a8449d54bb8842198aa5cc4550cbd52de75185ed1566181c55854b5a23a17b4a59c60717cd169e1c485a6954b0c0455254b19d46313462186070bd9)) (q (ReplayFast.packedGroup 6 0x513c462841b11922484a5788d889bb1a5c365441b88521374a2788c507da233c20d89af17162f640f580891235106e1f6841b15de25fc7a68ada883751d41f6841b122a486c30286cb0d2e52bc4d94915a76e0fb45eb896f17b9106e9db841b2436181436882fd11bf538418d441b970e26ac5eb80890d26106c20c845d2811233e26e944f118a4edc1f68a33145e28c46498925146d231621484dd0a5a4edc46288df136a2454467894d128a0d444e7c1eb254d26d61f6852d276e26d49db89cf29f252bc46349cf928625bc4a449b5936a53e4a7288c6936b250c2b68693054a1e9435288e3893e0afa46fc52d07da235c47194f911bd231621484dd293623124b3c6050cb523161f694e3276e51d416e83ed118a4edc4b394f9135b295452d896f8ada25b634b86cb0c0a17a24b3ca27143e249634b94830d9523164628925250a022420d8419231e0d0c1a5845d09ae0f8c50649259442324c50f48c592da324c4b744dd8a5a1374462892b11b224941f694ad1246259ca0a892092cf0fb449294ad124651d490d86050b7a07d48f088f4918b513c21484dd118a26bc5c5808914660fb45ec81eb1237093ca768418918b513c26e842907da51d44628967136a0fb4a5689ad123607ac90d86051712022420c89cf049d2e26a3a8b8929f62e3a48dd47517ba2f5c57793bf123526b6a3a83ed135626cc4d6921b0d32181432d94f30b71259e4b38a19145e3d36044921b0c0a3d32462c8c5136a1a0c9bc93ab0112106c20c845d281207ac90d824f0c0a2442a04c3430d4a1a8c26b83c107c62d0a9d5d4af170d4de6a5689ab135a486c30285bd12fe4ace0fa91e1854a47824dacb91136a2f7c04481eb243610641278605139f1174488c2870cc123164b38a19147228bc04485692436181430a8a31083610649d5834308ba281c33085bd04060f9226ec52d0852273c46284dd122a233c488944f128924460f583511222255c2c7866b0ace12944a684d71be124462c7866b29b2129226ed44f09b92336342916689bb10a429689cf118a0fb426e8911119947d615292b2922351d41f6891121be252c47d8949295a4efc4a1891b880a1a6419f85b9122718142f84911a8ea0fb448c891112364efc90d94ad080a1814489833f29b923361f688c7119a50248fa44dd8a5a13749bc54e5922252be0f5922889bb539486f84dd295d539648881eb29d252bc2519320a6f314b446394f9119923161f688e9118a238c9bc9415295a23829bcc3ed11c6235c46f90df86a23a8c20d82472851273ea27842921be4de4092947507da273ca7280892892106c20c8343069611745b383e31806135c8fe54e5a9d62e9a9e2c33d2789273e4cf89cf06a212a424489baa6f30fb4a2794e2a1bf4de4a7281250a3a437c17c54fba9ba196ca79c33f0e414de69bc944f92ba513aa56c56d0c2a17a29bcd4e528ea0fb4a79851d05ee0be417e86770cf64de4a5694f986a247d29bcca5d14b64d243478a5526f253728fad21b0c0a47d420b54f78d5a53d6100865ca9e75394a3a82dd07da147417b82f905fa19dc33d94f3295a4a169428ea2a9e72974341934914aa53cc35e54ad945252b490d94f38c0a16e2942c351243609ac20d94290112021c0eb928525dd53c638a81eea9df05740c354ed850e146aa75c99f29d307ac16054e783d650a2a72c429277e1014018895592aa08e2126c0890499538e4b88a5714460d44044841aa9c30a1c32e54cf850e094a9d9c5c7276510a621494cc8e4b1c94050431f85f20bcc0ae82fd030e0c7c040828704ad533614d8252a98703b405054b98c0a47d2a57c6a50cce1a0c353918d094a16244a554ad943e2884a34c6152435519619f8580885314ac214829b13ce2e52a27c405277f1124931c4550cb5465617e831a9feb4e542cc4c0184222f86645825a972b257420249e7889252e226ec4dd125d1c8622484048bdb020412d451b88ba198a214c2130a5614b41f685ed0a364edc21489e71d461c845f58c9317c12a6e931936e8e433a8c390949b12ad1c869db84ef1d463fd4649872093cf4edc21489e7295a2f624f3c9e7289e2f5a4f3d44f2936250a214c42913ce3a8c52fcc9314bd146e34b94730d960bac28d93be93cf295ca278a549267519425445ed842614aca3a83ed1266530c2f68ea317da53045e145ed97be2f645df944f0d1a2f5c2f785ed0aca1814a6e919517b924cea3482130a5614b41f689e71536135c6f88b951d46526c26c8932972b2e54a2784d918052e5626c8c009537084c54d8ea3172a24cca628914972b3a8c0929463172a52d45db4a9b9536300ca5a8c48953752bc1098a9b125e252ca60c53f27dd2a6e09294ce93cf51a4109852b0a5a0fb44f38ea3153613bc4ab8bb5182a04941a8848909512a6e7518a9b024a3fd45da946386a212aa54dd46312ad279ea34852d07da52b44f384ef153552b66238c03295a25124f3c213298204944f3927f15f9279e10994c1024a3fd44f394b78606313aa34c21307da52dca3454c988c2158aa5bd4b714d62904a63c4d9296952de7518a3d09b252daa62c489297b0d4425254b79d4628f452e94b58a7e1572a3ac33708a210124f3c9e7292a317a4f3cea3292e279a214ca5b1d4629a2174c2e9085251d2a25d44b0d9d52a62478670a94f0c0c5ea54a58606) (q (ReplayFast.packedGroup 6 0x12920f3c6db03ce48a2a9fc3430b3154f69aa8ea114520fbc535553ba8c226bc00d803106f21652a9cd3551d422eec1f78c5eaa6f122c8cd5535803600c41bc535589164d52a84c5750ae65422a99c68f0d79518633d8575135d281e5038a1509da28da503d46109ee281aa98d50505e551c6a3884fb09ca2f1aa8ad5152a1154be03d8029135d1a163418684aa5b11942338a048daf26bc36b82f8aa5714e42ad5529880e549e229845509b954962b686070bd5548e29c8a44aa43175c2e68a62aa3f54745298539148d547629f853b1475546e29c8a1aaa33290c5128a4f26f6299aa8bc3ef28bd54560668238a2db14ec30a83ef22d9544e17a82f700fa5412a88c4e5137d543e03d807d05ed543622d91bcaa1713945fe5315817603140e79314aa135414019816b135d541e7da85591f61541615a82b70065540e936851915ba0fbc57f55018a724682a7fc273047153f622d86cca9f703542a754f985e646dc33f54f386621012a76c3ef0bdd53ae15a85750cfd53a61f793a6a9cb14e4a71c48f23cd537e2328c1aa9b313e42b152b78ada185495b920ea88b14fca2254d584265362a5fc53f15f552ee1f794aca9730a8c15e54a38a8a5112a41c5bf0b76463622c839a8bdf14ec851939d02ba19ac33385ef0d7e084c8c654698a8a1aeaa2fc48f28bd502630485e90cca1af29dfc6050ca54eae29f855aa6f30924160536b866210228f0c68b0c1e4782953c53b0d7d4a8ea4385f08d6f11245ca42e985d21adc2979378a23b14ec88e5279828e364a938cb0f060630ea5c5c53b27dd2ab6a5789c8945f15ec33f49bb809a03ac04f49af85f20bd413e8238928b135c35246858d0a1a1c60843b5878e0f041da9134924319ec17946b78a520ba2234c5750b25106e39685bc85d3106c93c93ab0d6e11a45198bd905d252bc4d748cd850e0c0c18d4469883649e44dd93ab119a14cc35b841b17520fb49df840b067e11a4a6e860524364dc44904469a77e11a403f83ed2732181451794730c5a0c344a24a2fa4362f7c5778bd713cf0c0c9a449bb8d6e233420d8a2f17520fb49df840b067e26eca4194dc93771adc46693ab08360ba49df8a2f0d3e0fb451889e7171626ea4f3c3ed28d228e2466c6b7119a2ab44f38af70d6e0a949db8af10ada106c3448aed29522baa4f3caad0836279c17489e724e21154316840b006208e47c2944aa4e34efc4dd49e793ce101a904c91106352ab620d92791559302e18b82f2955b1adc20d8aad07da302c5e99009a30e2f1a605cc0b07da15a42f78213201214ec851920102ba463617e82f6a013461c5e44c0b97aa2d7e27d9068963b138c5e04aad8d6e2f7c5ee8683155a1a9252fc48f178d233635b8a37083623349db8a31192649e45174967a30e28aa466c6b70836528a35bc41b24f21adc20d846900fe2334a3991db06160c342038945a012035a466c6b712ce4edc4a28b27119a2c724a2c41b0d6e4edc4b393ab14be25145af8c5129aa30ca5afc41b0d6e259c9d582e9276e279c20589bb006218b411c944b05fa302c5af49e788aa279c4d586d098171a143438c0a928b311c9b585331289297e52b8a5f14d1429624589ad89122ff24b3c9ad12cd2e1e22a8406935b106c93c49678d6e4edc1f693ab12ce1a5c29986cb0c0a2e1c4d65009853e52ea4d6c6970d96181434f93b707da26b24b3c96708361adc9d582e925464edc1f689bb0c0a14cc5c3d21b293642924ddc40b006211a403f86d10d960c2c18686770472035c299920905f1259e20d89bb07da4634a41841b08160cc400e802f0d6e4eac234807f07da1b44185830d01ae14cc23b813d170e40244b3518da5464eaa4ddc3ed297d25663b287488d6f106c35b89bb07da25648c694d1127525664ac918d8a664de2610c351069e2cda551c6bb2972156a2c2c5850ce11ade35b841b26f210845d4865b0cc625bc22a864508161a6419f86ad040216fa35bc41b24f21ada464c6150d161aea386c34b09da213a35bd4e31376106c1f6870d11922a8c2458c5d281215a490d8ea30426144c75086b702ba4a9c3384aa387da31744e494af28112326a688c5d14a11c361f68c21231a1c3462794af13c11c36245864705ba2a8c90d8ea3119209ac08e85131d42111c0d481610e1a1d946498618954713bc55186a4a31b30ec61389cb09de07ac8c64c21a69e29c24e2c539181126ee20d927929c649c420d89c5024a3084a7483ed1375308661083ed230e300a4e2c3ed29bd26ee4e291871375538e20d82e926f153861a884a8a9b3057417b544f84720bcaa04d4d1184949c6a4d9270a757106c9bc527188364de493883ed243618149ccc4210cb54de69df8406a54f0a8c17c52a38842498a942c6770cf616e2938c41b07da49c493cc95d277e102a938ca4914ba122c93885129fd714ec7f552718a8a28f28ffc12506a224ca8f0c53f0d75106e295841aa14b4e644a14f4d89ae4ee25c5c60513592e2614f8662935b486c4d64b878da24cd432f4967a31e296c4b3921a9443296c2e48a62936b16642c98373214926ae17e91fe922b117448a496fa4e2198a4a6c65b24f2198a266c68d091214fc266492589b2263a48dc29f01ad245619082870cc5233e0ae818491930b0415f866f0cd212a42c486a2918b0a7c951442988e6196a20dc4290a5a) (ReplayFast.packedGroup 6 0x287e27c8a118aba14dc7c29472922b24541f7921b0c0a137429b8f4d0ab9259e4b38991135211841a68a0587de105a4d4d4af12f9264629889f292cf14c4564470d917222dc3864925932252bc5084915931a52bc502470d804614b4386891516ba4dcc5ce4915922a4dcc9b08a0c922b4d8450f470d8e1a24549b98bf9141524565fc8a1c8e1b122c48a83510e1a5284252470d86a21c341f790df124a213a48ac48b09e24d9c2528123069e281245bc915116e22e401193b909fe14b451689a9295e2f2a48ac8b71172008c9dc84d70a5a127448a919b12ce4f845fa496786a24fd248aca491476531450e48b79172008c48a93b909fe2f0c5c184d707de259c8c388b7295e2efa4b8c2a5091e4a2a48ad3b909ae24544b88a33109e0d449f08c02946725b452b4971a772245426b848b26c2213c1a89501147925b61a8884e922b135c24584a70246546c2ae48b985b24e1245bd481134d22ae9368aea90df26bc17c802d0062126c0f0485586a24eba36bc04d0275195627c84e5167d008e2968533004500962448afa8047008c32a95452772135c4b68531004a28cc36b8a4c804b1954aa28023004a25b4298886f10a9220e069847c90df4ee426b886f13ee24542b1486fa772135c36bd53f109d195615795410dad14f617e945a804b14c4011896d004a551429e8a2312e2299c4fe84650caa18149dc84dd09ae54f229ec53d10ab40245164849a67a03e406a82a08a7b1a5c29e8a1d12d6293c4fb84650caa181430384dd1496210e2b794468a7b546429e89f11dfa259229ec48b07de1194421853d230e25a2421d18713e914f632a91a10c0a14dc26e4025a34a0094298955717422f4c29e8c36907f04440fb453d88ca13c42b1411d8d361b32012c2af0a6204740128b9313650d1e07b81cf02c3034c2404025823a0094157853117263bf457b411d855e0b2408c9366804b0abc298802517262fba012c2af2aa254bcaab88b92a1213c445540238a66058434f811d0a62008ca9d885518ba22da011c53102c21a7c08e82af2aa254bca9d86d7004600940ae951528b60bf41a3884909de41a44494347868e210ca9b8860868f14ec90041618a6605841a3853117d630cca4294ca868f25b41a38a4d110654ea1a3c53112da0d1c437953b14d628cc2668a40868f14c44b69557144628cc5338465148213c4a95416182c20d1c08e888d2a750d1e298896d2aae28b45298347149e28ec266c4d915450d1e304951d2a8d058629984cd0a620d1c29e88c311822fcc0b095388a7b25b4298853d2aae28e229ec96d0916555c514951f23410d1e2988347023a14f442d953a8a7b0d1c08e853b091654ec8d0883e868f25b42989557068e14f433b867b0d56164426b93748a7b14f436b5557855e2e4aa9dc2af2a5e5544a848592979f114c2034b9385b20b125c2c0bf24d12cc62248406899b14cc266465585121952266c531179e13345c88b85166214ec27c855c899b2f3ca9d8ba3166a13b42668b92aa772f3c4b6953b14522e2c4f8553b979e14c4aab84ed055e54ec0ae935529022e6aaabcb3d0a765556278855c979f1034298896d179e0abcaa0953aaaa304bc1645541832a0b22a30c2af095604641644bcfa8c210345e7834714652f3e3868bcf142151865298a2d141613b42668a3a979f0fbc24585ef2a82285a579c01b005a04ea4b6c2bb12d92a8e346853f154525b6296954515e614c49dc84d7179e25b4aa894610246519aaa9c53705fa51caa30c32117a20a244d4496d92da51825c1d4e5170551869dc84d71786122c9af4bc3a9ca2f0a5e7cbcf2a8a2bcc298946102d225b4a3c81270a9e51cc17e831d2aa32bb4a53d3e115f551e628193b8a6e71184a6c519b970a2fe6152937292db51840ae853324da25b49b08b8292db0fbc8cd85170cd614dc4b64bcf8a6251e45e793e117f151e6298946102ba49b49b08bc295e714b45794bcd8c1217c2579d4150a662bcc298946102ba2f34a538c2f17aa2ffc2b6869328f1529e9368b9b2a6e2f225e6d551179a0a94a538b09287e2beaa53c3030be2498430a8bf6a69319dc3564bcd979a2bb4a539348aaa317bc9aa853b07de4fbc56d486f90de1582579c53128c205745798c3524da305a579caf326aa2c2ca608bf895e72f3c5c58af2a4d30be493482f4aa9f181caa6c2890ca55186a308592aa9709cc179554981861552aa3c68f0d755516296811caa4731849308c1891c7114c202411d823a238c5288531145a52ac51d48e38a6204744718a370a66289c2458a692a464682471c533023a14c4471934f201154f629b855aa6eb0d0c42750099432259e1f7896691c714c49a78a3291574dd4427453d82ba54f21a3ca1929da28e20b0c15d0dae166415a82b72729049e31584710cb504762988533234a04745e9812702c1079e471938882c314c408e8c3317a626b415284a527120d0c9d18c2c824f13645fe411da012122c08e948509b22e641f791a10ab2105c251936e823b4024245884f094e0474093954502c2268c1f79187137d05862458343054a060416e93892a8e466c1a391a100e614f40b08709274622ac0f35547a7462ec2aa2d0090916213c1a182a50b2a15942b786710d263142a65c84f18be2ed4a65853b252940262988beb171e0fbc80455438a6e1b3aaa0c4ed0696))))) (q (q (q (ReplayFast.packedGroup 6 0x55826f1c1c305e9373e6e790831be6091c8074dcf9b9e090c1248de29b9f373c12290029c2f40c470b8249218155be35c9030aadb164c2cc867b2aa20de28a4d1450d724522139c273047555ae13982790bf955a61398236910702fc4415567aa125596a8a865c868b01041a25563837648328f2cbfd23ca3052ab0c3310065557e720955d9d6a337e0a88cdeaa8310fc7a45427aa8225ca19ec33d0805312629d8c489e9b02fc7a6528da84e4a32aadc2850c8954f6a9e89e0aab30bfc562555786020c724d6ca5f135a2f4aa84c6632a121972a65d4cb1cd9538e18194e2aa8f0cbca8d5545a162407c1219090aa8327ac10c8a68aa7b317c10c8ac4aa77458ca029176aa730ec41e58d28aa6f18043118236aa5f164c33d85730aea0b24a8ec1290065546e15882b30065546634286a4aa2b030406186449397272c29c89c0aa17460489586b922f95426227847caa07113423e5501850607faa76c6670949538e1848a7ea9b34e7c16482b100652afe55f86151575535609882ca9127224c29c8874a853218426c8874a6eb50a49ba54cb9dde054469e465589e21952a5fc69d0cfd29de1848a76a97314ec58754a18212042c33f549d839e0682a4cc30129195216230948493c70c244f14a25944a11845095485869613b489f54478d8a19fa618c52d0a6608bc2b886010bfa11546188402a6eb4dd457b542989ea13ac575540397de137c60c537589be2c0a4d3c4f509d6269a9a7c6970d5d4d164d984df137d4aae2e385d114c14a363458c0ea517030405f8316a3e70cbc1cf51e78b9231528f2c3ef1731437e2a290dea33709dc18b40258916009286fc48f23c92fa61a88be88b4f181c2d3500993c22cbc9888c609e9b030c2ab4e5586064c425fac30d02d20bd25f4c34f16752cd61a88b34975b0c2c31686cc966b0d3c59a4b9d97a62e2e9f08bfc94bf122c52f4b158b8a181c58a4b398cf2124ca414b298af2500a570c15d0cde1452556c4e309e228aa450c5370ab917be0a38ea8804714c48d280228a230c5c14282810b79008e450813f00462ab46278bdd188e1444151868f0a5a309424585ef251a2e72288caad027e008c4508c4f17ba311c5708c250bde2e742f28511180d2b860b782f505fa525a556c13f114214b455689e113b227242b485ef0a2226fa556c52d027e2b845c58bad0a662ab45948b389717228409f852d17d227844e48b8b13112fa609f88a115c22fa462f8b27060652625f4c52d1caa50e40ae8bf51e9a0c0c5f44f4da6aa2c3a72ac52d05fa2fa2624c53f17f92fd661d8b290a662eea5f4c2af0592046418e9367161d2c2e1f790a295cb1a3c9534ae1827e22845f98ae517d615a45708bd30bde14445e34ae182de50e417e8b0a914322840118ae1269e465c5df48a195c204fc0118bdd004604fc5f48a5b13a6311c2968c250916228458c82a5271231049058efd1895228658c88a311420bf498882a518964e245c98c4097d3008c09f82af180e0b2408c927e975b52bc5344b938c4a4edc32e91c10cb52ab65568a50967352bc5134b159c66194c1218a229623097c72a4b0b863a2bda584c62508512c1e14f84790cc12b964d994af146d2b86296813f0a662b849a78ae509e252044b68b9895cb2ff4a8594c517412b86296813f234a2b7e5e394e517a5293627f8b6293b70d441a78b38930f11342a7498389fe4ee24bfd473143e153a4b3c2a5251523260f5945c91570fbc751486f856e26ba386c4d9298904fe011870d0a5a14cc09f886f11562e2c5d68c4926f63022455cc2717ea44745c9486f962a2c6c57094ed160d04fe299870d0a5a04fc43788ab11922e2c4b389db26f627024b3c967295e29aa4b3c3ef230e52bc52348c991562e2c52645118d1a498493688530a2122ae5f488ab119253b44c348c9a9da27f457f81eb24c249b417e815d29720bd2455c53b15ca2b742b4868d091e1afca81867110a70bf4429486f827e14cc386852d10de4e4c4e594af14a521be4fb8b1115be2c2c4c181eb16822324a148b0915da25fc8e48966827f14cc386886f027e22aa594c3ef21bd04fe1578b8b149a539460b89c107de437c09f8bc895e304c41634a4da9ca2e6a455c86f055e1c34296939317fe139416c82c7028e04640ac486f949a14cc296870d165214ec43794e315fd21be526870d0a5a14cc5948f4d07de25b4a5682af0a5a14c44558af102ba1a644374f4d95ba123c29d91e696532ba459483ef29392936296870d16222d0457d8a4d23e62bb2601c6670a292fa65748b0516224dec5944bcb88ca158a4b6c4f112d92e7629d92ab17392f0e17e9310973b14ec36093550bd60bf4a6a46af85b21aba5c9c4e50ab92e0e29d853f17f52d9e9ea820a968314eca5f4a67a68a26ba52bc1eb1c652936157813f826204fa519c46729b1288e2b485ea915722ac5764a1fa3de116ca3949a98542082a386c5330e19267e229854e88db11b45f449918062126a45bc1eb05791c3645b80230e1a26445d3937316cd264638688b70046264450f8ae1133e14b4583499f87de461c57e4991959e24969dc891589ae2842386c8b9116e1c34492891526e652bc4cf4915a6e6288a386c70d1172245450f8991135225fe1a6932103d614c44bf4915916e22e438689150a6214b45a049678a5a2b3248ac967122a) (ReplayFast.packedGroup 6 0x2a1aad9c2470826133aad7c0db00cd45be31d863f08b61b3a8a9c27f047d454622583a0980714ec60186baa0df0d342c544d185a619bc2684aa596022a9460d506da0de41b48a885a522dd41be8a9905f0b3a41ba8a9c5a30b3e454a792cf25030636e2790c1831e41569e0c18f30aa87228c3e681eb0fdd1f0e3d187c3048e36caa14c2850c81508e0168134a7f700ac1bd53f383c208da9abc4530a464c0a697c50f1a5d4d162868178a65707848d340078b46001a950c26d0ee54a1e194843d071939fe00c8e7ea42b070491c50df80ea01cc6d24f9784ce228274ac14717313a0e0a389be9cff00bc1bd4e279b0235c46e6c2cd1af135ae018802f05720cd2484c9090ba6253a643c0ef2655269ea838fb2934b012409d499da47207dc05f801900d9266e22883370709265e2cf93db0e461dbc2ed497d801a230600892189143321c73f487581c2459403344cf899e268c43a88ad133121d64cc84cf09d6268a438c4d7231d21ae21a846a899f2664438896510d62fe44cb40cf8d2e0b4c06784ce90d721d427f886a90eb21d4435d3b910d6269243ac98d10ea1aa4270897d29822694446c31d05fa228436748758d5a1acc3398699133a21d44cb84ff131a17244cd84b70b2121d64cc887127c22592438d1a513460b649c289a5133221ae29f93ef12f9219616c8861a6920b1242dc4530805211e4d39344905f15dc2dd48278e3e0822211c0e5087248521c0c4230701043610982471b99017602e9513021a00ca411c5a50b3e4392409c233044e008a048c329087a016403b81a50e0a49cc3aa922b0de60fc4935815f01211fc607292a08dbf0c9c02286de802702dc05980b100251fb6029928684f701f413d80d68fbf10f4194838a8fa708ec11b81e30bf51eb62fb93368f333e5c7c784cb1d4d17be2b885fc844b187c32e40cb8c3e17f200ac0cb002a4694438401581961f7c1128827002a13fc5fc8846802b4ee400a40cb802a032c9dc85ee819b412416690d08197005406680cb0ac214dc36782fd0f320c743e94799828e03342b085370d9e0bf434a82a505a51e1e02f805b0419032e06591970fd9033e17e9542819714140a387ad054a00542828147019a033c065935705fa568c36740bd8a52141200ac0bd232e0052341c5771ec1005600a80bd10ea1a0c4a240bd817a21d440995af063902f605e87ed0fe214fc2b040bd802a089405e85610a7e20bc27f93e110c102f600a84d7118202f442d41d182a23ada05ec68d0a52437c4464015802a033c065855500c201740e888230f0e208c00a80cf0196155405e805d00b621ac432955f039206043cc486b80ba016c7888d6b02a23a52411c4fb1046139441188710ac2219429484f1108d208e00a805d00b6508caaf47878a7e4fcc78881511c4d074600a8875019602f402e805b09ca073caaf4015819a005443a84e503a21aac46041d1915a21d200ac021002a04ec06780cb0aaa14a4432856103a221c490084fb2b4d07462948865019e032c2aa805d09ca4ff2066c86b0d2e1584432852d10d61a5c06680cb062e1584432882303a23a0c29494290f0e1394ad78e3690d7208c27d882309ca21c2411c8230ac221ac2f7c0cb017a01742f7486b9dda208c2b0887090473bb441180cd0196018402f95b310e21a5c34c831710d621d41818225105e4fec88890550b4644aa9fdc0cb017a008400a84ff0d5204ec9fd55b3819602f402e95b30bdf073c16d85eeab67032c05e805d039e051c75486a91d69208e40f85610d2e208c29f8812ab63465c40947998a5a1e62ad7c3031025488622281d5244156b61f685faab4f017c02e9075059a3c42936c5f70809323e0af926c85cb0a9c172485bab4e033c065855510e2323c42d8021002a04ec28281231d2956ae29681c891270eb48a14865912614fc29d8864ab530894417c8270a7e20ba3d6c531019602f402e8021002a1eb409a81c927c5569e460853f10e156960a88ce2ab4714a42a752f3a5e6019aad0c2ad05fe0b42acfca230426094a490cf61045e2482647cc8f09b2216a96ac26525a9550629b9540968f17dc5a3408f81ba023a732c0551cc94c9e0d39326a57f098495f48438d32210a910c5a5244217029bcd3790641477602891dd026d567634b86cb050a51caacdc04900d9566634384eb0d41565e1098254ab2b2e4c905525b81ee496a97ec70725f93f563158fd4ab27122cac8c121094d563e13c9330ab1b03040618640a10703440698640a01f403c2c9867b059204c42999082a01f14cc8075431a84a50c2a4ec07b00f202ec062949cab170bfc18d5589840e1de2ac3c6750cee045a1b9c3730b31561607380a2ab0715cc1b185908def037437b437986f21662ac0c3750b31403e298900f0b3155fe0628554a51b1a0c946557d8b6619faab3c44908f9403e8078f55282a559a807d57d06f3403c1bc557d852e006c025941503fe0b6c106556f9eaa008a81ad01f2ade40d2abdc61d0c5208faabcc0c1258555de028813aaab355645975575836a0682ab9c47d0cc155c6019816b2a250a5612c825b052a08faab6c2a3058d55862448a44a7f34fe4669514984860c6a860c61d0bf9420eab6900f8ae6164a806d19308353ffe03d807d05f137366e6900d048a3ffa801d14922093fee6e4907d1bb609247fd4df380fe)) (q (ReplayFast.packedGroup 6 0x9a439e839307220c941d28d4706fa14a4434473d80fe01f4689807918f21d0c91592ef19dd02162cd807900f6262c3a187070e7a021463382df02064f2239ec98b0e8e1cf42658443035601f403d8cb90206143c67383090a8d02162cd898b2482110c0d580590192031c037807b04d2021437f80dd01be32ec66382010b7a1964111482b8b3601fc03c806f00fa01ec6398d39197e343c4028ca3010a34fa402c0c92afd02160d28103065210f4265850f13164cfc3a187070e9a4f240b183f10436087404280871cc91ff612c82a08feb1fd400988c30b3657f4410830305b601fc69c8329087a01f4687807918e60aec9a88ca3028e0e4c3a187490dca48743a28cfd040233ac6e4803f03ae07ba3fac013118620841818d248027166cafe95c50026482c63787f5114622d445d85d311462084a87880900b201fc03c806f00fa01ec9a882ff18e634e465f8ca31a1e10f41948103043a0e343a186d9008200fc99047f5a8e64e14905807d00f60bdc062802702960aec2cd882b04021fd4588807f00f201ec3fe8c731a7232fc6518cfd19d60ca4081880184ce076401f88a08ffb01ec16f8cb7059a32523fac801100a174c3fa91c90ff31ff49f087f890570314013814b0b36016403f806f00f631ec63e882b1a36347465d8c9f04d2069c21e83290dfe490464cc147072520ae0628027017601e400b807b196a20ac8e481cf027606843cb8c80905720ac3278c98996b0e941d88c998192031405d81cf0906337263ec059017601fc037807d00f632e46898d0f1a1610f419481a704c61bfc920838d074a0ec48d98d1498df482c637938505b2031405d8027039e052c3f18147192d31be45188b50fde22ec2e9859b104201eca1c880900b201fc03c806f00fa4d4417f8c731a7232fc6518d0f087a0ca4081821d071a1d0c36c803f19d5004eae28013270a22d403f807d1a1a34ac63785e71a6531be009807f1a5601ec65e938511461b2431288bb0ba620b4b008d2f1121043603e807b2389004eafe810d18fa571434d859b018e031403c802700fa01ec6678013061e31bc16e820104aa052c64c86c929ba19e433d8a669933003c03d8ce703ae32d46798cd11931339e03e807b1972327468b8cd193164a749e44ccf98de080463dc0c500f2333c638933901ca492463d4ccf81ba037c68f924919a131be34d8d229623031405d807d039e333a009cc7d065210f402c80c500f2009c03e807b162232e463780130d9216f468c8ce7040200fc0a58d0b193a0994650401380fa31f4588807b197201e46378329087a166c02c80c5004e345c673803f0296327408184cb00263282588cc7d065210f4ae2869b0b362c44691c5bf0cf6348606380c500fa01ec63fc2f9061d2c4602c80c7018a01e4013807d00f60c3c100814b04aa2c4465d8c7119d2327c01f81031942051c0094b1180f22c44122824318d52c46062802702960b7405d8b11004605140e38c9698fb571406380c5017601fc03c807d18fa31fc100830f04aa008c0e38cda98ff01f403f8d1300f633142cd806f1a0616f413381d90d92405c6b04c7d80fe01e463c80c501be357c9248d5c821b5714afe88a3116a15a408686050c4a22ec2e985e92b8a22d408686c90c4a20b4b0088910b3601e421e8329071a1d0c3a486f3243a31fc3a283ef1a46143c63e8d07040233cc0478d209a4701e403d8cb718ce080465a808f197531fe03e807b2c0632e2086c07900fa16f410082550f9a043463f85e719eb31bc67382491a1531fe63f8d23049233d2086c07f00f201f463c810d1a25571634d85772b89580e9db88bb019202ec03f90b3116a580444896030a5e1204420846507de3572b01c0c5017601e4013801700f6580c29987b102be20247ff81cd055e503c09e8c80ac07217c451807f0056005c420837f06a20fbc6a35601819202ec01580170a5214ac240837f07c957fe16f8d36abfb031405d81cf19b157ee6ad859f1a0157e606480c7277237c432255f7806200bc15c4a2f8d3628baafac25104ee0be40dd80d6abe757c41159530abe300cc0bb95128e1701f403f870aabdf08bc9a195ed84b20aae07580a082370aac08d82beabd757ac51b48db8242236a955d2ab14aa172c52c55eb86a2289aaf4c29b25bd579e0ea95e584c24aba743c3e707d2039c216c42d1d0d023606f87df08220232af1c02b0709578634486a2abbf24a409188e697c718b432e4bdb97b6171c5f155dd88f2198a073c0ed01ce0fa2aedc68f06121af2aecc5770bf9575e30f94f98cb6561432e4b95aa4e2e5237ec2f10dfa53e2aeac5770c5e17f2ae9c2531356516aae8c2ff23160c6cae7c213299d1e962b487a4ab9b0fb46eb55cb8512401aae4d4a10065571e31785770d3616ea9c3c605270d571631785b89e77006c79d55c3809a029a421c84309b9563e22d958eab830b6c1044de3837a378a2d3c5cd0b4d329e0298ca685530aa415f4ca780aa016465355bf85f20b0c15b813aab0b13748e091ee808f011cac255bd86120ab417150c18c1217aa790c577218136d67908db48ad7092400880090e3a1bcc372808f03e215ac1a4858aab7718746eb55b980fa09fc92d55b7a196168c81f55b5981e137c5f2523fa47e1d1279fc07500e63cfa53ecb23061229f2a2ac44528a92a1e10c8a8307de) (q (ReplayFast.packedGroup 6 0x202445782ff2b6d024606380c500fa01ec17d82fd062e4e1418d8820810b003c042809104361d540868143018e00a40ff95c08e033c9c71d421d98ee168c636421b818e00a404881ff04150246a0a800e810f33d40438c6b048631c2043c245048e33a2042c00f0e1601fc03c806f00fa01ec3a880850f0622d4410950f26a220243a982ff197e343c6398d391a36328c10d8219043a037421e8329034a040c048870124460fbc913808702c51d863a982ff0b4633f2042c00f0ea2031c0148761282a07fc40e950f0fe61d4c2d1808519f91d860078761282a51cc29b93b909ae47bc38580c9018e18fc331845d0ab51d8600787510e16032406394150c8a0fc432e875e87e3031c007870b0192191401481ff07e257ea3afc0c70192191445488b1114e18241818d428ea701f403d8d112bfe330a1f8c5a307e1004e009820a8ea3050c3a84747840a16fa0a1c0bb002e01b491b83df0b31004ea0a81fe801f031c014800f0026050c0ff87470ea61d46410875105fe543c404475180f201f43a84753818e0314187810d2b811d1e00988a3028622bc2e288bb018e00a40ff80c5004e052c14d820710421d1cadb830f021a550c80a85a31fdd1d1e17f8809021a550c75f82cd1fdd050e06280270296004c03f807900fa01ec2cd87530e8e080c103873d263a0bec410880905fe462c8658edd1bee40fc8098329028620023a3c0130ea61d1c45d807900fa095403c807d0f9a543c404882105fe0a246e4907c8ea7031c062807900fa01ec3a993f706321cf40868205040609543e695431ff2401c1228dc68ea70314063807d00f61d4c101873d18fd1d4e3a988bb0ebe1cf4690475f80f201f410282550f9a1d5408695432b9620823aac0c7018a0c3a3a9c6250b7a080c32e474780fa01e4905882111860c0c3a382030ea309547fd87cc8e8f244c2de473d8cee50f2009c86500250e8e33b82c48027004c00b80bb00da032439e93850d5a1acc34c83a307c2253239ec0270e7a1d1c29889a48e8f031403c807b0df2068239ec07d040e01e412a82050026005c05d806d074a191c0628027038e04d439e879709fe481433a83a3097e57e41ee94568e7b005c0138135018a052c39e87a30f161e143ce81eb028e387a39ecdb31c6238ec2d187450bbe1dbc391470f802e009c09a80c5029620cc3c887d7028e4f8a009c0c5017601fc03c8027002e01f403d801327724e14036820705b213fc1f083df04aa1be44d2843103421e5c30d816526de1f5a30dc07900f6068403f8e4d1ce616243e18d8682cb01e498b81648a23090c6be437b9aee16246c1416580fe01e4218807d06f5004e06480c50aaa004c03e80790a221acc10382d904aa01fc33a807b0a4e0e8c03e80c7018a19dc9fb82fb0d3218ec03c802702ca1be429789a503421e5c30d8803285a207230dc61b114a171445f461b8c36227c3f594af0f91186e3078e468a23031c014869903fe1aa406380bb00f201f43fe820882cb18ec0b240138d5a1aac06480c7018a02ec03c8027002e01f403d820705b2081412a806d0026088c27f83e107be1be44d281a10f2e14449b787e88a2301fc03c843100fa41b4288931706f7393c72e8d892b6639d20b2c16506f6144641b85c510790dee03f837b117e22cc8b6888886f71714452889d29d221f20b2c8a9114e22c444094e91071021603e807b19ee0b7c65b400f801e57f406380c506f60fc42d181650a22229c04283172a1d021606380c506320212288c07f00fa17fa1fac3090d7d059645880c70192031403e807b0c8a059433d93f705f62074aab880287e3031c01481ff0192031403e807b19ee32dc1f8864502ca19ec9fb8cfd05f60b7c3f9830310190fc6063802903fe01fc681807d0a2234242ce85ff114d0dee063802903fe01fc03e86b506f60fc467b8d030a22342421e83290b3a09ac30d8899114e1dd497b92411152174c1c643f18d6a031403f802700fa168c44c83f102960fd40a38c9d195232c4133843d0652179c30d895925c90fd603f807d0ba622a479188a7028e4bc464e43f18b4621b21bdc37b0b46226443685a3018e00a40ff80c500fe009c03e814b07e2051c64e8ca9087a0ca491f838c87e30ec42e988a9028e32ac32c820a86f7009c06280c7005207fc1bd814b19350dee063802903fe01fc6818329087a01e4636807b196e01f467b86b500b20324062806f020606941bd8d070d9233f413482df0a9e14340b3870f244e1d5438083f501ba037c2f18cf90ef634121bdc07b196e069403f8d03065210f401580170996143c2a387610ebe49043a6838b07e20e941d5840d06f633fa0b2c07f00fa1802042d351018e00a40ff80c900fa178c322808502ca14442d188b10612200a288ccf70bce34220b2cd0f0bce350a042c0c7005207fc03f8d3919520b3468140138192031c05c400f801e004c0628510810748141bf400f8026166cafe805900fe01e4037802b002e01f403d87f526a220ac4028e69010a32546328c9d195a32a4287826908860ca439e8cab001e47441fa83f11962178c20684132bf232941ed837a801f09a428782df0ea61d443aa927d244e1c149e481650106003c10f473d80b2037c9214085a7064d444158085018a02ec83d40858d32166c03f802b002e01f403d8443099602146628d1305be) (ReplayFast.packedGroup 6 0x4c5c73a47c98f923a142098d888f9310542078d868f8f038c70487be8f8b00c40ef859306fd1f0e19292e48f83503462047bf881e21aa3dec26f0df51ee60ba94388f6f1a6430e882e8f6b0be40dd82f28c37248c09188e08aab059410a85550c361aaa3d4c123024223a23d1ceb927da3dea3c8c0f32b351e2e55082ff15f11e1655482ff16091e0eab586230cb9155622691c70aaa14ac44142158c361aac3408677042a196c31086050cc60a1c29b81650aaa378c35d8ad90ec3562c547461b82ca15342d5c5290a050b86078821b809601b210ac65b0cc61874730821b042a12dc32d861d1cc2198c281821a842b196c30e8e61042a0b8491e859122860eb46b4459187660e9c6a742e18cc6196c30e8e61042a081c17090f3074e4372170c3ab0762436a10dd5890d65085610d82150cb618844b7866305c2356474085ab0b22246a2d5c01700561c2c048837c8b23086c0db8fce85c3086c331820721c9086e33182e1043515861de915485c303c40368207009643641de90e0843705943bc82e11aa60ef46a284b704361532170c2150cb618844b78663001e4cc41e58fc8843714ac7aa8376842f359c1dc9156842b0594ad4856082cb3c8c30f95d709ba14dc2b04143824a24ca05ec56d26d1007e04482191f45003e8d280c50176003c00f8891017a56ac294885f09e2050c2948027002e05920e4c52910be13c406280bb004e005c0e7814302cb14b409b414380f201ec0d08e4102421ec200fc00f003e1ec409ec0c5017601e403d81cf034214c408c936710bd007e286800f0192031405d8079004e005c03d81810392050c45a801f1186154c29d8dc31e5e060c0af813d1c85050e00780c5017606040e4807900fa01ec0a18f1f02ca0434404821904b21f320b2c181004e005c03d87ef026a047c7144143818a02ec0c081c9028614340648027002e143c0af8809021a1fbc09a811f0a9e390a0a1c18100fe01e4013801700f63ca40af92c7027b20240868134803f003c3858f23114622ec2e288af0c5e1e72007c00f019200ac1c2800f019200ac1cd877b2392007c06280bb039e005c013813b00f201ec0d08797027a050c153878b1b660b8471441438ff21f4209fc7610fa904f606280bb039e01e403d8017004e04ec0d08797057e1f8c93f87dc803f007c286810d001e032406280bb00fe01e4013801700f637c41ea84ff1d16073c09d8431034214d200fc699018e031403c807d00f6007c0a1879d027a543c17c83170cf64e1410b85ba827b043406280bb00fe009c00b87b50f8204fc3e38529039a04f43c287bd024a36cc71e85e71c8d050e00f81430192031c03f807d00f642cca8782f90c820bf4364867d0a4e0c7440d41439be213fc31281430f9e1efca6387bc803f043400780c9018a02ec03f8079004e005c03d8241003e16ac6f883d509fe3a2c0e7813b086206843cb85910c36059441b87910fae07ac10d401f8482003c06380c5003e02ec015801700f61e7409f81cd2a26085418b83d527711d4e12382451c95085608680c9018e031400f807f00f200ac013801700f6544c18b93b9108613fc74581350f2e10c438781650c35074614d865c82870a6c9ae400f842a074408680c7018a00a40ff830f001e20243f9880305b24e1440683032b6d003e0e88215001e018c0a187831041050e10a80c7005207fc0e8810d26a2003c03180c5061e1e8c3c182ff0286168c3a98eea8f07031c01481ff0f051e8e06381d1042a00a40ff800f00c622bc3c1c2d9041908560e882150ef70b649c142158b360744086800f00f201f440482150b7a4a143bd87cd0eaa208417f879d116a08643c18dda8f3b01fc03e93d08f0700dc06d807f00fa423c72d908c8ef701e403e82c5042f080412a4215801e0744086807900fa09649a8880900a6031c05d807f00f201f403d87cd0eaa208417f877b11760a841448f4120fa42b46f690af1daa085c10a843d0652036c01b8ca08ef701f47908625116a3bdc461475f806e1784ad7876f0ddd074600781d10fde4c549b887b08ea7051c43941d183a24c540628027029602ec00b807b026a071c71481511d39074698a81d08ea30ee474041d1818a02ec0e380c9018e031405d87530f2e48cc294875f09fe024403f815103a23ac4757850f0ea11d7e03181572ab91d4e00b8027026a01fc03c807b0ea61c043af92c68ec3205c9f088108ebf031c03c80291aea036c01b8e5b0b36168c0ff8e308ea74dbc3c54751877220a210ecdaf1e36060c717421b823e38ba0a1c05300fe01e4037807d00f640e479c8dd520a63b148288ff103ae036c01b810307720ca4979409181920314ad140858b46356a007c00f282a0214007870b018e01e403e802903fe02440a1821b0eaa1d4410e87530ebe091c3db87610f711d7e67685a319c91d4e68885a319ed1d463aa807d1006207445387c504320bfc68743f18cf6164a10dc00f0176031c0a180850e16008c0868091005207fc0628079004e005c03d8135038e086ca0887a8843701e403e807b043a0fc42d18d1119da086c64443f180f201f403d8cf719ca320c10dc247281e1e120a1c00f010a024438580c9018e031403e807b0b260a6c33d86730c7e0be418786cd07e21d7c40e4091840e0a1c2c9867b0ce6024435680c7018a0c3c01481ff1042)))) (q (q (ReplayFast.packedGroup 6 0x3614194845b1b1a00844148d8904ce35ec1368d81016e03f416e82ef1ae64f2438492410dfe21aa059c26f1b2211546c384591b0a0ca422d8d8d04ce35ec1368d81016602c412e80fd005a18d411f82dd05de35dc6b981d527921c2436d803b113120a61378d91006a113c41448b38d8a17d433f48b18d9619cc2fd48af9102035a454c01d00d9229e0718898914b00346ba48378d3e0b6a01ac035106d228e01781f68e7309bc39c48a183c208fa41cc5770bee16ea01ac1a31aea00340d981b1036e06d4631930f1ae636346c0803500e636446bf82011b1e35f46bb80e104c600ec45083cb107122866c488a11b0a0ee422187ec914316d444fc3d522a1227607088999aea0034631429184ca0a42444ce8b1b0920e621c87ec806b00d441bcd79106e35c46ba81b50dd100d601a8d71106f06cc6ba4733888a10ec2208d851b12361c1ea872c806b1ccc01a883700e635cc0d88d74906f318c6c08271034635fc6ba8201036e35f46c78d771b1a0384325803b088e1ae49e387ed0eca0ee41e283cb0c3236146c18d890b361542415cd7d0f7f08046bf42918c960a42399c1b51ae91c4e07187ec8bb316d4288c45907090dee07a92b484d7116431f41a9840620ac6be400d801a00d61028d7e801b363c6bc85d9001a362c39381a91b0a0f6444491cf1af6007401a8d7706f6076428841a9801a362c3898d8d0e4e360c2ec8d791b1e003c077805b0b460eac1928443071a1d24920921d0eb61d146bd827f035235c40d992b524b611546c48d87106e35f4072864f0f7d06a66bc8d8f0b4600346c587271b060eac19287131b1a110c1c68749243a1d146bd85d9059a35fc6c08207036a06a46be400d9af2363c2ec800d1b12003c077805b04d61cc606882851b020b34398426b889e1ccc92d400d907217646bc8d8f001e03bc02d800d1b0a11644448d7b04d6035c399d2b5036a389a135c5d91af2363c13c8d7d01ca193c0ec82671b0635dc1bd8045048609ac39981f08a234f4c2cd87450e3a1b946bf81f1040e14422ecc5d910731c9c6c5804b1b1e03bc03691ab07a636240068d848bb3363c6bc8d911b0620e42ec8d8b078222622eccd911072363c6bc859f1aee0dec44c93db074a1c8c3b785d90d3e142241ccd8f0c9620e244ccd7706f6265a444c45901de016c03e93a904fe360495a85da835309fc03e80ef00b656e46c481a901ad1ba61668d80883f107c63180ef1ae9107e0eb85b51b0a363c2cd80d9018600ec1dc80671cb61b9c37486ed1b0e493c44086e50e6e35f412f824325d207c414785e306f6193c1988d89083e1012440c0f51ae921f63a091990e3e36142cd83910772363a439c1c325b521b602d80f101ad20a613082671afa4a5c6bd414b9c5610dc21a8439087636146c38d8d1b22052c4cd4713836e1be237fc3b11b1d06a613080e508b611546c68d871aea01dc21b8059105221b492086ff035a06a46b887131ae521b6194886b871a21a62d18d8e907b03bc7158c63105220ce01d80ab81c6019a006c00f01de016c434800d00220ca46c380ab1066115443585a31af20a0c06b81b7107921ae077882900b610dc1c884c5098235c46c681b325a248ccac78f911ae60a0c6be8d81034e35e407293de90d321a4055cd91015620e2434c0ef105210dc419838d0716168c26284c11af235c46c682830366116c9194833801e03bc02d8749243a20cc22d883d8ab2363241ccd7d106f081c6bf48338ab236340db80d704ba09fc1418d7b1af20764417c5a3255d20ae0558d8e90530ecc1d783a718c6362c3938d828e5f11542fb851d080d09ae121828e844309ac110872f0c2d1fc6056846a8f7b01d4a1d47759af64b3c6b9477181ca09bc1d994548477192c2cf82610ee201d4039800b1af635cc1c792af05de09f4120872304761cec2f186168ee3098402b92190e06484c0e981d90eca09046bd8617259a469c2f182eb135d1ce62cf85430f791cc691c8d708a87000c0059322829716d46bc81b70a8636040a585db859a35c22a1c4570a831b24965414b82964f0408785b0860f052c6b840ab8e624b542ce83b104ca1934072843700b215041c6874924821d8c3b285db0bbe02ac30c8f07060e1bfa2a0c64d04ca03942ce83b1086e0164006854107221d2492087630eca1bfc2ef8619060f0c1c2a192008a830034326826501ca167421b80590e721dd437f86190a821a3418386be8e730044006864d04ca0394398828f048216741d8843700b249343b692af0bbe35e46bb82431af612142f180ab0e761c142a084e30ab91cc62ce83b104ca193421b87350e621ce492087710eba4b941c880ab0c321fc419183290a7e178c2068d8711c6363216bcd7d1b1e16741d9864d01ca35dc01d806705ae1bb43b191970bbd117e21b84451b1236447c886c90fb211dc22f481d801e19243258d891afa09dc3bf465f81ae3f54986844d0cbd206e14f866301e6084240bc8171a960ecc89f4817874e0eb46b2481180d20faa406c2ad268d200e6da8e34900329f417f8abc8ffb2c6c17f8ab68ff30c0c1848a7a8feb0c0c53e47f392ea0c0c17f89788fd73acc2ac8eb68fd33e9c66981551d511f8ea7195588fbb05540ab8e1c8faf1f5c12382431b311f5e6ca82451d791f5657b88ff024a28023e8c5b508b20a0ca2683848f9f) (ReplayFast.packedGroup 6 0x51ba059c1a91af20a446c0823b1b0a21a40d48d7901fa35cc05987bd259e35ea148c25d1ae237340d4cd750352035406081671b1a03f46b98035235a05b42a741a981fa35cc08a8113005a107c14881a918c608ec6c287bf05ad107e4358d90835308ec0d48d848727116c2a0429182ce363401080271b12388c6ba426f8042009c01a80d9114e035c2268d8882cf059c6bc825d1ae206b411d8d85099602cc3df8d7d1afe2274102826f18c635dc01d80670dde248c3f6874b0b36505a137c2051b1e0ee463141679aea059c6be839304ba35c401a8291059a09ba1c9c25d072635c2148c0fd1ae605ac148439384ee1ba2148c1671afa03d401a81c6834b17dc8a94167913a09746b881ad0476361426580b310d23a7c4be839281fb08ec6c2825d1ae201540598073034a0a446bc85d91afa151c44e859b01fa363426584430e0a1d2c20f40fd8bb6360401385d90042151c148825d02ba561c11d8d8501fa10f46c3845f0b7d03f62258d910bb6360436480270bb235f42a18021006a22742dc80d704ba35c40d2807300aa02cc07e92730e0e0c6416e81670a1a3d322edc2911af209742ed45d9889636440108027006a09e42ec88af0b73112c6c8825d1ae20694039823b1b0a0154059843308aa116c22787051b0e36346c4874b0b71151e2258d9104ba35c40d280730476361402a80b31afa227430b87050e96151c22a845b089e361c6c68d890b730ca426586ff0715151e6be889d04ba35c40d280b300e6015430b87050ece49cc91582911af20b346c08543089636440ae802f00320084013803510e6363430c8d7b0b720a446bc81d90476361412e8d7109960694059802f006a1ad42a3850d0a1e361c20585e325d9186611d8d8504ba35c401a844b1b2235f42a182911af20b346c088731b1a132c013802101ae22740d280b300e6015430b87050ece49cc38380fd005e186435a85470a1a143c6c386dd8bee102a30cc0352a2a0c642fb82dd0e11185e12e8d71052235e41668d810a86112c6c8815d0476361401780190042009c01a8433088610f406b8d8d1b0e1b249e585f70b730c64a8293f68a87112c6c882910e6235e2225c2911af209746b881a50476361405985a5088a112c16688991b01112e11d8d85052235e42d2825d1ae203f40108027006a112c06c88a701ae3624166844d089236046c68d8725d63342225c23b1b0a11141488d790b4a09746b881a500e6015405987030e0a48743a585c100223262148c02d0522112c44e8d7d04eb09d40ff444b8522112c12e8d71034a01cc11d8d850166150c6c88d7f040a363c631859d0db9150e148802d2a01112e11d8d85005a1114a808d908523363c0ae823b1b0a09740108027006a0a44141844b086610dc47080d68897097411d815d05220a0c2ec859b04ba35c40d28073047636140598d7f040a1b746314291ab0e4a142dc8679022d08ee12e8d7100aa02cc39c859b0e6608ec6bc85b51b22363c2a18d7300e6069422587030e6e1d9430b8d810f7e35f432582910606186230bc25d1ae201543998739047635e42a18d73034a02cc039844b0e061d9493987071b1e16d46c881fd0b6e166c07e802f003200840138035103a1bec16e9505022212640b386190c2e23042f18ba90d6a155c45f444b8e7208ec6bc81fd0042009c01a80d9114e035c2258d888df70c6435a86cb0c32115c39d80d701b21c122a1c113022a044211dc25d1ae20514013825d1ae20b346c080b30e72166c3998899006a08ec6be877f1b12229c3de8d7b259e35cc039921903aa35da11dc8a518c61ccc39c859b016600bc44e823b08b20e6c1d285430df508ee44e873304ba35c41668d810476364244cc27704fa35f46bd889d0f791cce44c843304ba35c40108027005a00d498787331aea36449808d79059a3604142814b01ad256612e8d710042009c01a89588e7300bc39c838492b3470407c8d81251e3732491c0b30e3e35ec03a87ec8e7309746b8802f005a03542198457089611640ff8d8d1b1236446bc81ad114e0e7c1d288a50e72318a48dc3cb1b1d230622b84511b1a143c6c347398e72363a11dc23b1b1d20ae205852b080917660108027006a036445380d7089e362220fc8c10725097601a9238822316bc2db867e816700b412e80b3105636440ff841f1ae2043c0888828883f009c12e8021006a107c4158d91005a02cc0ff863101ae363c2cd85d91b0a02dc4528c630772051c1c88d750e961bbc41ec83d1aed23867158d748bb302cc2ec882b1b21176601785d8905720ac059441f8166107c6c8882b84ca20aa45fcd8d0e134f246c3441f8166097401681ff083e11646c284551b0e0ca422d8d8d089e362405980b701fa00bc00c8021004e166c6c783b1071a1d0c383870905ba54149e48829022a35ca384c41f0c7209740168035047e35ec13483191b01107e059825d0042009c016803501ae1c2411f8d7b04be35f445f841f1aed22fe14f863e8e13009c12e8021016600bc00c802d2a0a1c24435c1ff105316b4abe4709805e009c01080192a0a0b74059825d01fa00b401a8111093204546b8840b1ae6361c0ff859b0b6a361417a8cd125ce3632059c021004e35e413682611b0235f405993351ae909be1878d80816735e41368d8104ba00d4059831904de364422a8d8708b2)) (q (ReplayFast.packedGroup 6 0xa6c2cc8663085a096a673c1b5117d321664281551c413396142831499bf322c12a47a98f5224ac08f8a3891d723ac669c2ff06122402668c3a500cd333eaef8121023e28da662c2ff13d9330e17f906a997f3914ad28eb8997b32f47c9864b1fc532f632786491f3532ee1a7947c99732c5c559955718991ff638f81ff050617ba3fcc7f90ff90b9618082e4996f19dc33e88a0996b19ec33b867d03c2076c8a985ba8227044c0be4c3b989230ea5c9d50f23d916461d885908def2e4c90541a7834e1bda658c43d282520ce1e5883298cb03e463248dd80b62372059c0f9016532b601b95ae870311241c047ad88aa1eb213dc05f04f532ae35a928c81d306640744ca987c21e42434c18d10d106e603890de82ff06e40bf442d81da10b2652c059264d328602a8ca09947037496e4b93a7d22e4a64fc15319bd2d8e5a7853f16c532562fd860108b25142225c523089531f6294813894d70f5c3c8470384c220ba0d5c05503561c0a40bc0dd25b2022a3e1c3ab0f85107e0d786b926b10ede20f8817076e0ebc1d48d48883f107c53583c30776354a535d1350792351220fc41f226d29a6339867b0fd92906245884f252a144a4fec9fd18fa29a24feca41192a27f42ae853f124a29aa64ec2ff18fd326e0908e409933051c7864c9589ca29021fac53f07e932262a4930c8e570fac39583e899070c249304c7f855a47c263ed197148131eea7886f498ef1224ac84c738b92159c8374c7182424eea20fc41f22a931be140871f05e5085610a894c98db0a9c9b64c6b98d6315430a8c5a98d718243078c5098cf3164630860718bd319622791008ad7075402b8249007e01c438e856b0de61b9436c92c1023607ba631c089049d30e63178dd6986b15dc2bd823e907b0b6441e4c1789ea2f225f1c6010bf625f613f864292f312ec4be47d792f21f5c6cb4bb7abee0ce25d4c14705a92e8e0a3881c971b08d40f24281850207fa0ecc1d91f2d2dce2b3937c8caf119432b4b1d8c0a19349c686d296230c049304af989c62d6a55bc6eb0c0129f61ef837694f7174c2e88b8093b7276c5a4834d171929361e285890ebd28d608f812311e928c61b3859880c30184aa34a2d9a9210446a3498b9b3a3bd24bec05109ce0df24bcc0810fae3aec1248ed092eb0ce41cd4959803600b409b49278502478a491c02d006254d44da837c923704bc0948b2891cb0144850461b8c36048408f8a3091c353b435248dd81de4ea2460c69b0d9d22fe70886ce915f09a41368f68914f3d6c6d882471ed1229617f830915b1227622484028e2709b43894899817603140e6488984325492440d2b12ab60bca43ec10702f121ce6e284131f8921c602694c290d73f4c2098dbe90d3041c0d8817881d303a43e3c04d01411efe43887bf183a14bc3df8b9b09fe1f1c5ad483da6920b1a3dfc52f0a521efca728ba28f7f14a43df88710f8e4dec5268c3a903b047c0ac47ed86720e7a3e3c4d729911efe438852f0a52135c5db8c3518be13fc5bd8c1708c254aa3dec1cb1f4d109e300825908aa109a2e7cbb127e22eea055c0ab28421ef42ea85cf187d1ef6a108c4b0b0650848f3477f8386482a3bac22f04b11dc623286508ecf04bc01047658c3e1b3239dc29717c51ce62348ff48e6f187434147338c46429a398d51b05911c2630e84288e0b0a6410546ff805e007409a46fb8df6048409188e48df7249c08f8a348dd31ba448f811f14591ba6090812311b918664ee84651345176627d85d88c2f13d458e4145828a37d46e882431bcd176e4ad811f14d9176627284f1178d16e67728e6702a234b22a3c54722ee192c85f45478c92193486345438a72306a2a0c53f17ed145e5c18c3888bf06c492a444b837a267a20fc817077e35521fdc07104be0914909439387de145a183c2b302520b2216bc6070b9a1942148c4eb20d109be117860084bb0fec300423b82660b22110cc490d7506a6142933282db04e49fc414b80924c220a2c145210a091c80841458492091480240b7837655d2059c2790cb20a82055d329265a2dcc5be40358c76190c22a8600801b35d4006816d01ea35f41318d8104be35ec1328d9104c235e405b825d1ae2229463180351b0a02ac373887d09960e4c6c640ab82da03d46be8035107a361201ac00d04be35ec1328d9104c246646bc400d82da00340a58d7480430abc164400d8042003437340219aee2294631803b04ba05b4061930f1aea38ac01a80b31112360a006c021114a318c0b680d900a602ac0068772815701d40398774804305b401088811af900864528c63004209746b88d8103562294631805302da03640a287730dce35d40558e2a828b0a1c452820b02da35d471588a518c601d46bd800304ba35c406c871f0b3605546c7864f0796019c3768763231e177a055c8a518c605b406c891b00cd00d601e83bf015500360068035028a0c1a0b6c035039e35d20b3c5e7044103f601e83bf0f8d02ce1d980aa804300ec6bb400d805e08ec6c280fd1ae6044c08a800d08661114221843d1b2236346c38523081617cc33f86c327cd00360b38d8d001a229c44e826f1b1235f406a8958801b08ec6c2825d1ae206a46bc81671b1a03f46b98021004e02cc0d58d751b0200341c98c631b2205b47118d890ee235f49e7933082db030406a91bd02da) (q (ReplayFast.packedGroup 6 0x3cbc3438d89115a20945088d11063d284645681cb28fe24547f346878d0e29cc6c48a1113de33b48eb4a11904a4d3c3438903959e2b5c56a959915951a1e41293b91ed222b46c484ef12062ccc2e894930d46199c3408687150a0c8418e852905fa2d3c58e93bd0ab21942481d197120522b65b48b6b09f622b2460c2fd1181245627d890c915b241c7ad482589de135c4128acb0aba14e42948acc904b245441288ad1422135c793831fa926158c190864d063e4dc450a482589ae2092456c9151159241e2b1864f064122b65b584d7115920966c48825120d3c9e8c78b7c942313bc2978d8909ae13bc7938529142223cc5398acb191e2b327eac1c31f2f53ec1874f2789ae463c7934f9185260a6406b4f6995ae3d4418e4f5b8d4e2daa7a8ca8d05fe2b5a658c69b0c5e1b4a63cc50f196128b6516942b081e105463c4f4d8d9e5434366455f8a72157a7a0c53927013ce65b584eb16a13cbe5998b7c95132a245678c9d16a13c9e5be8bcb16753c6e0fd93dc9e2b083478a820885c3083417082089e2b03c40364d898a6213ba5aed5f712e92cd659a8b5c968725641644b33a32e2d5a412c90d2926242a277cd8909ae4ee45998b43104a13ba6c4cb33159228446c44f0d81d60292783c0891b813626599918f16952ccea3c8b32802b00546c44497802a125a635c01518d5325600a8c94918b00544624ab7802a2ada782c01529b11cc600a8730924700544914b29802a2ca248dc01512351cce00a87329deb005491641a9802a06a232fc0150cbd3bc600a95f49dd70054af94ee7802a57c276ac0151fb53b4600a95849d9f0054a7c4ec5802a54c275fc01524b53af600a8fd49d770054ac74739802a1ce2758c0152ae13abe00a952e9be700546f94e9f802a546a236c01508d93a7600a95049d030054a8949b5802a26d2734c0152729399600a92f89c9b005498f4e4b802a4cd2721c0151fad38f600a91c09c63005495d4e21802a470a06bc01501ad00ce00a8032892b005424a4e1f8c3e08bc70f444b8c3e3d84117867b0ce64bdc17c844b0d952ccea388e21166614aca388e3d28e2463a710d18f16b1387e6e686ca89df13bc56489251c4113bea3c84ee863f0abc77e8993063e08bc1098a2316f121563758f6089df51c4277852b1c3e21547188e3da9022d82718d4ab10a9387ea388b5129022d7242ace1f16b113be27788549c3f524c5ab4de796fa2cec6f38e3084fb09f43b24b3390aa51c459984a50cce1a9471e4b339bce0d448cb8b3291c308642f544ef9c3e2df44ed84ef11c1387e70f8e3d96761c345ac4e3b96d6465c5a84e3188ca44fa717c0152b2a1d549054e2b8cee19ec1588765234e032a714c23f22a609f43664e278a6e4edc9d98ad09c47187c9cc8e089c432d245a18b4b0ba21a8c3438b3e90ab2dac42a88ad915a2d4256acad50ba22b5a70fd4712925384668685bd08ae25d23e9c2ad27110cf613e87d3067a4caa6e6d2f71b9a032a412c8251696324c37b8b449c13005430f865b044a3c8c45885fb238219cc3b2485589ea2daa20bc3ef06a2215490d8649082d264601689909bef57148d78c38867b19d419e845325fd37d634d942e9bdb0d443094deba29644f42878f509bcf2d2c5f48b6a8dd700543754dd58c5e1a0a6e8c72d1bad37362be885a9a2313946884dc78c5e4ed210fc52f0271022e01f824703ae022c933821e98eb0054097951c945b28b463a45a78ada169a6dac5310a0936ce286840295830b64282405f8146068202dc1471d69005602d801500be2b041054db1a266416c2d191169b530bfc8a4918a9af335e47784787813a096a2c2c585094903360668ee6802b1e1cad88014903f0dac97d4015903e0b6400a4d9f89963c52449cd791ddd16462c88d69112645626cecc6722652a4e2fd860104fe4fca545c27d196d1646a0f85911ab12a0e5498a8308ca2a2a549c46108ce2a4a6ccd215247651ca269d55309a5365635586730b2934be3038d2f0ca1364633990ea9b1f44cc88f85e721291df6208877c9b1b36fc0c18e3e9b17192432790c49b1301eca454d879b0e37ec0728dea9b0f037406f90aa9b0b0f4c8f94d839b0601b218cc6cb0631360e061839a8ac30eac2b04d81a28e457c1d391729aff03947c7451f80e201dc6d444538a3e114c19e487390e63f626bec351083935ee26284c3217135e66bc84cb098644426bcd113098a44a26bbc397250935d62478aec8fd71fac75a44978cfe126424b8032931736744c58d9f082a3c122abc6cd0aad35ce13784551ec135c68c894029ac312ec09c4d5f8afe08b42fe406780ce32b401c800c9ab708bc12b4d5588aa49b269cc1d5105d000613080e1000221d2669c0e122ca3802478c0bf01a6120a475c8eb19a623c2699c53b0a722d6a697c40f0bd134ae0d68eb89a47015402b8ece9a43016c02495c88ea71d4c0064d1fa2ea192c85e4d1d98b231842e28c4e9a3313c45f94c6b8d9a563c3674c6798d6319a68bc07500e2377a689c0db1b7532c665892990fbd17be11785ee9a2313ec27c8b589a1f13042618eea9a1b19dc33d85ba9a170a9c43c4d07845a0792681c4e119ff123c29c91fa99fb1a2c9534cf988ce0b5a67bc34f0949023e04792310e3533d61818a8e99e7569c6e24cef802e4fea676c11f11e533ae0af925c99d3) (ReplayFast.packedGroup 6 0x34042ce8d08a57f119c5dc948517dd4aee32d928f0bf54a7682183b3208d00d601a85fc89df48ec277427f84fe08da8a3c5fd0bfe01fc3754d4ba28e44fc1e58d4aa5330144829529780a20df294ac42b26354a3e2109566810b167c042472188421c82869d0d31dd20b34825528d805e007409b5273a1760b2a936c2af004226bc0288ba29a67028406088a096c734cc5b14b71807200dc0064751a8322dc22c8c7510b21499e2e685d3139a310c77b8ab0a4bb5094a194d31983230dc2a28c60984f309c698525b86e211ea8c0c1d50ad6579268fcd1f2302430c3269172a4ab1de4872c52f08f534c669890f307664392921c67b068148fe730932f09b948f60a38c06a467051c5e352318b924ec25bfcb59121a4e2c5a54b7196e22dfa5c1c2191365150e2308bb88a2f2e0c2a1851681ef03dc24051e998ee2faa8e2c2790c7d43f6873904f0b4643f25bdd1e9238a0b2a5b7cb6f16f5308e4a3815f184548b618f8a16a4574eb43504e11a76e1894708429d8d0a1a8a14ac29d01420a52911c2830d9919ae184948c895319ac25452198cee454c54586cc829b123c0a64d759daa164a012c0251ae9484e17c87b510f93c9e14d8f26a403084cade51fb86c63a7a8f8c1f727f10a76060829d196e094a8f6d1ed16cd42b69ad90ac83670c7c5a6405fa4724b4408280bf0366017a8f6cce9060f4d6c1838738a00b50d480251eb86e21662782d35b2b0611a42cc83751e09479e34f8a7a924700a44914b6d863e2db228fc0730a3d2a2e1758a8aa3a3066c25c81388dfb0bbc37e4427884e17f2389c03b0e25014e02992f287f703741fd4ef180f23bc2268c69509a1473e0ea92be800f0ee400349238036248a3e2c01b0f893b9ea878ee68dbf01dc36f405daa1e0172775d50f1dd53b16a878ec48b4f1a442d351c580a242ea8e1c05107cd138e27a84e2a383025ca355199868219d42df519783f60792605c7b51815464612d8259052608fa8bac3351fc701441bf4a918d363f8a53bc34f069a2a423c5c78b060629da8b7cb2903c93f8e5948fe2a2db0144165516599da0b2a472c2af11ca00828abc14709a1362e186830b1c9935d66ba8aea99cf339c36747478e8e0f9268fcd8b1a3d452e8099100a23f07ec88f51498c125112853c2a5214d315e62685c718ad3036a558c0ca27b2c5c2e38b1e981b30142e38c0ca26b0e5c1f3511f8456079278dcf1b09290c66226844f06313c6e1158f1a9dbb3b740aa8d24a203113c32050df86d6166243ac26110e9437634e94a088830c440e581c482cf11040b350d98b8e1262409d43928b605a440980d6a19719e433d8673022e431e0e081bf0d9d431604c88ec90030fa41f5839706fd1fd614d94cd0e3e41ea24cc7f5100105c615b830d02e20bea0b9c4990a9605cc29350bf8bb21a92757c00f1d5d42f6aa88eae8a8314ec2a050b98cf60ac4159901495d3122c8d0486f82ee21ba1b6c36d06ba3a7a540cb0518fe2a0254bcae905fe2a5a857c2c5059604bc74f4447872e31d220fc447083d2d068fb852916813dfe10c8f7e96870ac45a14ffba86a3fea856ceaf0b2619ecaa84b67a99a0a6c38f8b6704b5428604490a0a14f122c9c44d458e7607fa3a8c751247a35141de8d52984f54e469683b921c127164e28c26a1430484006509f9dee2aca847cb290b75421606182a0a0f72f84105506b8a22427c365506984f2083a82dc6350805414ea508136a07315bc9f2832f2905185e30b85cb2321405e14f95dca02b39a42ca5013818203542404f0599da3c1254cc5110cb5138e2718a9899cb06ec6725011885a19824dac00f06c316641b089b488ef11dc23780d6a00f47aca505005a722011c05280a707ca2c1c00e85109ff74e4402383ea9ff3113432d4ff5918a082a7f8c29b26852696abb89a507d53f8e24a867e9fb702fcaa44fd78a521532248c4910cfd3da61b683eb009212fa7adc47108f2035a797d3c307c93c9e11582529c7738f432d4ced826633b260bc4eb182d389e1cc85bc9b9b0e6406b4d8982424eb20bec10702f91616244858499eb465c5214ced825a00ca544ca8906351c160358704919f233c17a4ba3820e04da5b5c46527412b961848ae495f32be418f8b81151a1a3c1fa8b5896bf14a45a54af996be1a2418f8af90d492c76a57899494f72c7453d8b6b0ba20a445ab4b6b963a29ec1488b50963b0c4c53d95e09513192c35e4a7b863e2db453d8b7e94e718c431980d6914b193c8904825904a229453948f38c624f342288dd6904b0bfc67a44efa5a250e218fcb1d151213bc18f88b902ca008c492882511e50cf630f833d0ec92a2658e84ef151222e449289ef295e25ea5a7d3b71faa482a32fc6970e76197c3314b1d863e2c742774b33a76e024437b4b1d85364ee43318ad589ae284622e8562922b153c45f48538c3e4b2432d85291bc6261a3f5c3ef091e057c28c465f88ee197a277c4ef0302072c508891515ae1fac50a811f063a061442982be8fd734442848b59063a15742b182fd0a6e1174a1c92d1028e1faa508cf69122b38ec18f891509f6389c2ae4915863e38ec18e82fd232e324c9058b5289df13bc298890d122a463a481d4af131d0cf619e8dcc915b13945d14687a2de1b3218fcd89063e23cc3438825a6e227ba343c825269e240c18fc8252772)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3040618642819b11ec7878b6480bf017c16282b1019a0a6ca66957b104d03363de8b690a62017c16285d9059619ec2c98d23019a08441a0c19f04b50846873929f0a5a30ba066c3e913be084202fcedd0f7a2da46ce831107f62d141a083dd008e01a429884cf0406017c06643419dba011c3de8b691b3a0fec5a283e301660d02868c57d25d542a62bc9198868314c416282090cfa19ec8c983410bb246948578dcf0f993b763de8b691b3a0c445a283e722da46943f1805f1db92d162989471201e2d141bb8caf25b20ea26cecb6907f6348c6ce804700d62f8c1ee901b099f1ef429885d9099e08248c98dcea03709e415044cf86221fcc88d91212256380c20884ce97c72f8c1f14d9d87d202cc1084d238f7a2da4298947108f62d141d4877906ee0fcc7aa958c97c7113c6c0413d827a22425b4cdb50f790fee1fd87bd00fe42bc01881a5299a0b2c3d6819f04b10fee1fd82c48f0b1e2c8fe83bb87761e125b2c3e307522be253cc7e30d790fee3de807f215e00c45b283310a62007422a83110cee29e402f8b690d5e42e42ec8be324a202cc6c0864708f214b42a684070c461ccc30e81ff03460fec86c90d087f745f4691915f1c32430c854844307f53606240806b07cd2f8e3de807f215e0cc41f14b698f7a01fc8578a79066214c422a8655168a0ea423e80f3195d2d962fb823c968b0c449784a798cee1ef4298931e87770c241818a78876b2fc4a598bec842f085c1e594051aad0ebe2558be317a614ec5f943a987760ed41d49143075e44e259acb6516d22db49f88ace87770eec6c045618afa129c255934d090e0d042008b348777158489f83b1226d0ea61dd83a922b12b265a28b4903664fc45644be395ee4fbc5f94adb9a8244941d99114872b0cdc1ca8be28f970cdc9424711abda094a36ac0ab1b39161e28094710a9a30ec89444f38ff21e2c279834f09550d2e931834b17b9123680f91050b1244aa0f7d1a52a7a01c43f1831105760b1480d82a30b0e00fc12381d715b61f2c0f7868f0e2219c424686d4a6572ad46258b19189e52646204bdb97b62fba279c7e309e61e2a13ac21104ea083253bca7710494ca62a68589138a441a993d1a518ce31642f88b20a6472fac5da94c51829424e61d854d212647dca9e53218c0209fc2fd434b86960d3c5d55263869a0d3c5c7522b9dee311a56dcadb136547a623392cca1f34ecc24c50f7a622500a86bd0d718ee1a3c93d8c1523d2255a63bcc1917de31dc4ad50d7983a2fcc63b895e982f4dd41818c169a3b469431d90d698af315c68e4edd9dba434254ec5d115391c86293872124c620aa608c4e5182130be87c89c521ed2bd64628662954b1f8c3c584f511d61f8c86c878b024248aa066c5d901991ef661787bd05960b149909272953b2a9463b8a9d193a2bd2220c10502fa15342204c2da91a30b2990c069039604143f48677263f1ab428250d98ff243643f152f38afa41d4a5f4449868211242008481017e4b6a600c29b180130be8e687bd058a19ec97990eb0cee1abc188931f0a52153418891a50fc630ec86a910720421624617531f86da003c86a95e10fc54c761d39108a62f0ec41d59102a61f051c60c53099772268c5dd8e5515cd4bb65cd830315b94b5684c8cae95b72fac9a38a9e94ef1fe424c92ed0ace162c639834f14ee0bfc56d50d798ce435a7d3d2d512311ef67d393090d6651c43de53099f4e140a96cc0f307e54b5654a920317413e9e0e582cb058a04cc15892f325b20fcc06092d50d623e9a97fc0c103fd421606a9084a5f30fcc9ea80f104b54bce25c82caa5e3209486852ed893217243fc500d9e4256ec30e900ca5d754dc2fd52e7817e4b9629492daa5bb034405f82a0a5b705e49345275a5a249d417a52d9820a1fa296ac1ff1e293e9e6888fa69c6738cca2e8c50a59f42942534b31872e0f945988340a4bb12e41f352218c6a0ff42fd511d8d1e49eca4a509f989e18246234c5798ae172c2e88c42938b271428b507594e616f2638cbbb17e631c44af43f987f2180277cd11d0d7d35266a48bb49ce70f8c7858d1e9bcf31244f04d6598aa30dc67e8c6099d72ee46258c5516e62fba624c95f27762eea616cc2d269a2f92617cceb189d10ae215837e938b15042e2911d138915062a08c2f0a72304261dcc49187614e460e4d63a2ba41d491090309a9f2fbca628c4a9a932fac6288ded188d31364cd833107fa12041f14c4592b630645618c8f186d277e227933c938f30648c38c369363277c4d894d1138d2f6629c8b9a87e701b402482ca80cb0fcc03246e38dc61de24e8cc4513a12e9e5ec834b174d3116626909f188933ae4a48c2519d62ad2030ccef00c10f362878d628787502c7f043c18786352c1e683c1078e3522657d431284a510492e47cf9df232ba3e4c47b06ee35921e4c7c90f9e39ca1e1cd4b07920f0c1dd8d688793353c1e491429adb14c42814c9988f62d649668c989acb352c8f3847b1bcd352e6a58d65077a0efc6b64d659aca0f148b952cd96fa119459d4f0f8a6214cc1bb4c05828e1f5a148cc4d0522301277ccf0f077e3be2249c67d092633b416452c98e5a4cbc876529da53a33ea5b7c9c912ee26fc64788d28ea31d445b750e784061cf2684d04902aa3b0a680cd010b3e168c8734d01a08616748274085810a) (ReplayFast.packedGroup 6 0x14bc02580608d431f240e58af9062201243c8806d0a1234447ed86a10fc6269a350c3110bae1a24350912a8f930abc010804900da02fc9348195020e02fc0bc852917450cbe3e48531065d175e2eb85d519710cbe02c82d90a1201640e582d911761f24297883d1e7633bc73f8af91a22495419781f719da557a45dc05905b214243e4805905b214bc41e8f3b11860cbc27792551175230e0868ced004122ee68891e7193120f623d83c110791f2602c82d928e2142c3e488bb0a6613cea38850b15f20c440e584f31f6522ee02c82d928e2142c3e4853300424a3432a883d195e42646a5486190fa49a241ed1e7104f2b5c40dd39317010d2e95f834b227d1f2e99791510cb51ef62d181d88f0b408c84a46d588d2206c03682748d63012c8d58b8900d91abe1ef82748d431a943f145878c76469418885868cab4a3494b464186ea47ea066d1a5018e032406644f391d61e2c09084f286130c241818a748c231a842f3ca9515ce168664e8b988b17142ca38912a8b0f1f8c36a440f89f24b321fdc989180a2c0a1f9c2751e2a4bfc1f943b597de47f460c43a3ab1a406a1cac7e30f1652ac1dd435b982e1f8a19fd18f0fc5033632080cc80b3473402c43378afa17ea163c0d528a507be57b85f117e5017e944828528a501663de805f00b242bc062800f03de196c9248faa83df017c02c87bd215e4d6c03e8017004e451c8d28865019b01f418888b50f9a202446188bb0fc64a9202cc05f00b2033419b81ef053653340ed820883df0334163886103dd0b1e1af859883df0c4402f80cd00b20cdc018823d058e0e548d28b07168a07bc1a18331065e0d6c9a583a3067e0ed42b3858b0b1e1674886908d1bfe179c12389d887470c448999097222e54f42c385a10d7907be3de805f00b2033419b91a50a620b1c018823d072a2c1c191801d0a660c445a280a307f60cfc1d183b50ace103c1a8858b211607bc6fe440f95ce268ca008bb487f7442c84b940d241e54f2163c7bd234a14c43f186b30d5a135c33b83fb058d0cde00e802f0062451c19b82c5053608a46bb81ff04110cdeab4865c819b016402f8337019a0b14a668cb516cd03363de8059081e403c02f83371e1e03322c3c3b51575133e89991170772350a207c6ad1cf219dc57840cd806208f48d283110a62166473c8af90fc62d14a388501220a033484843378afa0cdc2fd82c50f962d9a1dac9d518a23bdc62c43a397d62f9430a8bf2819b0d3c066433f957e2b1219dd3af18a10cde00e802f00624f64868914707fa08dcab480c12ae506b69e792ca819b2fac5c18a9e80b3209c018805f06221ef402c8337065e0cec2ca80cd035a17ec19f8d1d07460f6413a433f8f7a14c43c583bb09be12641dd86910a621e2c24487f90f0a21e408c956c835b033402c833b065e16543de8531066e00c402f81ad14ee133c188823d076a14b419f43b5876a103c4e885cd24ce30f2207c47b0ba617245d789db08c2440a1dad1092266363c5d38c211d320ed20d6c05906761ef419b805f0bf5033602c833b065e16543de853106220e5c23d91a5035a2be4a388501019906b61cb8586819b1f8c95f912080b3103c3de805f00b2033430881ad0caa0e8e1d186ae8cab00bc018840f0056033473487bd0c2214c453e8274835b00c429891a506221f8c633827507be06b2308c40f00be0e522b0c59f0b3a4142207c3110f7a01648d2805f081e14c443287e318ce1582207d2850589033606682c50cfa490a19fc31108f61d4419f91272216425c5648b351842103c543898c8ac3142ca38912c819b219406644cfa5f209d219fc82506221d445648b352436442c1a88b36819b1ef41988531067e0fb402c91a500be0c443f180cd0b2a0e54633910b22661f0462b9025295a162462343959aee0b120d6c5d92259016602f857d0bf615f402f839529ba133c2b0806b189a1ef402f857d072a53742678561080215341d2833125f614c400e802f0622060426b81f707c206b41658119228e1c7c10482510c2201644e291232262408482b86492652265a308c78b24fe0eea0d6c54d06220604023883d02321e1402c89c52226448c88391311c0a16743248415175d01662a69133222a44948848e07225e3bcc02c844500e2037c1a285410a2e06b437886110ee515860188274899f1ef4298865500be15f41ca94dd0f7a0cc4298847b25f60c4453b84cf0ac24c5c87f83bd221d158688a931d2249133e26781191079133e2b08ac8872b0cc497d83fd0f7a0e545b48d8107c50e56298847b15f214041d440cd8a62165428080cc80bf1ef429987bd00be0cdc1888395215e00a403e8017004e4d44980852d26b61ac48d284cf0ef622d444888410f9a3b4c40446b180fa031c22c90b52b7614421cac7bd00be0cdc22c803106764c041ca86b116ca1acc35686770d320b1ca8a8645029641a25b2c03122a653348d283110fc614b484946b1a5d60a6c104439580be00c498087bd072a116435883972362083c1ec86b28d6311641d085878a62140c35843958f7a017c2988311072a469431d87e3072e14b42c3439580be0cec5b2839707292d9602f80312602007478a433780fe0cdc8574b45956a313c91589d293bf12ac9d284a480bf017c413c5330f79133e85791cb018e191202fc86100bd0fee08c87848423)) (q (ReplayFast.packedGroup 6 0x42cc39e8397006601a4105828708820d6e1ad831b26e91106188839529950e0602c842b01560b2415982b10cee42cc2bb80610b76375c6bb8201040a00cc12d804f07020faa215c05905b202ac21584e30882181423a858489c71f8c275918e888315dc22084e28b6315dc2fe91930b75138e68682c88883464c2fe436986d22042215c0ab00410f261e48a2d02a2262a199c1cb029714142ec955e8157016416c80ab02621414055814b00b20ccc1038340867f54cc19bcc1d18fe2b12199c0610156052c8598059058629dc63a8397025e0cfc098857710020f9c19983310bf618c4414933d0415052e0a5805905b202ac098850482970cfc05580590586018416c83370882081c102842b025e04c40a5837f07a60cc401885bd0c6618c411b90b482970e941f183970262052c2d8852d237d052e2ec83111a3e0e540a54441825204bc0988801088207ec27183e706fe180c19a44e3872e4c043ce8c748883082c3e480b301f20e5c3ce84e318e90cde19f80ab025e04c402c82c300c204344e88c75072e14b4220820510020f9c8d4833310520cda220c0610156043402c82c313a231d41cb812f0aee0cfc09882d90b7a16fc33a84410f9201ac1ee92f3215205a43d695be88830e5c2bb85bf0cea14b4400806b040e011c9798de30bb23bb461d8e170c3245c219fc5330155052e896912b203e415424689968157052c25c805900c202ac0a5852f040a0cfc215ca6b07ba10aa19fc06100b20b0c055820502960b642978441040e322c12d806b067e1a84275c4eb0fc51a8629483110a2d1616a9990088a2f072c2a6950688eb1a2435e831d15010cfe1888c8b08ea0f4c19f859b22224484701912b203e42c482a843700e2037c00781d527be068c83a44758a520f8c8d78474888304344e88a9311860e5c215cbe30b79052e02c80ab040a081c030806b00d20b0c2bb82d912b2414c09b8ba30d0210ac645825b0296110453585bd0c0a18cc2c28311046e145c1ad884726ea372427d907d0512500a28bcdcf0fe6145a2c2c2f50b0a0bf427d953314f9052e26b814b0b7a18142c285170fc61fe44758a9d0d4d161617a82fd0a2f1a9435e8a7c8883110457892bd231e39cc63b4441a57a0bd417e85d91ce6463ca91442b80b20b64215845d0bb2158a215c0590aee0184055806920a614ac34082d908560d0c08c85d9150d10ae02c857700c202ac03490530a561a0409b820700d60b6421589c50a2e1414220451786b60c749ba44419ce61a94350442b826e027c21885050bb215341f68e731362145c70b40ab80b20b0c2bb806101562afc215812d026614bc2c2844106ba12d41e7867f107a42cc53b8cec8b0b12e4215444187ce0e5c1cc844089c715dc0fd81e5046226a223ac311231e1f8c98491052236104c7014441a67a120410580bb03f633b2215cabf251a1104028842a8883016416c8505157e016416c806101561104438811908ea096412d8213050e138c188918f0fc61614895447588ea2bc61ad8a4d908e4dd427d90f688eb0c448c787e314fa44147018d3d2256407ca998a4d0c961612220c5770a5611d428290b308820f9c2108c94957f2afc25e8af089d713ac1dd4af1957e0184564c4b907d52afe05580590aee018416c928d157e01441bf81370a56009c56491c1084e08a428283e90732110406b44e3a6ea462c26fc4e3154e137c54f4ac981564a34028837f0aee25642129320957f016416c80610a0a0faa2c2c31b0b0a2cba088c32f17e502ae02c82c300c20434055805113a22a4c946842b02212a4e1ae8cec93a315dc4e84111815601441a189c500b204642bb806105b24a3494c837f0d0214ac08883e909ae2a1e35283ae90c312ac19745858d1e218418d866f15ee2c642c28b0294fb31c44f04861894e0cba258d28b20b911261a892328223016416191bf0222082c96e8860815727140868059058615dc03082d914fa0a8410581fb01560f9c282812d096233b42978448815729f415081cb021a15dc1cb83d50b6e33b42ec9053009a463c0554a7d821a15dc1f283eb072e14142588ced02222e3253dcae706062eea53bc57703f6341a150c0f920ba552c150498d93a6263453ad4b7163129ce1818b2693b70354163944e93b31f5c0a8808693a307ec5c649c5855e04342bb93431ec208bc14c87b514e526366259311163122ee28392d4907b180c3e4c7c90415180e2bb81fb232616cc6f986028f9302cc2de46a192b62fbcac98c368baf427c625458b828e30722c3d08325b513ce6e08f6504923e52207c98927de2782197d39315ed02ae7b28dc11f2a09244c4939313c1018602c82d900c202ac19793d5040e081420784f30a62142a279c181057614c4a3890331c32430c83b803f258209240ea8c7a881f14242eb858709e64f5420782c9273e19f433b867b056212fc0258df304b62a4a207c5d7062213cc05587910a5e162c3f1912b081e44922ebc4f3055e00849cf804925ce01b22c5ca7b015613f40e58fe689e713cc1578021009201b45d18b8480c3016416c832f040e081403085310f922be418893d528e2142c35082c90e7a467429983770696175c2c590332186386412d82490fe51a86285947115f2491c3c8853306ee0d2c2eb8fe680c3016416c832f040a1f2427986a105921cf4284867d097e) (q (ReplayFast.packedGroup 6 0xb64055898d091a124c2e2868b16560c0c69886be89272c8462a8e5513a90cbe157810d025e04a463a86eb065d123602c82d9066e11d424682298042016416c833700be11d44c680ab023214cc114448d93662fbc72a8af688eb02ac342805905b207ec19b805905b202ac1d1c31307461744223cc0d17b50e8e1d1842b0b963032215c9cd187e395458943a397b62f5c9f88aee866f0abc11793430526302a02fc05901560b6402f8529053a0082197cb8d046a07e60fc8c0a85431a148d1429d855e0434096813325b61bac3da8235066d017e02f802083f7315c35140cda7262c82035d393165501869689269037e0bd202fc0ab055e01644ac8c6f24ea0b6402f8c57053a10ac4f08c6117862cba02fc05905b2046415780ab00c20e8c197898d00be081c15084b125ba0bd45d1887d00a214ac1f584d703f62e941a8886080bf016416c80ab02320e8c4c6832f055e25646378061041601a40358ba324d20bd40698de305fa017c066852b090208a45d28351088e500c4304447839632f2066c0cd2806211cada93110b8a183ca5c918287471a1435286170d450cde24a94be845308a462a8b73177108a611485cf06a212a49be4229964237b457341fb99d612ac3e083510c1e268caa68ae6819b30b46b240ab80b20b6403080ab019a07ec29891a50fc60c4428285d92256407c2998337020a08a42c58eee866f469402c82d9059239b415981f71dde4c3c0a88d3d1f6601ac10393cf0df212048418d1e8453176428291a50fc60c4408c81051dde48cca4b8589095507ee02c82d9234a03343f183370452016416c80ab234a03343f181fa8703081c66f422980b20b6406691a50fc60c440e585050bb23eca066c0ab00b20b6415784ef019a3ebc29691a50a0a17642a68c3b0a6640c48be8f110b1608a42c4914526d645ac139c14723c908a63478a751df1033606682af07460164010810d01560184114939f19da2a4c1c083970b7a081492e422980b213bc01082af01560b640308229234a14142ec833f04e60bf417a8ba300d2470a1d1c57b223d08a6066802100b208a410085b70b5e414c026825a8453016416c8505015601841cc8059019a0434157802107464cdc11382d909de08a21eacbdd180e4e2c4a44229a34a1764114833f04e60bf417a8ba300d2014410583eb1c6240d4a858589200509ce8d282732a450e8e17c87b517463e4428b433f8396162c75a4273a34a4472114d1a503fb313c9c98b1883f714a488e8c44819b016416c81fb1b6a03320f2d1a5158a2cbca9e918a819b07ec02c82d90156469411487e3062214c40668201040a12140f282c9056607dc249884726ea35c4642828902ae346a0f2c12903ee176424940cd80b20b640fd85310156469411487e3019a0c441c980610b0a0b2409481f703ca082c526848c83cb0b2448d82730746079422385bc83f7016416c80ab234a08a43f180cd00c207ec23a820103fa161c25c833f059219dc33d928506da44043a3433f87aa14a461d854d067e151c622458783ea135c8d287e30222161cac8895711a623fca0088ee8b0f199c33782d088eb02ac114806108ea016416c80cd0b0a0b2223ac1fb0156016416c822900c211d41ec85bd0c0a46943f1833e88eb016416c80cd0b0a46943f1820b04e60e8c2de8475072e04b4099916f19d911d626b91a521ad07ee02c82d90156469411487e3019a0c4403081fb0cfa0b0c65a8585040211d41b684be8b0b343439e958d072e406c74f851780d2082a23aca4d1cda5514469835b824226ca0fdc05905b202ac8d282290fc60334188806105920d6c0fd8201040a1214082849315e22a4c89a8cec86b70b2405591a500b20b6411487e306220e4c23a820706b6041424687e30a2e16f4302833e8a2f1f8c1888a6b0a52145a246c48d22563bbc85891ab114a4c3a1add259234a1f8c1888959236a08f41fd8493108e35c4144835a892755147418eee88eb0b2402c82d90156469411487e3019a0c44030859b074a082c14389bb04e611d41ad812d02662ca40f280330a5e2a4c2498529166111d682a8d3d1c064244656921f0e8908a6055802304510e4e8d285d7189e17c458c422981560abc0e2805900420b640308475025a08a41c085bd09720e4a215c1cb0f450e4e17e82f502ba11d493a91a50a5e3fec53d842b28ea29ac1e98529131630ec938858b072629ca275c089049508a603080ab055e07140108475097208a223ac959135e2e8c034820b29fe12c41794381a1064b92114c0610156016415781c504520434010812d02660e0429786810232469416c85291876103c35f8c488857082c96e92e4872b33540aa8eaa87032ca42488587211d08a601082af12b249b44d78ba300d20fac150820a838b07f42428c0a815702ac02c81c505b236d2055c059038a10ac4e282d90a620e5402c81c5015610ac16482b300c207dc85989c5062219dc29988f30a6215dc1148731072e16fc100820504b62004073848084530b6403485d9299507160558061085642cc4e282c9062219dc15988f307020db429781f70a523f5c0e58113038a3e4412d8253191608a406b80ed01260f941cb873087030e04560805888830c7453f43818856018402c83810882080410285b51d0e096a220c059085602ac16482b300c207dc16c82b1138a) (ReplayFast.packedGroup 6 0x188c60585f50bee18142398663137614ac218834300a24a645d1868105ea0ebc17e86bd1a3107ee05582a0838b008402c82d928e20444157805f0c46302c2fb80ab0e3e181408c8655038a07ec0f781fd1bce2fa443041fba8e254620e2c1c5041631944dd8430838b49643c884308223071408885991eaa437c5a1926c822302ac157805905b20444148852f03f60a7608c802083f746946f3939303f50a460888021038a02ac157805f12b231bc4ed833e8223016402f802103f20444103865c83f302ac02c82d90a520a72088c0210232016402f81c505b202ac0fc84d70852546408881fd03c60d444308de683c729ec0f141f980424a340e2805f08523f8c0e280ab00424a3497141e3863a2b9a0e2c0ab055e043402f8059052207147aa84690725071602c82d9038a017c14880ab055e04341c98b4303f2082c14b8c0b03c60c1c34e8490860f469418341f98e3e07e21c9cc6f13b60c4c7fa41c580b2017c0e28291a8ae1e4401041c580b20b6405582af021a00840e2939f0266451c37582350bf633b4114c69d27890716010805905b202ac32a928d28e2142c1cf8caf2a322dfa085c9af062621f2055c059055e018402f82d9234a042c055829b0a5a3ebc010825b03260bd428285d90a9a30ec17e8f1123ee162a055c10b0156008a085c05f0156016416c82af021a08a40e2829b0042096c02683930c4e042c78d8829041614bc645410b8396469494685050bb22e8c09b92690216378c415852705210e4e583866108e61f1a0e2c22900be505405582af00b20b640e283970c52189c605821300420cfc08c852f234a07f429491a51876103c624868f07250e5ea0a805905b202ac8d2822900be0abc0e285bd03fa0e641cb810d0042046419f939f19da04cc8478b29232e1a04109852f0a5230ec2078393a34a312435f8a7314f622ac938433f80420abc0868b43135e0c4c5d188c50a2d08a602f82af021a08a419f829b04b600849ea804d041616cc41485ad1e36414a19fc2af0156071402f82290c52302c11c8031236e01645a194830d0218148d2806105b23444284833f0a524694110422980be0744114431381a208e43da42298452016416c91a50a520c1e2848d1103961534148cc3b1fc908a615780ab038a16f4157802116864a344ed839a8157017c157810d00b20b6479095bb0c3a1cdc11a80ab00420464148822906262a4c6768709072e4f1420085bd0d0230ec10283e709ae103c6248c3b294a0c1a189c05900be56ec30e8f21046602ac148822900420b6458382af00c2043428285d9251a0cfc183865d050e08042de839901ae196c239889d232a1ee2183d4b516050a4602c805f2b7618740558021055e0b647d7832f0a0a0e5c19885bd040a0f9a114c05f0c3a02ac34480591e4208d4086802104522a4c67683970b7a08144a283e684531a2402c82d9217d057e27989888157016402f861d2b7653d420d405f82be016416c80ab234a017c5958c6118ce17c20f2ca31060e16642c9846906de19e433991911a661c4202fc05905b202ac8d2805f02be0794258805f00b20b6405591a50fc6057c633953283cb46943f1839303c9017e189822900be0c1c0558022845308a405591a500b20b640af8c670746316462f8b810856278414882132a4910ae2e6954c8747016416c80ab0452057c9f8932686c72de459d83ef16c10c4e114805905b202ac8d2831318be057c6338c590ada3bf44f08291042617aa189c22900be008415780ab234a016416c815f18ce0c4c02883a306c612d446194eb0d02170a115c22b05210e8e5d182f505fa0e4ea4693268627166402f42298156469402c82d9164e057c590856d165e1a3c30482af0d7a0bf417982132181057ea0a805e81573d5402fc05905b202ac02f91a518ce057c3f1822918aa483c63042298156017c8d2805905b2319c0af83110fc618ec1898229264d0c4e8d2932a84531714899415f8156017c8d2805905b2319c0af8291042608a462d8a23189508a602c82d90156017c0af829104264694633822918be288c627422980b20b64055805f02be0a4410982af234a319c114831327e2288c6284313979a311a148c2af18160a4c1294229a34a07ee59392b71641057e8d28c6702be3154595928118c1057e1c991a502be315c62f8c5913c2553c597415fa34a124c9f8806b964e2c544c4405f8156016416c805f02be1f8c2238441095201ac9c98b210cd629fa0afc22900be02ac02c82d9052214c40fd842b02be151c6498ab30a52308c661415f929e2ae458f85291986057c61541fb8d0a07ec342914d06265224ae88ab086274dfc589429181561a1402f805905b212340fd83a30522171c1894547a27a0c4a246c05905b202ac02f83a30d0a4e3a1d1c49908560e8c18e8b1e88571a140fd43a3a91210aa114c05f0156016416c83a3045211d424684b1958a12a6ae88b2e891b1f8ca468b2b2ba22b0a23acb212ba22aea114c05905b202ac34281fb01561a1402c82d904520b64351916717b508a68a6822906250e8e02c82d900be02ac1d184478fc640243f1898d09261a2c35e948d13ba2cac56195a11b52167c94943a380b20b640558685074607ea114c4470ba231745eb405f866e017c29880ab00b20b6423a848d18ae08a45f9448d866e017c296847500b2)))) (q (q (ReplayFast.packedGroup 6 0x2c0c0449278896b12c40888089092f37146dc85891b5d124e8d282d90226046402f8159019a0db624b833506b73e9c9dd84b0843b02246c98c691b72055425d8dc0822700848d282d9014a044c2ec85050396124c28584b11b823904044835a838b19cc065411382264e7c0fb4113a34a0b641fe80fb02b2029429481cb05b207148d284970a1612c41648113043a0db42a38b6e86db46949b584b509fa003c1b64547811237142c48db88a2f003463481511b25142e2d08a9489fb32fc6e28eb91fb20f7474a84111fc112d62848d110d62557a24bc8ff15ce2c0c53f8b0f0fd62c9a1fec05f02b23d542c985990ae61cec1fe8051097a477409b8127202e009c20280d702e614d21fec5930cf60b221c9c393165505661fe8497234a0b6408c85d902b1125e16c91a507fa0294249802109f5124e4c488ff15ce428457b43fd814a0b648d283fd0232041427e81cb066e125c5d284b5092513f61fe84bd0b31124e987849313b9125e24b930f1d71125e24b8efd2a2113ee19f83ae89e725246129203156912c649a8c9d11dd0ff6258852907f9138e07d85c515762c8464e8c0e87fb0b640e591a5014a0ff45d284e3261e27744ad8c45011213bc6c944e385b2469425ac4b50b8a2c8477e89d4896b2c6477e89d287fb072c1fe8bb913ba256c0448dc4814b3c3492c80a5014e082c060801b03fd12c602f8f550b32008416486770c82031c3aa868689532c9c5738b0326f62c3a0acc497261e056224bc15917963a5219dc61306750ede94691dd073e0eda035c06b1655124e049895a80d72c640358b20860f49dc183448da33e485c36644479772353c60c4441a64615a49d787c11a5e24645c78d890c2110c69e791bd19cd052e0fb814a81f703ec58c43af875e2b0a215c18b2ba223ba20dc8ff14fe480c5874337866e2622207c5631dfa18621fec3fd1606539458743fd9dfa0fd64e494e5137d0f5e5618b2b075f327460c43a3846e469c06880d50c6e155c369432f92b60cbc5614397867e0e4e58c8b2115ce37b457b433f863a3bf417fc2ff12ed0cf63d888092406224219bc8ff27762b9a19ac97711a6480c4e4432fa40630da191c5fd0bfe15f42014307a4ae1b3a0bdc17b037609ee0de86ce812702246c9404d809a080412d404d8c5e357c2bb869b01260b0c0268496812718bcaec8731012609ec2a593b48327453c0c9877485c757bc026877485431c4430085fd003a416a14ed1e30d950a463a98e4884570cd469342298a0a0f9a110c61f1e461d94365865b1c7a08920fed569044907ee2b385a883df183caa641c58a52017c29780cd8c3e02ae0558673019617ec30f82250cb655a4018889c8157187c19e86ca80d31a6c31785b080bf0334055805f1eaa505403481e516cd033602c82d900d202ac7aa91a50fc6164c33d8469062208f406690bd2aa23abc03c87850f99033602c82d9015611a40348f55047a46943f18311063a072c4c48b271efe29fa055c0ab00b20b6403491a50fc60c72055c05905b201a405591a500be2c9c5978a7f019a262490094cc819b1f8c4068a7e8157016416c806909c6016416c8069234a017c05594cd04260c7459795bd14fd02ae02c82d900d2138c02c82d9015601a418e8b2f0d1e0332088c977193a26fa07dcab5193a301a066cb2f14fe0fd458140ab8156016416c80cd0a621762066d519019a02ac034805f1e4256ec30e91930b7a14b48d740cd8a6602ae02c82d900d20c4402f80ab01f61f8c22082ad05c6084c79080cd0d260b4418e81cb165e1af42cf8fb681f70a84add861d1e42464c2de91af10721a0435285290bb102ae295805905b202ac02f80fb0a5e07140348aa508e603340f78d190d16044435f8605241252e20f7c05905b214bc034850503960c447d941c581560a8207dc05905b2344407d4111819a1a2c53c40fb80d2016416c80fb06221f8c2848110819b033462c411183963eca07dc06900b20b6457c80fb09f6175403480ab00b20b6418890f90a1244aa07dc1c5231d02ae02f80690c3a10a4806406980be02ac03491ed00d20cdc8d280ab00be533438f829b04b600841158059055e043416c80fb0a5a3ebc63a8193064649a417a80d31bc6556c08883a50416198465483d70bb230ec6b1917e81f701a402f80ab01f61fd20f1c18512ad03ee29780fa822301a402f80ab16cd03ee034802100be0a6c12d804d04560cdc055805905b24a3409b858121b901a6157810d00d242f4034802300d214c402c82d90bb201a4299805905b214b408880fb03fa078c30281ef053a07e69a684ab06a22e820f1c05f03f215f458381e30bf507e6034832f0041078e01080690a5a016416c805f021a046419783fd10260bf432e828703c64d3418d8b0e83c70c6c57b40fb8222016416c80690a6602ac07d860503de078c5f4946083c731046278a75241d0446055951881f701a40558059055e043416c80210ece04a419786eb045217ea034c0ab022203ec7aa806881f70abc44080d313b600b49728b4280d303ec03441c589fa3ce207dc1f9004101a60108059251a04640e282d9055e017c0888623181608d43108605015604340e581fb03de0a44ae181e303fa379c1a888612b6a1a2c35e822105fa1ee477387331eb6231403480fa8523016416c81fb0232017c0e28111055e) (ReplayFast.packedGroup 6 0xa8402391a5027a11cc1b492728543011c51883730da909ce052827305964694023811905410b66494927f12690a769678af7262226ca14ad5e916cd08ee08c829c814b02940e591a50452176411d827d02320a5202cc1cb053a046414a8058854314ac14ec41b04fb0c8421582870bd909ce8d2822904790796246827d03c902960528229008e4694282823d04e614ac09e42958bb214140498c9b096109ce96f842908e6081c315872a827b072c2ec80fb0a0a0c7c09e809309620d3c0908fc10caa390211ec5d909f608ee5818af700b247f2114c52f008d07262728b0283270cfc5819481161d04f658184e916422c0c67f8b0e814b0fc40238a31014a164c53491a5146214bc28383730b2619cc2cc86b116fe4a543bc40a5808e28c42979471234a2dfca3d83d680b323fc0908af6808f011c8e68047014a0162097d59d0c7d044605d806c814b064c8d280470222535416581190bb204bc07d80a515ce2c0ca628af6825f044402394d50a0a04f416290b9025d04f68d281c9027904be0888047059604bc11482c48223044402391cc845b2f1c5f2838916950446023811100b107e64358fbe83cb187c14e87648327011c9c2413789ba3f548f7413186ee0c7ca38850108f60d2a088c8b903f204dc02391a5026217642828193180204420c9c5d9234a011c1eb8b7b01f6138c220411183960464ae18337022212c4783850a826314a40fc8193117204648d285d903ca03ec052813083cb011c5bd419383f204dc02393850266072c02391a50326079416282b1052a08b41eb423389ae2f2a0f2c11906d9064e8d28119067a04cc0968d74826f079402381f905620acc09b8529008e4e1402381f902323d540c98c01234a072c023832f045b138c7d5410382062f2c5734193832607e2114c2b107e507e602382ca826f04dc02482748327469408c81930669079602382c483270d6c19b417d92b2042a098cb1915ce2bdc4b68b0e82534b1c79440cd93662e3c044892880d7485445f40539e4a38e2023c2d9234a014c023811905860414098806b045204a40c9852d019a17640be81e5177230dc62d83ef138d07966a481f903c904a602f8053008e0b0c0358bf5021a04a409780230dd608b41128e090c3e1e0c14f8ef50cb508b60358053008e469416c82290262176408c8393081e0ed2114cf55215a008a0f2cbd324662e3c5f283ef0b8a181c7848b871e3105f65ee927f180d01ae029804702620b648d2806b215a05f4066c29b068101ae029852d00d50296285946301272f1c64e8a9e80d70b640298047026217648d2811900be024c03580cd072e0f5a049c2d9234a014c09e8047058642f2035c093259e01aa049cb2114fe00943e98b2680d72fac4d99401153d011e029805f008e008416480930a5a01aa049c29b299a089439d8cb680d7469416c8053008e0b2429885d9004242b4282867700be0f5c27184311fcd011e029852d05b24694029805f00420b2433b82b1056607dc29885d90a0a01ac7158431047a011a035d1a505b2014c01082c90cf614c42c985d90126111c19f806a81270b6416482b30a6214142ec81f7056219dc010805f234a0e8c2188047aabe081c02383fb1b9e0442029c2d9234a024c0528053039607941148529251a17642828fe31f823d947f3858907a908a6161805f08d2164c782859918de19e4339857300a24c6c3828ba31dd61c441868e650a92149c3ec86ca83cb469404987f505b208a405281e502fa14a402941e59e0a07948ee85988453029402980930fea0b648d28f5505c614a40bec5d907260ebc081cbcb0a15014e05282c30232024c3fa805f05b24694114817d0206014a0bed1a50232164c78285990ce6014498d81e5020712a424b831d05fa233a029c10502320cbc0be80fb09c608cc1d2833b1c6608b41c08f3f008a072c7d384a9051612c41a481851d723e24671810303ae014a116c71f039612a418e8eb9059a3dea114c0a5020a046404987f500be0b648d28f5505c60cbc19e81cb09c608cc116822908e908b616187f500be08ec09687110dd608b438f8ced24422a4c38287c70902096c1038ac884670c7c23d85091a22119c8b942299f4e13cc2e2861308923ae2052c09305921fd405282b303ee0b642948333043b081c5f040a585b2024c01091a505920acc0fb867b0b260ac402f80a5039631142718cbf02b348641c0411383fe0a0491140a585b2024c01091a505920acc0fb867b0b26017c150871f20f6081c0e58c4509c632fa049c05f05b205641fe81130586124c0498b43251a3f8c05289af1746012428292e3063e22ec1db40a58c3e0894704865b040e0a7c4cd8229251d024e294849302260b0c02f815901262d0c946810b0c3e382444e865a8127044c1618493021a484c38f84b5020a469416c83fd02b2029402f812d026608cc0858031081209cc1fa849701262e64a728ba0812708740494497926a539449f421d8112125c25d8343011208746de8dc11b260f4c8f284c51b7509ce0188409063e3cec1398bab17623a542e48eb884e7024c1a68fbd04e63ab2049c94913a648f404944b5a426474c43482f51c9623741054233821a017c30f822510a61bac119865b053e0c347ad92ba8927044c08291a505b20ff405284930a524a347f180fb0bce072c25a898911fe)) (q (ReplayFast.packedGroup 6 0x28240e8890289f713cc5ad8acb0d320084504856f256616ea279c843063d13be26084cb1e25044600b8110872f01fc277895d09e6102420180c301a60e5a279c51d09e50f0e1e18ce289e7164c4ae86790ae2238c39044ef9eaa1ada236c46d216d138e83184c31d8d1346221849680d71a5c90a806b28e512d654c83e48967008416d44b182aa338a254c3c1263232ba215c42b07560f1466c42e58c125024360850f05c90ac61178293006a19ec60542858a5615c42f7822f0b2e0ac47628e9d050a453c3da83352312511a253cb5d0735093e144824e80d706fc035449781c2098400344938772177223ac2ed25e911b66bd8edb09823b5a224c1b5036e51ca223d3cf04224b0c3214441aabe1f742208c9f192d11063ee8c8086730ce48354395872a3eca218cd0f1af110ae7dd83b919ad109e1e583b11a6d107e32c8ed088374754a81440fa78a100a200c0c1017e0c3c4bf43fda88612fa1fdc0c1245d0fe613b91ee87ef47548d943f59c7e33740a88eb287e750441db83b30e010fc61d0839f018622a21ebc44f0c850f5665e8fe11fda19347cc412f825e13721dbcd8d1e550ed637f874e875f15c401a43a38ada17aa10bc2172a750e66123907e872f1ccc32d439392ae04945f54381936604944694375801a1d4c1248e5886e705ac37580990ee90db608f88d286d34f14204435f94da1714531435b89e228da1a5d1e90a862df21a4d4d313f906a68a3860108aa06a21a0c0d101a6191219fc0a512410cf688a85a520b10cee199831e812f08bc3ba809b012e0ac403c8e9d1d8a1ed46c580a507ee17fa19bc22f26861dd4158807901363a7476282c705290b8e15182e2866b08bc60543338c3e10a2197c31f16790b8e7a989ab26850b661448656859714348d742c985fa4a9a162c08907de384a161c54907fe22c2159c1eb0b1906ce2c181b2856315f41fc42af9b224812150c69522ad0a7601095c084e309c420f429581d63bc213ec3ef13f909ce11795ef0032007429482730cf651dc8a7427384de35cc20141b386a20d340d9423dabee4f1211dcda1248a08a630295ac844f122495c42198c2a15b447041e580321c420f0c375006507161b7835f1d6105f6117842682c30eec41283890931057eaf7804f0ee905660de80d6829707542b585c0827b30745728aa6826702fc0b041318b220f9418f412d9322481a086c44f089a1b42081c6391c4d03ee11781c51c3d029631b863501ad024e10c8069a68e4e1c2f5405f83c238a202cc059123a123c48f40598916122449640518d261a54607404d8c3e4bdc2fd867303c9011e07c847c8043017c45c80210a5a0162010c05f009a043402386f700be008402c80470a52141407d8051009a04c4a0a82af058a04348d2806902060294382812d28b6089c04980d6825b1c141858e4d012718e40494069808e03eca0a91a5009a017c01080590d3614a42828051055e25649468119021a19fc690810307ce0e0c0964051808e50542948959251a0134028806906163b9a098c30d0f7104b624385d9025a129c17a8bc724660bf426841038a5604c207dd1a50042016429489590232013415780fb020626bc0ae818505b104b60ae8487094e06144944103a34a011c02f869b0042016429485d90a0a072c082804d055e15dc317867f2836121c75a9233247a52f474a40fb809a011c7aa926d274501660108119234a016413940a5840a16bc1f340938e0a37342de4069809a0abc16280470d360434472805122ea2e8c8e082f5061a39342368639073216f410283e880b3011c026810d055e017c0108133025a2a442598a2e80430084026c0470ef601642968069009a0b2c28281cb2176041402487e880d314a402cc05f234a013402c827302320b2a02cc047169e14c48d28059027a024c47f8b0300d229fa049c04d0596046416282b1234a4644040818b096101a66478b0e80b3469402680470aee18bc3ce817d07ae01a41628d5f22ca35dc9ec8d11020501360268533234a179c02685310bb2024c023852d214a1294a5e8343274603ea026c05f008e4694052867b02fa01340af852f0a560162026c04700be029433d817d03960acc16182b1045201340ac823b0a52052a11dd1a5008e017c052867b02fa08a402682b109520c8418e828705fa011c02f869b0d9a454c129404d808e017c34d862f216657646fb8dd710720ffc200804c82fb1a6c9db920b0c4a05f2114d1a507ae0cfc5738b0303c711940e4c4e50ac5064e0078cbe82fb249c2dd40a5808e017c71780a482bf04f4294823c814b469405285290bb208f404982c9023209f48fe8b02814b4694052813d87ae064c27d81c8814b08ec164405b851226e2023c86500b6011c14a8047014a14ac2978533055e04f40be8020827b017c02d8e23008d016e05282af234a016c7d780210a5a0464139405b814a469427781cb045214142ec813d00b62c0a09ec15f027a02940108119055e4694ae98213063a0bf417a815d03c606144a8952512b5057e0af8533008d09ce2ec92cf15bd057e05282af008e08a409e8775229e008404d8ba2827b011c05282290a56469428285d9004204640e5827305fa50e443e92dd2422057c967813c84e74b3c14e8bee827b2fbc77e89b28127024c57b40a5808e14cc02f80470a5608a428280a504e6) (q (ReplayFast.packedGroup 6 0x847f783a507a6054c26190430306394c045813906ca14a49819045011b104463c408b807e034c06f81810a5a02340459045206e0cc436e418d9eda083c0e74183a09e340432482708083053c7b6401180220ef48264011841a374c00880491fde394c8268589082a01040c187150e7e0d542cb835883073db437a83450302060c22f8f368023083c0368dd3082a010406f904d1fde1624008904f0c92151c3ad92410e7e1db43e183590bc2410c27a83d9209100467b6904d001e083c03682091ba63fbc0c68f370b12008403184150082117475d904b08761c5439f835506b20044192849d03e6410c09183d91ca63c2c4d2443b8dea0d140c1855902b510e621d8439209e3aec825418d9eda06c48268589082a01042c683450dea4a4438a873f031a0d541ac8e530b2f004409181f28b1b3db40d8820f2535151e21d8546841f3db407780f5041d162e34b84dd23c61b322c3c449039d0b9618082e4890703cc2414585a91e29b22b5d56b04a5155e9bc818a8aa30bf49c686ce86af0c6cae78356806b3d4c117867b0069148e0108a630a464dc44a845238a622f940108bf914c508a629d94d104521aea274d4910bd512be346860928d111fe37183c088f3535c50b44318862224a1cfc4791d7a3b3a1bec52310b50dd633c867b022d0b6e25d957682ef051c1d2817707e247cc1cf9151005e07dc3e741779e02053c7e7408785b605dc043802106ea0df44fd8a610d1e0c0c544437d80420dd42ab85c506934e4c4ff408785b60084043800f03ea0df41a48a65140627b434995a0869300840bb8f55069211fc2f889fa88ff00840bb8f5506921a2c23f85c313fd11fe0bb8f55010e0b6c31d820108fe11a40ff447f81a203045189013039e32f21bec46918de19ec15b901486eb299453785c514b905de0bb8531010e081410092df06fa0b6c0bb800f0cba11c438f828303fe191400d802d00622adc296889c82ef021c10092df040a0dd40bb84d714220df633082830fa207fc3e283e482ef00840bb8375010e080496f82050d5619cc2c981cb02720df497188a308810df60e58139257a07dc220437582ee1c7c043820105b6081401084ff240a19cc1ba847106fa0f9c294865d235218048dc437d8aa20e1437f83fc86eb19843e883e882ef00842b582db14e229140bb82cf88ba0a0627293aa82ef00842b58a4505b629c410086610c0a5112043c2db0ad608041028021059e280450a8a712a4228845368f55201e164c33d857506ea021c4da8a072aae27ac8ec8a5102ee0a0417a40878b320d0c01088e7144e33a49c8808686eb16641a1802111ce3d54ac091eb144e33a4053808792e61214043808907961072167c2db0402008425782cf06ea16141be437584020b6c25782cf040a00848f5846903fe03540608f5508fe18ec4fe81ff0502030406880d5039e0e841ea8374859f07d401082cf0b261664331857506e20fec0ff42cf89d248b44f782cf056113a62c385c914ba27e451e830309d20e24150458794ca27ec51f82cf8606051c16744af85b6080401084af0b0a0df42c38a65254627ea2c3c0210b0a0df42c385c90cba008452e891313f1161e010922d254627ba2c2c585141e171450645858ba6173452a437d94b20df427d44af8b2619cc28186aa86eb29bc4ff8a6109f6185418184ce85b7008416d83750d2e12462348112883711240e58023061d0dd635a856b00420dd41af93b90d2e044c00d802d240e0c1c20d8a5514b2173491684ff147a264409d81470a5a072c3c98e1c883700b400d837d245a13fc4c8813b0836171452181470a5a072c37d8e1c883728fc0a3852d0396186c70e437d8ba61724530435f86be296a1bac00f0ad60804102802106ea4b7c18f873b0cc619740ff8477003600c43e88a2127721a5c2249207085612bc1be437588360a040ee802d0e3e0084100820509661a5c92b833906ea1a5c90393b91ada13fc296899086eb4ee4016801b026a124427f87c507ca11e40508255124a0dd44b0449183960c7c79d842a88370084100822513fa15ac20d947314b6289c522937b14a214a451b95eb06b6477a20dc021001e0b6c35a820500424ee434b91ef02260a0c0ee81df240e1f4420d922d09fe1f144c883e50a963d6a20dc3a50a063cec248841b0b2115ae01088368aaf27e49f88a5886eb2764148c3750521152600d942287870f0c2a483b9076233722a4cfc9079633622a3c64908d5150e286854c87032ec45dc93ff177509761c0897282fb14fc158415f8ae230c411792fb02fa09740af44fb89f6150c5fc8b488a870ac4456853112151476278888c89f7008450942b1856213ea285c11f24050ac61588aca89e714c467442b185622d442798b5b234a2d642cc93b9096e2fe459f44f385622d442798b530be218547aa8b5485630ac4542925309e62d4c2c1831f16b61a3c1588a85159614745ab850b131d14761808ede8a17160c18f8b5b1596244c0e842b195960ac45aa84f316a6160c18f89e716b50ac61588ff112050ac62c1831f16b62b2c2798b5316ae1714307954d131e0ac49a144fb80422822279d41509e60c7c5ad86050be22b2a279c4f309f5141e2bb95bb0e5a5372279c4f309fb15dc6e894dc89e713cc27dd1a516b113ce5aa8acb09e62d6c27d8bcd16ad13ee27d8b510042) (ReplayFast.packedGroup 6 0x92c7d18419050e146c42c406f801614b4037807300ee14c4314861c80df2254037926110cd01be18188948017002c2968818801701cc03b85311d42203a001c07700e201d4001852d00de002c04e8de10a3e0644a3984dd2b3a558c23a802d022a22cc11f409d801601bc296800300e2027406a80d32a4e115422883150152065c0bf84db25ea14942fc867f0d3202c43d3871f016e186204ec00b00de14b40018195037202a404e86970a6651cc23a840e813b06e4038807519ca376c299807500e206e40bf8d971bca46bc68b84cb013902a6005806f09ba0c44038800300ea37a400584dd1bca01bc29680a91bb5065e00584dd00de14b4001807300e236ac6d680a91b4d0656037852d168e002c26e819180de0b9a05bc09d00e202a470784cb1b4502c60388e051bfe366c26588770a76219a054c6b9013a14e444a400b80de14b4001807300e201d400581bd0386147c6d28b4723de1532005c52d00de000c4cf91c70a3e4bd4290867f0a9e01c403b80751bc2035422d8457186a3854705800b0f4d01be299852d0006064405486972a4e54a4207822f00de0bb40dc40a9832202c42968003015202dc16384072336356a054c0030a5a06440ca91af00e202c4006806f080e14c422a93cf0c42068405482f106d21a643d3871f0c322ef409180212a3d02a603880751bd2379435c8dda80df01bc6ad822f124206e422a80a8832b01cc0388075179e4f9c1178da48323000c03880770a3e06446de40b1800602c40ca851e816314b400180b12a4e065c20482c7032a50e429884e6832f01bc1178d7306e606e2058c06f080e356c11781b9015305a47c8409d902a21dc18087fa8017167470940038a5a000c010853100e601d400590870ffe3d2c3f2400b80e601d430887f6800706a40cb80950132027412080a90016000c058806f00e601dc03a83790a5a54a479e825105d23cd4a0a8f430b061e9c0f887150e6a0a3ca928f4510750ba60378197035214b404c809506f201cc03b807505d221ec4f4889a85d301bc04c809506f214c41744379a29e08bc15b82f7061a109a174c07300ee01d475188571d4222120d4c197013a01cc03b81a90a6214b4173862105d20de4851883486f318bc31142e98a62026404e807300ee01d461890ad05d23cf4128923706f2497c2cc462f80ee01c43149449109518a603980772145188e039887b26aa2132310c07300ee225430ecea110c50b9e29682e683530274296861d03520b9a30ec61d108906a60cb852d0c42025404c809d00de01cc03a8623229e08bc33d82b705ee06a478f462380ee3d1441a93a7107518860398077117a428c44342e780e601d43108819112a0b9c3ff462180e601dc03a90a30a324204405461d80ee01c477188bc8c33376470d85a51c19136e26d8c1f2419185e29685290f2918467a587da8c0700844fa45fd87c2198a1acc80306b2243448c846121d117de25981cb1f5512c67f384b11d7110a636484288beb0db44b945ef8d1e1a5460e45ed8522373c0a987d68bcf20fc2d9867e8baf1a5c19c45d180ae4a821e0c77923e60f020e7c1cf12f9173e4a9812517cd172e7258c6a825717142e484fa821300b4095810902150fe62e8852284f309e41fc45c7889249222e1c4490df1170634b89148b7f00f443a45bd8b7a038c06f8c688b7b337406d8dbe8ae3048c499456b8a5615321d7c5710ad60eba2adc4e50ab50ba6174852d179d16ee12f81d7260d16dea9384048aaf14ec360442b8ade155a1d6c42b0759163630e858c8633034c18c45b3821e07da028c68900a116c667a8a6c88eb06ec23a431981aa0c622d7c249031516b62348599299a0a6c8c89153202116a6092953f126516865b68acf02fb05f49f7459788d207447aa915329990dde25b8376847741bc1a6856504750a1629982848b1b1a64a7b87b68aaf1a6481c85948a8f0c8459545078a0e24244a145078b9217344a342ff85fe262227ac0db24de019a22fc973024626ca21dca3511a90eb67e78fc5075a338a21cc531127d109e0528854882314c42084415823e155a208c4ff00421054a7284ff0822291220aca5126e224fa208c4ff26e214c449a43658c3a141a1afc52d19d10d6e6e18dbb0996364a0bbc38902ed0d664ab893f07de24621aac02114290b1600787cd0f6222d442082c51121031e06380c90c890d16016886e84e31394a5a4265a7aa566c0d0420f95b6109c88783b91a750826955835e83e713c45df41cf88b2113c1f1418d831a00420d8d07122f616948ac41a5a0e6168c8ad418d904643f20c1d5b721a9054606281bd06ea00ca046c24904ca192c40b408b8a1a46a2025caad06b501068d2852280233db40e58f6d03363db4008804119f5004600890471eda012c1f08d6d0395012e7b6804b1db2394a025d0491eda054c6438ec2802300440e58f6c802300440ce8f6c8083394c0a8814f1d850046008904100820634069804b19f634247458dd31eda06340d88f37036e412c821804b08ba4a740208ec3099602348228011208233ec68481511ca612ec0da903f0412031421c80d300aa037c038904d0306066c81f8f37027225649469439105606942f18ca5206d012e7b6818d036a40fc0db904b03623cdc06980411d86015400890411ba6037c038820f0e4e012c0369049209a))))) (q (q (q (ReplayFast.packedGroup 6 0x4694ab084a484ef15b48ef8093154d07861528935287e0e4a0d0c2a50ada4e24049848b155d05ce16280d71d7a197413b86cc82e306f417d40718e7205cc06b4013a1be01c4331852f2a1203cc32e862d0b2615d40094071a1be01c2078c6590d9a1b2c0e195a280e314a429881710a5e48d416280470cb618947aa82ed00e2142423f80f12b3501c68d2807082f703ac9a5859882e314a42979235058a0bb47aa9583080a0e6c18a82f1234a06840388f550a5e560c91a82c5080a011c78691a50cb625bc1ac8c2702f6164c43685990aea46dc0b881e0834301e429491a503410c5691a82c50b9614c444c42f185da12ca162c62b1ff24c320d0c07b03420b12176d2350d5612dc2cc42e99daa05c475e42e783960ac46708fe90ebe0d6a038c07105610b8e0108a3885ab0a8c17d4003800617420d5c00303550a860018712851f000c211426980064cea0e3c0030ead06fe001877282ef000c3704135aa5a289207dcc191dfa26fa04dd5d90a45009634b86b501f6008404d8177013a0e9410f86ad02ca081c14b829f247e0094a3984dd037e0c3c32c8ebd004601ec00b802700f204d40e383f30f41009635a809d074a03ec0bb821f247e1a5c35586ad040e0094048841f096e164210fd38304020a3a0bbc02102ee1f9c150821f0d6a03ec04e865f18e628720bbc6b5013a0a842e48269013648a40f58176854309a40108a4b013652bc4e14269843e1ad407d93b70c4a261c330421f81361ad407d809d004207640b281bf23de181413485c91496087c5fb8023115a24e2134c6b501f607640b2809b004209a45258c2914ae270a134c6b5013a026c07d81d9037e05dc2b39473038211240108eb90566051c51d417782ee26da0dfc6b501f605940ec82d1089202fc04d809d074a00840e1830d037e1374302821f0b92159c134896b0542046408f8cbf04ca232a150c09b00424dbc4b54269856627f447089e4843f2aac61489c30ad223820ecc77f276d026e35a80fb0d2e4d6c150809b0c3e1d940e184dc813709a40ec86b501f614cc04d842d28d9026e13481d901361ad407d935b0542112405f86f7013a0e9491f806d0759076635a80fb04d214cc9ad82a105a2112437b809d05c614bc16a821f00a60d3c0ec421f804214cc10f42d58d6a0b5404e42e38d6a03ec9ad82a101a602fc04e83a5112e51b216ac939127648c448f42d1837606f4a3942a18d6a03ec13482a108de51b2150ce430cbd0a3e34b8e1084d31ad407d946d0d6a09a40f6423f9142264411f42698d6a02741d288830d6a02741d280fb1666454434b86ab0b8e261c8ed847d01e612dc1d6425188fa540c8ed41ed832a02741d2947883d31a540a384d30541049e0ca8697013a13e4586851d17a214bca648b9e81f703ec08eca33013903ee5fd8021149e22b449e809d0a664dcc5cf409d832a02748d280fb186e13ec34b8b0d130614745e840fb832a469401081e9063e07b40b28a51184a049c5e9811d06662e8407d8bfd06a2272426c81eb13bd04760b280211e461bdc2918a51155e159c08e8bfc824f07a418f81651e461bdc291861f067621fc7048225024e46a48d783230e3e10440c6820707cd07b60ca91a503d20c7c0f68c2504a230cc010852f174209a432e860514a20a3c0f5959f13910a3e010922914a10a2e1908b0e84d300845288287053627240f58c63087109465e98021171629420f6c697037107a60808b61124a2b32080c101037207a45874093854e024a0f4c51d21be2f4a0dcc021037224944fb41b9a40a06e40ecc92515d906e635584d7111a529a0cbca510a462ff4557811d935a1a4495c4101804219cc34b90eb173a294204ed1a5032a065c1288101161e04747aa8c251baa148c2e2809717422dcc04e8bd28203065412881b92452065c5878101023b574455741018006065c61981b9051e30940f481ed0ad22c3c12082dd054a4dbc17181010bd23a8c305860d24d61ca493e924d27b6047433382d105aa0a2c0d5411d8ad20472080cc3326de0a941478c2503d207b42b48241020204764b38bfc8203000c291888b0cce040419686db0db21ca438e81d9144618149ed82d105fa04720ecc1d924d609a416842e38b8a501c303939b271219442508352851f000c619888b0482160ca0a85232a4a4e6c152922926de4e2402181d703e20404196871684a306540cb91a5161e3bf44e4424b939252bc61241b98042065c0d4d1a514a1065e0cb802580424ee426b8925004a27dc9af8aec832f065c4c18021141614c44568904832f260c158419597fe06540c8cbd50042064452941958042294c4568531128106469f08bfe82ff09141248ffc82b300f46fc4115a1f6168c87140b7889a0562058c2c1011e062a054d39b00e90276298827280ef0b8c9b14075a82a148a039ca2711ce02244b9407196762d849bd8b7880df025c19b400b845e0eba001d1a5000601dc005806f0f3e461c3cd406f8042002c9b8807300ee1f943f0848f0a31002e005800300423b243c4400ba6e214a4001878d00de1ecc00586970a3a1e52037c0030a5601bc7a28ec90f1d01be0018ec90f361eac26686168017000c76487ae8007000c03980770a5a223c750853110b9000e005852d00de1a5c00185310a3a212a001c003001614cc298807700e201d484387bb1062) (ReplayFast.packedGroup 6 0x28542918b79214e2d2a10ac15f066d083e107899315f23d5419b420f804228545468241038a20b457c820f0dee3d54009852316f205ec0d08b4a841f07145b08ae5170107161aa81b98a5a06e2049c56d012506e648682a5037107062b6822683734d8c5af416b977e13940bd888d04ed02660108a9b13f90256117825900f2025404c837902d605a421341b1840604c20d5c13f1f2106965e18df482f706940bd8eec834b06c42958697034a06c40d581b9115a14b449441ab835606e20c8c6730cee06420dcc1a503621a5c0bd8673178e2e640dc834306a2165460341b98d2e14b4a3e89348363069434b869b0a4605ec4d681b103722f1c15284a517320d0c1a88c0725f64e2460a41b98d021a5c34d8523034a26b45bb86970ce606ac2c98bdc83631a5c34d8523036248d40dc81bb8ace15b462341b9834a1a5c4d682a50d0219c20d8cf5503621a5c0dc8c1929ca30da0dcc1b90d2e26b40bd86730666187c18f85fb07da06ec67b8c068377461c67b8c24837306c434b869b0a462f1c5f78bd30666340c18f41b18d2e26b40d2869b0a4605ec340867303620a940dc887917b906e65e38bd30a72191c4288501169608b4964846722ba0fdc8aa41b18d2e06940d58533293624d20d5d3e1034b1a5c0bd8021148a28dc0d28a5b0e1a289c01094810a5629420d2c697004228dc522848902f619cca4f41919ea61b147b0417b8d2e1762096c12d022505861c2813082a306940d8411988aa046209fd4fd0d9d0466010823d0815040646b81211431031e2d782c080e300840388537067a1a7c0a88165002604fc062854b037a031c51881010b261ce449290cb04ee04649b7930b04fa27c209fc33d02a2004c34b82c50e76031c80b8925027e035a0a8c07102a220147ed8ec11c4105460b080710382031423482af0e72153400c802f0a5a04e40a8859282c301c406994150ad601c410a855508fa011cab241178982367a051c43105e20bb46d84085a79e4ad2038c35b246e0a5c234833d0d3e160c323941503fe021408b83a5146205ec7aa85930b320f441ef83db0cb605843ec954100e2028c1a082c7279e48e40c89159222a35648338d2b054240b2038c11706b60a7ca39858700e1064666c85e10ede1bbc3af8d132232372a08bd2370b56045a0b0c21722c6355c3af8e0c822f045c06394150f960214234835b052e07fc91b829f067a140cac0806d02c202cc0c892390a5e220a0c8c599097632fca0e83e682c30d6c14f92370a06560403680c7282a1f2c042865b1eaa0d0491c83c305622d8c0a38efe822f0d6c14f9237018e50547aa8599279e140c4a6837108f90216234835b052e50540ff9237053e0cf434f85830c8e02147aa85990e4e072c96293cf0b0e008c0ce81b50a5a028c0b0820e810b02141ad8071018e466c0dd80c506220a5c31e846903225604ac184951d3a00cc25c8116832302140388502818f0cf41af93b880e350541ad8297053e11a4010833d055e28c491d80c7270a1a5c8ed93b902ca1b2c2c9820709ae25545ca859906860dbc492827703221d54038884f037106460b293b9067a0ba4011800f1ac232fa063c2c7246e028e7aa859907b62532042c46906b60a5ca0a81ff053e008419e864728e60e4c2c982071eaa48dc2cc857312aa135c0428a3109fe0f6c1b780a3072e196c4a684332396031c2968c7d0aba505432d83412472253421983a50d3e160c3238cbf0bc216f428b876d0ebe33541348ccc818f51cc1a09239018e1814010856503220dd408c855d26de547a0c8ca31074a51cc34f858302ba041c17381c503560d3c3c583bb288a4c940c841ab8a8232fc2d185e10ec616f47528f6f115e06aa173d47307061a7c65f85e10ed61da4379874105ce15041fa85a31eea33341ac88a70ef90b9ea39869f069e0b9c006875f19210b9e01087a90dd24994181936904ee048c4f84085867a11a41ad83931eaa25542c9867b0b3248dc103947307060a5ca0a81ff053e1a7c2c186470a06560425d8371014614a410781610a620bec96882e7078602cc04283f31e2e0b3483c43f387060ee41f340858706150465f83b901090f9e042854119c1083e1c1820e872748d4356420f87ce083c05984cf05da15041c943e796c60d3a1d7c2db23e10e4e69f83b9225d0d6ea0a835b0b310da6297950886b73d5491b866307b61974227833d06b60fec322835f8026140a1add2370cc60f6c1b8850286b30d6c6dd87df1b790d4e91c844085cf2d8c173434f9c0a34fc3af912e844f1a44113433d8b2e3d54191433b864616b219bc32303b7533414d81db053906960d2859f0b3a4182191c59319d219ec1918fff0ae611a48628eb086470c8c163856f064619ec44081d086470d7c2c9867b0ce63ffc16283230d9e0c346c58e430cc603b412d40b7816e06f4710432d8cba1b3471d86ca8647378c2a7432181fa3492063c70b018d0c5627b84ed17a50bc60108a3f26e22fe4498853117810bb62b0833c84ef008457589f3115a23d4a72852d15d90786102842a819f1a540a380ce819b469429180cd2a7e0782066c01300423d548d28469146e26cc5f58593054a15b49c4867b0ce6024c4d68a9f004614ac4d78929019a53ba0f0c0131eaa46941769235095651f40f0802305e209dc8ef8c1485e3477c4df42ed8042)) (q (ReplayFast.packedGroup 6 0x469415288b704d10b5e8d282d712ae00849b889fc85af14b48d2802529ca3052063d1a514e2031c2d842b185de304a156c17505ed0a862548056852f009429d89ca851f0c2454b4069855a01a2145c55106ad09f6647826f8a520092134c26f129209a4603426f80424dc452d42698042296c29893e117b9092e1b9826e847729bc60d93e117e108ce1198fc91fc20eac7df423384663f141d88fba84670ef41d38fce83d307a44de42279982143c6a342198a0e015a10bc59100ad083e34b8021094d07be00d8019003a065415c8d2683d30bc430989b881db00844fa80ed26e214cc47b40ed842e089c5808233130203b457f858d05e20a6c0e882250c0a1a4c582934303dd03b610c8afd044e2c0456e8233130200844fa820f042e0a6c0e8946d0c0a113c0f48b050d2e4ee411d84d701da48149fa827681db542451180ed2b2d07a62f186b503d1083e10b869904764ebc10791c9037108ee1a8834d04ee481402b423384322bf401094af13e9089e1138add0a5e092c13b422784322bf411380570ba60d349d7823315fd089e1138b0504322bf401089f5042e4ee427f823a844f180c10c8afd044e08ee13b83510ae108ce2e9823a844f119429491bb0049086610c8add042e01c4580822704664ee2125c02117f227d2113c21915ba3d5411388f7282a2bfc58282f1297608b62968024844f00849b889f4843300844fa853311ee16a42978276842f4694581420f80ae17542e985c916062c041788df115aa51b20fdc31101460eec24c853920c907b634a8ba883b7239c4f58c8f148906a625981cb1f51068652289350a162a9a0cbca45023e24d20cac01b003a1602093c52b0049047630f86ca80eb11a43fe4025804201d40128afb13ee4f842988276818f18244fe40b18b9a015a03ad393004a14c40f68074813b30c41914075a34a01d4093809c80eb031c03a8c25186e174c0588ba1069a4ebc11d8c32818f02c45d08075184a0d34063829b04b6020428d841c818f0084528824b00eb031c012811d18620c8c61b8c3301622e84093809d08c60b5c03a4127a7262c3a08ec127018e178c08e81db186d047606394150a462abc30383a30426094c58782872932194c2e6809c818f0094ab7807513922abc06381951eaa083a063c0250a622f4c4e480211eaa05ec0d08a5081371814307809a816314cc012c021023a02c403880c7032e292401281a8832f04740588071032e00940fd4197818e06549b8830324c224b2063c8f900424dc44fb40b1842e02c47aa811d0162469449f8197155e008452883231392031c14540b1a34a0084528893f023a191c612828b063a098c10c8bd3024a47fc0584219a34a309410c811c818f047c0634219863a0bf493886b524160274297852318e62e820d4d3930329065e01081a9023a469449f8197184a555c4488195013a1bdc2918c73174214bc5e983151975065e16e8021023a50542918219032a3d54619856d032e3d5419d801284332c445fe41279eaa30ca08ec11d043200849b889f7063a0bf41818195013a049ca398467271908668d28b0f186e4e4c04e947b09c22ff210bd1a5161d047647c9393023a24f2107c219186506860d08c3283f74dc449b41ef8d7a51141dd41c5804227e20d9c02114b906be2d1804082fb17141fc412b8946475a067c5b5260200c41ce40a986020d5a02bc0570256033c56c82b10a7e1a3c054817d09f61aec302860909fa2b4a0bec0a91be2135c551412b8042033c0be8a1726e2243c299817d019e285c9b8890f025616841978531036504aea0a805780ae2b44067939316e9015e0d78057019e166c0f784fb0ea2523417e88250256084c1d181af00ae4fc4569412b838a033c02b859b0ea213ec179867b0b26168409594cf0ca507be02b81c5019e166c14d946d03a2113c0f4d2b104a506be0678021142e06bc2968531013a4d845a641af819e06bc0108a16835f033c9b8890e80af015c0678021142e0a9456c86931eaa16840e281af09f6184c43c936f094257445a68a8f0a6214bc13941af9fe25744547405783d207bc09584fb0c1e1a2c0e2824103f6015c9c981ae83df3d542d041e98d16071406781d11fe2181441286bc838b07147aa81e8838b02a40f4807109f607140f78289019e00849f88a1726e2243c011876083df07140679393132907a62d080cf03d22c749c981c483d3071401080cf142e258c0f484fb025607ba0f4c021019e285c23c920f0c0a233432e41af8c1e1a2c35e86510d7606bc0fd865304da0a3a0e2c97b038a168401094af13dd0716054807109f6033c56c860f0d161af441285931eaa19ec95b8ad2819f0714054831f00e213ec010820f13de0a9429793b9158e135c158938103d2131c06741c5838a083e49280a8838b00844f781b997f209da0d9c583063e2d340d98570815346941aa8ad701520c7c40d40a995ae083c0548a8d1ea20d5a054c1c509f64dc4486820f042e30c45bc81b906c602a2107c993038a13ec7aa8b79044e083c54642279eaa4dc4011890c842f4dc4299890c841f222403a41c586aa083c10b831f17021a3c0e28b61054a08b45a5848b0ce1083e11382170b42083c2b4856716f21cdc291422d8a624dc44864227842e16844c98021295e285210bc82d041e08540e28b61104e008437b8f550026) (q (ReplayFast.packedGroup 6 0x1aac28180b300d204641d284010b0e01ac246864720d612d424d8343019a19fc15c801b03a60dfc2068043000f02ac1fa840d009a1a5c355806b194e005c0498027025a014410582790b1618ac2e082d10346140c059806902320e942008587091a191c0658437000e11ac195875b0eb249043a6838d0ada0192065c40d074a191c06590671fe6417c41984352505032e20683a50c8e038c21a80ca81c7071c23582670eb642747fe924b1065033602686970d5601ac013906b0126140c00b812d00e2014410582790b1602cc25a862b0b820b440348119074a10042c3848d0c8e06542c0837f03a61034066804381c6010c66c8cdb199a03fc2d18cbe81ff4a1c3a49241243a1d6c3f892ae808734546828d5d198e32346788d691aa60ca407f80430f79038e0718d5d087a354a071c437086a3542066c647009a01c400b809300a2100401386970d56140c096820b04f2162c059806920d612d40ca837f081a15941a18119074a161c035848d0156001c1fa8437086a417c065cefb1e920b34214910c8157038c1fa40078156001c235875b0eda32fc2c78478800f40bc8008ff72052099c00340aba2321bbc3ae846b07e9029e02686970d5a1aac0498503040e17f2049c017009a1a5c0498f4d08923e5c45f4093815612dc02680270d2e481400b80a728e6475404940aba7720132053c04d0d2e1aac25b804d051a009c34b9205012748fc02b852f04a208ca034c1650d2e01c40138021200e0b6c27384b4802f14b402680930d2e4814028852b00d201c40108c7d014e005c0158079001e22643cb837f1d121c3c00684131cf5029e0268093014e0e7c053804d0d2e322457a40a7809a1a5c3558ad5009a1a5c049920500a2152c295806905a2009c293867d0bae121c36782fd0d56135c9c28663050e081c1f283430636129413b4093809a1a5c2d586aa80fb481c08940698d2e008411e85b680a30594026c06905ae0144026807d0ce6088203ec0cb03fa024c03e87648127032c118861f0bf614ac04986c708a64fca049c11d00fb14a40bd404d80a201a416b861f015601a416b887f00a201a416b8421009901a60b3807d00d201441739353072d01f60108051014d01a60b38051004e01042b685e30042004c0bd807d062a1364034407d8026009c020856d00420a9c349809300fa0332049c027008205ec049407d878601f424f867082cf0144010802700820fdc1a782a5295e09a400980cd03ce0d02028c29b00a20a7209dc0270e3e032c339857f02250146010810304d2009c38f873b03fe077c06582d7299a014414380a7295e0e5c17f831a814f0fdc18a940107f10146013871f0e760144a66813b020607fc0ef80cb05ae010432e860502ce09a491481eb014d059e32e860505ae0084013804109b20e8a053c42b017a08b2028c13b004e1cec0ff801b0e3e014414d872504a9014601080270e3e040c134873b03fe077c065813b0036029c0b387c503b205ec903848705ae01440d841d989b2134c0398ddc836306c41aa834f29ce0d020d8c0271a1601020d0d2e30541059e0108529034104ee297873b004e07fc38f810302f600a419681df01960b5c0ee802d027611cc96f82030fa204c4295822a827705ec90382c5005209a4018802d0e76009c0208057073a248c2e4816702760bf49d8851682cf06c4331413b82f61b3c23b854b0935040e01384691a89032630285ea804f009c28e407f9ffa372c122900a80fb4dbc18a4027804e087c9c180c903b223141008102804f1894064821f0d3648142cd80210c8e01f400b802700f201fc007813b293a1e5c7288e891d36397c006824703ae059a10fc28724160bf423786f681931bdc10f86250176032423e865a843f1bdc28e82871612482c17e821f08df0c6c237451d8c4a197228dc42703d610aa283c507299911862308056857b0af419d45078536141a28cc30d02f605ca28bc31d04ed142e18e84188a0f08bc16b832304d215a410982d7290e17aa280c43117f2109a27eca2305ad068601294e50341133e29484ce89f750540204269a34a09a20edd1a503b5026e8d2809a834346940d0413da34a04f20cbd1a5032d06ee8d281ba80e7469403944f9a34a17d207dd1a501f513de8d285ee85ff469417f4411a34a104222fd1a508bd13b68d2854684bb469412e44dba34a16121c0d1a5070113668d2942689274694249436da34a0db2269d1a52bd50d2e8d2834a899f469461d44cda34a333a263d1a50bb512ae8d287d48953469452f44a3a34a1fba250d1a50f6112568d285dc88f346942f04475a34a217a237d1a51041118e8d28bc688b7469460c4451a34a2a9a227d1a5148911368d28a7e887346945954431a34a2e3a215d1a51345109e8d28a26884746945cc4419a34a2b9a207d1a51771102e8d28918880b46944ad43fba34a234a1fcd1a514010fde8d289ea87e7469451b43e7a34a177a1e1d1a513650e5e8d28988872746944f04379a34a1f321b9d1a5165d0dbe8d28c6086c746945dd435fa34a2b121add1a518390d668d28bf286ab469454a434fa34a25da1a6d1a515850d068d28a9e867b4694403433ba34a29c219bd1a511fd0cce8d288ee865f46944af431fa34a26fa18ad1a512e50c268d288e685f7469449a42efa34a24a2176d1a517dd0ba62e4805685cf) (ReplayFast.packedGroup 6 0x10416b84270946113ca8b80250b4e549402b82130e7214b40f2406587ee019419d407da946113a03cc06b0b620cec03c82d72292113a035c33b0a0e01aa03cc33b09460a14035c06507ed01a6232842680cf000480740659906113a02cd445089d014611793430eea4d6c075805100b20cfc052830b0586035a02cc30d055901463ba935b0a5a4d0c0758273004208bc0288f611ae655ac30280d702ea0bdc17e84f70d7a0cbc19d949b06b10146143815f04d208bc33d85771ea605f414a83ff277e17fa026cd7d0b3209a2021d0c1255a49ea01cc0430071011e20783630a7e51148a483810c0a1a0c16b4043a6e2102a01ec07f007a377c1218dee807b05fc1cc40398042109a018c021067500a607980010052196410382030d5a1acc33983e10a5e267402385292576540c16380250f7e1514869402981e600a41f08368805346ac01086b307fa14a41028a6b0f22012408293d70a5e14c48028471005e041c20181cb0002153401880290a823f942628eb680631534012846d006200e4813902b0a1e3cca01cc1cb049236ea018c1cb0a9a0a5c7e640298052168c2778f17098a45f2014cecd099613047654007805200c40038f02806316742774029822e3c0c2619160800f138c261859f22bd00060038000802f0eb402b401387c60ea402b40078026001ca364013802e004c0bd8029005714a42084029802e004c34b8508804f0f0402b4017800e005c32d80270c5600f200bc0070cb6198c00986c5002e001c43f86970cee008c01382f3090a081c0324017802605ec33b8675000e21fc01180271b0a14a425f810b0cb600c42884013800e21fc0138021175a00a433d82b528b20b14331802b040e1ab42c98013002e21b2015c00710fe008c162866300720a7c01482b7004e010c01580791e1a39dc04f8361003a0582021c007058a196c013803c807322642e5402b804e00a433e807d041a12cc010800710fe008c0158d6100520adc1838663053e196c15a945900721b24a8780171d7900e60c9804c805700a415b8307000e198c33d8593053e0b1443f80270cfa01f41518bad004604c401595e3009900ae098887f0cb6009c32386c91cc20e9427f838500d200ac75e80b70a960264098899b004216f401c80670dda1d8c0288043076e014c07e812880a3186c1f38e44808701649c44029800e21fc0149459058a198c7ff829f118a01341868170805311a400386630052001c43f8023004e0a7c02683390086014410182070d5a01962fb81cb002206bc7d04051805a00840988f3b00a20fa48d684b3075d010e014804d000e21fc011852f0cb6146402140518062006c0418f3a809b1b2c367830d1d79010e018801b05e61bf4740403d8e5611fc02b4007800e009c01e8bad02260ad4021830d04f60bd2021c027022600a419682c5020605cc23b8f5b1d7e03cc02b80cf1e760eb201ec0070276009c38f8677007a05ec011873b03fe00b400b82f90a5205e201ec007004e00f433b8f2718dd00f69ad8007004e0cb432c871f04a5001e003830d007a112c19180430a662fd40b488830cee0bdc36682130c0a1964028804d05ad014635583e1041501365118268808700f4003830d01a60134297888300a2196402180f080a30c342258323004e1974129860504260194a39805080cb181401386c3240a014602082d7037617aa026c007061a00f40bd86cd0d9e19642a58535085e096a01ec007061a031401e8659065a010e36886771bc500f6003830d01a2089414e82d11725005e18680d1172606f4a254007800e03543168bad061605ecad186d0800f001c1128e0901f23bd2003c03d000e005c20f820a802f00f400b80f90415005e16b800708ee009c0208f5b1d7a035c77a9503213641b408686cb05fa005c0bd403d800e11dc7ad802701e63af406b8ef52a06426c128810d0d96010416b82fd02f641b400bc529004a0fbc2854007804201ec03c80bb001e3c8c9ad8023000e073400b84a309420a9467982be802f1a5c35583e10221001e791800f0176009c0108023039a082c059800700261374048879720763912009c00f00820b5c1348379094615b41594007804201c400984a308ea526c2504001804e0084323804d00e21a5c00b802501260144200812d03de04dc316862b0232170422482d1218e08fc35580070482010c989865900ca0e941f0847307b600040e18039014e00f413380a70f4602ac166806a81573a9c6698eac814f3dec7b88f6b1ede098c669406b9f5a334c7c5403d9efa16fc7c04039999a325c1668cd48003000466d8cb30a1e3382000c241004e191c01c806b00023de478e850f1ee9000643a8001007a168c6f5406b9f321e647b585a305e100e612080210c8e01ac12b819f00723dcc43a8f8e807300f401c8e7080d704e40508b710e0213d46dd4065809a1a5c35580930a05010ea368007814e013434b86ab004e01c400b809300a2123409684010c8e082c281806b0b0e09e41d2858b0c56046405985c100d20b44055906b096a019495e840d000e010c66681d51995001e0268071002e024c20080270d2e1aac281812d041609e42c580b300d202ac83584b500ca4af41a1858700d6001a055c04d0d2e00845db8d6b07c9019602680170d2e024c013812d004201c4028820b04f2162c31585c105a2)))) (q (q (ReplayFast.packedGroup 6 0x2549cb86cf0d9a14dc302936901790256179867705ee05a4a8781ab008d020e023809505ad01ee1b180f70be21062023c22d013a01ec023822f229e0bdc33d82fd1ec218142ab40478a0e0b5c2998047013a103c1f7807304d215a4041866f2739011e299809d01360b5ca74842329d2191c023409b813a01ec11782f701360bf42ab40838106116a03dc11902ba01ec04e90a316160fb412582d68233141c2998047084502f6298932508610276283822d0a66027416b836307de461c1ad409d813a08bc17b82fd06e6533c18d409d804a14cc1b1809d0212156c1ad408d88aa023204ec46506dd01ce04e822d1862008416b80430a665054020856d00e60534211407387de02f43038072822f43b416b41139d123a5c2878e2c81bf4dbc2d840dd81be0374731411186760494197410b884e047c20540f7881e18241b140e79ade0f3466440cb81963f247f080bb19b9032e07380cb019a338a073ccd9018a3f3a03ec3f5197e03140668cd880cf37ec85582492031013ea398a1f00fa034480e403983961fcc1ea8db711a100d601c80350d3212dc35540398072019c02782690126117422d809904de54ac22d406780720f6c1e780670a5e1204073933d006a11741a180f7084609bc29882fb27420c7c50282d72b8a356c09e40f78072019c1ed826f0a5e03dc099901d016314e42728fe480e7461c22d406781a601cc0a491ab0a62019a039d1ab01a601cc91c84410a62474a039c3db0a1100e6000852f0072220c76084cf0a6206a2033c1cb09661fa425d93f880730dac2978039006a0084134847106ba11741a1826f1b6656ec16b85690b1e281428d4039806a0dac1348531085a0a6c12b865d26ee084c30284fc806b00d401c804f04d20084104853102fa1014456845a807314c40008039006a0dcc010833b00820d0c0338269139e4d4c1c9850706bd019e000832f08ba0d0c1b884f306c64e841c94039806a4e4c039810b06e2013c279810b00ce00841a1803901620c5427c936e8073042c03380388163019c22e93a1066d01ce01a845d06860dac08880410a5e09a405880210a5e09a42b38531083a163c03981eb06da4dba058c0210ace02c2088c03506d609a40be8531085a096c086c287053613b2058c51b0b1d00d601a845d0abe09ba01ac10d006a02c42388001068603b417881110042291c4e789c126a60744298829b155210b412b8d5b25610446076830319fa09ba086c03500e200040108117021a4dc4298892e821b000408688ad022502c601a807108ba008405880010222045e4fc8a5d298228f2088c001022203b49c98c08822300040a38099021a2074089410d915a4984181853111f502c617482f1000202c453288ad0a62254a058c099275500d6872803507ba14bc1ed93b90266404c18b845d1d8248e41a3839501622cb407684e50a7e4ff2058c3030392306a027c36b24b500d632380350162024c23d83710042295417888ad0a66086201ac64706860f7429783db06d604cc80993b9062e04442e2810d16462ecc0108a65009e00d49a98abc809f314c0278776806b2c8c3238531006a254c4eb81eb0112093a086c5c52772191c297813320260c5c347810d0c12046457194b1022e1264298803511fa2dac4c24117822e1afa08cd3ef022f0bc42a2826e821b17149dc86470266404c18b83d7022e17c40864117822e0c0c8968d4302ae4dba08bd44501d904469dc8111022e2c6c58991e101d9045e9dc81172726310a08bd3b927e24dc4089c531129504460e2802103664fc452a410d804227ea085c04105d209a2084c53b0a720d6a081c1030212049a081c0ff0612109c039818b021209bc227804b179652d40814109a9ca113a081c33b0002136a07fc00b000216c40818427179603fc137804a8207049c07fc04303b503f61d2849481f30e9423c40f1874a0e32075c3a50715038e1d2839081af0e941f34057870e015a067c3a700ad03361d8805681970ecc02b40c7877e015a062c3cb00ad02ee1dc8056816f0f1c02b40b3877a015a055c3ab00ad029e1e28056814b119c02b409f8712015a04cc4e100ad024e2e98056812314342a9408d8a1a101a042c50d081100960b7802481071a34a544081aaf2021203fc345021101f6000868680f300fc046406b800204ba032c16b17bd0146abc841a809b168c2494043808614ac012804d089e012ca40404d8a5e010e02182d7084e013401283ef230e113a026c051009a09a4213800b000216c429484d30eed014600580010b62109c028804b17950146213804305ae013e1f7826e809b13ec213800b000216c402182d70c0e01441f98465017a0094a9282130a5a1c4412c804f01020132028c00b000216c402182d719f2437c02b40438016014402186051baa057c02cc427000216c4104877080a3025c0054043801606441178f610bfe19ec2be82f9012e0df4365400b801601ac2d8400b8676191c02880c70086576c1fb852b0015014619d804300ca002c1fb805100b20cea032c52b00850146900809a80870144012833b00ca0b5c021860f0082375c1f6945f089d019619d8025095e113a028c6050087009403e833a801714a402882d7001609a419d856907e6113c244868d0ce20a8c021400b80ca16c4a0a800a80cb0854032400b80ca01e419d86470016) (q (ReplayFast.packedGroup 6 0x4aa42f2809c808f0104018831f08560e4c24785450d1a1aec28991a10c0a0fb408b403180d24e4c023804b065e002c1ad8031072604ec13e835e80630904025803080d3011c039813b089a00841fc804b00d101ce134839700ee01cc226802124a60fe203bc269008e0dcc0218419066e0e5c07694450c0a01dc22e8465087200841fc81eb1222318a03bc28101d900c603b8043008e0cbc1c98363011200c417e824d0426061c0ae82df00420d7c16a82bc80ef011c03b831d06e500c60238393006209a203bc00b063a2d02018c1eb006101a66368336808f010c020404584de002a021c52f0015007e06891f8801701a4064801f0576012c00584ab26dd002e00f8bf9003e002c021804500ee010404b8047078501de021813b1dfa0f0a022d229003d010e9a98340803f03ec010804b01fe3bf418a400b8086007c04d804b0016007c03b809505ae01ec04186090089020e9b2835e808b0494160808306020c1419e93630286046c15484e90cda01142f483270dbe05dc913927d25de19a40c493c90d75020e35e866926c501ee16b832f0666102c172812680ef0b5c034800b00f604ec16b808300ee3bf418f40839dfa0e4a03bc6092946049a00fc07705ad002e16b807701360b5c0258bcd05ae0dcc197808306be007c1c993650015020e1b9813b07260a24275821329364c4429e833a80ef0d645e6827680d3008403481b907f101a6025806900422fe4081406980d200841e182ef082a0fca034c001027601a41ac9557068101a6000813b004203fc03480bd24fe1142034c02101fe475c000802101fe02a4088405983860242021c5050bb2008402184cd0272072c72040438a66010602c8069008601048eb85310215010603b804100b200840b0844e80ef09bc034c043012a0a9c010804b099a0afa020c0210086000420785b100d20bb422d8d71298a477c134834325f64e8c16b81c1008101a613780010086116c647804b080901660258021084e010c636840a808701a413780590106008403b804300024dbc26d813704b901a601080f700b201a4041830881ef0434034804302520fec20582fb02660b5c0a48041119203da0a4c1a5066d04ce1f792a9273614dc19b804111824c42086c06900b20004041840480ef00840814069804200049b8844f00d2157a02cc05929ca114202cc22d004205241fb404783d603da021c05905ae010c1aa804708a24dec1164047866600840a683f68087010c02380770217000401084c703c6065a03bc0470042042a021c02126de010a02cc10d02ca01646ea815f04d201dc0be813280ef016401080430002101421c807705d9059602c8272821b04341aa8001069a11440b0c4e51e81053608f802126de0fda086cf55004204341fb822d029309bc199949b06810436134822d1baa04cc0be810d268504ce0108043268609cc143810d26de195c099413fa03a04fc2a1413d8a720bc2005c021001504ee0108043008e4dc41979393066d04de15d936f1dfa12aa099c431024a102a088c11106b104be1899344825b3d648bb850f22d102ee6468e91017639f2095cee521de055469692471f4904766ae850f1acd046654191d70269037e7ef8fd30a1e3caa064c0210096136c01080de817b0ccc0928340812b0084081804b823214c401080bd000205ec094804b07e609dc176811d0aa20a2c04a404b817a08b4298802101924c2c1f6811915d20b5c61c804102520004520804b02563d5413486131ae104a611685310106032408c834109be290205ec22d019202f408c84f1148102f608c85310192020c116834104ee0d6418080bc823b119417641198a6200842998500817b1afc65586bf0cce02f2064c0c90a6e14c40bd86cf05fa0084000822d023214e4041844f08a20d5c07641198a7203b422d9311063d0326084822c817b468428986c10c0a573416b409b80422fe41fc4083808e55bc039c531008e00841168059004603241348083017a026c2c781eb00e5026e336809b023102f604180210a6609a405e84d282330cec0f582bc80d301a42d84033806608d48a3860108aa36ca07dc02107f103de7aa8268804b009417a40c9808e14cc21585310786008c7aa826906a208b42458847094902f602382bb093a08b424594af0856117ca70409b8aca19941144095a6220f0a041c047078600841f9805906b208b40118f5504d214ec0418ae1116d020e023822d00b20f0c1ac88b7054619a416482f480e7011c0118f5504d200841f9822d091614cc213802107e6012ca5e4059845a011c011809507da14c4254808300e618142998f5500b101ce0208001004243b4134809b22f201cc18a409b872e10e446483f8812b14c402384a90a26000404a853901f502568c380ec80b30104010826922f20162041c53102f6011c01195d518720fb411684a90a2614dc0418cb105d64f12041c0470a6208b40118c3902f614cc4798db280e700040108efd0b61011e299804701060084021800100e6025411682690ad225c422d8423082e118a04ac09505fa01cc13480830ad20084021826f12e20c7407640958a66025404180470042010c039809b017a009417a86770d9902f613482130ad23a8c1f7809d92e2108a04dc07304d2020c2b480950426032204ac07304d2020c2b4804705ee0bcc0ae80250cee) (ReplayFast.packedGroup 6 0x3a3c22292151d26389496b807b859a39aa03ace911cfa02040708e4f00763344373924f00ee01d42cd80d71cb6192c7428e93066201ec72e84251aa901ee90d92e880eb001403a8e4e80ef00147278e9101fa166c03ac0870e3e475c2dd8e5c809b002c038800500ee398c2c18e910d52323403d8e7d0176020407e804d0b36167472b8e9300ea124431d408181c21dbc3778cd10076393a03dcc8d1d2201ec0538e75282a47ca03dc00b00e201dc73185831d2232341e892fb1cea3804376876301fa03e42cd864b1d2618ec22c8d990c7e55e41fa40559d1a053c02a4077a82a160c748800500f6020464682011cae393c7aa803b03aa026484291c51d26167c03b80fc813300141008e571c9e075401d8241052607c438c876f01fa01342cf8e7d04d63a4a040c207000901ee0028207013101e60f0800a80cf03d4040405582ae38fa01bc30313c5005618182768013027446c400580423e940028055002a16e48e8812a800b002c01080151a5a00147d293cf029e3b942dc815521de13fc2739383070900167d2800b21c243cc002859d21ea168c00882830b3601e40079385279e111c0388663006e0dec7724005802a01e487083e521e6003c69680670b060d9c07e87690ede1d04377800501e2002403d8cd11bf603647d287390b260204074818f06e9001600590f3002a01e4033858301fa1dbc377876b0e0e0f941b3818121c24e1469680b5015e110c21e8cd121e243a4002854326ae058c7a3407983963e92033c0371dca01560a78fa4806f002c0c0801507d213fc0108d2d028216e47d2819909ce3cbc6fd840d01b600dc982807a802b3e9400580ef0b86072c9e795790df2321c0c08015036e06d47728f4721e2433c02a819927aa399c0a990ef0e4e0f6486d90e1064a132c22180eb07761d0c16e92fc80ab37ec02a803f203101560058dfb190e3b9402a86f9036a433c0db90f1279e03bcabc80151e8e068c0e581810b860324008820321e640648558d8700ce4b0403c8263034e205c37890f52112191c0df84470b6a1eb4aa040c9990e3b9437c81b5059a433a05ec925001502c64c1800a815b002c27f8012813b09dc04e94c1001602b44928276815b027445682e28153008451c82a50f520afa04ec02126e228aa04dcbc500022f2204cc0bb1d2232348f980a71ce9025e0298701015633cc722409580161a5c18c8a1e81234e14005408988ae4072041c22d11d101fe29d822c80f7036c66840778ed21dbc91286ef255e02b46684073a706002a034c02d04e90186230805b92ca266445688c6808b0114023805b00c2029c08e8cc680c344ec2878f4e80b703140598226808f011c06280b31a99011e6b380a7228101160738deb018e04b2020c12302b500e652189ff298229ba019c59b0c8e060c4cd83d1113e0f6486690c90642433a014c0ab014e34a2013c12f135d004e005852f0a6209bc35986ab27721a642a181cb00520114009804120260f5c424803901da0bc401393931835009e013860f181227045cd85c505b1009e7f68f9b0b8a016a009c00b0d5614c40e586990026009c1f5872b097a011a009c00b0a5e14c435586b300521a64339867704de164c1028069002600cc039800b27721aac014869905e203b4302867704de0c7417e82f505e605740e78c03068630243098c1a8073072c058403380164ee4298826f0396150c05883110065004e00586ab0d6614c40148045040e14bc64581cb04de4ee42a1867700264b4491d810503ee018491c8039005a034411b80731b9e0eeca834013801614c40e5826f2772150c009831100e600ce1dd89a68027002c35586750a5e14c413786770d3200a433986b30b2608140348f690042011401983fd00264f5c16585fb00fd00ce00586ab0cea14bc298826f0cee1a6401486730d66164c10280691ed201141038c8b068612f41ae8d850066057403b848f0a2a001c09e407780164ee42a182f103d2054483285ed0562028c976853b29bd00ce00584bd0d5619dc7ff8531039609bc9dc85430d3219cc29795871d0200cc16394f300e60bc40a8906520da143c2ac8f2c80e7002c29881cb04de4ee42a180b080d3002c9dc854307e226740098e7f043602fc108928b268a0bd40fd402980161acc014866300d2081c0134069801600a433186b3040e01ca014c00b0a62072c13793b90a8600a425e80688053002c01080770d561a6433b86b3277214c41fe83b50a9206841038049005219749eb810701da01ec13f8f851d0101ee07682f907760c7203bc00b0a620114359407380161aac34c865b07d21164395404b917e04fc970901c808b011400581cb097a09bc29793b90a86012c034d1ab011600d42588fe725a2044c0ab80e68097002c355869903960874013872b008f034c1a94045801614c4297802100860ed43558699043a0682021c6b30015010600582af00e211ea018c5390a76291a013c00b0d561a64013400b8062002c86f804300161424688804108f60d2c29881cb1fb90106005804109e600c2020c021008e010402184188083011c1fc80ed081a01041b9804b0089011e005826f0016010c0238531020601cc025806880e7002c298841505f5012e02081092946012c8c24069891e002c020803102120d8c8d0948105ae207c04c404b87da00c430290ed05ae))) (q (ReplayFast.packedGroup 6 0x571c0588b3900be4f5403480230b36014c0598f771b7e3e4c7b1804b1f0d014e0158055016200a404395c727aa01a4011859b00be3dc47c08f5d1f1a36e4025c74504be075c00740298a6214bc0158081097209bc058802b000211ec0e58029015e02d402a804b017e0364029821b00f9014e000847b0396085c9ea8053009e08648a14029805602c405a800100aa0d0c014821701ae4f54297826f009602fc06c82652b36025c035c04f04323f82005c26f00560154035804b0386002a014c02b000201544788028816302c401540b99fbe3fa40598fc280571e04056801315aa00aa023c047197d00ae00984d700420c44298852f097212dc05c802b00d2198c2b18119009e047c09a40b9806e23ac147811f08c238fa053c5431fd221cc02640a58042029c052860f0c0a27fc07682cf0cb5029e18180a50c1e181401088df069102969c980b90b4a1a2c05286b9059a029c26a80ec814b4e4c152868b05a603b405284c90d7d0296052856723e9029e076848f091209bc13b40a58c1e18149c980a5162e196c22e80a681734e4c07682a503d9029e0e480ec814b4e4c307861500e23d545924005843a001203cc07900090246a6d8004810f0814002407580ea0012034c2070009017603380b880a30f9410b404d8a762f62011c023039500ae015804d0166031c6a0404d9a76029c892402ba20634d406291088047008c6b6803a804700ec9e78533045a008c06d804d017640746e34023845a00ec01584d700ce0174011806901760144012405d8a660244a36822d007600ac26b808700b902460ce853311da0d1a043c03b00e7135c05e948101d901a6034878b0a2d01a6010855d269a14ec29c8123148d0136010802b09ae013202ec021009b03ac2b14043a62225a2019d3e101d900b631c84570131009609f808680231184073400580860134002814f020a00ac03980210022009409e822d0c3638d2012c005029e48547d44011800a07dc0168073247203440ff801100ba034c0178385242a0454012853904590096012800100860134002923b247207dc016807301a207fc019814f020a00ac01080e31c690176021804d000a48e4012807303ee00bc01680d103fe006491d800105e200cc02e83ba809b01cc002899d00d207da014c04b01e9009600281f7021e00bc016923901a603440a7923b015e4b44026806703fe190c1c282f5031a12647ce4005800a01cc01484690b3209d401282e080530014039804308d21abc2cc402583fe030410d4005800a0094014808381da531c13b4029a7260092002c781008600ac039802907e200148d58fa11f3e02ac7d5400580e6010c015802907e200147d08043005603347d540298042010c01593f912f23e7c014800501663eaa014c021008600ac9fc89791f3e01cc44f80291f550096048802480c7029400084610a5e2e5a012c02501ee01cc031802501ee010c2818c0905d21e047d54063813e051c7708ea9279e0e82012c043004200ac04880250083291c51c9555271614e4041402581e2010c01580210122135c07c8bc926c2013418e867700820bf41dd802500c6072c0b640f9808600ac0788091028e22b49f0892b193a01347548aa129ca19dc070802481ef01cc021802101ee00ac178809117ce4f8453240f780e602441788043028e140c75481ad1dd214e413740f181e203b207ac001024e11ea078c0910042280c456890101df539411640eb81d603a623280ef01d22e449f08b9a81df286c51494c113e103ae01c823b01d34e4c0dc40e7814a2682071c7a9060610ec090827681c34a2c96940078622001a035c8bf01a601aa01bc037198a280a003c0a309320eec0039064809f118405289168017013c00540dd841e002a06dc58d001501c6038800a81b30b4400540d78b86002a064c36500150146028800a80d701ac00540bb8892002a05ad23f001502be6cc800a813b287c005409989ba002a043d473001502069dc800a80f7472400540778d56002a03ac6a90015019e34c800a80ab1a5c005404d8d5a002a00fc53b1835003629d8c0880073a44005801f1cfa000c00683d31c9e0f641fe8e751b2a162474684e503e5000e00f8e7d191a000c053806680070154001872b279e38fa001c0031cc6323400f8e7d07a239d470086e70dda493c3b180751cae013403b4075800607d410540558006398c646801f1cfa166c01d83d11cea3804376876301fa01362c48e4e807737c4005401f8006398c1c1801f00ea02ea00fc00b0706000c7318005040a003472b8e4f04c2168c69c87230e961dbc07e80d70b12191c3258e751d260f7c9dc8e8d00760bc407186990866110c111801f1d1d00ee26284c11c4a4854747400d800a081472b8e4f03aa000c73182611d224f5400680dd04920e3c749800f2bce1c0c2cd932f1cf9003e01f82490e3a4934372873503e2024c38d4003801600141008e571c9e3a4401d86e7244a50dc749800f03aa081c646807b247207dc90a923b034600b47478e6b000609b402a843f255e1aa402685e71d0a166c2f9946480f700141008e57040e38941668e6b1eae0fd201dc00f000a081c6468e4f00763a4466881590176019e73a903d01a64f3c91c83f4801f0014748800f0402395c06c8e3f00ce4b4c03d8e2480eb3a441f28e7d191a01d472b84d1092e) (q (ReplayFast.packedGroup 6 0x1049c980030002280c0028082801301c40014007800a02a2001c021000a000c0038123001600245e480ef0f5100260028003000e048c13b831d000a001c00181230029001e00480030016001400880e3000e005c5234009800a000c0058011001e00343d480092982236a008c00509e21394515400d800e291c347807f0d7d001ea40822c80070014005936f0042000c003801109e200340e581391c8a004c1388017860603b2009ca6f120e280a006c021002213c411691d9001a29ba008c005002a28e2006c021001a158c2328533060628a2006c02113fa27fc501822d29d214cc4f84007800a0034001800b000e0b1ca1480e126de00844fe8039045a01640088a3909e2520452340118c123faa006c0050016001c00182c7285203849b78021027200242788e451c8e003401c4007800a004c9b780210022000c005800709ae00e40cd8fb70a6600340748fb922963ec2006c6490ac5001e00280210026139c579800b020a001c0119579279e111c0ff83852596028a003c0050026002c006800326de008400881050072139c5799315072a01a404380490f0e3ac401d863b07aa29ac9a0800680274dbc01080110016005a001d36f001600840018311006e00440098017845a00c42a18e6e80274dbc001802100160c4401b8011033608b401885431f6900460028139039638da007ca0324c203b2001c005001a002c010800f05260a6419a806f0eea19ec15b8d730dae12040758002801f4d0c006c021000a0034008800f26de0c0c02194c100234dbc0058005147249fc523400f8042002c9b780388017001400580bd001b03b493f8276801700140058021001a001400780210016020426b822d024e2f2c080400f800a048c05e8276801b08b437d400b80e60202002c781001e019c03d85310026004405f80d3000a002c1cd89750a5e00742d988830142006400680d9002d003600c8011017e004c007807b01a6002c81e852f0a620e6c00e80a100ce220c4ba85b304de1cb400287810a8600340234019801e01ec00880d3001640f4297888304de1e0400085430172004405f8013001e01ec069800b207a14bc298839b003a0284033888312ea16cc137872d000a00fa00bc01707e9002e0028011001e019c03b807b0a5e220c01640058022034c05f80d10a62003c03d800b00d201b4297801b003a0da400280870736017439e95c5062500462978010802f004c298800f00f61e040278cbf018a5042008c02b002e14c4007806700ee01ec01087810052002c13784b7006a007c02893d50122009433f85790af615dc0428027003201b40608239005e016c00881f8805f003c03d805127aa1e0401e8145015603347df4025801e021c39e401f84de14c4007806700f600a4005872d008a4f54048802f268a007c0128c3900962a2c533404b8a6209bc022802f268a003c03d802b27aa0244044872d006a005c00980210f02037c027813500c2047c148401f801e019c03b807b008a00ac9ea826f01121cb425b80170f0202e4006c00f00ce01dc25b93a304de01ec3c08539003e003404980a6805f003c03d8019005e360a022c26f0112003c03d872d00ce01dc25b802b002e004c29880210f0201140ae92d107ea013c09a811f030900d6007806700ee12dc1378017002614c403d878100d2014439680350112026402292d1268a00641558047007f0f240264035801e01ec00b806700ee12dc028872d04de14c48c68459005e40749a280448057005c298800f00ce01dc03d800b00e20004064852f04de0ddc331865b0a8602340348627008a01444ba82b72689005e007807b00ce01dc015800101921efc13784d723b1004e0078067097201da007c017015a004c01a8069001d00d607993ea801f00d400980ad27aa005c1d08781009600fc7b18f931f9236fc043800e807f004c05693d5002e0e843c0800b05ba03346dd8f5f1f1e35fc01f82490c9e021c7b991cf04c207542dd808f19460e3c7c1840d1f8e1cbc7e8404b802602b49ea801707421e047f08fcf1f323d9c6e280cf1f8a086c04380c11ef6198c0a591811fda027c0318642806b004c05693d5002e0e843c08087133a00d47f08fcf1f323d9c6e28f311ef63ae421b80e5007e09840ea918100ae328201ad3d50f0200d47b18f931f9236fc007cf7704c20754007882e806b4f543c080b7016603346dd8fbb1f963d7c7c7803f049212ec32780870e02205c1308f72802f02b429880130f02030c069806d0436566c9ea83f10b320064297826f00d24d141b4809708f601aa009c00b04de02b40098075002e1fb48a8872d23e639841d082b7008a034c2989344802f004c00b802d896e014200bc017005702b48724017815a1f2c015878125a2005c0658035005a12c2015c26f0002150c056802b22a21cb48f98044805709bc0008543015a1e0400b80cb011600d47f48fd90a1e3cc200bc0ad0f02005a014c675095a01da005c029001600ac2988081039602bc02a8021009600a486f84a700f200b49d1400b9eaa002a016c4bb0059012e06a80d3061e0272016c07d006a32fa014c02b005212dc040402980560004058804b005200b48728130805b00ac01680dc809700a401580230b3602c4000806927aa021c029804b012a120a029cdc51ef63e648c08f66809700ac02a8029010e) (ReplayFast.packedGroup 3 0x42003c9c980010042002c001864717f20012000c0210016001c00180db000200249f0801280131a54010800b0012000c00087a526de123c116801680130084004800b001a2fe4008400da726003a003c007001a09c4178400d800e0084005801b001a005400e801928cd007600d800d002a14cc1168bb3027a290200dcc1109ae0202003c021000d0016002809a803300142e74017800a1ea200ac00517cd004e0028bec80230014032400f800a09dc019800a801b0004001400780162fe40028003000209dc0068bc901de001a006c0a50be1002e00280030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36124 : (runProg 6 (evenMask 217) (s36124,get4 s36124 0) p36124).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h27 h28 h30 h46 h48 h54 h58 h61 h64 h76 h82 h84 h91 h96 h107 h110 h112 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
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
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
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
  have good : Claims4 f s36124 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4400,(R Z7507 u82 82),(R u1 Z3 1)⟩,⟨(R u84 Z1001 84),(R Z5350 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1914,(R Z5802 u107 107),Z1914,Z1914⟩,⟨(R (R Z2770 u118 118) u125 125),Z7003,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z247,Z4632,Z7637,Z247⟩,⟨(R u71 Z1172 71),(R Z5520 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2080 u112 112),(R Z6733 u16 16),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3018,Z7155,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z396 1),(R Z4990 u96 96),Z7770,(R u1 Z396 1)⟩,⟨Z1557,(R (R Z5622 u96 96) u107 107),Z1557,Z1557⟩,⟨(R (R Z2289 u107 107) u112 112),Z6811,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3386,(R Z7276 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z652,(R (R Z5238 u96 96) u107 107),(R Z7851 u116 116),Z652⟩,⟨Z1764,Z5707,Z1764,Z1764⟩,⟨Z2556,Z6892,Z2556,Z2556⟩,⟨Z3868,(R Z7426 u16 16),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4464 u96 96),(R Z7536 u82 82),(R u65 Z25 65)⟩,⟨Z1046,Z5368,Z1046,Z1046⟩,⟨(R u110 Z1952 110),Z5824,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2854,Z7044,Z2854,Z2854⟩⟩,⟨⟨Z295,Z4686,Z7674,Z295⟩,⟨(R Z1232 u96 96),Z5550,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2145,(R Z6754 u28 28),Z2145,Z2145⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7182,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u12 Z453 12),Z5015,Z7787,(R u12 Z453 12)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5645 u96 96),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2334,Z6836,Z2334,Z2334⟩,⟨Z3505,(R (R Z7297 u16 16) u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z699 u94 94),Z5265,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1816 u107 107),Z5730,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2621,Z6912,Z2621,Z2621⟩,⟨Z4092,(R (R Z7446 u16 16) u28 28),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4548,(R Z7589 u28 28),(R u1 Z42 1)⟩,⟨Z1076,(R Z5386 u107 107),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z5855,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2875,(R Z7078 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R u71 Z321 71),Z4730,Z7727,(R u71 Z321 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5583,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2194,Z6771,Z2194,Z2194⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7209 u82 82),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z493,Z5035,Z7809,Z493⟩,⟨Z1706,Z5664,Z1706,Z1706⟩,⟨(R u48 Z2408 48),(R Z6854 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3642,Z7344,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z749 71),(R Z5284 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1832,(R Z5756 u107 107),Z1832,Z1832⟩,⟨(R Z2664 u116 116),(R Z6942 u16 16),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4224,(R Z7464 u16 16),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4586,Z7613,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1135 7),Z5409,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u48 Z2041 48),Z5872,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7122,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4947,(R Z7749 u28 28),(R u7 Z340 7)⟩,⟨Z1464,(R Z5602 u96 96),Z1464,Z1464⟩,⟨(R u48 Z2247 48),(R Z6790 u16 16),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3325,(R Z7250 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z620,(R Z5195 u96 96),Z7829,Z620⟩,⟨Z1744,Z5685,Z1744,Z1744⟩,⟨(R (R (R u48 (R Z2479 u16 16) 48) u64 64) u176 176),Z6871,(R (R (R u48 (R Z2479 u16 16) 48) u64 64) u176 176),(R (R (R u48 (R Z2479 u16 16) 48) u64 64) u176 176)⟩,⟨Z3753,(R (R Z7405 u16 16) u82 82),Z3753,Z3753⟩⟩,⟨⟨(R u65 Z854 65),Z5312,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1862,Z5779,Z1862,Z1862⟩,⟨(R Z2692 u20 20),Z6976,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨(R Z4279 u107 107),(R (R Z7481 u16 16) u116 116),(R Z4279 u107 107),(R Z4279 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4416,(R Z7513 u82 82),(R u1 Z7 1)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),(R Z5354 u107 107),(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨Z1922,(R Z5806 u107 107),Z1922,Z1922⟩,⟨Z2827,Z7010,Z2827,Z2827⟩⟩,⟨⟨Z267,Z4640,(R Z7647 u28 28),Z267⟩,⟨Z1197,Z5526,Z1197,Z1197⟩,⟨(R u57 Z2086 57),Z6741,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z7161 u116 116),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4997,(R Z7774 u116 116),(R u65 Z421 65)⟩,⟨(R u27 Z1566 27),(R Z5627 u96 96),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6817,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3445,(R Z7281 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5245 u96 96),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1773,Z5712,Z1773,Z1773⟩,⟨Z2576,Z6896,Z2576,Z2576⟩,⟨Z4059,(R (R Z7432 u16 16) u116 116),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4484,(R Z7547 u82 82),(R u65 Z29 65)⟩,⟨Z1053,Z5372,Z1053,Z1053⟩,⟨(R u110 Z1959 110),Z5828,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2858,(R Z7053 u16 16),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z302 7),Z4700,(R Z7683 u116 116),(R u7 Z302 7)⟩,⟨(R u57 Z1244 57),(R Z5558 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6758,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3107,(R (R Z7192 u16 16) u28 28),Z3107,Z3107⟩⟩,⟨⟨Z472,Z5019,Z7791,Z472⟩,⟨(R u1 Z1672 1),(R Z5649 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z6841 u28 28),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3521,(R Z7301 u16 16),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z720 7),Z5269,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1820,Z5740,Z1820,Z1820⟩,⟨(R Z2635 u179 179),Z6926,(R Z2635 u179 179),(R Z2635 u179 179)⟩,⟨Z4104,(R (R Z7450 u16 16) u28 28),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4558,(R Z7593 u28 28),(R u65 Z63 65)⟩,⟨Z1088,Z5391,Z1088,Z1088⟩,⟨(R u71 Z2007 71),Z5859,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2884,(R Z7083 u82 82),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z326 71),Z4927,(R Z7733 u28 28),(R u71 Z326 71)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z5588 u96 96),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2202,(R Z6777 u116 116),Z2202,Z2202⟩,⟨Z3257,Z7221,Z3257,Z3257⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5045,Z7814,(R (R Z540 u76 76) u91 91)⟩,⟨Z1718,Z5669,Z1718,Z1718⟩,⟨Z2441,Z6858,Z2441,Z2441⟩,⟨Z3649,Z7364,Z3649,Z3649⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z5290,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1836,(R Z5760 u107 107),Z1836,Z1836⟩,⟨Z2669,(R Z6950 u82 82),Z2669,Z2669⟩,⟨Z4244,(R Z7469 u16 16),Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4592 u107 107),Z7618,(R u84 Z183 84)⟩,⟨(R u7 Z1143 7),Z5413,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u48 Z2050 48),(R Z6716 u16 16),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z2941 57),Z7139,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4951,(R Z7754 u28 28),(R u71 Z362 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5607 u96 96),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u12 Z2251 12),(R Z6795 u82 82),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3352,(R Z7254 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z628,(R Z5199 u107 107),(R Z7835 u116 116),Z628⟩,⟨Z1751,Z5695,Z1751,Z1751⟩,⟨(R u57 Z2512 57),(R Z6876 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3793,(R Z7411 u16 16),Z3793,Z3793⟩⟩,⟨⟨Z873,Z5336,Z873,Z873⟩,⟨(R Z1869 u116 116),Z5783,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6981,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4296,(R (R Z7486 u16 16) u116 116),Z4296,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4432 u96 96),(R (R Z7520 u82 82) u116 116),(R u1 Z17 1)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),Z5359,(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨Z1928,(R Z5810 u107 107),Z1928,Z1928⟩,⟨Z2832,Z7022,Z2832,Z2832⟩⟩,⟨⟨Z271,Z4644,Z7656,Z271⟩,⟨(R Z1207 u20 20),Z5532,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2115 121),Z6745,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3032 57),(R Z7165 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z428 65),Z5006,Z7778,(R u65 Z428 65)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5631 u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2313,Z6822,Z2313,Z2313⟩,⟨Z3488,Z7287,Z3488,Z3488⟩⟩,⟨⟨(R u110 Z682 110),Z5254,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1790,Z5716,Z1790,Z1790⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6900,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z4080,(R Z7438 u16 16),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4515,(R Z7561 u82 82),(R u65 Z33 65)⟩,⟨Z1062,Z5377,Z1062,Z1062⟩,⟨(R Z1973 u118 118),Z5832,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2863,(R Z7069 u16 16),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z309 7),Z4708,Z7701,(R u7 Z309 7)⟩,⟨(R u121 Z1270 121),Z5572,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2166,Z6763,Z2166,Z2166⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7196 u16 16),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z485,(R Z5024 u107 107),Z7795,Z485⟩,⟨(R u65 Z1692 65),Z5653,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R (R Z6846 u28 28) u116 116),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3545,(R (R Z7305 u16 16) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z733 71),Z5274,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1824,Z5745,Z1824,Z1824⟩,⟨Z2656,(R Z6933 u16 16),Z2656,Z2656⟩,⟨Z4116,(R Z7456 u16 16),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4571,Z7598,(R u65 Z70 65)⟩,⟨Z1105,Z5395,Z1105,Z1105⟩,⟨(R u71 Z2016 71),Z5864,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R Z7093 u82 82) u116 116),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z330 71),Z4934,(R Z7737 u28 28),(R u71 Z330 71)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u155 155),(R Z5593 u96 96),(R (R (R u27 Z1363 27) u28 28) u155 155),(R (R (R u27 Z1363 27) u28 28) u155 155)⟩,⟨(R Z2213 u171 171),(R Z6782 u16 16),(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7227,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z548 12),Z5049,(R Z7821 u116 116),(R u12 Z548 12)⟩,⟨Z1729,(R Z5674 u107 107),Z1729,Z1729⟩,⟨(R (R Z2450 u107 107) u112 112),Z6863,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3666,(R Z7375 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z5300,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1846,Z5765,Z1846,Z1846⟩,⟨Z2677,(R (R Z6957 u82 82) u116 116),Z2677,Z2677⟩,⟨Z4260,(R Z7473 u16 16),Z4260,Z4260⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4614 u107 107),(R Z7625 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),Z5417,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2062,Z6720,Z2062,Z2062⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7145,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z366 71),Z4978,(R Z7760 u28 28),(R u71 Z366 71)⟩,⟨Z1490,(R Z5612 u96 96),Z1490,Z1490⟩,⟨(R u48 (R u12 Z2255 12) 48),(R Z6801 u82 82),(R u48 (R u12 Z2255 12) 48),(R u48 (R u12 Z2255 12) 48)⟩,⟨Z3372,Z7262,Z3372,Z3372⟩⟩,⟨⟨Z637,Z5204,Z7843,Z637⟩,⟨Z1755,Z5699,Z1755,Z1755⟩,⟨(R u121 Z2538 121),Z6884,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3800,(R Z7415 u16 16),Z3800,Z3800⟩⟩,⟨⟨(R Z887 u20 20),(R Z5341 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1893,Z5787,Z1893,Z1893⟩,⟨(R (R Z2745 u61 61) u181 181),Z6986,(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩,⟨Z4310,(R Z7492 u82 82),Z4310,Z4310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4439 u96 96),(R (R Z7526 u28 28) u82 82),(R u65 Z21 65)⟩,⟨Z1032,Z5363,Z1032,Z1032⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z5814 u107 107),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2850,(R Z7032 u116 116),Z2850,Z2850⟩⟩,⟨⟨Z290,Z4676,Z7661,Z290⟩,⟨(R u84 Z1220 84),(R Z5542 u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2128 121),(R Z6750 u82 82),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3046 121),Z7171,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,Z5010,Z7782,Z440⟩,⟨(R Z1605 u91 91),(R Z5641 u96 96),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6828,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3496,(R Z7292 u116 116),Z3496,Z3496⟩⟩,⟨⟨Z689,(R Z5259 u107 107),Z689,Z689⟩,⟨Z1797,(R Z5723 u107 107),Z1797,Z1797⟩,⟨(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),Z6906,(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122)⟩,⟨(R Z4086 u107 107),(R (R Z7442 u16 16) u116 116),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4536,Z7569,(R u1 Z37 1)⟩,⟨Z1072,Z5381,Z1072,Z1072⟩,⟨(R u7 Z1986 7),Z5836,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2868,(R Z7074 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z317 7),Z4722,Z7715,(R u7 Z317 7)⟩,⟨(R Z1282 u91 91),Z5578,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u110 Z2175 110),Z6767,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3231,(R (R Z7200 u16 16) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R Z489 u76 76),Z5031,(R Z7801 u116 116),(R Z489 u76 76)⟩,⟨(R u65 Z1700 65),Z5660,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u48 Z2402 48),Z6850,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3551,Z7323,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z742 71),(R Z5279 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1828,Z5750,Z1828,Z1828⟩,⟨(R Z2660 u116 116),(R Z6938 u16 16),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z4204 u96 96),(R Z7460 u16 16),(R Z4204 u96 96),(R Z4204 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4579,(R Z7603 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z5405,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R u71 Z2022 71),Z5868,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2914,Z7107,Z2914,Z2914⟩⟩,⟨⟨Z334,Z4942,(R Z7741 u28 28),Z334⟩,⟨(R u84 Z1435 84),(R Z5597 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u48 Z2243 48),(R Z6786 u16 16),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3319,Z7242,Z3319,Z3319⟩⟩,⟨⟨(R (R (R (R u12 Z569 12) u16 16) u28 28) u140 140),Z5053,(R Z7825 u116 116),(R (R (R (R u12 Z569 12) u16 16) u28 28) u140 140)⟩,⟨Z1738,(R Z5678 u107 107),Z1738,Z1738⟩,⟨(R u48 Z2459 48),(R Z6867 u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3690,(R Z7390 u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z823 1),Z5308,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1853,Z5775,Z1853,Z1853⟩,⟨(R Z2688 u20 20),Z6968,(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z4274,(R (R Z7477 u16 16) u116 116),Z4274,Z4274⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4620 u107 107),(R Z7630 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5512 u96 96) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2075,Z6725,Z2075,Z2075⟩,⟨(R u121 Z2961 121),Z7149,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4983 u96 96),(R (R Z7764 u28 28) u116 116),(R u71 Z370 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5616 u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u48 (R u12 Z2260 12) 48),Z6807,(R u48 (R u12 Z2260 12) 48),(R u48 (R u12 Z2260 12) 48)⟩,⟨Z3378,(R Z7270 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z647,Z5234,Z7847,Z647⟩,⟨Z1760,Z5703,Z1760,Z1760⟩,⟨(R u121 Z2547 121),Z6888,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3824,(R Z7420 u16 16),Z3824,Z3824⟩⟩,⟨⟨(R u84 Z944 84),(R Z5346 u96 96),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1903,(R Z5792 u107 107),Z1903,Z1903⟩,⟨Z2764,(R Z6995 u28 28),Z2764,Z2764⟩,⟨Z4384,(R (R Z7502 u28 28) u82 82),Z4384,Z4384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4404,(R Z7508 u82 82),(R u1 Z4 1)⟩,⟨(R u84 Z1002 84),(R Z5351 u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1919,(R Z5803 u107 107),Z1919,Z1919⟩,⟨(R Z2771 u125 125),Z7005,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z261,Z4634,Z7639,Z261⟩,⟨(R u71 Z1174 71),Z5521,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2081 u112 112),Z6735,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z3019 57),(R Z7156 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4993 u107 107),Z7771,(R u1 Z398 1)⟩,⟨(R u27 Z1560 27),(R (R Z5623 u96 96) u107 107),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6812,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3388,Z7277,Z3388,Z3388⟩⟩,⟨⟨Z657,(R Z5239 u96 96),(R Z7852 u116 116),Z657⟩,⟨Z1765,(R Z5708 u107 107),Z1765,Z1765⟩,⟨Z2560,Z6893,Z2560,Z2560⟩,⟨Z3966,(R Z7427 u16 16),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4466 u96 96),(R (R Z7537 u82 82) u116 116),(R u65 Z26 65)⟩,⟨Z1047,Z5369,Z1047,Z1047⟩,⟨Z1954,Z5825,Z1954,Z1954⟩,⟨Z2855,Z7047,Z2855,Z2855⟩⟩,⟨⟨Z296,Z4688,Z7675,Z296⟩,⟨Z1235,(R Z5555 u107 107),Z1235,Z1235⟩,⟨Z2151,Z6755,Z2151,Z2151⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7185,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u12 Z456 12),Z5016,Z7788,(R u12 Z456 12)⟩,⟨Z1659,(R Z5646 u96 96),Z1659,Z1659⟩,⟨Z2336,Z6838,Z2336,Z2336⟩,⟨Z3506,(R Z7298 u16 16),Z3506,Z3506⟩⟩,⟨⟨Z705,Z5266,Z705,Z705⟩,⟨(R Z1817 u107 107),Z5731,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2623,Z6916,Z2623,Z2623⟩,⟨Z4100,(R (R Z7447 u16 16) u28 28),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4550,(R Z7590 u28 28),(R u1 Z43 1)⟩,⟨Z1077,(R Z5387 u107 107),Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z5856,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2876,(R Z7079 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z322 71),Z4732,(R Z7728 u116 116),(R u71 Z322 71)⟩,⟨Z1317,Z5584,Z1317,Z1317⟩,⟨Z2196,Z6772,Z2196,Z2196⟩,⟨Z3254,(R Z7217 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u27 (R u12 Z496 12) 27),Z5042,(R Z7810 u116 116),(R u27 (R u12 Z496 12) 27)⟩,⟨Z1712,Z5666,Z1712,Z1712⟩,⟨(R u48 Z2411 48),Z6855,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3644,Z7347,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z751 71),Z5287,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1833,(R Z5757 u107 107),Z1833,Z1833⟩,⟨Z2665,(R Z6943 u16 16),Z2665,Z2665⟩,⟨Z4232,(R Z7465 u16 16),Z4232,Z4232⟩⟩⟩,⟨⟨⟨Z141,Z4587,Z7614,Z141⟩,⟨(R u7 Z1137 7),Z5410,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2042,Z6713,Z2042,Z2042⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7123,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4948,(R Z7751 u28 28),(R u7 Z341 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5603 u96 96),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u48 Z2248 48),(R (R Z6791 u16 16) u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3326,(R Z7251 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z621,Z5196,(R Z7830 u116 116),Z621⟩,⟨Z1746,Z5686,Z1746,Z1746⟩,⟨(R (R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64) u176 176),(R Z6872 u116 116),(R (R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64) u176 176),(R (R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64) u176 176)⟩,⟨Z3754,(R (R Z7406 u16 16) u82 82),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z856 65),(R Z5327 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1865 u116 116),Z5780,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2719,Z6978,Z2719,Z2719⟩,⟨(R Z4280 u107 107),(R Z7482 u16 16),(R Z4280 u107 107),(R Z4280 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4419,(R Z7515 u82 82),(R u1 Z13 1)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),Z5355,(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨Z1923,(R Z5807 u107 107),Z1923,Z1923⟩,⟨Z2828,Z7016,Z2828,Z2828⟩⟩,⟨⟨Z268,Z4641,Z7652,Z268⟩,⟨Z1202,Z5529,Z1202,Z1202⟩,⟨(R u57 Z2089 57),Z6742,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),Z7162,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4999,Z7775,(R u65 Z422 65)⟩,⟨Z1594,(R Z5628 u96 96),Z1594,Z1594⟩,⟨(R (R Z2294 u76 76) u112 112),Z6818,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3446,Z7282,Z3446,Z3446⟩⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R Z5246 u96 96),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1787,Z5713,Z1787,Z1787⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6897,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4060,(R Z7435 u16 16),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4504,(R Z7549 u82 82),(R u65 Z30 65)⟩,⟨Z1054,(R Z5373 u107 107),Z1054,Z1054⟩,⟨(R u110 Z1961 110),Z5829,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2859,Z7062,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z304 7),Z4701,(R Z7692 u28 28),(R u7 Z304 7)⟩,⟨(R u57 Z1245 57),Z5561,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6759,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7193 u16 16),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z473,Z5020,(R Z7792 u116 116),Z473⟩,⟨(R u1 Z1675 1),(R Z5650 u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z6842 u28 28),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3522,(R Z7302 u16 16),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z722 7),Z5271,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1821,Z5741,Z1821,Z1821⟩,⟨Z2651,Z6929,Z2651,Z2651⟩,⟨Z4111,(R (R (R Z7451 u16 16) u28 28) u116 116),Z4111,Z4111⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4559,(R Z7594 u28 28),(R u65 Z65 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5392,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2010 71),Z5860,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2885,(R Z7084 u82 82),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z327 71),Z4929,(R Z7734 u28 28),(R u71 Z327 71)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R Z5589 u96 96) u107 107),(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨Z2207,(R (R Z6779 u16 16) u82 82),Z2207,Z2207⟩,⟨(R (R Z3258 u125 125) u128 128),Z7223,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5046,(R Z7815 u116 116),(R (R Z541 u76 76) u107 107)⟩,⟨Z1723,Z5670,Z1723,Z1723⟩,⟨Z2443,Z6859,Z2443,Z2443⟩,⟨Z3651,Z7367,Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),Z5291,(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1837,Z5762,Z1837,Z1837⟩,⟨Z2671,(R Z6952 u82 82),Z2671,Z2671⟩,⟨Z4245,(R Z7470 u16 16),Z4245,Z4245⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4602 u107 107),Z7620,(R u84 Z186 84)⟩,⟨(R u7 Z1145 7),Z5414,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2053,(R Z6717 u82 82),Z2053,Z2053⟩,⟨(R u57 Z2945 57),Z7140,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4966 u96 96),(R Z7755 u28 28),(R u71 Z363 71)⟩,⟨Z1484,(R (R Z5608 u96 96) u107 107),Z1484,Z1484⟩,⟨(R u12 Z2252 12),(R Z6797 u82 82),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3353,Z7258,Z3353,Z3353⟩⟩,⟨⟨Z631,Z5200,Z7837,Z631⟩,⟨Z1752,Z5696,Z1752,Z1752⟩,⟨(R u57 Z2515 57),Z6878,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3794,(R Z7412 u16 16),Z3794,Z3794⟩⟩,⟨⟨Z882,Z5338,Z882,Z882⟩,⟨(R Z1870 u116 116),Z5784,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6982 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4304,(R Z7487 u16 16),Z4304,Z4304⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4434 u96 96) u107 107),(R (R Z7522 u28 28) u82 82),(R u1 Z18 1)⟩,⟨Z1023,Z5360,Z1023,Z1023⟩,⟨Z1931,(R Z5811 u107 107),Z1931,Z1931⟩,⟨Z2834,(R Z7025 u116 116),Z2834,Z2834⟩⟩,⟨⟨Z285,Z4646,Z7657,Z285⟩,⟨(R u84 Z1209 84),Z5539,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2117 121),(R Z6746 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7166,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u65 Z430 65),Z5007,Z7779,(R u65 Z430 65)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5638 u96 96),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6823,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3489,(R Z7288 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z683,Z5256,Z683,Z683⟩,⟨Z1791,(R Z5717 u107 107),Z1791,Z1791⟩,⟨(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R Z6902 u16 16),(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122)⟩,⟨Z4082,(R Z7439 u16 16),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4520 u107 107),(R (R Z7562 u82 82) u116 116),(R u65 Z34 65)⟩,⟨Z1064,Z5378,Z1064,Z1064⟩,⟨Z1977,Z5833,Z1977,Z1977⟩,⟨Z2864,(R Z7070 u16 16),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z312 7),Z4712,Z7706,(R u7 Z312 7)⟩,⟨(R u121 Z1271 121),Z5574,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u110 Z2169 110),(R Z6764 u16 16),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7197 u16 16),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z486,(R Z5025 u107 107),(R Z7796 u116 116),Z486⟩,⟨(R u65 Z1694 65),(R Z5654 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z6847 u28 28),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3546,(R Z7313 u82 82),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z736 71),Z5275,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1825,Z5746,Z1825,Z1825⟩,⟨Z2657,(R Z6934 u16 16),Z2657,Z2657⟩,⟨Z4119,(R Z7457 u16 16),Z4119,Z4119⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4573,Z7599,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z5396,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R u71 Z2018 71),Z5865,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7097 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z331 71),Z4935,(R Z7738 u28 28),(R u71 Z331 71)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u155 155),(R Z5594 u96 96),(R (R (R u27 Z1364 27) u28 28) u155 155),(R (R (R u27 Z1364 27) u28 28) u155 155)⟩,⟨(R Z2214 u171 171),(R (R Z6783 u16 16) u28 28),(R Z2214 u171 171),(R Z2214 u171 171)⟩,⟨(R Z3263 u125 125),Z7232,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u12 Z550 12),Z5050,Z7822,(R u12 Z550 12)⟩,⟨Z1734,(R Z5675 u107 107),Z1734,Z1734⟩,⟨(R Z2451 u112 112),Z6864,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3668,Z7377,Z3668,Z3668⟩⟩,⟨⟨Z811,Z5301,Z811,Z811⟩,⟨Z1848,Z5766,Z1848,Z1848⟩,⟨Z2678,(R Z6961 u28 28),Z2678,Z2678⟩,⟨(R Z4262 u96 96),(R Z7474 u16 16),(R Z4262 u96 96),(R Z4262 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4616 u107 107),Z7626,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5509 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2068,Z6722,Z2068,Z2068⟩,⟨(R u121 Z2955 121),Z7146,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4979 u96 96),(R (R Z7761 u28 28) u116 116),(R u71 Z367 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5613 u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2256,(R Z6803 u82 82),Z2256,Z2256⟩,⟨Z3373,(R Z7263 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z638,Z5206,(R Z7844 u116 116),Z638⟩,⟨Z1757,Z5700,Z1757,Z1757⟩,⟨(R u121 Z2541 121),Z6885,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3818,(R Z7416 u16 16),Z3818,Z3818⟩⟩,⟨⟨(R Z888 u20 20),(R Z5342 u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1894,Z5788,Z1894,Z1894⟩,⟨Z2757,Z6988,Z2757,Z2757⟩,⟨(R Z4372 u96 96),(R Z7494 u82 82),(R Z4372 u96 96),(R Z4372 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4440 u96 96),(R Z7531 u82 82),(R u65 Z22 65)⟩,⟨Z1038,(R Z5364 u107 107),Z1038,Z1038⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5815 u107 107),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2851,Z7035,Z2851,Z2851⟩⟩,⟨⟨Z292,Z4679,Z7667,Z292⟩,⟨(R u84 Z1221 84),Z5547,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2131 u107 107),Z6751,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3055 121),(R Z7172 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z446,Z5011,Z7783,Z446⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5642 u96 96),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u110 Z2326 110),Z6830,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3498,(R (R Z7293 u16 16) u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u110 Z691 110),Z5262,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R Z1813 u107 107),(R Z5724 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2613,Z6908,Z2613,Z2613⟩,⟨(R Z4087 u107 107),(R Z7443 u16 16),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4539,Z7572,(R u1 Z38 1)⟩,⟨Z1073,(R Z5382 u107 107),Z1073,Z1073⟩,⟨(R u7 Z1987 7),Z5837,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2872,(R Z7075 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R u71 Z318 71),Z4724,(R Z7721 u116 116),(R u71 Z318 71)⟩,⟨Z1288,Z5579,Z1288,Z1288⟩,⟨Z2177,Z6768,Z2177,Z2177⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7203 u82 82),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R Z490 u76 76),Z5032,Z7803,(R Z490 u76 76)⟩,⟨(R u65 Z1701 65),Z5661,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u48 Z2404 48),Z6851,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3613,Z7326,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z745 71),(R Z5281 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1829,Z5752,Z1829,Z1829⟩,⟨(R Z2661 u116 116),(R Z6939 u16 16),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4215,(R Z7461 u16 16),Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4582,Z7604,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),Z5406,(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R u71 Z2023 71),Z5869,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7112,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4943 u107 107),(R Z7743 u28 28),(R u7 Z335 7)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),(R Z5598 u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨Z2244,(R Z6787 u16 16),Z2244,Z2244⟩,⟨Z3321,Z7245,Z3321,Z3321⟩⟩,⟨⟨(R (R (R (R u12 Z572 12) u16 16) u28 28) u140 140),Z5054,Z7826,(R (R (R (R u12 Z572 12) u16 16) u28 28) u140 140)⟩,⟨Z1739,(R Z5679 u107 107),Z1739,Z1739⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),Z6868,(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,⟨Z3691,(R (R Z7398 u16 16) u82 82),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z849 65),Z5309,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1855,Z5776,Z1855,Z1855⟩,⟨(R Z2689 u20 20),Z6973,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z4275,(R Z7478 u16 16),Z4275,Z4275⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4627,Z7631,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5515 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2077 u112 112),Z6726,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z2962 121),(R Z7150 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z386,(R Z4985 u96 96),(R (R Z7766 u28 28) u116 116),Z386⟩,⟨(R Z1499 u125 125),(R (R Z5617 u96 96) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u48 (R u12 Z2261 12) 48),(R Z6808 u28 28),(R u48 (R u12 Z2261 12) 48),(R u48 (R u12 Z2261 12) 48)⟩,⟨Z3382,Z7272,Z3382,Z3382⟩⟩,⟨⟨Z649,(R Z5235 u96 96),(R Z7848 u116 116),Z649⟩,⟨Z1761,Z5704,Z1761,Z1761⟩,⟨(R u121 Z2548 121),Z6889,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3825,(R (R Z7421 u16 16) u116 116),Z3825,Z3825⟩⟩,⟨⟨(R u84 Z947 84),(R Z5347 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1905,(R Z5793 u107 107),Z1905,Z1905⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6996 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨(R Z4387 u107 107),(R Z7503 u82 82),(R Z4387 u107 107),(R Z4387 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4412,(R (R Z7510 u82 82) u116 116),(R u1 Z5 1)⟩,⟨(R u84 Z1004 84),Z5352,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1920,(R Z5804 u107 107),Z1920,Z1920⟩,⟨Z2825,Z7006,Z2825,Z2825⟩⟩,⟨⟨Z262,Z4635,(R Z7641 u116 116),Z262⟩,⟨(R u71 Z1175 71),(R Z5523 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2082 u112 112),Z6739,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z3020 57),Z7158,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4994,Z7772,(R u65 Z415 65)⟩,⟨Z1562,(R (R Z5624 u96 96) u107 107),Z1562,Z1562⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6813,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3390,Z7278,Z3390,Z3390⟩⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R Z5242 u96 96),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1766,Z5709,Z1766,Z1766⟩,⟨Z2563,Z6894,Z2563,Z2563⟩,⟨Z4056,(R Z7428 u16 16),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4476,(R Z7538 u82 82),(R u65 Z27 65)⟩,⟨Z1049,Z5370,Z1049,Z1049⟩,⟨(R u110 Z1955 110),Z5826,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2856,Z7048,Z2856,Z2856⟩⟩,⟨⟨Z297,Z4692,(R Z7676 u116 116),Z297⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5556 u107 107),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6756,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7189 u16 16),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z459,Z5017,(R Z7789 u116 116),Z459⟩,⟨(R u1 Z1663 1),(R Z5647 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2339,(R Z6839 u28 28),Z2339,Z2339⟩,⟨Z3517,(R Z7299 u16 16),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z716 7),Z5267,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,Z5738,Z1818,Z1818⟩,⟨Z2632,Z6920,Z2632,Z2632⟩,⟨Z4102,(R (R Z7448 u16 16) u28 28),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4551,(R Z7591 u28 28),(R u1 Z45 1)⟩,⟨Z1079,(R Z5388 u107 107),Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z5857,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2877,(R (R Z7080 u16 16) u116 116),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z324 71),Z4921,Z7729,(R u71 Z324 71)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),Z5586,(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨Z2198,Z6773,Z2198,Z2198⟩,⟨Z3255,Z7218,Z3255,Z3255⟩⟩,⟨⟨(R u27 (R u12 Z499 12) 27),Z5043,Z7812,(R u27 (R u12 Z499 12) 27)⟩,⟨Z1713,Z5667,Z1713,Z1713⟩,⟨Z2413,Z6856,Z2413,Z2413⟩,⟨Z3645,(R Z7356 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z754,Z5288,Z754,Z754⟩,⟨Z1834,(R Z5758 u107 107),Z1834,Z1834⟩,⟨Z2667,(R (R Z6944 u16 16) u116 116),Z2667,Z2667⟩,⟨Z4236,(R (R Z7466 u16 16) u116 116),Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4590 u107 107),Z7615,(R u12 Z152 12)⟩,⟨(R u7 Z1139 7),Z5411,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u48 Z2044 48),Z6714,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2939 57),(R Z7131 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4949,(R (R Z7752 u28 28) u116 116),(R u7 Z344 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5604 u96 96),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u48 (R u12 Z2249 12) 48),(R Z6793 u82 82),(R u48 (R u12 Z2249 12) 48),(R u48 (R u12 Z2249 12) 48)⟩,⟨Z3327,(R Z7252 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z623,Z5197,Z7831,Z623⟩,⟨Z1749,Z5693,Z1749,Z1749⟩,⟨Z2507,Z6874,Z2507,Z2507⟩,⟨Z3756,(R (R Z7407 u16 16) u82 82),Z3756,Z3756⟩⟩,⟨⟨(R Z859 u82 82),Z5332,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z1867 u116 116),Z5781,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2731,Z6979,Z2731,Z2731⟩,⟨Z4283,(R Z7483 u16 16),Z4283,Z4283⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4420,(R Z7516 u82 82),(R u1 Z14 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),Z5357,(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z1924,(R Z5808 u107 107),Z1924,Z1924⟩,⟨Z2829,Z7019,Z2829,Z2829⟩⟩,⟨⟨Z269,Z4642,Z7653,Z269⟩,⟨(R Z1203 u20 20),Z5530,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2093 57),Z6743,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3030 57),Z7163,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z424 65),Z5000,Z7776,(R u65 Z424 65)⟩,⟨Z1595,(R Z5629 u96 96),Z1595,Z1595⟩,⟨Z2295,(R Z6819 u28 28),Z2295,Z2295⟩,⟨Z3447,Z7283,Z3447,Z3447⟩⟩,⟨⟨Z679,Z5247,Z679,Z679⟩,⟨Z1788,Z5714,Z1788,Z1788⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6898,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R Z4071 u96 96),(R Z7436 u16 16),(R Z4071 u96 96),(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4508,(R (R Z7550 u82 82) u116 116),(R u65 Z31 65)⟩,⟨Z1056,Z5374,Z1056,Z1056⟩,⟨Z1963,Z5830,Z1963,Z1963⟩,⟨Z2860,(R Z7066 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z305 7),Z4702,Z7698,(R u7 Z305 7)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5562,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u110 Z2163 110),Z6761,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7194 u16 16),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z476,(R Z5021 u107 107),Z7793,Z476⟩,⟨(R u1 Z1677 1),(R Z5651 u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z6843 u28 28),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3524,(R Z7303 u16 16),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),Z5272,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1822,Z5742,Z1822,Z1822⟩,⟨Z2652,Z6931,Z2652,Z2652⟩,⟨Z4114,(R Z7453 u16 16),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4567,(R (R Z7595 u28 28) u116 116),(R u65 Z66 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5393,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2012 71),Z5861,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2888,(R Z7089 u82 82),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z328 71),Z4931,(R Z7735 u28 28),(R u71 Z328 71)⟩,⟨(R u27 Z1358 27),(R Z5590 u96 96),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2210 u171 171),(R Z6780 u16 16),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7224,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5047,Z7818,(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1724,Z5671,Z1724,Z1724⟩,⟨(R (R Z2448 u107 107) u112 112),Z6860,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3663,Z7371,Z3663,Z3663⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z5298,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1838,Z5763,Z1838,Z1838⟩,⟨Z2672,(R Z6953 u82 82),Z2672,Z2672⟩,⟨Z4248,(R Z7471 u16 16),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4604 u107 107),(R Z7621 u116 116),(R Z189 u76 76)⟩,⟨(R u7 Z1146 7),Z5415,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2057,Z6718,Z2057,Z2057⟩,⟨(R u57 Z2946 57),Z7141,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4975,(R (R Z7757 u28 28) u116 116),(R u71 Z364 71)⟩,⟨Z1485,(R Z5609 u96 96),Z1485,Z1485⟩,⟨(R u48 Z2253 48),(R Z6799 u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3357,Z7259,Z3357,Z3357⟩⟩,⟨⟨Z632,Z5202,Z7841,Z632⟩,⟨Z1753,Z5697,Z1753,Z1753⟩,⟨(R u57 Z2518 57),(R Z6879 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3795,(R (R Z7413 u16 16) u28 28),Z3795,Z3795⟩⟩,⟨⟨Z884,Z5339,Z884,Z884⟩,⟨Z1871,Z5785,Z1871,Z1871⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6983,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4306,(R (R Z7488 u16 16) u116 116),Z4306,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4435 u96 96) u107 107),(R (R Z7524 u28 28) u82 82),(R u65 Z19 65)⟩,⟨Z1025,Z5361,Z1025,Z1025⟩,⟨Z1937,(R Z5812 u107 107),Z1937,Z1937⟩,⟨Z2836,Z7026,Z2836,Z2836⟩⟩,⟨⟨Z287,Z4647,(R Z7658 u116 116),Z287⟩,⟨Z1212,Z5540,Z1212,Z1212⟩,⟨(R u121 Z2119 121),Z6748,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 (R u27 Z3034 27) 57),Z7167,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u65 Z431 65),Z5008,(R Z7780 u116 116),(R u65 Z431 65)⟩,⟨(R Z1603 u96 96),(R Z5639 u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6824,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3491,Z7289,Z3491,Z3491⟩⟩,⟨⟨(R u110 Z685 110),Z5257,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1792,(R Z5721 u107 107),Z1792,Z1792⟩,⟨(R (R (R Z2610 u82 82) u116 116) u122 122),(R Z6903 u82 82),(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z2610 u82 82) u116 116) u122 122)⟩,⟨Z4083,(R Z7440 u16 16),Z4083,Z4083⟩⟩⟩,⟨⟨⟨Z35,Z4523,(R Z7563 u82 82),Z35⟩,⟨Z1067,Z5379,Z1067,Z1067⟩,⟨(R u7 Z1981 7),Z5834,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2865,(R (R Z7072 u16 16) u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z315 7),Z4716,Z7712,(R u7 Z315 7)⟩,⟨(R u121 Z1279 121),Z5575,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2171,(R Z6765 u82 82),Z2171,Z2171⟩,⟨Z3211,(R Z7198 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R Z487 u76 76),(R Z5027 u107 107),Z7798,(R Z487 u76 76)⟩,⟨(R u65 Z1695 65),Z5655,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u110 Z2396 110) u112 112),Z6848,(R (R u110 Z2396 110) u112 112),(R (R u110 Z2396 110) u112 112)⟩,⟨Z3547,(R Z7314 u82 82),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z739 71),Z5276,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1826,Z5748,Z1826,Z1826⟩,⟨Z2658,(R (R Z6936 u16 16) u28 28),Z2658,Z2658⟩,⟨Z4192,(R Z7458 u16 16),Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4574,Z7601,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1125 u82 82) u118 118),Z5403,(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨(R u71 Z2019 71),Z5866,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7101,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4939 u96 96),(R (R Z7739 u28 28) u116 116),(R u71 Z332 71)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u155 155),(R Z5595 u96 96),(R (R (R u27 Z1365 27) u28 28) u155 155),(R (R (R u27 Z1365 27) u28 28) u155 155)⟩,⟨(R Z2215 u171 171),(R Z6784 u16 16),(R Z2215 u171 171),(R Z2215 u171 171)⟩,⟨Z3317,Z7239,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z555 12),Z5051,Z7823,(R u12 Z555 12)⟩,⟨Z1735,(R Z5676 u107 107),Z1735,Z1735⟩,⟨(R (R Z2452 u107 107) u112 112),Z6865,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3670,Z7383,Z3670,Z3670⟩⟩,⟨⟨(R u1 Z814 1),Z5305,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1849,Z5767,Z1849,Z1849⟩,⟨Z2680,Z6962,Z2680,Z2680⟩,⟨(R Z4264 u96 96),(R Z7475 u16 16),(R Z4264 u96 96),(R Z4264 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4618 u107 107),Z7627,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5510 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2069,Z6723,Z2069,Z2069⟩,⟨(R u121 Z2956 121),Z7147,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4981 u96 96),(R Z7762 u28 28),(R u71 Z368 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5614 u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u12 Z2258 12),(R Z6805 u82 82),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3375,Z7266,Z3375,Z3375⟩⟩,⟨⟨Z641,(R Z5222 u96 96),Z7845,Z641⟩,⟨Z1758,Z5701,Z1758,Z1758⟩,⟨(R u121 Z2542 121),(R Z6886 u16 16),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3821,(R Z7417 u16 16),Z3821,Z3821⟩⟩,⟨⟨Z917,(R (R Z5343 u96 96) u107 107),Z917,Z917⟩,⟨Z1897,(R Z5790 u107 107),Z1897,Z1897⟩,⟨Z2758,(R Z6990 u116 116),Z2758,Z2758⟩,⟨Z4376,(R Z7495 u82 82),Z4376,Z4376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4452 u96 96),(R Z7533 u82 82),(R u65 Z23 65)⟩,⟨Z1041,Z5365,Z1041,Z1041⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z5816 u107 107),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2852,(R Z7038 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z293,Z4680,(R Z7671 u116 116),Z293⟩,⟨Z1224,Z5548,Z1224,Z1224⟩,⟨Z2136,Z6752,Z2136,Z2136⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7173 u16 16),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z450,(R Z5012 u107 107),Z7784,Z450⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5643 u96 96),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u110 Z2330 110),Z6833,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3500,(R Z7294 u16 16),Z3500,Z3500⟩⟩,⟨⟨(R u110 Z693 110),Z5263,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1814,Z5726,Z1814,Z1814⟩,⟨Z2619,Z6909,Z2619,Z2619⟩,⟨(R Z4088 u107 107),(R (R Z7444 u16 16) u28 28),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4544,Z7582,(R u1 Z39 1)⟩,⟨Z1074,(R Z5384 u107 107),Z1074,Z1074⟩,⟨(R u7 Z1990 7),Z5853,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2873,(R Z7076 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u71 Z319 71),Z4727,Z7723,(R u71 Z319 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5580,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u110 Z2180 110),(R Z6769 u28 28),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7204 u82 82),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z491,Z5033,(R Z7806 u116 116),Z491⟩,⟨(R u65 Z1703 65),Z5662,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u48 Z2405 48),Z6852,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3633,Z7337,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z746 71),(R Z5282 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1830,(R Z5753 u107 107),Z1830,Z1830⟩,⟨(R Z2662 u116 116),(R Z6940 u16 16),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4216,(R Z7462 u16 16),Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4583,Z7606,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,Z5407,Z1129,Z1129⟩,⟨Z2030,Z5870,Z2030,Z2030⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7113,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4944,(R (R Z7746 u28 28) u116 116),(R u7 Z337 7)⟩,⟨Z1447,(R (R Z5599 u96 96) u107 107),Z1447,Z1447⟩,⟨Z2245,(R Z6788 u16 16),Z2245,Z2245⟩,⟨Z3322,(R Z7248 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z599,Z5055,Z7827,Z599⟩,⟨Z1740,Z5681,Z1740,Z1740⟩,⟨(R (R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64) u176 176),Z6869,(R (R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64) u176 176),(R (R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64) u176 176)⟩,⟨Z3696,(R (R Z7403 u16 16) u82 82),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z851 65),Z5310,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1857,Z5777,Z1857,Z1857⟩,⟨(R Z2690 u20 20),Z6974,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z4276,(R Z7479 u16 16),Z4276,Z4276⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4628,Z7634,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5516 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2078 u112 112),Z6728,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2963 121),Z7153,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z387,(R Z4986 u96 96),(R (R Z7768 u28 28) u116 116),Z387⟩,⟨Z1553,(R (R Z5619 u96 96) u107 107),Z1553,Z1553⟩,⟨(R u12 Z2262 12),Z6809,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3384,Z7273,Z3384,Z3384⟩⟩,⟨⟨Z650,(R Z5236 u96 96),(R Z7849 u116 116),Z650⟩,⟨Z1762,Z5705,Z1762,Z1762⟩,⟨(R u121 Z2550 121),Z6890,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3854,(R Z7423 u16 16),Z3854,Z3854⟩⟩,⟨⟨(R u84 Z950 84),(R Z5348 u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1909,(R Z5794 u107 107),Z1909,Z1909⟩,⟨(R (R Z2767 u118 118) u125 125),Z7001,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨(R Z4388 u107 107),(R Z7505 u82 82),(R Z4388 u107 107),(R Z4388 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4413,(R (R Z7512 u28 28) u82 82),(R u1 Z6 1)⟩,⟨(R u84 Z1013 84),Z5353,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1921,(R Z5805 u107 107),Z1921,Z1921⟩,⟨Z2826,(R Z7007 u116 116),Z2826,Z2826⟩⟩,⟨⟨Z265,Z4639,(R Z7646 u28 28),Z265⟩,⟨Z1182,Z5524,Z1182,Z1182⟩,⟨Z2083,Z6740,Z2083,Z2083⟩,⟨(R u57 Z3021 57),Z7160,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4996,Z7773,(R u65 Z418 65)⟩,⟨Z1563,(R Z5626 u96 96),Z1563,Z1563⟩,⟨(R (R Z2292 u76 76) u107 107),Z6815,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3443,Z7280,Z3443,Z3443⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R Z5243 u96 96),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1768,Z5711,Z1768,Z1768⟩,⟨Z2564,Z6895,Z2564,Z2564⟩,⟨Z4058,(R Z7429 u16 16),Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4478 u107 107),(R Z7546 u82 82),(R u65 Z28 65)⟩,⟨Z1051,Z5371,Z1051,Z1051⟩,⟨Z1957,Z5827,Z1957,Z1957⟩,⟨Z2857,Z7050,Z2857,Z2857⟩⟩,⟨⟨Z298,Z4696,Z7677,Z298⟩,⟨(R u57 Z1242 57),(R Z5557 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6757,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7191 u16 16),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z460,Z5018,Z7790,Z460⟩,⟨(R u1 Z1666 1),(R Z5648 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2347 u125 125),(R Z6840 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3519,(R Z7300 u16 16),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z719 7),(R Z5268 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,Z5739,Z1819,Z1819⟩,⟨(R Z2634 u179 179),Z6923,(R Z2634 u179 179),(R Z2634 u179 179)⟩,⟨Z4103,(R (R Z7449 u16 16) u28 28),Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4554 u107 107),(R Z7592 u28 28),(R u65 Z62 65)⟩,⟨Z1082,(R Z5389 u107 107),Z1082,Z1082⟩,⟨(R u7 Z1997 7),Z5858,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2878,(R Z7081 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z325 71),Z4926,(R Z7730 u116 116),(R u71 Z325 71)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5587 u96 96),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2200,Z6774,Z2200,Z2200⟩,⟨Z3256,Z7220,Z3256,Z3256⟩⟩,⟨⟨(R u27 (R u12 Z503 12) 27),Z5044,(R Z7813 u116 116),(R u27 (R u12 Z503 12) 27)⟩,⟨Z1717,Z5668,Z1717,Z1717⟩,⟨Z2427,Z6857,Z2427,Z2427⟩,⟨Z3647,(R Z7357 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5289,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1835,(R Z5759 u107 107),Z1835,Z1835⟩,⟨Z2668,(R (R Z6949 u28 28) u82 82),Z2668,Z2668⟩,⟨Z4240,(R Z7468 u16 16),Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4591 u107 107),(R Z7616 u116 116),(R Z164 u20 20)⟩,⟨(R u7 Z1141 7),Z5412,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u48 Z2047 48),Z6715,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2940 57),(R Z7132 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4950,(R Z7753 u28 28),(R u71 Z361 71)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5606 u96 96),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2250,(R Z6794 u82 82),Z2250,Z2250⟩,⟨Z3351,(R Z7253 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z625,Z5198,Z7834,Z625⟩,⟨Z1750,Z5694,Z1750,Z1750⟩,⟨(R u57 Z2509 57),Z6875,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3757,(R (R (R Z7409 u16 16) u82 82) u116 116),Z3757,Z3757⟩⟩,⟨⟨Z869,Z5334,Z869,Z869⟩,⟨(R Z1868 u116 116),Z5782,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2735,(R Z6980 u116 116),Z2735,Z2735⟩,⟨Z4284,(R (R Z7484 u16 16) u116 116),Z4284,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4431 u96 96),(R Z7518 u82 82),(R u1 Z15 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5358,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1925,(R Z5809 u107 107),Z1925,Z1925⟩,⟨Z2830,Z7021,Z2830,Z2830⟩⟩,⟨⟨Z270,Z4643,Z7654,Z270⟩,⟨(R Z1205 u20 20),Z5531,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2095 57),Z6744,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u27 Z3031 27) 57),Z7164,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u65 Z427 65),Z5001,Z7777,(R u65 Z427 65)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5630 u96 96),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2310,Z6820,Z2310,Z2310⟩,⟨Z3449,(R Z7285 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z680,(R Z5249 u107 107),Z680,Z680⟩,⟨Z1789,Z5715,Z1789,Z1789⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6899 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4079,(R Z7437 u16 16),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4510,(R (R Z7559 u82 82) u116 116),(R u65 Z32 65)⟩,⟨Z1058,Z5376,Z1058,Z1058⟩,⟨(R u110 Z1965 110),Z5831,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2862,(R (R Z7068 u16 16) u82 82),Z2862,Z2862⟩⟩,⟨⟨(R u7 Z306 7),Z4704,Z7699,(R u7 Z306 7)⟩,⟨(R u121 Z1268 121),Z5564,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2164,(R Z6762 u116 116),Z2164,Z2164⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7195 u16 16),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z483,(R Z5023 u107 107),(R Z7794 u116 116),Z483⟩,⟨(R u65 Z1689 65),(R Z5652 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z6845 u28 28),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3525,(R Z7304 u16 16),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z725 7),Z5273,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1823,Z5744,Z1823,Z1823⟩,⟨Z2655,(R (R Z6932 u16 16) u82 82),Z2655,Z2655⟩,⟨Z4115,(R Z7455 u16 16),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4570,(R Z7596 u28 28),(R u65 Z68 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5394,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2013 71),Z5862,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2897,(R Z7090 u82 82),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z329 71),Z4933,(R Z7736 u28 28),(R u71 Z329 71)⟩,⟨(R (R (R u27 Z1362 27) u28 28) u155 155),(R Z5592 u96 96),(R (R (R u27 Z1362 27) u28 28) u155 155),(R (R (R u27 Z1362 27) u28 28) u155 155)⟩,⟨(R Z2212 u171 171),(R Z6781 u16 16),(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7225 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5048,Z7820,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1726,(R Z5672 u107 107),Z1726,Z1726⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6861 u116 116),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3665,Z7372,Z3665,Z3665⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),Z5299,(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1845,Z5764,Z1845,Z1845⟩,⟨Z2674,(R Z6955 u82 82),Z2674,Z2674⟩,⟨Z4252,(R (R Z7472 u16 16) u116 116),Z4252,Z4252⟩⟩⟩,⟨⟨⟨Z194,(R Z4606 u107 107),Z7622,Z194⟩,⟨(R u7 Z1148 7),Z5416,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2059,Z6719,Z2059,Z2059⟩,⟨(R u57 Z2947 57),Z7142,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4977,(R Z7759 u28 28),(R u71 Z365 71)⟩,⟨Z1487,(R Z5611 u96 96),Z1487,Z1487⟩,⟨(R u48 Z2254 48),(R Z6800 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3359,Z7261,Z3359,Z3359⟩⟩,⟨⟨Z635,Z5203,(R Z7842 u116 116),Z635⟩,⟨Z1754,Z5698,Z1754,Z1754⟩,⟨(R u121 Z2535 121),(R Z6881 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3799,(R Z7414 u16 16),Z3799,Z3799⟩⟩,⟨⟨(R Z885 u20 20),(R Z5340 u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1879,Z5786,Z1879,Z1879⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6985,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4308,(R (R Z7491 u28 28) u82 82),Z4308,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4436 u96 96) u107 107),(R (R Z7525 u28 28) u82 82),(R u65 Z20 65)⟩,⟨Z1028,Z5362,Z1028,Z1028⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z5813 u107 107),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2848,Z7031,Z2848,Z2848⟩⟩,⟨⟨Z289,Z4674,Z7659,Z289⟩,⟨(R u84 Z1215 84),Z5541,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2126 121),(R Z6749 u16 16),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3045 121),(R Z7170 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z436,Z5009,Z7781,Z436⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5640 u96 96),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6826,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3495,(R Z7290 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u110 Z687 110),Z5258,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1794,(R Z5722 u107 107),Z1794,Z1794⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),Z6905,(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,⟨Z4084,(R Z7441 u16 16),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4532,(R Z7568 u28 28),(R u1 Z36 1)⟩,⟨Z1070,Z5380,Z1070,Z1070⟩,⟨(R u7 Z1984 7),Z5835,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2866,(R Z7073 u16 16),Z2866,Z2866⟩⟩,⟨⟨(R u7 Z316 7),Z4718,Z7714,(R u7 Z316 7)⟩,⟨(R u121 Z1280 121),Z5576,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u110 Z2173 110),Z6766,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3228,(R Z7199 u16 16),Z3228,Z3228⟩⟩,⟨⟨(R Z488 u76 76),Z5030,Z7799,(R Z488 u76 76)⟩,⟨(R u65 Z1698 65),Z5659,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2401,Z6849,Z2401,Z2401⟩,⟨Z3550,(R Z7322 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z740 71),(R Z5277 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1827,Z5749,Z1827,Z1827⟩,⟨Z2659,(R Z6937 u16 16),Z2659,Z2659⟩,⟨Z4200,(R (R Z7459 u16 16) u116 116),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4575,Z7602,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5404,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2021 71),Z5867,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7102,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z333 71),Z4941,(R Z7740 u28 28),(R u71 Z333 71)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u155 155),(R Z5596 u96 96),(R (R (R u27 Z1366 27) u28 28) u155 155),(R (R (R u27 Z1366 27) u28 28) u155 155)⟩,⟨Z2242,(R Z6785 u16 16),Z2242,Z2242⟩,⟨Z3318,Z7241,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z561 12),Z5052,Z7824,(R u12 Z561 12)⟩,⟨Z1736,(R Z5677 u107 107),Z1736,Z1736⟩,⟨(R Z2453 u107 107),Z6866,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3689,(R Z7386 u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z817 1),Z5306,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1851,Z5774,Z1851,Z1851⟩,⟨Z2683,Z6965,Z2683,Z2683⟩,⟨Z4272,(R Z7476 u16 16),Z4272,Z4272⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4619 u107 107),(R Z7628 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5511 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2072,Z6724,Z2072,Z2072⟩,⟨(R u121 Z2957 121),Z7148,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4982 u96 96) u107 107),(R Z7763 u28 28),(R u71 Z369 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5615 u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u48 Z2259 48),Z6806,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3376,Z7267,Z3376,Z3376⟩⟩,⟨⟨Z644,Z5233,(R Z7846 u116 116),Z644⟩,⟨Z1759,Z5702,Z1759,Z1759⟩,⟨(R u121 Z2544 121),(R Z6887 u82 82),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3823,(R Z7418 u16 16),Z3823,Z3823⟩⟩,⟨⟨(R Z940 u20 20),(R Z5344 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1900,(R Z5791 u107 107),Z1900,Z1900⟩,⟨Z2761,(R Z6992 u28 28),Z2761,Z2761⟩,⟨Z4383,(R Z7496 u82 82),Z4383,Z4383⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4462 u96 96),(R Z7535 u82 82),(R u65 Z24 65)⟩,⟨Z1044,Z5367,Z1044,Z1044⟩,⟨Z1951,Z5823,Z1951,Z1951⟩,⟨Z2853,(R Z7039 u82 82),Z2853,Z2853⟩⟩,⟨⟨Z294,Z4684,Z7673,Z294⟩,⟨(R u84 Z1227 84),Z5549,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2140,Z6753,Z2140,Z2140⟩,⟨Z3071,Z7179,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z452 12),Z5013,(R Z7785 u116 116),(R u12 Z452 12)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R Z5644 u96 96),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨Z2332,Z6834,Z2332,Z2332⟩,⟨Z3501,(R Z7295 u16 16),Z3501,Z3501⟩⟩,⟨⟨(R u110 Z696 110),Z5264,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R Z1815 u107 107),Z5729,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2620,Z6911,Z2620,Z2620⟩,⟨Z4091,(R (R Z7445 u16 16) u28 28),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4546,(R Z7588 u28 28),(R u1 Z41 1)⟩,⟨Z1075,(R Z5385 u107 107),Z1075,Z1075⟩,⟨(R u7 Z1992 7),Z5854,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2874,(R Z7077 u16 16),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z320 71),Z4728,Z7724,(R u71 Z320 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5582,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2186 u122 122),Z6770,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R Z7205 u28 28) u82 82),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R Z492 u76 76),Z5034,Z7808,(R Z492 u76 76)⟩,⟨(R u65 Z1704 65),(R Z5663 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u48 Z2407 48),Z6853,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3635,(R Z7341 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z748 71),(R Z5283 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,(R Z5755 u107 107),Z1831,Z1831⟩,⟨(R Z2663 u116 116),(R Z6941 u16 16),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R Z4220 u107 107),(R Z7463 u16 16),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4584,Z7612,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),Z5408,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2036,Z5871,Z2036,Z2036⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7116 u116 116),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4946,(R Z7748 u28 28),(R u7 Z338 7)⟩,⟨Z1461,(R Z5600 u96 96),Z1461,Z1461⟩,⟨(R u12 Z2246 12),(R Z6789 u16 16),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3323,(R Z7249 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z609,Z5056,(R Z7828 u116 116),Z609⟩,⟨Z1741,Z5683,Z1741,Z1741⟩,⟨(R (R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64) u176 176),Z6870,(R (R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64) u176 176),(R (R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64) u176 176)⟩,⟨Z3752,(R (R Z7404 u16 16) u82 82),Z3752,Z3752⟩⟩,⟨⟨(R u65 Z853 65),Z5311,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1859,Z5778,Z1859,Z1859⟩,⟨(R Z2691 u20 20),Z6975,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨(R Z4278 u107 107),(R Z7480 u16 16),(R Z4278 u107 107),(R Z4278 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4631,Z7636,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5519 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2079,Z6730,Z2079,Z2079⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7154,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4989 u96 96),Z7769,(R u1 Z392 1)⟩,⟨(R u27 Z1554 27),(R (R Z5621 u96 96) u107 107),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2282,Z6810,Z2282,Z2282⟩,⟨Z3385,Z7275,Z3385,Z3385⟩⟩,⟨⟨Z651,(R Z5237 u96 96),Z7850,Z651⟩,⟨Z1763,Z5706,Z1763,Z1763⟩,⟨(R u121 Z2551 121),(R Z6891 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3866,(R Z7425 u16 16),Z3866,Z3866⟩⟩,⟨⟨(R Z969 u91 91),(R Z5349 u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1911,(R Z5795 u107 107),Z1911,Z1911⟩,⟨(R (R Z2769 u118 118) u125 125),Z7002,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z4391,(R Z7506 u82 82),Z4391,Z4391⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36124 ok36124)
