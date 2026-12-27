import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s25720 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 837755299711893532) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 1026937270118940756) (lf 15235113123) (lf 15235113123)) (node (lf 5436465227) (lf 1103503968992739416) (lf 5436465227) (lf 5436465227)) (lf 1157561459784024256)) (node (node (lf 112710479093893) (lf 8855446056262632734764) (lf 112710479093893) (lf 112710479093893)) (node (lf 26391299309604) (lf 1103464381473275916) (lf 26391299309604) (lf 26391299309604)) (node (lf 1794139) (lf 7969732107153134878732) (lf 1794139) (lf 1794139)) (lf 3162443)) (node (node (lf 117108525670547) (lf 123157785346106) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959840787) (lf 1103500666028621846) (lf 3959840787) (lf 3959840787)) (node (lf 1099008066820260036) (lf 855785094605422618) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 102261695397899)) (node (node (lf 981886983952629915) (lf 981886980462428218) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 141300197695665) (lf 134701315129382) (lf 141300197695665) (lf 141300197695665)) (lf 679987) (lf 112160387203096))) (node (node (node (lf 1089541) (lf 9150611967044938924060) (lf 1089541) (lf 1089541)) (node (lf 15369281669) (lf 1080983764853375066) (lf 15369281669) (lf 15369281669)) (node (lf 14698569875) (lf 675614717875765256) (lf 14698569875) (lf 14698569875)) (lf 3326217)) (node (node (lf 647215) (lf 125356405981236) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 137998105182220) (lf 4228259887) (lf 4228259887)) (node (lf 15101305051) (lf 8191264172823892541452) (lf 15101305051) (lf 15101305051)) (lf 3285391)) (node (node (lf 7822230220957683957892) (lf 119860458373196) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098977826827436180) (lf 1130522264061280282) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 60480320979018) (lf 1071975465952673824) (lf 60480320979018) (lf 60480320979018)) (lf 1117004865827602443)) (node (node (lf 120956816408716) (lf 8412670166292385923136) (lf 120956816408716) (lf 120956816408716)) (node (lf 14295867589) (lf 138000118644778) (lf 14295867589) (lf 14295867589)) (lf 1728691) (lf 8265060162915189489688))) (node (node (node (lf 11074183301) (lf 123156845821996) (lf 11074183301) (lf 11074183301)) (node (lf 11879620745) (lf 9150666049822886068324) (lf 11879620745) (lf 11879620745)) (node (lf 16577716441) (lf 1071957875511640072) (lf 16577716441) (lf 16577716441)) (lf 3293463)) (node (node (lf 5436219409) (lf 9150449850652492824628) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 1130500273425743892) (lf 16040452263) (lf 16040452263)) (node (lf 12913153249393756454942) (lf 6125012669280108625942) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 1116978477548142603)) (node (node (lf 48930482233367) (lf 14630600794) (lf 48930482233367) (lf 48930482233367)) (node (lf 34088820293674) (lf 16442327072) (lf 34088820293674) (lf 34088820293674)) (node (lf 62129856897103) (lf 855785096081817648) (lf 62129856897103) (lf 62129856897103)) (lf 1080989262411497483)) (node (node (lf 14966579355) (lf 1080969471202213952) (lf 14966579355) (lf 14966579355)) (node (lf 58829174317131) (lf 134702926594110) (lf 58829174317131) (lf 58829174317131)) (lf 141303956054201) (lf 9150593950447406153752))) (node (node (node (lf 221195) (lf 9150449846254446313516) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 1130496974085505032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101272277) (lf 7969660049559096819724) (lf 15101272277) (lf 15101272277)) (lf 3162411)) (node (node (lf 14161240211) (lf 9150566944242804670516) (lf 14161240211) (lf 14161240211)) (node (lf 16174686383) (lf 1130488178931875862) (lf 16174686383) (lf 16174686383)) (node (lf 1153045214564942040) (lf 6493992586751244533782) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 13690830855)) (node (node (lf 50029725442067) (lf 16643981418) (lf 50029725442067) (lf 50029725442067)) (node (lf 11732417495893935505438) (lf 1130514568150859812) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 62129789796400) (lf 111063023091786) (lf 62129789796400) (lf 62129789796400)) (lf 7822194189957278826520)) (node (node (lf 87046201075363972919820304) (lf 9150593979034708475980) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1679437) (lf 1103512763341062206) (lf 1679437) (lf 1679437)) (lf 1941725) (lf 810733701947621404)))) (node (node (node (node (lf 286727) (lf 8412580074508629049372) (lf 286727) (lf 286727)) (node (lf 29140078338053) (lf 1080980466318491732) (lf 29140078338053) (lf 29140078338053)) (node (lf 7449731147) (lf 138003608305758) (lf 7449731147) (lf 7449731147)) (lf 3219847)) (node (node (lf 918820095555379332) (lf 94565114363948) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318390292645) (lf 134699569905676) (lf 97318390292645) (lf 97318390292645)) (node (lf 51683154083914) (lf 7453277316283856453644) (lf 51683154083914) (lf 51683154083914)) (lf 3342667)) (node (node (lf 117108525703317) (lf 131953878499386) (lf 117108525703317) (lf 117108525703317)) (node (lf 12550824099) (lf 1130534358420930582) (lf 12550824099) (lf 12550824099)) (node (lf 1099008066820014244) (lf 972868784883023904) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 954868679756480523)) (node (node (lf 18143888236565) (lf 1026922976736215098) (lf 18143888236565) (lf 18143888236565)) (node (lf 140750441922736) (lf 134701315325990) (lf 140750441922736) (lf 140750441922736)) (lf 2007267) (lf 125354526933016))) (node (node (node (lf 4630585349) (lf 1116978477548781596) (lf 4630585349) (lf 4630585349)) (node (lf 1324083581831888902) (lf 1026943867188707424) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 48384216547396) (lf 101164196823048) (lf 48384216547396) (lf 48384216547396)) (lf 3260685)) (node (node (lf 1433759) (lf 136351522422836) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 134699570495500) (lf 7449468971) (lf 7449468971)) (node (lf 15101305045) (lf 1071933684510949388) (lf 15101305045) (lf 15101305045)) (lf 3187075)) (node (node (lf 10256524826167014998022) (lf 131955086458956) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12416622745) (lf 1130534358689366042) (lf 12416622745) (lf 12416622745)) (node (lf 16175177957) (lf 7969786163542802956324) (lf 16175177957) (lf 16175177957)) (lf 1080980466318344199)) (node (node (lf 2214846491) (lf 9150539929242110165056) (lf 2214846491) (lf 2214846491)) (node (lf 14295801989) (lf 1130507971886301232) (lf 14295801989) (lf 14295801989)) (lf 2007253) (lf 8412670144302153367576))) (node (node (node (lf 188423) (lf 131952938975276) (lf 188423) (lf 188423)) (node (lf 101166882275492) (lf 1117024657037197418) (lf 101166882275492) (lf 101166882275492)) (node (lf 1827027) (lf 5534689831825006821388) (lf 1827027) (lf 1827027)) (lf 3244315)) (node (node (lf 96766755176584) (lf 8412634130898297126964) (lf 96766755176584) (lf 96766755176584)) (node (lf 62126769446959) (lf 1130507970007253012) (lf 62126769446959) (lf 62126769446959)) (node (lf 123160269373598) (lf 7231817313704694988822) (lf 123160269373598) (lf 123160269373598)) (lf 94565113888779)) (node (node (lf 48930482233353) (lf 15033221216) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015911211163) (lf 138003608223776) (lf 105015911211163) (lf 105015911211163)) (node (lf 110620845065368920025317422) (lf 96764003221552) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 136347495776267)) (node (node (lf 999903581552459926) (lf 9150666030031676768320) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 58829174300739) (lf 16845832272) (lf 58829174300739) (lf 58829174300739)) (lf 1121531563521802424) (lf 1080947480969658392))) (node (node (node (lf 24740152582149) (lf 8265096202707324796972) (lf 24740152582149) (lf 24740152582149)) (node (lf 102815948431523) (lf 138001058430984) (lf 102815948431523) (lf 102815948431523)) (node (lf 1843417) (lf 6051207673089068548108) (lf 1843417) (lf 1843417)) (lf 3309867)) (node (node (lf 46732801122323) (lf 8855446060660679245876) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174686381) (lf 1130494776001740822) (lf 16174686381) (lf 16174686381)) (node (lf 1859683) (lf 855785094336987158) (lf 1859683) (lf 1859683)) (lf 15301640199)) (node (node (lf 85232590831888008332066826) (lf 8265006138411358617658) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935583406) (lf 134701181108260) (lf 105565935583406) (lf 105565935583406)) (node (lf 141303419363505) (lf 12348883024) (lf 141303419363505) (lf 141303419363505)) (lf 774702705636900888)) (node (node (lf 2885984291) (lf 1080976068271980620) (lf 2885984291) (lf 2885984291)) (node (lf 44535388872717) (lf 1103500669115629636) (lf 44535388872717) (lf 44535388872717)) (lf 7986733119) (lf 105563585773596)))) (node (node (node (node (lf 286739) (lf 954848889755303964) (lf 286739) (lf 286739)) (node (lf 15369281699) (lf 9150666041026793046100) (lf 15369281699) (lf 15369281699)) (node (lf 12396644407632502292496) (lf 5460866824533992112136) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3285391)) (node (node (lf 139275) (lf 1116987273641803820) (lf 139275) (lf 139275)) (node (lf 792728653582860428) (lf 1130494775330652172) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610245066907) (lf 909828289194442764) (lf 122610245066907) (lf 122610245066907)) (lf 3342673)) (node (node (lf 99516339626117) (lf 119859653066816) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557179428) (lf 1130494776270176282) (lf 3557179428) (lf 3557179428)) (node (lf 62129454243941) (lf 111063023042592) (lf 62129454243941) (lf 62129454243941)) (lf 105560230330375)) (node (node (lf 17594132414484) (lf 1080966172667363386) (lf 17594132414484) (lf 17594132414484)) (node (lf 6644392003) (lf 138001058709546) (lf 6644392003) (lf 6644392003)) (lf 2023651) (lf 136349643374616))) (node (node (node (lf 2483200005) (lf 8043591158634331406380) (lf 2483200005) (lf 2483200005)) (node (lf 11678310562) (lf 1117015860944093280) (lf 11678310562) (lf 11678310562)) (node (lf 117112149942421) (lf 6272631650169745866760) (lf 117112149942421) (lf 117112149942421)) (lf 3244303)) (node (node (lf 2214731789) (lf 9150422829054728552500) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 1130488178797658132) (lf 11879702699) (lf 11879702699)) (node (lf 14832803997) (lf 81370840039444) (lf 14832803997) (lf 14832803997)) (lf 981868287690473483)) (node (node (lf 10268893331) (lf 125358553464916) (lf 10268893331) (lf 10268893331)) (node (lf 16711688377) (lf 138000118136864) (lf 16711688377) (lf 16711688377)) (node (lf 15906676909) (lf 8781559997477323096102) (lf 15906676909) (lf 15906676909)) (lf 119853881704455)) (node (node (lf 2080595991) (lf 981890278997311552) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 138000521101360) (lf 125908377182341) (lf 125908377182341)) (lf 8121147495) (lf 9150539907251877609496))) (node (node (node (lf 9739988966106397196292) (lf 837764095804915756) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101166882259080) (lf 1130485978969063432) (lf 101166882259080) (lf 101166882259080)) (node (lf 1108007568621060246) (lf 6124985642184786214924) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3244321)) (node (node (lf 1812127763) (lf 8265096207105371308084) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446929) (lf 137998642053140) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332689952801) (lf 738672804677025814) (lf 53332689952801) (lf 53332689952801)) (lf 1008905279020367883)) (node (node (lf 119309428007063) (lf 15301656676) (lf 119309428007063) (lf 119309428007063)) (node (lf 1126004372998013082) (lf 1103473179177041956) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16108085422) (lf 104465953325118) (lf 16108085422) (lf 16108085422)) (lf 8412417942723020161048)) (node (node (lf 35736342732825) (lf 954875278034370636) (lf 35736342732825) (lf 35736342732825)) (node (lf 99740291179273090748661770) (lf 134706147819630) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2105595) (lf 9150666008041444212760))) (node (node (node (lf 81000834017446539126980612) (lf 8855392013067104190508) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102266259734699) (lf 134699301863432) (lf 102266259734699) (lf 102266259734699)) (node (lf 1777817) (lf 7453160222693544607756) (lf 1777817) (lf 1777817)) (lf 3260721)) (node (node (lf 29139004465157) (lf 1116991671688282164) (lf 29139004465157) (lf 29139004465157)) (node (lf 16174817457) (lf 134702523662358) (lf 16174817457) (lf 16174817457)) (node (lf 15369789603) (lf 882787995705966614) (lf 15369789603) (lf 15369789603)) (lf 16107044871)) (node (node (lf 120407194837147) (lf 9150503897146556252218) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015844126878) (lf 1130496976098770982) (lf 105015844126878) (lf 105015844126878)) (node (lf 1153054011731837104) (lf 130854232637544) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 98966247473176)) (node (node (lf 11208532131) (lf 8265123246295321624660) (lf 11208532131) (lf 11208532131)) (node (lf 43985633050636) (lf 134703731245130) (lf 43985633050636) (lf 43985633050636)) (lf 7919616062) (lf 125354795368476)))) (node (node (node (node (lf 1204357) (lf 1008892085552283676) (lf 1204357) (lf 1204357)) (node (lf 11611185285) (lf 1026940568922259546) (lf 11611185285) (lf 11611185285)) (node (lf 1745107) (lf 7453115184498247565320) (lf 1745107) (lf 1745107)) (lf 3211529)) (node (node (lf 647179) (lf 112162266251316) (lf 647179) (lf 647179)) (node (lf 1062946280693858444) (lf 1103486371706159116) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9224371956933029675162) (lf 7453340366678639755276) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3318163)) (node (node (lf 6641530511650192507012) (lf 12885770304) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 99517816152213) (lf 1103486372645683226) (lf 99517816152213) (lf 99517816152213)) (node (lf 1621357445551800420) (lf 104458973855776) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 1008918473160097803)) (node (node (lf 86322065875085) (lf 8412634137495366893632) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042021443) (lf 138000118448170) (lf 55531042021443) (lf 55531042021443)) (lf 2056403) (lf 864774698184474648))) (node (node (node (lf 13221568645) (lf 105564659515436) (lf 13221568645) (lf 13221568645)) (node (lf 12416589991) (lf 1080989262411513956) (lf 12416589991) (lf 12416589991)) (node (lf 9002984002601856041108) (lf 7453250292487068925960) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195157)) (node (node (lf 3288473609) (lf 8412580087702768582708) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 1130493676355878932) (lf 11745452199) (lf 11745452199)) (node (lf 6510338127) (lf 999900282278887444) (lf 6510338127) (lf 6510338127)) (lf 837755296490422283)) (node (node (lf 18143619768341) (lf 136353669906516) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638576115755) (lf 134702925594656) (lf 34638576115755) (lf 34638576115755)) (node (lf 62129856929895) (lf 8191264189316566958122) (lf 62129856929895) (lf 62129856929895)) (lf 123152416636939)) (node (node (lf 6375596055) (lf 9150593972437638709312) (lf 6375596055) (lf 6375596055)) (node (lf 1777801) (lf 134701986414640) (lf 1777801) (lf 1777801)) (lf 66528373178456) (lf 8412724187497681911832))) (node (node (node (lf 1122437) (lf 8043645201829859950636) (lf 1122437) (lf 1122437)) (node (lf 58826892337187) (lf 1103472077786349576) (lf 58826892337187) (lf 58826892337187)) (node (lf 66526426865689) (lf 7010429357724455305228) (lf 66526426865689) (lf 66526426865689)) (lf 3227943)) (node (node (lf 14161191059) (lf 8855392017465150701620) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333678096) (lf 134700107366420) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53332622835744) (lf 999881586956828694) (lf 53332622835744) (lf 53332622835744)) (lf 1116991671687872523)) (node (node (lf 972878684850667668) (lf 868454) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35738356244511) (lf 1130500274499485732) (lf 35738356244511) (lf 35738356244511)) (node (lf 62129856913457) (lf 1071961177267748926) (lf 62129856913457) (lf 62129856913457)) (lf 6641602569237720039448)) (node (node (lf 35736342700049) (lf 8412697194487219961932) (lf 35736342700049) (lf 35736342700049)) (node (lf 1671371) (lf 138001460625470) (lf 1671371) (lf 1671371)) (lf 2105581) (lf 7084360458003596869660))) (node (node (node (lf 95118293082253) (lf 981879283612598316) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131685) (lf 134699302060040) (lf 26941055131685) (lf 26941055131685)) (node (lf 16711885013) (lf 7453178237092054122508) (lf 16711885013) (lf 16711885013)) (lf 3277119)) (node (node (lf 86321931657363) (lf 105565599039546) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466419) (lf 1103489670912180246) (lf 1466419) (lf 1466419)) (node (lf 57181383442500) (lf 855768595756744730) (lf 57181383442500) (lf 57181383442500)) (lf 864793387331960843)) (node (node (lf 120409073901723) (lf 8855392020763685584954) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362584096) (lf 1103486373450989606) (lf 4362584096) (lf 4362584096)) (node (lf 974931) (lf 122052770775120) (lf 974931) (lf 974931)) (lf 810731502655930392)) (node (node (lf 11476983971) (lf 1008922871609426004) (lf 11476983971) (lf 11476983971)) (node (lf 1062962225558880396) (lf 138003608223824) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17249018049) (lf 136349911810076))))) (node (node (node (node (node (lf 155653) (lf 8855274910680699322396) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 8855464092651374805076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6376005711) (lf 134704670769240) (lf 6376005711) (lf 6376005711)) (lf 3162371)) (node (node (lf 112711552835717) (lf 9150593961442522431532) (lf 112711552835717) (lf 112711552835717)) (node (lf 26391299309580) (lf 1130485979237498892) (lf 26391299309580) (lf 26391299309580)) (node (lf 52232909905995) (lf 7453232280287582666764) (lf 52232909905995) (lf 52232909905995)) (lf 3195211)) (node (node (lf 117110136283283) (lf 125356808634426) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550840499) (lf 1130525562327777302) (lf 12550840499) (lf 12550840499)) (node (lf 1099008066820260004) (lf 7231979445490303877146) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1080966172666970123)) (node (node (lf 981886983818403986) (lf 8855419042361449857082) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115624272048) (lf 137999850012710) (lf 106115624272048) (lf 106115624272048)) (lf 64877763379250) (lf 116558433779736))) (node (node (node (lf 872488965) (lf 85769021341724) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 1080983764853407834) (lf 125905692565637) (lf 125905692565637)) (node (lf 1744981) (lf 8781325793804024987656) (lf 1744981) (lf 1744981)) (lf 3178765)) (node (node (lf 81605370723245044590002182) (lf 12080431156) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1103500665357533196) (lf 7449485359) (lf 7449485359)) (node (lf 14832853205) (lf 909804097522712588) (lf 14832853205) (lf 14832853205)) (lf 3309935)) (node (node (lf 7822230220957885309060) (lf 123158993305676) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1098979476296204436) (lf 1130525562596212762) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 60480320978986) (lf 122052770775072) (lf 60480320978986) (lf 60480320978986)) (lf 1026937269984591879)) (node (node (lf 990878240020267148) (lf 954868680964603968) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15369609413) (lf 1130534359763107882) (lf 15369609413) (lf 15369609413)) (lf 9224480056518695862450) (lf 8412634115505134338072))) (node (node (node (lf 13221666949) (lf 125355869110316) (lf 13221666949) (lf 13221666949)) (node (lf 12416491657) (lf 131948912394342) (lf 12416491657) (lf 12416491657)) (node (lf 14967054487) (lf 7969849198544423469064) (lf 14967054487) (lf 14967054487)) (lf 3326231)) (node (node (lf 9731940489) (lf 7822338320538517733428) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 134702523645972) (lf 16040583343) (lf 16040583343)) (node (lf 15101321435) (lf 6272586621870053474326) (lf 15101321435) (lf 15101321435)) (lf 864785690750451723)) (node (node (lf 48929945346057) (lf 131956025983066) (lf 48929945346057) (lf 48929945346057)) (node (lf 34088820293658) (lf 16844980256) (lf 34088820293658) (lf 34088820293658)) (node (lf 7584211023) (lf 972878686393663536) (lf 7584211023) (lf 7584211023)) (lf 1117018059967332363)) (node (node (lf 12819095703) (lf 1116998268758048832) (lf 12819095703) (lf 12819095703)) (node (lf 50032947060803) (lf 138001461477438) (lf 50032947060803) (lf 50032947060803)) (lf 1153058410315284696) (lf 1026904284770107416))) (node (node (node (lf 352267) (lf 8265060173910305767468) (lf 352267) (lf 352267)) (node (lf 90068884532267570048622602) (lf 1103478674856214536) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1777877) (lf 8191020978444014092300) (lf 1777877) (lf 1777877)) (lf 3195179)) (node (node (lf 7748434236364146507923) (lf 8412724202890844700724) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607919) (lf 134700240994326) (lf 132504104607919) (lf 132504104607919)) (node (lf 140752589668572) (lf 7969732112650693017622) (lf 140752589668572) (lf 140752589668572)) (lf 13690830859)) (node (node (lf 50031738724379) (lf 136355548954736) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691405487) (lf 134701180911652) (lf 106115691405487) (lf 106115691405487)) (node (lf 62129789599792) (lf 972888582535184458) (lf 62129789599792) (lf 62129789599792)) (lf 8043555118842196099096)) (node (node (lf 87046201075363972919787536) (lf 1026932872072429644) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535388921925) (lf 1130534361105285182) (lf 44535388921925) (lf 44535388921925)) (lf 1153058959936815324) (lf 8855247889082935050268)))) (node (node (node (node (lf 548871) (lf 9150449837458353291292) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 1117009263874326612) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449862223) (lf 1130534363252768862) (lf 7449862223) (lf 7449862223)) (lf 3227907)) (node (node (lf 918828891648401540) (lf 1080958476085936172) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390292621) (lf 137998104789004) (lf 97318390292621) (lf 97318390292621)) (node (lf 51683154083866) (lf 7969786150348663422988) (lf 51683154083866) (lf 51683154083866)) (lf 3178833)) (node (node (lf 99516071190661) (lf 136351925076026) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550824083) (lf 134700509429786) (lf 12550824083) (lf 12550824083)) (node (lf 61029942616103) (lf 909820588183601184) (lf 61029942616103) (lf 61029942616103)) (lf 981890277923356683)) (node (node (lf 18143888236557) (lf 9150611983537613340730) (lf 18143888236557) (lf 18143888236557)) (node (lf 140750441873584) (lf 137999850209318) (lf 140750441873584) (lf 140750441873584)) (lf 2007251) (lf 10201382936))) (node (node (node (lf 1409392645) (lf 9150666010240467468316) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 8855464099248444571744) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48384216547348) (lf 855758700152094728) (lf 48384216547348) (lf 48384216547348)) (lf 3326221)) (node (node (lf 11678236816) (lf 8264979113515059462196) (lf 11678236816) (lf 11678236816)) (node (lf 4228243495) (lf 1130534357749841932) (lf 4228243495) (lf 4228243495)) (node (lf 15101305037) (lf 101165002129428) (lf 15101305037) (lf 15101305037)) (lf 3219847)) (node (node (lf 1252013892092182534) (lf 136353133035596) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 16711622837) (lf 137999715434528) (lf 16711622837) (lf 16711622837)) (node (lf 16175177933) (lf 855785095276511268) (lf 16175177933) (lf 16175177933)) (lf 1117009263874179079)) (node (node (lf 2214846487) (lf 8265123235300205346880) (lf 2214846487) (lf 2214846487)) (node (lf 15369543813) (lf 1103489672657010736) (lf 15369543813) (lf 15369543813)) (lf 2007221) (lf 954846690732048408))) (node (node (node (lf 319495) (lf 136350985551916) (lf 319495) (lf 319495)) (node (lf 96768164659336) (lf 1130480481410842632) (lf 96768164659336) (lf 96768164659336)) (node (lf 2023647) (lf 5682263784414951669772) (lf 2023647) (lf 2023647)) (lf 3277083)) (node (node (lf 1204243) (lf 8855355988668131672116) (lf 1204243) (lf 1204243)) (node (lf 35737416605713) (lf 1103489670777962516) (lf 35737416605713) (lf 35737416605713)) (node (lf 1843297) (lf 7453178242589612261398) (lf 1843297) (lf 1843297)) (lf 1080958476085461003)) (node (node (lf 84122774184073) (lf 15033253984) (lf 84122774184073) (lf 84122774184073)) (node (lf 102816351084699) (lf 16442523680) (lf 102816351084699) (lf 102816351084699)) (node (lf 1966319) (lf 972874283515314224) (lf 1966319) (lf 1966319)) (lf 1117024657037197323)) (node (node (lf 35736342749209) (lf 8043735291414593568844) (lf 35736342749209) (lf 35736342749209)) (node (lf 58829979639883) (lf 134704671424600) (lf 58829979639883) (lf 58829979639883)) (lf 1153058410180837560) (lf 1116976278525493272))) (node (node (node (lf 42334217805837) (lf 8412670155297269645356) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082649251) (lf 1103486371437723656) (lf 102816082649251) (lf 102816082649251)) (node (lf 16711950553) (lf 6272568601973985820684) (lf 16711950553) (lf 16711950553)) (lf 3178801)) (node (node (lf 29139004497941) (lf 9150593965840568942644) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607917) (lf 1130496975025029142) (lf 132504104607917) (lf 132504104607917)) (node (lf 6913040483) (lf 972878684648833046) (lf 6913040483) (lf 6913040483)) (lf 15301640203)) (node (node (lf 85232590957989897477251082) (lf 864793390150582330) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105565935583390) (lf 137999715991588) (lf 105565935583390) (lf 105565935583390)) (node (lf 140753663541484) (lf 130854232637520) (lf 140753663541484) (lf 140753663541484)) (lf 774702705905336344)) (node (node (lf 2886000675) (lf 1117004865827815500) (lf 2886000675) (lf 2886000675)) (node (lf 43985633099844) (lf 1103512763743715396) (lf 43985633099844) (lf 43985633099844)) (lf 7449862207) (lf 112160655638556)))) (node (node (node (node (lf 548883) (lf 954848890023739420) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 1008926170412744794) (lf 125905692565667) (lf 125905692565667)) (node (lf 12396716465226540220432) (lf 6051162634893771505672) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3293443)) (node (node (lf 647185) (lf 9150666019036560490540) (lf 647185) (lf 647185)) (node (lf 1062946280693907620) (lf 1130496974353940492) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122610245001371) (lf 101164465651724) (lf 122610245001371) (lf 122610245001371)) (lf 3227993)) (node (node (lf 117108525670533) (lf 123158187999296) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557179412) (lf 1130496975293464602) (lf 3557179412) (lf 3557179412)) (node (lf 66527500755045) (lf 118759604551712) (lf 66527500755045) (lf 66527500755045)) (lf 105560230330379)) (node (node (lf 17594132414476) (lf 1116994970223198266) (lf 17594132414476) (lf 17594132414476)) (node (lf 1613893) (lf 1130507971483648042) (lf 1613893) (lf 1613893)) (lf 2023635) (lf 9150422813661565763608))) (node (node (node (lf 4630814725) (lf 8412526040109193527340) (lf 4630814725) (lf 4630814725)) (node (lf 11879637157) (lf 1117015860944126048) (lf 11879637157) (lf 11879637157)) (node (lf 121510330671253) (lf 6493992579054663139336) (lf 121510330671253) (lf 121510330671253)) (lf 3260687)) (node (node (lf 3288473613) (lf 7527136372163099492404) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 134700106776596) (lf 11879702695) (lf 11879702695)) (node (lf 14832738461) (lf 7453250299084138692628) (lf 14832738461) (lf 14832738461)) (lf 1116976278524854283)) (node (node (lf 10671562903) (lf 14227914836) (lf 10671562903) (lf 10671562903)) (node (lf 16711622809) (lf 134701985955872) (lf 16711622809) (lf 16711622809)) (node (lf 15906480301) (lf 7969786166841337839658) (lf 15906480301) (lf 15906480301)) (lf 1080983764853276683)) (node (node (lf 4228112411) (lf 8855419045659984740416) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276964839556) (lf 1103500667773452336) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 974951) (lf 8265123213309972791320))) (node (node (node (lf 1188959098322862084) (lf 9150422824656682041388) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1400875) (lf 1130488177992351752) (lf 1400875) (lf 1400875)) (node (lf 1777753) (lf 6272559594774731063308) (lf 1777753) (lf 1777753)) (lf 3277089)) (node (node (lf 10134659219) (lf 8412670159695316156468) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132681342992) (lf 1103500665894404116) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287299617) (lf 747680004065984534) (lf 53332287299617) (lf 53332287299617)) (lf 1026919677798285323)) (node (node (lf 119309428007061) (lf 15301689444) (lf 119309428007061) (lf 119309428007061)) (node (lf 1126002723126591642) (lf 1130494776941264932) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1958062) (lf 972881985465417790) (lf 1958062) (lf 1958062)) (lf 702645111598841880)) (node (node (lf 53328528777241) (lf 954875278302806092) (lf 53328528777241) (lf 53328528777241)) (node (lf 99740291233317385855918090) (lf 138004682702958) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2056429) (lf 774704904928591900))) (node (node (node (lf 81000834017453136196747268) (lf 9150539918246993887276) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102266125508770) (lf 137997836746760) (lf 102266125508770) (lf 102266125508770)) (node (lf 16711884953) (lf 675616915288408076) (lf 16711884953) (lf 16711884953)) (lf 3309873)) (node (node (lf 46732801187861) (lf 1080962874132480052) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686353) (lf 138001058545686) (lf 16174686353) (lf 16174686353)) (node (lf 15302680738) (lf 972859989864153110) (lf 15302680738) (lf 15302680738)) (lf 16107044875)) (node (node (lf 102814874558611) (lf 8265096210403906191418) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581121) (lf 1103478676869480486) (lf 1581121) (lf 1581121)) (node (lf 140753663541424) (lf 1071961172301643838) (lf 140753663541424) (lf 140753663541424)) (lf 7527082313574408159256)) (node (node (lf 11476967587) (lf 8855419056655101018196) (lf 11476967587) (lf 11476967587)) (node (lf 112713566560397) (lf 138002266128458) (lf 112713566560397) (lf 112713566560397)) (lf 7382745150) (lf 10469818396)))) (node (node (node (node (lf 1335429) (lf 9150593952646429409308) (lf 1335429) (lf 1335429)) (node (lf 15369347237) (lf 8855464095949909688410) (lf 15369347237) (lf 15369347237)) (node (lf 14698586323) (lf 6051207670890045292552) (lf 14698586323) (lf 14698586323)) (lf 3227913)) (node (node (lf 647175) (lf 116560312827956) (lf 647175) (lf 647175)) (node (lf 1433647) (lf 1130507969470382092) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029609626) (lf 7453367388276404027404) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3342687)) (node (node (lf 7822122132367603810436) (lf 131954281152576) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973625493) (lf 1130507970409906202) (lf 101716973625493) (lf 101716973625493)) (node (lf 61030076801099) (lf 972881979022753824) (lf 61030076801099) (lf 61030076801099)) (lf 1026932871938015243)) (node (node (lf 121506572230805) (lf 918839884214009920) (lf 121506572230805) (lf 121506572230805)) (node (lf 55531042086981) (lf 1130522265135022122) (lf 55531042086981) (lf 55531042086981)) (lf 2056371) (lf 864774698452910104))) (node (node (node (lf 10000375941) (lf 112161729380396) (lf 10000375941) (lf 10000375941)) (node (lf 11879637129) (lf 1117018059967348836) (lf 11879637129) (lf 11879637129)) (node (lf 9003002017000365523092) (lf 855785093397463048) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162391)) (node (node (lf 5435957257) (lf 864790091347263540) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 1130494775867523092) (lf 12819226795) (lf 12819226795)) (node (lf 6510338079) (lf 7969849205141493235732) (lf 6510338079) (lf 6510338079)) (lf 864776894657298443)) (node (node (lf 13745439023113) (lf 123159932829786) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576115739) (lf 138001460477984) (lf 34638576115739) (lf 34638576115739)) (node (lf 7584211051) (lf 8781559999676346351658) (lf 7584211051) (lf 7584211051)) (lf 1080987063388209163)) (node (node (lf 6375858207) (lf 1026926275271098432) (lf 6375858207) (lf 6375858207)) (node (lf 14564237449) (lf 138000521297968) (lf 14564237449) (lf 14564237449)) (lf 8121139304) (lf 1008889886260592664))) (node (node (node (lf 1187977) (lf 8412580083304722071596) (lf 1187977) (lf 1187977)) (node (lf 58827831877675) (lf 1130493675550572552) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526963769369) (lf 7231790286609372577804) (lf 66526963769369) (lf 66526963769369)) (lf 3260711)) (node (node (lf 10403111059) (lf 9150539922645040398388) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 137998642249748) (lf 11879702701) (lf 11879702701)) (node (lf 53332220182560) (lf 82470351667222) (lf 53332220182560) (lf 53332220182560)) (lf 12482723847)) (node (node (lf 972878684850667656) (lf 16107044966) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362592315) (lf 134702523777060) (lf 4362592315) (lf 4362592315)) (node (lf 62129856716849) (lf 909834889216999492) (lf 62129856716849) (lf 62129856716849)) (lf 94568200896536)) (node (node (lf 53330676293657) (lf 981896875798642764) (lf 53330676293657) (lf 53330676293657)) (node (lf 14631403723) (lf 1103500668712976446) (lf 14631403723) (lf 14631403723)) (lf 2105565) (lf 7822230220953321111580))) (node (node (node (lf 112710479126669) (lf 981879283881033772) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131661) (lf 137997836943368) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564368537) (lf 8781343810401557757964) (lf 14564368537) (lf 14564368537)) (lf 3309887)) (node (node (lf 99516071190675) (lf 112162668904506) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959857203) (lf 1130514567211335702) (lf 3959857203) (lf 3959857203)) (node (lf 57181383442468) (lf 999883785980084250) (lf 57181383442468) (lf 57181383442468)) (lf 954865381221548043)) (node (node (lf 120409073868947) (lf 9150539925943575281722) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738289045536) (lf 1130507971215212582) (lf 35738289045536) (lf 35738289045536)) (node (lf 974899) (lf 999917871512141912) (lf 974899) (lf 974899)) (lf 9150395792063801491480)) (node (node (lf 12013854883) (lf 1008922871877861460) (lf 12013854883) (lf 12013854883)) (node (lf 1062970472097464460) (lf 16442523728) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 17248952545) (lf 8043618171436002656284))))) (node (node (node (node (node (lf 286725) (lf 9150422815860589019164) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 9150611997831264501844) (lf 1351717) (lf 1351717)) (node (lf 7449747535) (lf 1103512765085892696) (lf 7449747535) (lf 7449747535)) (lf 3187075)) (node (node (lf 112711552966797) (lf 1026915280154820652) (lf 112711552966797) (lf 112711552966797)) (node (lf 24741830492172) (lf 1103466580496564236) (lf 24741830492172) (lf 24741830492172)) (node (lf 52232909840411) (lf 7453250294686092181516) (lf 52232909840411) (lf 52232909840411)) (lf 3260747)) (node (node (lf 86321931657349) (lf 12483084346) (lf 86321931657349) (lf 86321931657349)) (node (lf 12148170915) (lf 134700241584150) (lf 12148170915) (lf 12148170915)) (node (lf 1099004218327990436) (lf 101166075904032) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1116994970222804999)) (node (node (lf 981886983952621714) (lf 9150566947541339553850) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1153027620231119024) (lf 1130522264866586662) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 2023669) (lf 119856968712216))) (node (node (node (lf 1409359877) (lf 1080949679992913948) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 1117012562409242714) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734814781461) (lf 738665108095631368) (lf 46734814781461) (lf 46734814781461)) (lf 3195149)) (node (node (lf 1302673) (lf 12080463924) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 1103503963892465676) (lf 3154468903) (lf 3154468903)) (node (lf 14832853197) (lf 8781559983183671934988) (lf 14832853197) (lf 14832853197)) (lf 3342703)) (node (node (lf 1237015) (lf 125358016593996) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 134700510019610) (lf 12953526453) (lf 12953526453)) (node (lf 60480320782378) (lf 1071978764487606304) (lf 60480320782378) (lf 60480320782378)) (lf 1026937269984591883)) (node (node (lf 120956816359564) (lf 954868681233039424) (lf 120956816359564) (lf 120956816359564)) (node (lf 13758931077) (lf 134702523875376) (lf 13758931077) (lf 13758931077)) (lf 2040053) (lf 8043735262827291246616))) (node (node (node (lf 13221798021) (lf 11543560236) (lf 13221798021) (lf 13221798021)) (node (lf 12416589961) (lf 136347495776358) (lf 12416589961) (lf 12416589961)) (node (lf 2023641) (lf 972852293282758664) (lf 2023641) (lf 2023641)) (lf 3162395)) (node (node (lf 11879456909) (lf 8043699249423435006004) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 138001058529300) (lf 1450033) (lf 1450033)) (node (lf 15101321375) (lf 6493947550754970746902) (lf 15101321375) (lf 15101321375)) (lf 954857684640038923)) (node (node (lf 18143619751945) (lf 136354072559706) (lf 18143619751945) (lf 18143619751945)) (node (lf 34088820228122) (lf 134704670638112) (lf 34088820228122) (lf 34088820228122)) (node (lf 7449960551) (lf 8781560002974881234992) (lf 7449960551) (lf 7449960551)) (lf 131948912394247)) (node (node (lf 14966579351) (lf 1080969471202246720) (lf 14966579351) (lf 14966579351)) (node (lf 58829040083011) (lf 138002266783818) (lf 58829040083011) (lf 58829040083011)) (lf 1153058410315284664) (lf 8855464059666025971736))) (node (node (node (lf 614411) (lf 9150503889449974857772) (lf 614411) (lf 614411)) (node (lf 90068884532267569981440010) (lf 1130500272620437512) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16711885013) (lf 666609717644263436) (lf 16711885013) (lf 16711885013)) (lf 3244331)) (node (node (lf 1220629) (lf 1008905279423381556) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 137998775877654) (lf 12953460909) (lf 12953460909)) (node (lf 140752589668568) (lf 747680008495218710) (lf 140752589668568) (lf 140752589668568)) (lf 15033171975)) (node (node (lf 50031738707987) (lf 7822284280641524072506) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691405471) (lf 1103500666968145956) (lf 106115691405471) (lf 106115691405471)) (node (lf 62129386946608) (lf 111063023288394) (lf 62129386946608) (lf 62129386946608)) (lf 8264916047727113371672)) (node (node (lf 1335331) (lf 8855464088253328293964) (lf 1335331) (lf 1335331)) (node (lf 44535388921869) (lf 1130514570298343492) (lf 44535388921869) (lf 44535388921869)) (lf 7986864223) (lf 9150395794262824747036)))) (node (node (node (node (lf 155659) (lf 9150503880653881835548) (lf 155659) (lf 155659)) (node (lf 11611185315) (lf 1080980466318524500) (lf 11611185315) (lf 11611185315)) (node (lf 62128917192783) (lf 134706147213416) (lf 62128917192783) (lf 62128917192783)) (lf 3252619)) (node (node (lf 918828892453732493) (lf 1116987273641771052) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 95119232770189) (lf 1130493675819008012) (lf 95119232770189) (lf 95119232770189)) (node (lf 51683154018330) (lf 855785093665898508) (lf 51683154018330) (lf 51683154018330)) (lf 3244369)) (node (node (lf 117108257235077) (lf 112163071557696) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482805) (lf 137999044313114) (lf 1482805) (lf 1482805)) (node (lf 65428391780391) (lf 104465953177632) (lf 65428391780391) (lf 65428391780391)) (lf 1008911876090232843)) (node (node (lf 15944730714125) (lf 1080966172667330618) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 1130534359494672422) (lf 5033730115) (lf 5033730115)) (lf 2007219) (lf 10201415704))) (node (node (node (lf 2483134469) (lf 98967589650476) (lf 2483134469) (lf 2483134469)) (node (lf 1324114368627269638) (lf 9150612004428334268512) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 46734747664404) (lf 74773770272776) (lf 46734747664404) (lf 46734747664404)) (lf 3162383)) (node (node (lf 1187857) (lf 837768493851426868) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 1103464382010146836) (lf 7449468967) (lf 7449468967)) (node (lf 15101304989) (lf 855765297221861396) (lf 15101304989) (lf 15101304989)) (lf 864774695634010123)) (node (node (lf 1252017190694215686) (lf 119860995244116) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 136901614280857) (lf 134701314785312) (lf 136901614280857) (lf 136901614280857)) (node (lf 16175177901) (lf 972878685588357156) (lf 16175177901) (lf 16175177901)) (lf 1117009263874179083)) (node (node (lf 4228128799) (lf 8412697187890150195264) (lf 4228128799) (lf 4228128799)) (node (lf 125908377247941) (lf 1130514568956166192) (lf 125908377247941) (lf 125908377247941)) (lf 2023543) (lf 954846691000483864))) (node (node (node (lf 1122313) (lf 7084387488397454164012) (lf 1122313) (lf 1122313)) (node (lf 101166211170440) (lf 1130484879457419272) (lf 101166211170440) (lf 101166211170440)) (node (lf 1826967) (lf 666609712812425228) (lf 1826967) (lf 1826967)) (lf 3326235)) (node (node (lf 1543675923) (lf 9150503893848021368884) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446957) (lf 1130514567077117972) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332690018385) (lf 693636812966674454) (lf 53332690018385) (lf 53332690018385)) (lf 1116987273641295883)) (node (node (lf 101715094462613) (lf 131956428636256) (lf 101715094462613) (lf 101715094462613)) (node (lf 1126004372998078634) (lf 16845176864) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16108085422) (lf 8781623053369664536624) (lf 16108085422) (lf 16108085422)) (lf 85772107743256)) (node (node (lf 53328528793625) (lf 8265096220299510841420) (lf 53328528793625) (lf 53328528793625)) (node (lf 58829979607107) (lf 138003608961118) (lf 58829979607107) (lf 58829979607107)) (lf 2056411) (lf 1080947480969691160))) (node (node (node (lf 80999653353768227677749252) (lf 954857685848326188) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837765199746654370) (lf 1130507969201946632) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 15101272217) (lf 6493929530858903093260) (lf 15101272217) (lf 15101272217)) (lf 3211569)) (node (node (lf 46731190542357) (lf 9150611980239078457396) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030833297) (lf 1103478675795738646) (lf 132503030833297) (lf 132503030833297)) (node (lf 7181475939) (lf 101165136936982) (lf 7181475939) (lf 7181475939)) (lf 835591)) (node (node (lf 85232590957989897410068490) (lf 8855301948771138011194) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144299262110) (lf 1103512761596231716) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1153054011731837104) (lf 118759604682840) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 8855211858086892765208)) (node (node (lf 3422904355) (lf 1117004865827848268) (lf 3422904355) (lf 3422904355)) (node (lf 43985633099788) (lf 138002265931850) (lf 43985633099788) (lf 43985633099788)) (lf 7919747166) (lf 116558702215196)))) (node (node (node (node (lf 548899) (lf 9150539909450900865052) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 8855446081551400173658) (lf 125906229436579) (lf 125906229436579)) (node (lf 12396716473473078771728) (lf 6272523563778688778248) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3318163)) (node (node (lf 253963) (lf 102266661453876) (lf 253963) (lf 253963)) (node (lf 1062946280693907596) (lf 1103478675124649996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 120410684874907) (lf 101164465848332) (lf 120410684874907) (lf 120410684874907)) (lf 3342681)) (node (node (lf 117110136348821) (lf 125357211287616) (lf 117110136348821) (lf 117110136348821)) (node (lf 29140413874196) (lf 1130500273828397082) (lf 29140413874196) (lf 29140413874196)) (node (lf 66528037642343) (lf 12348882976) (lf 66528037642343) (lf 66528037642343)) (lf 1080969471201902603)) (node (node (lf 15944663597068) (lf 9150666026733141884986) (lf 15944663597068) (lf 15944663597068)) (node (lf 46734412128323) (lf 1130514568553513002) (lf 46734412128323) (lf 46734412128323)) (lf 2023603) (lf 8043645190834743672856))) (node (node (node (lf 9463472261) (lf 9150395803058917769260) (lf 9463472261) (lf 9463472261)) (node (lf 12416508069) (lf 9150666047623862812768) (lf 12416508069) (lf 12416508069)) (node (lf 9003002018649834406084) (lf 7969732104954111623176) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293455)) (node (node (lf 5435957261) (lf 7822284277342989189172) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 137998641659924) (lf 12819243183) (lf 12819243183)) (node (lf 1826911) (lf 855785094202769428) (lf 1826911) (lf 1826911)) (lf 810733698323546123)) (node (node (lf 86871620378770) (lf 14227947604) (lf 86871620378770) (lf 86871620378770)) (node (lf 1116998273120764056) (lf 138000520839200) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1080994217999302828) (lf 855785095679164458) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1117012562409111563)) (node (node (lf 6375596059) (lf 9150566950839874437184) (lf 6375596059) (lf 6375596059)) (node (lf 1777861) (lf 1130522265537675312) (lf 1777861) (lf 1777861)) (lf 2040055) (lf 8412697165899917639704))) (node (node (node (lf 1188963496369373188) (lf 7527136367765052981292) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 32438747504683) (lf 134699301470216) (lf 32438747504683) (lf 32438747504683)) (node (lf 66526963769429) (lf 6493920523659648335884) (lf 66526963769429) (lf 66526963769429)) (lf 3162407)) (node (node (lf 10403094675) (lf 954862083894837300) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 1103503964429336596) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332622901328) (lf 101165136347158) (lf 53332622901328) (lf 53332622901328)) (lf 98963160465419)) (node (node (lf 828746454143238280) (lf 131956697071716) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564735) (lf 1130496975964553252) (lf 1564735) (lf 1564735)) (node (lf 1974385) (lf 999903583229689918) (lf 1974385) (lf 1974385)) (lf 702645111867277336)) (node (node (lf 35736342732817) (lf 8855392030659290234956) (lf 35736342732817) (lf 35736342732817)) (node (lf 99740291233317385788735498) (lf 1130514569895690302) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2056413) (lf 9150359765465805717532))) (node (node (node (lf 86321394720901) (lf 8265123224305089069100) (lf 86321394720901) (lf 86321394720901)) (node (lf 102266259726498) (lf 1103503963624030216) (lf 102266259726498) (lf 102266259726498)) (node (lf 15101272277) (lf 6272586616372495335436) (lf 15101272277) (lf 15101272277)) (lf 3326257)) (node (node (lf 46732801122309) (lf 1116991671688314932) (lf 46732801122309) (lf 46732801122309)) (node (lf 132504104607889) (lf 1103486372377247766) (lf 132504104607889) (lf 132504104607889)) (node (lf 1876069) (lf 8781623039076013375510) (lf 1876069) (lf 1876069)) (lf 16643981319)) (node (node (lf 120407060603027) (lf 8412670162993851039802) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356162593) (lf 1130500274633703462) (lf 35738356162593) (lf 35738356162593)) (node (lf 140753663525040) (lf 118754235842640) (lf 140753663525040) (lf 140753663525040)) (lf 8043591147639215128600)) (node (node (lf 12013838499) (lf 9150566961834990714964) (lf 12013838499) (lf 12013838499)) (node (lf 1062970472097464516) (lf 1130534361910591562) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 17249018097) (lf 10469851164)))) (node (node (node (node (lf 1335443) (lf 1026906483793362972) (lf 1335443) (lf 1335443)) (node (lf 12148056197) (lf 9150612001129799385178) (lf 12148056197) (lf 12148056197)) (node (lf 14295916691) (lf 828744803935240200) (lf 14295916691) (lf 14295916691)) (lf 3260681)) (node (node (lf 385055) (lf 119858847760436) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 1130514566540247052) (lf 3288719403) (lf 3288719403)) (node (lf 9224362949183415074970) (lf 909804095912099852) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3228009)) (node (node (lf 7822230220957885309074) (lf 136352327729216) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1098979476296319140) (lf 1130514567479771162) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 61030076604459) (lf 6979977248) (lf 61030076604459) (lf 61030076604459)) (lf 112157300195339)) (node (node (lf 121506572230797) (lf 9150503900445091135552) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042021381) (lf 1130525563669954602) (lf 55531042021381) (lf 55531042021381)) (lf 1859795) (lf 8855301930079440338968))) (node (node (node (lf 11074117765) (lf 116559775957036) (lf 11074117765) (lf 11074117765)) (node (lf 12416508041) (lf 1080989262411546724) (lf 12416508041) (lf 12416508041)) (node (lf 1777875) (lf 972878683709308936) (lf 1777875) (lf 1777875)) (lf 3227927)) (node (node (lf 3288604689) (lf 864790091615698996) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 1130496974890811412) (lf 16040452267) (lf 16040452267)) (node (lf 6376087631) (lf 909808493958610964) (lf 6376087631) (lf 6376087631)) (lf 1026906483658555403)) (node (node (lf 48929945346069) (lf 125358956118106) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638576050203) (lf 134703328296992) (lf 34638576050203) (lf 34638576050203)) (node (lf 62129856929871) (lf 93465468338218) (lf 62129856929871) (lf 62129856929871)) (lf 1117015860944044043)) (node (node (lf 10671579287) (lf 9150611986836148224064) (lf 10671579287) (lf 10671579287)) (node (lf 14497120392) (lf 1103512762401538096) (lf 14497120392) (lf 14497120392)) (lf 8121139288) (lf 1008889886529028120))) (node (node (node (lf 1253513) (lf 864785693569187884) (lf 1253513) (lf 1253513)) (node (lf 58827831894059) (lf 1103473177297993736) (lf 58827831894059) (lf 58827831894059)) (node (lf 1549304248956297300) (lf 7453151215494289850380) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3309863)) (node (node (lf 12013723795) (lf 8265123228703135580212) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 1103512760522489876) (lf 132503030849709) (lf 132503030849709)) (node (lf 1153045214564942040) (lf 1071939182068498454) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 12482723851)) (node (node (lf 972878684850651272) (lf 16643981414) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592303) (lf 138001058660388) (lf 4362592303) (lf 4362592303)) (node (lf 62129454063665) (lf 107764488208452) (lf 62129454063665) (lf 62129454063665)) (lf 7084324427007554584600)) (node (node (lf 87045020344130017658339344) (lf 9150566957436944203852) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14631403723) (lf 1130525565012131902) (lf 14631403723) (lf 14631403723)) (lf 2007277) (lf 8412526031313100505116))) (node (node (node (lf 112711552868493) (lf 9150566939844758159404) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 1130534357481406472) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711950553) (lf 909804095509102604) (lf 16711950553) (lf 16711950553)) (lf 3350935)) (node (node (lf 117108257235091) (lf 116560715481146) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187619) (lf 134700241387542) (lf 3557187619) (lf 3557187619)) (node (lf 55531914428452) (lf 1071941381091754010) (lf 55531914428452) (lf 55531914428452)) (lf 981886979388424203)) (node (node (lf 837756402579759250) (lf 8265123232001670463546) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362469408) (lf 1130511269750145062) (lf 4362469408) (lf 4362469408)) (node (lf 811091) (lf 1071975465952804952) (lf 811091) (lf 811091)) (lf 102264782405656)) (node (node (lf 15235080355) (lf 8855446078252865290324) (lf 15235080355) (lf 15235080355)) (node (lf 8707854107422429315212) (lf 134706147213392) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17248952513) (lf 8264979100320919928860))))) (node (node (node (node (node (lf 548869) (lf 8043645193033766928412) (lf 548869) (lf 548869)) (node (lf 29140078338083) (lf 116555346919508) (lf 29140078338083) (lf 29140078338083)) (node (lf 6375989323) (lf 134705073422430) (lf 6375989323) (lf 6375989323)) (lf 3195139)) (node (node (lf 774704907479523460) (lf 9150611975841031946284) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26391299260428) (lf 1130488178260787212) (lf 26391299260428) (lf 26391299260428)) (node (lf 50033349713947) (lf 7969759128750899150860) (lf 50033349713947) (lf 50033349713947)) (lf 3293515)) (node (node (lf 99516339658901) (lf 12483117114) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170899) (lf 137998776467478) (lf 12148170899) (lf 12148170899)) (node (lf 9003074083391570215076) (lf 972867685371379744) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1116994970222805003)) (node (node (lf 1286173) (lf 1008908578226700346) (lf 1286173) (lf 1286173)) (node (lf 140750441922744) (lf 1130525563401519142) (lf 140750441922744) (lf 140750441922744)) (lf 2056437) (lf 123155503644696))) (node (node (node (lf 2483101701) (lf 1116978477548748828) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 9150666044325327929434) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933972254741) (lf 747672307484590088) (lf 48933972254741) (lf 48933972254741)) (lf 3244301)) (node (node (lf 1433745) (lf 131953475846196) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 1130525561656688652) (lf 4228243499) (lf 4228243499)) (node (lf 14832853149) (lf 76972793921548) (lf 14832853149) (lf 14832853149)) (lf 3252619)) (node (node (lf 10256524826167014998022) (lf 13691043916) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115288703129) (lf 137999044902938) (lf 106115288703129) (lf 106115288703129)) (node (lf 58830449360938) (lf 7969759141945038684196) (lf 58830449360938) (lf 58830449360938)) (lf 116555346771979)) (node (node (lf 1302559) (lf 8855392024062220468288) (lf 1302559) (lf 1302559)) (node (lf 15369674949) (lf 138001058758704) (lf 15369674949) (lf 15369674949)) (lf 2007269) (lf 8265096191712208519192))) (node (node (node (lf 73735) (lf 11543593004) (lf 73735) (lf 73735)) (node (lf 828759099600830600) (lf 1117024657037197414) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1777815) (lf 8781623031379431981064) (lf 1777815) (lf 1777815)) (lf 3195163)) (node (node (lf 11879456905) (lf 8265060178308352278580) (lf 11879456905) (lf 11879456905)) (node (lf 35737416622125) (lf 1103486372243030036) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967070879) (lf 7010456384819777716246) (lf 14967070879) (lf 14967070879)) (lf 981879282806915079)) (node (node (lf 48930482233365) (lf 125359358771296) (lf 48930482233365) (lf 48930482233365)) (node (lf 32438948806682) (lf 134705073340448) (lf 32438948806682) (lf 32438948806682)) (node (lf 7449960527) (lf 972874282441506864) (lf 7449960527) (lf 7449960527)) (lf 131948912394251)) (node (node (lf 14966841503) (lf 1116998268758081600) (lf 14966841503) (lf 14966841503)) (node (lf 58829979623499) (lf 16443179088) (lf 58829979623499) (lf 58829979623499)) (lf 9445854497302812229816) (lf 9150611964845915668504))) (node (node (node (lf 1155085) (lf 8043735273822407524396) (lf 1155085) (lf 1155085)) (node (lf 102816082665643) (lf 134702523547656) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564368537) (lf 8781316788803793485836) (lf 14564368537) (lf 14564368537)) (lf 3260715)) (node (node (lf 29139004465171) (lf 1008905279691817012) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686289) (lf 1130493676490096662) (lf 11879686289) (lf 11879686289)) (node (lf 140752589652184) (lf 6494019608349008805910) (lf 140752589652184) (lf 140752589652184)) (lf 15033171979)) (node (node (lf 85231410240267290920763402) (lf 8043645209526441345082) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144299262110) (lf 1130525563267301412) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 132507192107185) (lf 1071967774337515594) (lf 132507192107185) (lf 132507192107185)) (lf 8412490000317058220056)) (node (node (lf 2617548835) (lf 9150611993433217990732) (lf 2617548835) (lf 2617548835)) (node (lf 42336231399437) (lf 134703328395332) (lf 42336231399437) (lf 42336231399437)) (lf 7986864191) (lf 102265050841116)))) (node (node (node (node (lf 286731) (lf 8412670146501176623132) (lf 286731) (lf 286731)) (node (lf 12148056227) (lf 1117009263874359380) (lf 12148056227) (lf 12148056227)) (node (lf 62128917192781) (lf 138004682096744) (lf 62128917192781) (lf 62128917192781)) (lf 3260675)) (node (node (lf 918828892453707908) (lf 1080958476085968940) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318390243469) (lf 1103473177566429196) (lf 97318390243469) (lf 97318390243469)) (node (lf 50033282596890) (lf 882806691430170636) (lf 50033282596890) (lf 50033282596890)) (lf 3293521)) (node (node (lf 117110136316053) (lf 116561118134336) (lf 117110136316053) (lf 117110136316053)) (node (lf 29140480991253) (lf 1130493676758532122) (lf 29140480991253) (lf 29140480991253)) (node (lf 4353927054535982596134) (lf 107764488110112) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 1026926274868150283)) (node (node (lf 18143888187405) (lf 1116994970223165498) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570650179) (lf 1130500274902138922) (lf 5570650179) (lf 5570650179)) (lf 2056439) (lf 131951596797976))) (node (node (node (lf 4630618117) (lf 7822230229749414133804) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 1080987063388258400) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48384216432660) (lf 1071931485487104008) (lf 48384216432660) (lf 48384216432660)) (lf 3211535)) (node (node (lf 1140957193) (lf 8855274923874838855732) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 1130485979774369812) (lf 7449600047) (lf 7449600047)) (node (lf 14832804045) (lf 972858889278324756) (lf 14832804045) (lf 14832804045)) (lf 954846689523597323)) (node (node (lf 1252017190627065862) (lf 123159530176596) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12953526425) (lf 137999849668640) (lf 12953526425) (lf 12953526425)) (node (lf 15906676941) (lf 855785095410728998) (lf 15906676941) (lf 15906676941)) (lf 1008926169741606923)) (node (node (lf 6375612447) (lf 981890278728876096) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311429) (lf 134701986218032) (lf 125907840311429) (lf 125907840311429)) (lf 991351) (lf 8855392002071987912728))) (node (node (node (lf 9739988966106397196292) (lf 8043618180232095678508) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101166882275464) (lf 1103464381204840456) (lf 101166882275464) (lf 101166882275464)) (node (lf 2023575) (lf 6051198665889813790732) (lf 2023575) (lf 2023575)) (lf 3178785)) (node (node (lf 1812111379) (lf 8043735278220454035508) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672337) (lf 134700107169812) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332690018337) (lf 8781343815899115896854) (lf 53332690018337) (lf 53332690018337)) (lf 864790088797028363)) (node (node (lf 101715094462601) (lf 136354475212896) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126004372998078618) (lf 138004682096672) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16108085422) (lf 909831590682116158) (lf 16108085422) (lf 16108085422)) (lf 7822122132363240767512)) (node (node (lf 53330676293663) (lf 8412670172889455689804) (lf 53330676293663) (lf 53330676293663)) (node (lf 99739700883462732043010058) (lf 16443179112) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2056379) (lf 1116976278525526040))) (node (node (node (lf 81000833945388945089052676) (lf 954857686116761644) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95669055742114) (lf 1130514566271811592) (lf 95669055742114) (lf 95669055742114)) (node (lf 2040025) (lf 7231799293808627335180) (lf 2040025) (lf 2040025)) (lf 3244337)) (node (node (lf 46732801155093) (lf 1080962874132447284) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460881) (lf 1130500273559961622) (lf 12953460881) (lf 12953460881)) (node (lf 7181492323) (lf 7969849206241004863510) (lf 7181492323) (lf 7181492323)) (lf 835595)) (node (node (lf 102815008792731) (lf 9150449853951027707962) (lf 102815008792731) (lf 102815008792731)) (node (lf 105565935485086) (lf 1130534359360454692) (lf 105565935485086) (lf 105565935485086)) (node (lf 132507124990128) (lf 1071975470918910040) (lf 132507124990128) (lf 132507124990128)) (lf 9150359763266782461976)) (node (node (lf 6644129827) (lf 9150666036628746534988) (lf 6644129827) (lf 6644129827)) (node (lf 42336164282380) (lf 1130525565817438282) (lf 42336164282380) (lf 42336164282380)) (lf 7919747134) (lf 123155772080156)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412724189696705167388) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 9150593986731289870426) (lf 12148121765) (lf 12148121765)) (node (lf 6107603027) (lf 6493884492663606050824) (lf 6107603027) (lf 6107603027)) (lf 3178761)) (node (node (lf 385035) (lf 105565196386356) (lf 385035) (lf 385035)) (node (lf 1062944631225090188) (lf 1130500272888872972) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9224371956933029675210) (lf 7231979437793722482700) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277151)) (node (node (lf 117110136283269) (lf 12885737536) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557064724) (lf 138001058578458) (lf 3557064724) (lf 3557064724)) (node (lf 66528037642341) (lf 882809985133166624) (lf 66528037642341) (lf 66528037642341)) (lf 1116998268757737483)) (node (node (lf 17594132365324) (lf 8043699256020504772672) (lf 17594132365324) (lf 17594132365324)) (node (lf 55530505150531) (lf 134701583564842) (lf 55530505150531) (lf 55530505150531)) (lf 2056419) (lf 8412580072309605793816))) (node (node (node (lf 10000343173) (lf 102266124582956) (lf 10000343173) (lf 10000343173)) (node (lf 11208532105) (lf 125351439941732) (lf 11208532105) (lf 11208532105)) (node (lf 9003002018649834406036) (lf 6494019600652427411464) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3178773)) (node (node (lf 2214731785) (lf 8043645206227906461748) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 1103472078591655956) (lf 16040468655) (lf 16040468655)) (node (lf 6510338139) (lf 101165002522644) (lf 6510338139) (lf 6510338139)) (lf 10469212171)) (node (node (lf 1253401) (lf 131955623329876) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 16845832224) (lf 1531963) (lf 1531963)) (node (lf 1957999) (lf 909820588586516522) (lf 1957999) (lf 1957999)) (lf 1026943867054456843)) (node (node (lf 4228112407) (lf 1008911876493148224) (lf 4228112407) (lf 4228112407)) (node (lf 1613961) (lf 1130525564072607792) (lf 1613961) (lf 1613961)) (lf 2039929) (lf 981868288764755992))) (node (node (node (lf 1188963496839159814) (lf 7822284272944942678060) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 58827026571307) (lf 137997836353544) (lf 58827026571307) (lf 58827026571307)) (node (lf 53332287332377) (lf 828743704692031500) (lf 53332287332377) (lf 53332287332377)) (lf 3211559)) (node (node (lf 12013707411) (lf 954862084163272756) (lf 12013707411) (lf 12013707411)) (node (lf 91882494649641645491191824) (lf 1130525562193559572) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332622901280) (lf 855766396733489174) (lf 53332622901280) (lf 53332622901280)) (lf 1080962874132037643)) (node (node (lf 972861642219094152) (lf 136354743648356) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356244527) (lf 1103478676735262756) (lf 35738356244527) (lf 35738356244527)) (node (lf 62129856913489) (lf 104465953521726) (lf 62129856913489) (lf 62129856913489)) (lf 9150287705672744402968)) (node (node (lf 53330676293661) (lf 9150539935839179931724) (lf 53330676293661) (lf 53330676293661)) (node (lf 14631403723) (lf 134702925742142) (lf 14631403723) (lf 14631403723)) (lf 2105589) (lf 98966515908636))) (node (node (node (lf 112709673787525) (lf 8412697176895033917484) (lf 112709673787525) (lf 112709673787525)) (node (lf 1417261) (lf 1130525561388253192) (lf 1417261) (lf 1417261)) (node (lf 123709622493337) (lf 7010456379322219577356) (lf 123709622493337) (lf 123709622493337)) (lf 3244351)) (node (node (lf 83417800140907063963435012) (lf 9150666023434607001652) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8855301943827497320592) (lf 1130507970141470742) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 57731139018789) (lf 747682203089240090) (lf 57731139018789) (lf 57731139018789)) (lf 16643981323)) (node (node (lf 120409073885339) (lf 954865382698156090) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362584112) (lf 138001058676774) (lf 4362584112) (lf 4362584112)) (node (lf 974947) (lf 1071975465952673872) (lf 974947) (lf 974947)) (lf 8412526029114077249560)) (node (node (lf 15235063971) (lf 8412724220483030745172) (lf 15235063971) (lf 15235063971)) (node (lf 990904631520952460) (lf 134704670638160) (lf 990904631520952460) (lf 990904631520952460)) (lf 17249018081) (lf 131951865233436)))) (node (node (node (node (lf 10872832132) (lf 8855464061865049227292) (lf 10872832132) (lf 10872832132)) (node (lf 15369412773) (lf 119853881802842) (lf 15369412773) (lf 15369412773)) (node (lf 1794259) (lf 7010438362724686807048) (lf 1794259) (lf 1794259)) (lf 3293449)) (node (node (lf 647199) (lf 123157382692916) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 134699570298892) (lf 3288719399) (lf 3288719399)) (node (lf 9224371956382669815962) (lf 7969903243938975268876) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244399)) (node (node (lf 7822230218758660702340) (lf 116561923440716) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098979476296319124) (lf 137999044706330) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 58830516477995) (lf 118754235842592) (lf 58830516477995) (lf 58830516477995)) (lf 1080976068271767563)) (node (node (lf 120956816408724) (lf 8043735284817523802176) (lf 120956816408724) (lf 120956816408724)) (node (lf 11953940561512599404548) (lf 134701583761450) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1859763) (lf 9150449835259330035736))) (node (node (node (lf 13221601413) (lf 119858310889516) (lf 13221601413) (lf 13221601413)) (node (lf 12416589989) (lf 1117018059967381604) (lf 12416589989) (lf 12416589989)) (node (lf 1827033) (lf 101164197412872) (lf 1827033) (lf 1827033)) (lf 3277079)) (node (node (lf 5436088337) (lf 8855301945472603127860) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 1103478675661520916) (lf 12819226791) (lf 12819226791)) (node (lf 6376087583) (lf 693636808134836246) (lf 6376087583) (lf 6376087583)) (lf 85769020735499)) (node (node (lf 18143619768329) (lf 14630568026) (lf 18143619768329) (lf 18143619768329)) (node (lf 32439015923739) (lf 138002265882656) (lf 32439015923739) (lf 32439015923739)) (node (lf 7584211047) (lf 1071950177185366058) (lf 7584211047) (lf 7584211047)) (lf 125351439925259)) (node (node (lf 12819095707) (lf 105560230641728) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 1130534360165761072) (lf 1663051) (lf 1663051)) (lf 8121024600) (lf 8855446045267516456984))) (node (node (node (lf 106507) (lf 8855301941074556616748) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 1130494775062216712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1549304248956297240) (lf 666609716033650700) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3326247)) (node (node (lf 12013756563) (lf 8855419039062914973748) (lf 12013756563) (lf 12013756563)) (node (lf 12953460911) (lf 1130534358286712852) (lf 12953460911) (lf 12953460911)) (node (lf 123709958095064) (lf 6272631657866327261206) (lf 123709958095064) (lf 123709958095064)) (lf 12885426187)) (node (node (lf 1269787) (lf 16107044970) (lf 1269787) (lf 1269787)) (node (lf 4362592287) (lf 1130507971080994852) (lf 4362592287) (lf 4362592287)) (node (lf 62129789796432) (lf 107764488405060) (lf 62129789796432) (lf 62129789796432)) (lf 7527046284777389129752)) (node (node (lf 87046200935750735069642768) (lf 8855446073854818779212) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1786059) (lf 138001460822078) (lf 1786059) (lf 1786059)) (lf 2007261) (lf 810733701679185948))) (node (node (node (lf 95118293049477) (lf 8412724198492798189612) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 1103463281961631756) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101272217) (lf 7453223273088327909388) (lf 15101272217) (lf 15101272217)) (lf 3178821)) (node (node (lf 99516339626131) (lf 119859250413626) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187603) (lf 137998776270870) (lf 3557187603) (lf 3557187603)) (node (lf 125909316706469) (lf 7453250302382673575962) (lf 125909316706469) (lf 125909316706469)) (lf 102261695397895)) (node (node (lf 981871590655615122) (lf 981886980193992762) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115691389105) (lf 1130514568285077542) (lf 106115691389105) (lf 106115691389105)) (lf 811059) (lf 105563317338136)) (node (node (lf 12013887651) (lf 9150593983432754987092) (lf 12013887651) (lf 12013887651)) (node (lf 1062970472097415308) (lf 138004682096720) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 17248821441) (lf 8412553052910864777244))))))
set_option maxRecDepth 524288 in
private def p25720 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8d4727c5d10b9e39361c583689c9339240514e4b8d4e18f24e0c9c50a8a2702724c63d0ce71a9c31842d78c6a0b5c30ac6150ce5002615185cd05a637dc335800900921814575866107be0984723c51d15f5391603080631625390606080b914e538ae5ae82791721389e354863a9c2701247134df18092009c05b813f16d7013c05188899be2185a005c2bf001608c243dc1bf0386071c0d38b8f16262bac5ce8b3105460184024840b017a028c31686050cd60a8c2e7836906e60b642ac8ba08c971a84325400b803a387400d85d3057e37ec14981e10ba2173c2e683691bc60dc41b9808b010e069c0e381c307c2061c1ef838b047a15b4005888915de2b9c5708afb160609e428e848510f522260248dff0a3a2dac447853f11112dae28e84090b9a384c13c8b0f16ce2dac24285591445384e59a8b1514ca2edc09f80b71c55002e0058aea9bff0aa40318bad16c22cfc5f78279017a102c6fb400b96622e3c5898b9d172a02f4151806101a2102c242800a9bf7173c72041e18ba6173c0f08dfb1bfe0afc70982931c8307e413a4e198b9e38626ffcdff1c81390e15d83709c8339045df8e138b9e384c1b44e419bf62e340f082770ba6173c1628293057609d400e8e1d165201847208e3f017a2d3a720c2bb1bc6379c05581c7181538fe14f804b0b9e38de71e8df69bf737ec0d38e3703c20a345d18063051e2efc14e81c71816379c0e18b0900922d3c05e80a30c5a1814335827705a6173c71ec37306d137ee2e78dfb057e0dc26fdcb4f1c6e07841478bbf051a2e8c5c6804b053a018c13b85cf1bf60da41b98dee8d8f1b1c32a4e3b8362049a71cc6a90ca938de55581e11c6a2d3c058805f0ba638dc5d182971c72071c0e181bf18162c245948e3d027e38ea71ec0491bce37ec71180a3054a08cc5c64e3983c238d415a85cf1c7138ee1208a7c9c73384c1b64e379556078471a8b4f016237ec15a805f04ee173c2e6828904ea2dbc00e802d1c3a2ca40c5806d0c4618143228e3706da071c0e183df18162c245fa80d1090a05a271bc1e11c2638d62e985cf052a0a6415d8e309c670a64718c1f304e938be2e683de9c5b05a4342c0a30c8e1846355862e801705a4323864b0c12184431786850146002c1e741e183c22f4a715c0d10092018c2e785cd1c46028c12a825702ce260432284b70c0a193c0ef4e2381a201247114e298b9e17340c041e18b9e07845df8e1986fe0da20f0ce011746078413c8b6f1c322d3c1218a7d008e02f46fd829d00c638440e381c3037e302c5848b291bce04fc713c0d11c4b028c711c6311c43183470fc63d025138760df8dd89c3307847008ba30b9e029c05482bf056a2e345df827904f62dbc555803d010e061c1b48373169e38641218a7c9c33386409b8145027e2b7c5848e1b81a604d270cc0bd1bf6012c0ee86510c1a186c02b4e178452385631f86a10cb53826093804f1bdb18ec363c6a90c2d07862e78e090d8e07841b446c78b9a1b1c6ff8e01174602940e381c3037e302c5848b2901a237b46f241e18b9e0dc41b98e01174617342e78e09109e21ec12e86c71bfe018c05382b5177e07845a74e099c0238245d14e1386fe2f4a704c0631c060dcc7048dff0b9e0dc414d82bf056a2e345df804b1bdf37bc5ff4e118b9e0dc2707c64103d608a4706c6150cb9382e27685209c1317340e381bf18162ca4703c4851bc9381632e80a30c2a18d2701c5cf06d137e62e785cd1bf138062e782bb04e137fe5a78dfb834e173c2e681a9035637ea6fec1eb045137ee5848b291bf3036c0c24df785a637d60518df38cd637c6354862c9bdf173406082d30cd6181431680a3080237920f0c5cf0b9a02f4169866b0ce21814308862d0ca6028c6f38c0b0992132c0f081871bd606045944ded96522d3c6f58de700c2173c2e6848510f6213c12e81690c8e182431780a3017e2ffa6f5c1870312062c56f8aab1bd300ec0434de78b9a101c6f2c3df17e9378e2e78de1814a029c1b84ddf8b5e17ba6eec5b30bdd16662ea85990b0e0e9c21a4ddb843e27926ecc5cf0b9a06121b5c5af0b750da61b580a906d1375e2d483a1095e10d22e3c5a908ca171a0fec1fb03fa168a6eac5a508f2170a6e9c581091537460b181909b9f16bc2f84dcd8b4a17d42e14dcb83ee007a6e2c5a5083211946e24dc9882e122a196c1070659371e0ed83789b8b045421b432d8b4a0c0c196831e9b8716a420c84670962042421b4dc183ae0de26dfc5a50b850bd62e7834f06a20c2413742e385ea0b8c0554dbd803a13ca6ddc4b300f606822c4c5970b1236426dcc2bb04d936de15c826e9b6b169c28085e1086907d60fa81f306a536ce1a7835303e636c615d826e9b5f113422480e29b5b0c6406b811893cb16ac192831c93c7278c4f285110a2e27aa4f2c9ef0a2627a24f1c9e713ca14544f143538b9e0d4a6d5c6a10c7d36a6181831c83ef07d40fb85a29b4f16d42e14da58ad615d46d1c2b70155172e2fc85ca9b4312dc26c4d9f81a6046a6cec4ab07fd366e23e85ca9b331aa43454d97856e15426caca6f090a29da6c9c5ab043e142210ac225042a007a6c8c4b30bc5363e1e384889b1b0af41384d8b878e14926c4c4ab0bc5361e1e3848e81c303840bf4d85883a007a6c1c5bd0af60c426c0c1f9057208c26bfc2cd0501) (q (ReplayFast.packedGroup 6 0x49c31d863f0d521a8431b865b01ee37f40188b7b046e2d7a73bc27d04f62d7c1208ba88c7339dc58d8b3b1bf22bdc05b813f0c7137e60de8df88c7339ec0238277009e185c30c86a90d56195431c8dfd16f603dc54d827d04f62d7c1198ba881ef17342e78e79159203dc0c381810306029400c80869cf317342e78e789cf717342e78023004a2a6c5648e7981aa06640c14e77808e018c2e78e75111639dc1b681a70386071c5708b23161a02dc09f81270c7e1a8431980a3080e38bc58e4e77962e39ce19288a4911739d42e781bf1ce6222c1b64e7585860ad4286488b837e173c44582df06e1222e0df888b05863842739c1bf0b9e0b1428682c306e139c617d83429cdf2c4c28e8b1c9b2b36545294e6d853a0a7c5b84e6b858a17442e9850d1cd30b0c732c5750a9d182620386089cc7030c72d4de9814a37a255ccab902722b9a700c1c3026919863548660951b38045468a929c9f1734721c3df172938fe35386589c6b04ec0934e0184fe09ec5aa4df58ca2378e353861a8e8b012c3a24be58a3a2dfa4f4c13f03b927062e684090c111a7e02489e88c0b032c068869e8a1b143400486051bc514362868e4e8e630304051450d8c0a14340f0888b0ba6174439889c1048615b47178afb14de2fcc2ac850b0f9204fc59f4b4d85f60c424e0c605111600240f085d30ba215b44e08a439c5e2d824e0c5970b0e174c281824b0b9a0f7c5f985590a1628e427b83b717c91a7e70e8b108c1b0f7c57d460987be2dfa302c88b03c2182434f851d0c0a02f4306460583c21a7c28e8e430c121024032888b0c0a06ac306498d937e14fc4e047318b9e0cbc1b4460d8ba617442b68df51699181602582a30b9e028c31686310c0a183433586590e6237c234fce431c9e182402581e10812019444582a3131a380434f8b310356028c318860d0cb2290c530824317422d5428581e70455290e02581ab014618c430686590c5a181430b813f009e00145d0850b045527a605186310c1a18f4097469f9c021a7a4c6ce431c9e182402581e10812019444582a30ba609dc4c6829304862e8453085590172287c0d58b30931b38d413b8e430c12078420480651116174c2e885cf0b9a0aec13a801d1c3a398c71f80bd161a15b45a685590a1628844c68a43078e02144f44e63835606c45864e438c12078420480650a1a222c2e78e4315d60aec138827504ee00745728e1d017a2b840d48e3e9c8714747214e618cda0b52721c5d30ba215b45838df58ab2142c5214a8d84f22a325c5c95f0a7e25623a2c025009d18260048b2f03c20024445850d15d2012420480650546173c05e81ab014618b4302866b171615643a2450d9c86002428686091bc738bc5bf46258d56189250fcdf505a918260f086090a1a173428583df17e51d1671e82d88a1b070c6fc8609001207842868b110a162c9a286c1e10e8a1824004850d0a3a287c2268b868a1b078430483550a1a378c2f84e37889a2fe26f1c60903c21d1428e8a1f8ba617442e684850a7e15b45114745838637e4722860903c2222c15180090b9e17345b88b1300960f7c226869f172a2e7420481b5014618b4302866b0e630da41b9853f05b1195e01e80868c13070c6fc81e111160a8c00485cd07be113432b8e4316e22e745898b950816019434f804b089a2e742e781b51c6e11345ce8485036a0194025860901461a7e0608b988c1309dc032804b0c5e18c4304860d0c8e1a0c32c822b002200546f18169079e061c1f0806b011a2a4a32bc1c3089a37e40f0888b0546002434f87310a3a195c5888745170d195e031804b03d637c413086570d56198a3a2c1e10012222c0e1869f0e6214742e68485143d1cc603181c3089a17341ef8df9163a2dfc5f781b50816398471f469f80c611342e683df1bf20a8c34f855b0ab20b3c3988b1d16fe2fbc0da804b1be2102c70246738ce61962398c5cd0a3a2fe43a2804b1cca1cc23a2c40917f2018c3a2860d0cb237c45c547458c62028c0da8b1e8d3f11346fc82a31cc6102428e85490d3e183432c8745170e399e0258df08e8b174c2e8856d0b9a1d145118df11ccb12145884e6380c611342e683df1bf20a8c58e8b7f17de012c6f8840b036a19643068631014639860608bec813714ec04d4e5f8c5a1aa43114e5d807e022a72dc035010d26362e785cd144226340b188249cb318c40514e438386390a72bc1e504e937c60f5822a977702dc59a488b91162cd405f8bb09117078443d800916ea0ab402585cf111602a40d381bf162a018405186310c1a19645dd850b045607940f58275171d222e0048b7503c2395c6f8888a9c87173c7214e578b9e01840318b15171e376415d8e4d803a09d2445c87b055a012c2e780a30c62183432c837105762e3c0f5888a9bff0aec13a4df1966a06a40d58b151bf22bba445c22b0a162eea43dc5cd08120f7c5d640098b9e0afc00481a706e1026e4458545111d002e2ad87c90a8a1f32004c1e110f6002c2e885cf1c9a0aa40318e351c020afc2e78235047a0da41b88373038e070c04d8dff00122a2c5418a8d1be2292a6ffcb3516b229946f88aee8013018c13d80b30011026e2e6809b08120f7c6ff487b801638d470082bf03c2173c43d83709cab013c729c003024d0b5e16b80a29ca301b416986250cdb1aac336400b8016) (ReplayFast.packedGroup 6 0x344755863b0c7e18f435486a10d4e185c319864902ce05a41ab8b7f07b60fcc7718b7c86af01840d38485170e071c5bd8e7f06ae0f2c051404d834e02a42e685cf037e07040268ecd1c3e3adc5bd8b87165e3b9c3048b7104aa09d413b801d03060f7c0c38b7f00ca39241ba8b751d9e3aec3508a910c5201b2724c13f1dce3adc0ee8e9d0ca63ad43508abb0c5239e40368a909c3f02a47518ec91c863b7470f4e438b9a018c0328e429c3f3a8c76681bf034e011c7248b93166202dc09f8edf014618c473d86a70006387a76fcea301520abc74bc553174539ee7668ea3166204fc05b88889c933b340df8df9034e011c2e685cf1dda392474b813f166e2cec7778ab5054e008c06a80a3030618b40c386a90c4601b413d8ede9c933bb476681bf034e011c77880031cf6049c1538e489de70a9c14e8ba89de306fc0d380a9008e3bb444480a31d130a9c1548e889113011c4444eef951639e455a4eed816e02ec5a14ec99d463b340e081bf034e011c5ee8b49173a02dc03182a71dda028c31686310d521a9c327863d1d920dd45e68239176d3bb60e085cd1dd33ba4775c3df17dd3ba605484090aa6302a5b5c51d17dd18260268ee70c123b34597813f037e2dec75b81a7008e018c1538b6a9dcf008c0128a911cf22aea772c0471dc700a402846098b9a1822770c2af17453b7e11c8b349db30dd416c4ed596de08d45e94ecd809a057c07b8df915d23a8c5758e2f15f614745848ea18152154a70ac4d1082901360e081bf1bf2069c0548047009a2b9457b8b03016e0aac3068e151d9a028c31886a70cb2395e05485cf1bfa08a472b8aea9c2b37e40df804d15ee0aac57280b7008e17441c48aef06ea1b7c742404d809a385475080b71c822cd2750c1c11bf2069c0238ed50556382474b813f156a2d2473c8a8b00be395432e86991d41395605485cf1bfa08a472b8b309c13011c72a86990cba08a400880051c1138560e081a70152011c2e78ed50556385476c8b49027e395434c865d1bfa08a472b8b9c9cab011c30f86411ca9385676a82ab034e02a402380b7015e2a2c73c8ebb156a2cc409d80cd1bfa38540934ed99daa0aac0d380a9008e3b6435086330cb608a400780a31dbb154c76dc40b1bcd3b6676a8ecf1db119ce339822c9db302a42f58ed78aa62d3a76ac1bf034e011c73d8b3b016e04fc02786170d5218ec0964ed38b9a173c1ad88fe9da30f7c59f4ecf8c7e069c023813f02593b260d380470b9a173c09f812703ba032c7644e859bf22b940df8af706ea0704581860d034e02a4051862d0d5219ac16c85551d093b36031805f15d63b2e75d8a828c1b1734203860c9d93061c0c14ec7880e028a762c4071ce5184600b80a30c22181a334c6990cd13b0e2e78b591c622e3a760c2b70aa53afe75f8b289d6307cc7584ebf867a2e8a75ec1f305293aee2e7828b04e1397e72f80a29b33028c20a8d990c593ae615b856a9d6f02dc5974eb5819e03345888df915d13ace5c7833d17513ac62e7828904e53a5e09d8e969d5f37d40ee4ead808e02bc03680511bc6189a755c0d1024d3aa615a836c9d4f018c12f4ea586b60dda751c5cf1d1d3a8631a80a3080e3a7e7178b3e9d3b011c05b81ab1d3707740938e999c96194274bc14515c93a5622984e09d271a4433e862a8caf031414786569d1f07e415c82748eab1d5407580ef10251d563d680f30ea93a3634c86129d0b37e40e0854f160617ac58448899112014273ec019006a06940c14e61882e11642154dfb8c6a028a4dfcb1b1bf22bda445c46d09c1060617d831281ef173407b89bf111639f46fc8e8517522bdc0248b3b017a06ac0c080a903822f747308b931bf62dec1ef829f17aa01942038a1f0aaa153c7454e619cc23a262a98be29cc3102c74441819bf23a1457b8b3b035601245d485d50b9a173c0c28181003a03540d28e8f172639847468be31d121024748c3df17a93a2614e8063017a3a22746c5d10ba63992730cba917260a7403180bd0b9a0f7c5ea8e8d05822dec0f582610a96198c2aa8e609d1b2ea45c9829d00c602f47468be29d1f37e457b81ab017a01242e685cf04aa09d4042829b057a0f6c5f18bd500ca3a362048e899d12287a745cbe31d13156c5ec4e8784ea2e4a742c5d11cfe0e247354e7f86e6173c73f89069d070bec1a34e6b8b9e39aa740c55b132121462e7885106b6217273ec88b137e17441c485cf120e222c73f8b1a9cd739fc4b5488b937e222c7358b14937f03dc4df888b01ee26fc2e7836906fe2c5a4dfce7d137e3a0473fc35b123126fe73f82c517be0ddc2cb8587047e174c2818e8310ba26ec17489c50a2226fa741c2e506620bc444788850a2e224273fce7f1d030b944234e7f923239f41ad8bc281ef03dc73ec5cf120d39de5e1823504722d7c13c8ba89ce738bc5ea463997aa10245f142558b9e095231bc1bf06e109561398271003a02a46ec40f781ee0d5412a834705f60d6c31b8e731231095619c835506b60954102863712320c4473946378ba20e1c48c42558b3609544f2891884ab161c2cb85d3114a0c44105850312a503de1a1834506020bec12a863901ee222c5298b17048a090c58a8279161d073605f80a3039a104207bc277163629b46fc8af71cee2a6c73c8ac9167604e46fc8af7167606ac73c8ac90092))) (q (ReplayFast.packedGroup 6 0x37bc02683571d4639140d380470a8637da4d9c0a90a9e3a2c1668e6b0152153c1ab8ea30a762e8c13c8ed492db17441ab80a91bce153c00483891d4601342e685cf1cae39b44d9896d138a096c5d18b13172617ac0b28163173a0714575813f1d3939b675183751cee2e4a72bc3571d4602a46f3854f00122d9c2e88389009a069c0238e571c8a173c16b896d138a151c75f8be29caf0dd45f18e57081239ca72bc04d06ae3a8c72281a7008e287a729cbdd038a2bda703c2791725380e31680a29be70dd419e884c9bcf17445bec5d30ae92d9e77982a117250d5e054855306ad2ac605485cf03ca07ac72946738ce6028a4c6c0a306ea17966f982d8871f0cf44be435786ae070c1c785418a820ab41578b7a8a832e341558be2871f3bb41ab81c3156201340d380a9008e173c1c78b8d16522d3c5f18c0b1bce0184051862d0d52185c2a08ba304ea07cc5b7802700a515060268b2900c2069c0238de7014618bc35586630c8e02942e6833d03d6097c13b8deb1c0e05aa1c7ceed06ae070c558804d0b9a0e3c5c38bdd164615045ce833d0bca102477545e58a822e740f5804d164601840d380470b9a028c31786ab0cc6099428e8eea8a8301345918061034e02a402385cd0b9e09d40f983df16ce2fbc0138409160d0e3e7768357038617941c7898d0a822df40e185eb1d0d2df620581a7008e0184051862d0d5219ac0e18e050bd602a42e78b93175209c413b853f05a926361ab81c3009a17ac58d438f8ba20d5c0e185e50712102c02681a700c60e3c5888b1b161a2c540f58375131917962058eed009a17342f280f716fa0f7c7374b7d809a069c05480471d762a1c02f8023160f028c306c62d0d52185c02945e586ae070c2f285eb167517962058eed034e011c03080a3071e18b4354862306ae070c2f580610152173c5c982711d7609dc5be8a9a871f3bb42e683570386102c0d3804700c2028c31786ab0d060f7c030840b0b9a173c2f58bd5090a14744c083d5067f0cfc2f2838e872314744c0435795620d5c02681a70152011c5708ae916060184701860d07222bac7508b09055a2c1c70280b9015e3b2c5774e059c0a08aa1c8c3570152395c1ab8ae9054a2ac4581860d009a2b8403081a7008e17342e78e2f15f6121428e89810bca0cfc57280b7014618bc355868307aa0e3e1c783910b05395e2a98b08960f142c5834e038152173c0f281eb04ea2baa558c04706ae07140e38af7009a2b845748ae5016e018415581a70b9a395c32e86990c6a028c1ef8afb08022bfa328c5cd08123b421abc3570ca22ac47014e4984ee09c2701ce0306ae2cea4c6c2ad008e02e4051862d0c621aa4353866b0cb20b6411585550a722632701c3571c0602a459b837f1c923b5a729c2751661392629b850c9c47071c59d4b5d8cba1a64320812e9563013458682ab15612c8613b825e956303440d38047025e18fc350865b1ca919de1ef8bec8ca30d5c59746058b9a24422a0c5eb16f50d5e33b83570a821814724461b808e3a5c02b4541827e02dc02385410ca21a9c30d863d009e04fc0d380471ca515065ae81c7027e02dc0d3804703c607740c38ab10c7618fc35486a10c2e19ac319865b009e00840008005004615045db84d1176115060d380a501520a7c16982d9014608ac13b85550a82021c2a78aaa9563069c05b813f03ba061c0f18e6d0ba2173c1b48b5d0716071c02680471c462c3c59184cf164204a406580cd1562010418d8153023139b62e78b5d027e02dc02680a9008e2d4c30b861b0d521a9c31d866f1c462c5414f82d304ee09e41388b129c47069c7554b5d838e04fc05b804d034e011c70c8b17179a03447118b5d1d2e2d4a711c04d162e018409f80b7034e011c7588b911c460a9405184071c5e2f125a9c0471cd919de1ab813f016e01340d380470cee39ec5a98b1b175203447558e9d0c76061c0c586a91536185c0288657004e2d7a5a9c1a70cee04fc05b8a918556382233bc04d06ae04fc05b81a70152011c5888b7b01a23aac75a8e9d0c7a2a440c381890d4e2aec33b8de916a62dc41538ec3867a0d825a9c277008e3aec1468b7516a60a8401382d3009e3ade6f1866e9d6b0134588806106ae04fc05b81a70152011c2e7818b03ba1824329833d0d422dc4314827104ee008c036460981a201843044e9b830e3a6a74bc6170d5218ec0944e878152173c0f281eb1d0d392609f81a7008e04a431d86a90c2e04fc710c0b71383011c02b460982ce38843244357827e02dc02681a7008e0d5c3048b1100c23aac31d863f0d521a8430b86331382028c7248b531cdb009c0274e49816e0294023804f0042008c5488657010e2dd41468e6c96fb008c72449c1815227042a98b8c8c13182409f80b7009a069c0548e09055a154c5944609834e39ec304813f016e011c755863b0d52185c5be8a970046013a73dc13f016e0a7c7044b7d808e04fc0d38eab0c761aa430b80b701522df4704804f055a009c2a98e1e9c93062c0364e1f97463ac45b74b7d827e069c05b82a51c110d5e1ab85d5009a0684304c047027e069c3048eab0c761aa430b813f016e069c05480471c12013c14f82a5055a009c7618ebb1d2d182609f80b7009a069c0548e09053e0a9458a8ebb16250d5e2ea804d0342061c09f80b7034e011c2e68b1100c2) (q (ReplayFast.packedGroup 6 0x794114406d8c5e1aac303862d0d52188c0b58061008e173c1588ebb04e209d4553827703ca008c328806d0786058400b49b38bd62ffa0f0c1e117c521ee05c8bba82d738bc0b54651804601c2306c50b17e505ae00a848502d6183473a8bd482d7121400a8bf50012173c2f5816a8c1b12141abc5eb17e900562e683df002a2fbc030804717f202ec200855305360b0416182bd170e2f745ce81b306ad18261bf8bcc87a7002470840158aa60b0c739855305820a6c24281b500c2173400a83df07a5150e051862d0d521a2c20943d3808e2fb45bf80bb08060d5e0f580a30c621a9c32c8228855309ec6f94015890a06d40308e2f17da100c00a416b86e22f52050c2bd0aa5013615e8274802b011c2e78b3f172a02dc75182bd04ea2dfc0f982ab16c2028c013860c80133bb405485cd00120f7c2a989b280272c245f180d1067a05b2004c0a1009a0d5c7518e45034e02a402385cd0b9e00240e381c504c63a8400a83df002605ac32386ab0c5e028c3288639067a26043048547169d05ae0b4816b01a20cf457b40138152004c1ab40159d4200240e380a10b9a173c154801507be18e419e89810a8e2c8200ac2a91d4202a41ab8009038e098c0e280a1009a3a8c72281a7014a011c2e680a30c5a18bc35486ab0c2e191c33186831bd20f7c00a80d102da0cf459d8bd5027e0f540038050802b2bdc57d801507a90aa675080a906ae0024009c1c704c63a8c541887a80130d5c75180131d4202a413181e10552002470c8b9080273a841ab80091d0e02840268ea31c8a069c02380a307a638640e181e1009a0d5c7518e45034e011c051862f0d561a0c05085cd0a860f7c5b5801301a20f5457d4b6b966e01341ab8ea31c8a069c02380a30c621a9c31e8b6e8a870d5c7518b9087a718bc35586830cc6191c72281a70b9a0f4c0b581690026150c19e8be307be0f545ea43d3834e02942e681870a8637a45b58b3b07be06240c58bd515922a6c28e803b07a60f840444b6b8b9a173c19e898107be17ac5b54de9969e2f8c6f5833d04ee05b4008825e8a872e4c5ce85eb174507b62f58bee83930cf40b2c51d03d9058e60584851bc902861ab81a7015217340e481c7038a028413181650a860f7c2a98639067a194430481628ca32c242048afa8c13011c30445439d46154c54142639d123a8c5c9855312d5059605081c9038a01341ab8ea31c8a069c05480470b9a028c31786ab0c8e198c1ef855304c605940b3801101a209947238b0882cb072413186310d4e18f40e384b5034e059419e8e531675098e31886a70c7a0d5c7518543166102860e481c504c63a8405081638ca22d3a050c3571d462a0c050816102c6061c004804d1c8a069c0c4818b164210247178afb159a2a7432b8de916c209dc0f4825f0cca1a9c31e8b129643379456bc40117fd2abe353860a9507393c2048ba284c707240e383571d463a841318a4392d639b2131c1c9038e3a840b18187009a0d5c7518e45034e029402385cd014618bc31886ab0d4e191c33186830c7a21ec1ef8a43169e388c59f80150a3a0f4413183e100d609dc0468a8a948705840b18187038a002402683571d4639140d3818903162c4c5578a830cae2c8243dc04d06ae3a8c72281a7008e028c31886a70c7a21ec5c941c9809a0d5c7518e45034e011c2e78e6f1d0e39dc0e48ea103c20aa4051862d0d52193c5218ad7160638f45a44ad786ae3a8c737804d1cee072475081e105523a1c72281a70b9a12141ef8b3f15f604fc7094a43809a0d5c7518e451d0e069c0238e6f1cee072475081e10552028c31786ab0cc617340c3816315ae058c0c3804d06ae3a8c72280091d0e069c0238e6f1cee072475081e10552028c31786ab0cc6173424283df167e06240c58acd153a195c5218de89cef0d5c7438ea31cde013472281a7008e070c739833d054e028c73b862f0d56191c0b38003009a0d5c7518e45034e2c1e0238b069d0f02a42e685531db63ba273bc18706ae3a8c73781c31ce60a9c19e804d1c8a069c02385cd014618bc35586631d4239dc6058ad796920f7c0c4818b17de2b5c553851d1bd209dc1314e779ce612142f58de58b9a3792739c5cd17ba0f7c2428bd49cdf393c2428b9c9cdb2e4c1548be29ca72c4c7294e3d827e38f40ee4b6f96262bca521c277009a0d5c7518e4504be098c0f48b6f0a3a290a43dc87b1745395e01f80869bdf04ec0284b2195d62a0c5738de903d22c82589c047027e04a24d9c3571d4601344b6c0f71cde2ca21eac51d07a9150e02683571d462c4c0d380470a8521ee598804d1626069c02385eb10f525ae1538ee08c1304fc304487b973a150e0e28aeb027e3aaa0f7c4d11b3100261ab80a90a8607bc5d48553001107be2a180a90ba2174c0f7887b1cca2efa0f7c3571d46150c5c782a7009a2c5419e8e45034e02a402385cd0b9e028c31786ab0cc60f7c5d68553177e14744c081ed84ca179c24381ef03da160a00ac2a7067a004c00a816d079a09922a1c0a90ba2174c732854306ae002459d89b306ae3a8c0048543009a17442e78b4f161a2cc41c4833d12da25aa4d9c543169e0d5c2a180091d462cec73f8b3112db147474f454386ae02a46f3854f001225b42a183751d15150e6f383570152153c00485d1071225b44d98ea316ce013472281a7008e) (ReplayFast.packedGroup 6 0x11c3034677836e2c2457d86478a3a2baa303cb091c6a2b7a302c2ab16e10e46714818501aa0e4405543d3804a37ba1c8c0c5034907b600980090b9a173c58d8b931c9a061200ac1b703762c0c6fc8b228027004c05c80bb1762005400980b71505005600a8013017202bc05d81ed0b9a173c5d88bd917fe2a8419e89810a8a25fa0f6c013017602e405680091b462ec2009c1ed002637ac286412d86ea259a009c013025a00542e685cf067e2f62027ced30c09004e0278012871f173477542d986ea1812009c013025a17345ff84090ced013e00981ed04ca2e4c72784070c0e2e72009c1ed002614341e98013825a2f64009804f025a07b400a833d0b9e17344c085d10ba615c41c88bfe8027004c751812d1731013e00981ed1735004e0968983071e018402386830a82028c316862f0c621aa435586a70c2e19ac323865913662f6400a85410b9a173c19e89811c5e004c5f28b8c802704b44c18061002a0cf40b68003019600240238df1009e0b6409b8135002526ce0968bd9025a260c03080470d06150405186310d4e18f45218b8d16d626ca521c12d1306018402386830a820e3c0f6801514850b662e685cf0a8a14fc16c8980948717442e98b990ae22ffc521853f04c5290e051862d0d5219ac2e78e0503ca3b4c139827705a5288e1398277143d26ce2f58b868d0704b44c18061008e07b43418ef3014618b4354866b071e00545ec8e110a95260e0d98bd88d070e3c09685cf17062e645ec82ab057a09c40d9827717750e3e0f68bb1025b07b42e885d3025a10142008de51be615d420284011bca00542e685cf0a9e0af472783df17aa0cfe19e88fe825b07b46f5850d03da17442e98deb0ae2005403080470b9a173c09686831d46290c51181b3014618c4353863d1366156c2f58983067e0cf41c749b39bd61a0c7518a4300c2011c00a81ed0ba2174c2b8812d144606cc051862f0d56191c31686a90c2e057c4d9468395ee37ac09681ed0ba2174c2b880150d062dbc0f046839bd615040308047014618b4354866b025a07b42e885d30ae200542e685cf0d06156c4c182d986b60b62341cdeb0a82018402380a30c5a1aa430b812d1bca014c0308047014618bc35586830c8e005401080070006008c1e7816917762aac1f0818704ee023a511c5cd03c22e4c2ad83df14452eee0308047002a3b4c6fb49b39d7e26ca096c1ed1bd601840238ba9177e06cc15780a30c621a9c31e812d0bd62eda096c44d087e04b257bc1b303622eec2268af69c23155476982d89bd707b46f4c5d10ba615d42a54b6f8ab6098a511cbd50a3a288a4d9c01500c2011c6f443918a76260a131c5cd1446151451041ed83da3a8c15982631366154c1c881e108122dba1c8cedb07212dbe7178bec9367101420086091bc9098e0f682b30012173c1b8826303da0acc2a98bd913662dba131c1ed0566002413181b31bd5098e13181ed00120acc708426383da0024131860916de2c845ee4b6f9d460e4600a800916420cfa1c7c04716dd0cfe2e685cf173a302c1ef833d07222fba131c061008e07b41598263014618bc35586831d4600542e685cf1c320e3c5c981e107be0cfc5ea4e198c1207b21c7c4b50bd60e3a54dce9903c50cfe28e8a9b067e26026f4c16d0006014a5ddc1b3036a2f720f6c0090b9e384c0f64a8380120ad42e7836d06fe2cda0f6c1ed17b207b400a85cd15063b045ff854712812a0e54181ed1d82150425a816b15fd2a0e0f68ec113662fe20f6cde903d90f5615880aa83db005403080470b9a0f540f68bdd036a0f7c5ea8ec10a820784051862d0c5e1aa435586170d062eec54d43d58b9a100c2008eea83db3b042a080610366011c05185cd07be18bc3558683002a018470c8a83071e0f540f64a838b9a0f7c31786ab0d0600540308a830bd6388a723c047014618b4354861700a600147024e3d8b9e09c471bc2ed01552a6e1ea83cf17260f940368a9a9c472fbc5ce83cf00da0f945534e1f807e022270cc62d0d52185c5dd438f8ba2175427180150b9a173c6058b4f150613441c743d385860f4a709c2b506e137ce2e885d31cd12e6e2e885d3173537ae2e781a906e22cea00ac0151bd3173400484c90baa1744604c46909cd2fce28e890695432a840368b9882cb198c0b24be38ba2174c2028b9b1bc9015e02b8df503c52bfe71b8afe82d706cc030816a9777011c003805282cb0cf4153806102c92ed62f3858297370b047324b85899610525b7c44d15d6034421f812902862e6a5b5c047089a2ba4068843f0252050c5c2412d808e2ed4577814302592c862ea85cd0ba207260e484c8950718c4353865917463a8c5c683550a82011c70f865183ce08a2303c6070c130b042a9460783663b041e1844d087e09945b88b9b15d6050c70443c385420aac5ba42658ba2174c15e8e64839310fc273416b81a21a7a00ac5cd07be05ac00a80bb17f101b61588eba802b05ac5f7806d17ba00540b5850d0012173c15a860906d901b600a816b18161024030804703660abc051862f0d56198c0368ea303922e72036c01502d6302c20480610366011c15780a30c5e1aac3318b8700da2e7428e833d03d60992036c16b170e0054605840900c206cc02382af014601b45db816182c215646044161855e028c31886a70cb2173c50f827704e6)))) (q (q (ReplayFast.packedGroup 6 0x5962e88015071205922e1c015018e2e5419e8bad0baa17342e88389167e0dd40e485c28c1b16cc2f645c38b9a173c4b385d50ba22fbc25b89690b1f11a427045418c66028a241c129176d0aa62ea85d30b9e0a540d08483067a15042c7848516920aa4553458f8b9a173c4b3884f06ea09ec54545418b9a173c59a8a97176e062c24287fa890717345c78a9316622e740c58375090a201a096c0090b9a173c5308a6514ae365419e812c818f031c5b8833d002a2dd42ea85cd0ba2173c1c48b2f06ea259c24281c9170d0cfe2008730818f005406383c30baa17342e883890906072412fc04b036601840b2833d03d6150431786ab0cc6097c13b833e8a830e445d88b4317f202f476343918802028c06080bf16690cfe01a80c30baa174c324808a82cb17442ea84e30b9a2e3c5988b9d17320dd424284d11355031e1e181b300c2002452f8a7314c2299402580c10802028c31986a10cf206cc0048a5706ea3b0a00ac5cf002a02a40d380c716362c74588806500960aac750896d16523ac4036827108122c3c5438277005a059403480b5163d05961f28b1e818f0e44063800914de09145e240c78b9e0054054816504e209dc2ea806d1d62163c31f8061034e161c2cb85d10ba6031c1fd856b0a060ee42e1833f0ba2174c2b58bff1556303c1f289e282cb005431f854102ca183419e85d30baa0f4c324c3b707e918365d18b710c1a142c5d0463b890a17ac31d463f9d420052306c061034e2e645988b71080202fc302c04b0ce517a623f84e6890717542e983fb0342120c19e83d289072e645988a9307ca062c3f543d38b9a173c48388ff078e23ea1c8c009071d098e19e8bf282cb0024530833d0905005600a800907a500560b285d10ba600540f08b211ce62f642b58bdf0aae098a00ac06102ca173c00a82b104e209dc0368eb103660e442f4433f867e15145c545e98012031c53743919642174412283870721031e0048a7d0812297c02580c6867f173449f8959078e249a19dc33b176908be2f58a7682cb00541588e3d0a9d058e00b8aaf0c4d031e0048a5f14e6296c52582ab005a0f9405a80699cbe01c200ac06915ee005458d40699c8a00240b1816512da0cfc1c782a70b9e0cf40348b7f15f62fd402581eb01a2241c2a28b5d045d01a619e82a70906031c19e85cd0b9e1b6c47f89070796191c28e83cd01a22e340f5816b025e18fc31e86a10d4e183c3338649002e097c0b3802100d209dc0c3808715550e3e1c78a6c890700242e78bf314f90cfe0b2896d02c60a9c0048a6116e22bac02580d1025e18fc350865b048219445aa416580120adc0b2860c867317a419c848282cb059459082b70c0e0cfa1c7c24517850cfe00485cd0b9e29b46ca833e82cb0adc004860714c1058e3028ec112da1134153816317aa39cc0f0851d17ba2cec2ea85cd0ba2138c5ec84d11425058e226896d1c8a058c0b285eb071d059619e844d024a17342e784090a3a1bfc4c0848502ca2d24355862f014602fc57f4163889a058c31dcc0b0baa174431d467785be02aa32cc2e1015518ee2718bff0b9a173c19e85eb12fa13445a7460d94a6181e06380aa8c0b0024530824517210a9e30282a7054a2dea302c60517250f4e5298245162d0e46004804f1b2a09145e28485179904ae5c38129890a013a009c4d1098100260098e750b9e00241b880138b9a0e447488013072204ac07b812916f63a8c5c9851d17360782094c013072226fc09481ab167504a60958391002626fc58d85cd0b9e00240c280d5159204ec43d87450c2e1aa431d80cb008e04a21c8c5cd07be004c07b898307223a8c3418df90cee260c1c88ea30d0617342e78009030a0354095887b1bf225ac02383d315f62b345ca80250276018c44480a317c62fb21e9c98307223a8c34185cd0b9e00240c280d5025621ec6fc896b008e01941e9865901450f4e00980f71d46191c023862d0d52185c303851d07a62af2303c62d0d52185c02383d315bd0e464c1812b0a82288c6fc83910256260c2a08a230b9a173c004818501aa21ec6fc860d130615040958a231366181c32cc40915ad181e12a80650b9a173c004818501aa032c43d8df9008e028c31686310d521a9c30b863d0c0e290c32c8ee715d237bc55d465980ca011c05186310d4e196431686a90cd609dc00980f705aa14e41164a43808e2bbc71a8ac0936717342e78009030a03540658df91366290a511c01316521a0c58a8b1d162201942048a23002b06dc00a844d15c1288e05c801301ee011c2e780a30c621a9c32c8673045214e40f28a228c8f191c5844a83975a2e3c28e8bbe930704ac6f444838906160a306cb7f15f62b3409d8e08872306dc0d68ae483db3bcc5b38b8e8257004c07b85cd1d8204ac0f081ed0a3a3a420f6c12b03da0ac45c9412b9d8200242e6812b1d460acc1c883df0d0504ae2e683df1d82150400980f70012011c2e685cf130637e40c28391019603541588a43150614745bf8afb159a07ac09d812b0c7e1a8432d860d045d2a0e6fc8b9515d606dc4d94a43808e2c245d18b8d036e383c30349b38b9a173c004818501aa032c6fc801301ee011c03284090a3a2af4575813b024e18fc3508633014602dc59849838012173c34182b104e225fe17380aa872317542e685cf07211a0e009896c8c0f) (q (ReplayFast.packedGroup 6 0x173c1a743238b5210da18fc5cd09310c762e6849a85b3173424e42d78b9a125a154c5a70a010a9e2d3850884cb169c28242638b4e141a12ac5a9087108be2d48434845716a421d41ed8b560c7a0f0c5ab064507762d5831c839b16942e241c98b4a17220c2c5cf06a105ae2e7834c82cf173424f41658b5636a2004c00914d905860048a7a825305240ef40cf80c2033c0c4816680af134c02b40f78a660a4a063c46f1b4d028e15080bd06ea0b4a036c66d0cc5013e34c867a806319f434440158d521912009c031178a00c45e1801300da00c4094806502be03dc2e88385009e0f2c00a8ea3046e07b405181ed174e2cdc0db8049017a0dd47158df6814701946fc8ae515de09941ba82a6802b004c0af8df9006203dc2e8806d070a013c1e5812900ca173c0b083c30392005406380a9034e05945d3816b166e38c42e780bd06ea37dc05188f90c62096c3538abd0c7a08ba0b5c0130baa174c73c83fa82cb37e45728aef017a3a12063c15f01ee07240e685d50b0e17342cd85970ba6173c7148185003a03540d2831f010a089c1d185008063004c0368031001229bc11e8b7f04862d840f38bd5078637e457d804904521954354866b175a057c07b85d10b9e0e2459f80bd06ea23e4169825b04ee09545ca403184c608f41218df902c201940af8015137e2dec59d8ba917be2d7c0d5829f017a079c0188dd9015207045ee8ec51c0a142c2a981e08063079c14f806502be03dc06580d5159200c40638e0504560f2416c40c780ca142c0f080c717b100562e883891bf20584131806502be03dc1e1804f07960f341e38265036e0b5c05480a5002a2cd45978b2b1562395432e86990c6a184c05180b31dde03340b54015836e0f0c6fc8161002a39e415480bd06ea028c6fb862d04ee1aa412a8e5b0c9e061c0ee4015802a059419c8375151a37da19cca9716b22e3c13e802d00d10b5e6fc8161078609942e685cf030a032c06a82d7165e2cac55a81e7006208a416cc0171d1a197216bc5cd0b9e061406a8e29030e06dc1e18df902c20aa405e8375014637dc31682770d52095432781dd83ba04e455c827915790aa60b08b7515822d640f38e17045d09966fc8ae515de2b9c0d680bd06ea37dc13b827904aa2baa131c06502be03dc6fc80090ba229b45328a51054201240db83891c82295c132837504aa09dc1318df6854f3a8c38886090c8d09960328df9001229947208a5114ae01240db837504ca29340668139054e070453b84071c490a9e0048df914a2012474d8e2884cb00245308a650b9a174c2e78e7901aa292c14a8dd904f6214442c81c1109a147c19c8a76845f033409c812680db00240368239047629a20b5c031002d04a60048a6880db00241c7801302be03dc2e88129048a0e1c0b5806d0baa174c1fd822e83930724027416b802604a4122824102d5073601b85d50b9a173c73e416b8ba20e1c00982a7178a165c2cd8203009e37e40b0815f01ee17542e9806507960f341e38b9115e606dc0b583fb1cf200d45bb81eb1bfa197434c86350c261a3c132801f0196005c0e68ab500622caa0e6c1cd1791099631a86410146049c0668ab5017e2b42117c04f178a07261e3816b82d624320b0c04900962ba2094c15f01ee00242e78a6f1d8229f428e8a61056209d400e8dd9038208ba009c009002604a4529823d162d04a600980090392004c13282a9025208f45e28b9b02c104a613280131d462e6c0048a6514de17442e98a7d0ae204a2154c0131d460024530823d17210996009823b001208e453441c994da08f45e1416182c22f4a00ac0bd01622a5a009c013163a005458d83c3162a17441c48b0d16362c4407b81c904c70f2c16c41c980ca098c0e48b1e84c702f40d6804b131907262ae8b26818f030414f804b067e18b4354854b0aa619ac2aa82bd1c0e0b52009c0c7002a2f5459d80130c7207845d480bd03522dec14f804b00c22f7c285867280272dec0098ba9167602f40d485d116f60a7c02580610ba62f6420083910c5a1aa434581c904c602a4732426397b217345c284c8839315745ef4013967606a40308ba9017a012c14f8bdd080e028c31986a10d2e12140098bd882d70d6c1e941618b9e098a096c55d082904ae051855b0bc904a600485cf14c229cc19e851d1d01031e1328015078606cc03085d10b9e0e2406380a902522dfc5d68bf5167e012c1ba80bd1cd623e419e85470a762e5472482d68253031c05485d1002a0e2413285d30b9e04a40e2812d04e205845a7812b1cfe0d6c2b6853b1211058613b804f078606cc030816106ea02f473583cb02562e340258df682c3173c5df812b1cfe0d6c29d8de7121104ae02784870b9e04ac735412d8ba20e241e185cf0b8604b45988263169d04b60278375017a39ac1e5816b0c8d04a62e88015071204b40948482818f174413285d50b9a031c1ab81c917dd031e2e880150baa173406382a9039204a2095c51b067623e2094c5d1002a0e241328161025204aa0b0cb4f0bd62d22094c5d1071218bc05e85d1071204a4204804b036601840b0462f9816121416c42a98ba20e242ea85cd025207245db425f809608aa0b2c5d30b9e38cc138412d802a09942e8838902ca0aa409683c304be18ec5c345c38b9e2a0c759890684cb005413285c30152153c2e8801516f9) (ReplayFast.packedGroup 6 0x79e0f382ab045119ae061866a90ff21fc1cd886897bf106c18f4bdd8382048a5ecc4550b712f560fc8db6974312b42fd8ba0979b07c41184bc98aba36625e2c0e5161d2f0e249817e95c33a9c3348ae0977f017c0328c82819b06ac0668126977706e40934bb7859a0df25dac23f06752ec60db8a90975b12941fd40b1831e02c40374ba981720a7c001c487151a185c0018050974f082c18b4ba3854a399a5d0c52d0bc52e760a081ab03c52e6e2bd8312893f127c5a94b998bfa2dc25cac1ab19ed2e4e2d785ec930314cc4c04b9183ce146a5c7c41708512e3629482a8839b16d40e64b8b9d6e0b525c3c5b30a7e17b25c2cc3d028230722c3c58704bd2e0e2538177033d1a1e29882a68a370a7c28d4549823e0464258822e87a7029c2a943d187a215241e9868696ff12140b6456f8ade17642b94b7d836e04ba5bdc1d106f12dde5bb8b7b0ea203bc4074b7b81d603cc3d44b778eee1f7407688d296eb1e2c289878896e3173c2f14b6f8a2e0daa5b5c5ff0bc52d9e2bc842a96c312b42714b5f8a2e13ec2bb85ba96bb2d0c2be852096b316bc2dc44258afa109427e41cd866207325aac5e1169f06840cf803b01152d2627584f8968712dc2444b3f8a66021414a4b3b8756007a59bc019076511de23b898c966b039418a4b31842e0782329c65300a52cbe02e825096572cac63983e318dd2cae1f283e719e107362fc81cc96530e6c2144b278a52178a591c4b307f52c861788574963f11c42284b1b81de0c4a58bc0f306252c560728b08962711d41174b1181ca068a587c4a908c2241a586c4ed09f52c2622a86fe9573115c55c4b03882e115c077842a95ff096c2914afb882e12dc6c74af7896e122a579c41f05b12bbe7728ded024d2bae2a28ddc95d3096c1a04ae78bae17440ffc1ff0402168a572c5a304020d4a570c063053a37ea0c5cd170316340a56fc3d907be2b5e25286a495a30c9c085c10b03c12b361f183e919312b26158828904db07cc1364ac18b6216ea55ec5150b7519ee2568461083219ea55dc4ed09f92ae620b842a956b0b341bb446b8b6a11aa558cc6102863122557c2791d4d2a1e020811e88d711ac5434aab882e363a553c2bb01552a866d58a978c3a0142549c0cd01a2312a546c0491c492a2e0f4827d1d4d2a1e2fb8dbe80db0a74169806d1d4d098614e81e904f20982541c1bf06921cc253ec52314f70d54129816a94ef15dc2f64a73818a022a537c4b3010a0692536c4eb09f50cfe198833e94d3041c0f64a65842e0772530c4a90bc5297e254822e824703540be411d8246006408e4a5b8a7617ba52bc3a30551294e117859d0551294620d8dd6949b0aec1b74a4b883608ba521c5f50bc5288e02f80631427082c14249bf8afe13f24d9c5290ae926ae25b84d6931b128c20d83229307106c115434586b60d124c0c08507fd25f62fe82f10ad925b61d3896b88320952350c5af0d4125a622c85bc92cf17ec2f1490d8bf6139a483c419064523fe29d852491f717fc1c3488988aa1faa43dc3a71b6921460308065109f12dc246484d88e2201e02e83bc8ff7018403286788fd716bc2de47458bfa0bc41c5473185760db2388c5fd0bc51bfe21585790b791b6e0ed84da8d5713c400f46a988360b5a353c1770d4b107c18f46a385ba38da350c4530b791a7607981948d37087c0ee46998b4e178a34bc4791b991a560f9826e8d13019402f86888d270c940b2469180ca018c33e4689881e0fb2341c06100be1a060eb81928cfb13b4293467b822a0c8a33cc417091d18de15d83490c6d19ce25282d88cdb00a41b0c0b900a5013e15083751bf6013c1b0466b806a0222248c1bd01b605f2070c49101c1139623f84df89ca176c26f4667837a053409a4663836e049a32ec4f30b45196e25885e28cab0ad417b46538d8e097a328c419045d193e0e1836e8c93079c5a986c70451191e20184868c8b053408c463f838a04d231ec4eb09f918ee0e385ca8c73046c09180d703b918d623184191bad18ce14f850b0ab21522318c4d3138237d40ef44ff89fe168a317c3e900dd18b626981de8c270bec1a0460f803a089a305c0ff041e007a304c2c30aa117160e385c48c0707dc11345e5804e014a2eac5ab0b4a0cd22e9c0b91381172e16180aa8b93007406e81ed044d16261d1852f0b120aa22e3c35506f10d9e19b837306cd127e30b8e27093d0d5e0288ded06ad1716161836e8a3f0e8c1fa402d816600b413f851e8b87392c09745878cb636ac0974057808e015a28fc05f1ca101a602f80688a37012c702450988063852283c2a11db1141602f8eac8a0716946d345018b9e36ca24fc1ab162512760d58e7a893716946cd4053808e014a02ac04700a9014602380508453012c114407180be01c2039c05f00e50986031826082d301840b4416d80c205b21e8c06507a108b6025822c825f012409741278092049a1e7c065079d01be02f806e818f169406343918d4e0e4224cc6a70d39125e3538692890f1aa4701438f8d520e3a241c6a90d0110ee33e86a4887319f434d44378cfa1a5221ac67d0d210f4e34c86a287931a8432940178c26005a1e1c60f002d0e463058016871f180c00b435781a2012471d40cf8352033a1a8c4b11b890d3e2da85c6869b01046d6433f8b4a172a19dc5a70a050c862d583208673))) (q (q (ReplayFast.packedGroup 6 0x20045bf82e9053207cc13a8155857a15ba090c3bf100216b44b285f90bfa1a6409084910726057c12988ad03e60a641c08a4f02aa056433e8b77085d05663aa815894ff3a0c4c94159996e32ac2688cb882ab05641dd8154949f114c22a845702b2293a456ce8f0726094c13a82b114fe22b40914a7f88aa115c1db824f065e293e3e3867d0f9d259612985fd16b9200634c85d7100122b6079842e8c4f075c0c8402b9912189c34c802a90270af42b6480380ba055a400c1ff09e6168c06f801e8d33006c00c8275015205f2313c0a7014a09d400e817c805712942e686990055048606a81208a0b080419d402b851a12941ff8c890b9a0f84015412390062002034c8ad117900ae1c9815f04a60efc2f180690056320c039c2e90ae900ae63f849104ee048c1588275003a04844098965005603bc07980e900e5048e63f849104ee0a642ba81f30a9a09d4054829b0572007c09180cb14fe03d407780f3150201ce28280730c4e392c5478bbf077629d45dd8a4e951f2f5c3318afc95032a6454f8aa5152a2a046078a8e94ff2b545678ac714fe2b7455f8aad080602d40dd855b0092150a034c5e304ee01a4158829917f208144698abb11ad01a663f849104ea00740fc80ab0242069c4b28813005601a40c787d680d32d045a38b3915c62cb405a840300920aac0344bf984a60efc2ba854d17f132261468c6f894a05ec1348b1d003e0ffc0228ab385ce0a624b2cad5159e13445594813953e2a942688a88851b057c252825300ce0fcc041807d051a2c7444f88130d3a1ff2409ce8312e51ff674187fc8fc7238c33e88e6851b0a2c14680670fc631bc153815f04a60efc63989651912204c33e880f0d022682644c5fd190725dc4bcce8311fe25e24b2cc7f02be094c1df8389102615d44018e830d0225925dfcbbf099a134c5a3481390261a044d24c7f857606fc05549779d0625da639c8d30cfa235a637c17b187b09a400f47e3851a0a9c3f147ff8a8a23ba3f1c0670ffe1f8a60ec42b1803160418948039d0623fc40148019d0620023ffc15f04a60efc58e869d1d06200433e87fe963b099c0bc80aa8fc70a2c033849502be173412983bf180200740bd8275057a2fe42b78b1d183a30e434088ff0fc530e647f88be983b1f8445e81d718392c762fc8b1d0b5e2d7260ec1930fc12fe62f185710b4a2fe2607c04b018206ec2018e2498030a2c12983bf014230042eb856f003e07fc2d68b5d16ff16d43004b5d8bf22dfc5ae48ad868a22b2600c5e30ae2169412983bf17f32dfc58e8b591787228428b88a6977f2d142688c0096ff115458e4b5d8b7a2c7647b88ff11e929b622a84570ef50f4620483d08c1708743054631817618c202bc0bb00ad172606985c89447144c5604129816e04a24c0c53b16b91d060da8b7e8c5f02d431747378bf615d238dc52b0ae9142605f85088a0f02f428346cb89522c4a364c4a718e51b162518a228d8707045e140b1805602c2353c4b31301199e2888a6c8ae70b041184567894e1a9a29ac0db0ccd126e03085cd00ca0f7c58e448f8bee126a070c1c101c109c6138805f00c60a1436242718d8a082c3924051981e2fe438d83e10d92014429a85310e8101460288c3d0d96123c02f805100c6019461e8c850a5a14a40308c7917f21764053826f04e207cc1a48c7f05e61b0a247c06500be328402f80650a5a018c6428bf90bb2123c63f81f304de0af41588572891f017c0318065190a018463c85d9091e32942b983d5037e17ac64c448f8a5214b4030805f00ca31e40318c850bb2159c6378d8c80a32fe460786cb0d921c6c1f08c3d183a14d402885e10bb2138c06286c9183a01940318529091e34e469b8d0b09a21a4439b448f814e2f54137827103e62efa0efc57d091d01463648c1d0e360f84045803b006a02340c3809100020254032805f00c6320c69c8c391966342c0a280510c3a0f240ef84d107d9320e1f0808b00362f5413782b107c2022c01a803d049531ce0bb831c8e8f05dc39fc31f0b420d4a364c05f00c61b22328c4630ca11c3e03080631d051b2e6078bf900be018c36586c98e8e1b242948a130e7d1b2e5fc8c0f0d9630f4387806100ca018c67f81c100be321463980c50cb131ce03180650bb215cc29b85248e1f30f45fc8c0f0d9630745ea870f014e09bc13881f305e62efe29485d900c2019402f8bbf18f231fc637c3490d852efe061824a8e1f2fe46078c1d187a1b2c637870f00be01945ea8bbf0ace328c652850b0ddd1c3e02f806500c231e40e0856f057a02aa361c06500be32646448c7d07120dd438786c298df2f5438d83e10116006c01a803d04de0ac41254c3d97f21c6c1f083d88d971c6c60e83e10a6b1b2c29a806500be018c14283ef0a4e08141c984e904c93076298852d0e831a443a046c98e8e14b43644c0f97f2302c38d85e10bb21a2460487388e1f082c3874bdf81ca0c5a511c17717bd1c6e03280630e3614a4297871f8e3a23fc38f471b94461c6c29587410e7e302e032806311fd288e5118c0f0a66302a607c6910d91302e348871c8b7f145c2df4bff88c608ba5fccbf90dae14a436a86910da52fe6032806311fe1b525fac13f15212fce1818338814709e4051454d857a15325f7c1c709912fb61cd8aba97cb12a41914505804614125f1c0c30b95) (ReplayFast.packedGroup 6 0x3492015c02b0a560f62171c2f30ae909c622a88e480570f6425286d30d420f6425285cf0a0a189c0158567101e20542d785bb0a262042015c3d9094a208c0154257854e0cec1d786aa8057189c1ec84a50b9e00ac28285fb09ba114c1df837b0fd62b8c502402b87b212942e78505077e00ac1ec862704ae09c41df82e3094a0efc49a84bb0416382c55d853707261cfc2b744bb934212662fe88e285c721ac437897d10ad09c61df802b07b2189c252825711ae234c17188b484af2d1c49a82570976114c0c384a504e21264502820b15760e4c37d449988a616bc2dd8af70aaa1e9c1bc837d06ba0d7c16282cb0ade14dc7058b930e4627dc28c84b9093239623d3c1d103ae1e9c4fb820b15760e4c40344bb90d621bc705854510d9095e1f0855504ae0dee3f58a0e84af2dfc13887eb140a1cac4ff867d1c16075c26b82570a8e136c25d85eb0a860b2c1bd4b7f8fd621ca5a3c8d711a6382c2a288d4953f075c1be4a999d7215d24bccec10ae9189e31383d9094a208e36986a1894a173c35047e18b3e14023e9c2050675140e23985028e8f114c28146fb87fe398c1de46a18b4e0e8c1ff82a9054e16742c8803d1b950b8e2fe8b990b16382c18f853705c5189e350862707b2129401586fb1532159c3f087d31052082c2fa882307261c6c39fc3ff058a019c14346fb8d42189c1df86fb0e8e0efc57185f50ff11bee2b387f08d43189c1ec84a50e7e1bec2fd86a109b9238e178871a8df7159c37d481785e602aa39fc62707b212941df873f0bf625e457187f08e7f0efc39f88170e8f2a7c3a348178fd611543f7473f8ace205a313c3d90056238c313873f168d2d761058698968f03cc2528a99174e173c28288909533173c2828a3e8e7f129407986ff08a62a64392894a8c4f00ac1ec88e3077e2d1c5ae867d1c16094c29b856b01e6129439f862702be082c34e8abb00ce0e4c1ff4b5d877e2bdc4a84b4780560f6447183bf16ba2b8c25280f316fe2d1a5ddc317062616042bd842d09ee16ea5bfce950dfd2d7607985fb168e2e9c3928840968f03cc37f8455128d238e45288e3168e2282171c17905c615b25a3c3bf15c5238e2fd85fd0bea238c44b465985e61962471c3bf11c619f470582530e7e057c4548b47113e11540eb85eb09ad2d1e416889f03ae1a0413d837a91c723b444488e28c7b082c31e497d92fa382a411c4fd09d6208a59cc39b0cfa0fbc13e8bec8e8f129c3a34b1d8bea031a39fc5db0e7d189e2fd85fd0bea1cfc441862710c12bde27785450a412b8e70585370ad525f629b897c95bb05dc0d0497982ee2dc42c5831e902f222440b4813902609ba40cc06b07dd1ff601e80888e4f0ba435a472581e62c2237dc88910311b5e10283108dab19ac14c46d3884205ec18f46bf80ce0a62015c02b07b11af607986b9980210b235ac21b0525048e1b7816a805700ac252873f02f205ec3518293052a020c106801e80570f7c09183df0d7a12942e6802b0ffa1afc0308253077e1ad435c85a712cd1ad635f806104a61ad435cc6d70d721b444bc46b980c23a0c35c46b58b4e1c4435a86d30e1e1bea369c6d10e1e1ae2368c06100be1a7235ac6b50da21a0c36746bd80561afc030805f04a60efc369867d0e4a1a7435e46bf80c2017c36a86bf0d3a1c9a369c67d0da51b5e47f86d68ffb0f7c3fe8ad695ab36141918101003d2b2606a8118958f12bc1d08ac701aa08aa563c4af0742375c115847b02312ace0728180955b16bc4b44aa5858a0df254fc2530cf92a662fd84dc951f03941894a8185d20a6253fc3a30d4d293e1c986a6948703cc0c041df83be149a409c2b1102525de467897711ad281e06d817e8c4f057c3134991874604824c4c1d7032d13e6275851109f1261e20b842c92ef23644c088d092cb259450649739b0209224b2c53f140d22be29d8545141100ae01583de915b105c5a148ab8182150a282c5a5148512462fd84e285d7105c57b42e785d615d2015c02b0247129404281a102ea05c4042812305320b9c1ea42ed837e0682091c1f301bf086400f402b894a00ac35240698a762e4a015c253077e057c01580df0bfe17ec2fb87fd00d20bb44bc88ab02450bb612982ed0436124414c82b10a0a09d2248c3f3054d0bb653f82ed16de1242176ce83132101a61df825300d230e447f825305d91ff6134817b094a1ff2455c0f30a4e20062bf83128ffb2c7400f807d0eab0e941ff4347905603cc50842ed868a22ba146c53f1bb9037e25284e28057057c12983bf051a00ac176834701be1ff474185270eaa25ca1a3c3bf04a622ac47385270afe0d1a176c2ed04d205ec252801f0fc70ebc1ff42ed84d205ec2528253077e1f8c58e801f05da20044fd881901e622b2176c2ed07fe011414c48ad9566081418b48018cfa23fc51547e384a60efc3f147558afe2c5a06fce83130d00ae14680df00551a6607983168ad3075c27fc35b06f112467418988870316c42de412184360a9a06fc49502be12942e68253077e0ffc637869902420e0406f85910922320c12988d911fe235a1c0c15f04a631cc4bb867d1d0625d2090cc6f0d3212941ff84950b9a04841c080de892312442b78ac9067512462b482bd1c650e062c8821b067505662be852681bf175c57382750562007c14c80df09fd048624a85cd0242)) (q (ReplayFast.packedGroup 6 0x1e8212bc04f0b6e03a410a82570cff328c02785b701d20c0c6ed860084af013c6cd8257111224d212bc04f0b6e03a410a8d9b009e16dc07482570cfe0c0c29d888910ce272c2078c6f1bb6267a33fc88913e5095e6cd8257009d0e3e1948a6884af222425b8069071e2752027c2571296295c12b804f01d2085412b804f01d20c0c51284b71b36283c4f68a49081e19fc4e383270f9e115c26a467f93da2924207889118de0fae29f8a44809f0fac02788a484af013c12b867f11ba0fac50b467f94ae095c33f80e913ba21f434d8215144d1a6e181853b081e31bc6ed89b48cff013c1f588c50cfe2c7446f467f8a76103c0e6883118de22da12bca5704ae19fc07489e1042a0c0c65b8a348cff366c02783eb11a2105c3704327864e29a212bca5704ad15de22b8b4684af366c12b80e90aee275c1e38981042a28422bbc25701d212dc33f82150aed19fe12b864f9a2e26022bbc4171b1e27ba12bc04f1b360fac2bb8b1d04ad15de20b84b71b1e22621f5c30307d5085618182251b6614a433f821506750fae195869a842b05cc10a439f843e099212bc8c3119e235c1e38976844b04441128320809f0c3402781cd04ad0e3e69b89f284af095c0bb856703ea193c1c742cf907e2934490425790ae15dc12b82cf14ae0fac1cf859f06120c2c06385d916760aa21f5cb43096e0f1c3068926873f0e7c1f58a7d1442276c43c4a4d881e31ba2bbc257059e2c742bb49af86a6293419c483b859a15823f0c01b003a36b22bbc94112be2fe44ac42578fc2095c4a589af15f6159c25a894d0a7617b42f9857706aa20ea57dcafb124615f449d4afb935e253250ac2cb058e15024efca1513be33dc51749af9b6214a46e2833b05f21b5a42bcb1d059d1f8612b81f4878314fc2b041f58a5e1f841d781f484af05dc0af82cf1b36095c4a583c11276105c69c43c193e227342be8b1d13f9095e3f1852f02e6095c6ca42cf809e22a41678d9b01d205dc52b89af009e129c2b384b515f60f02350c5d90715193e65986a08783235c03488d8859f295c07489af009e23a442b88e6809f295c07489af0ace12d4327894f066e25844b1892b0dea212c37b840f0a7613642f985ed0ac606b42bb82cf009e0f042904afb962a067a42bc8570acd1a865aa80a70d41276e166840f0a76158a4d7c177094e26ba327c0e90ace12d40bb84a71b9e0d5419c82f90c9e0c4a4d7c5291b8a1684465c3d905b11b2625a86c890af12d4034483b830a1b8e129852281d303a444e80e90dc623d452b88cd078e2d0c47546e394ae03a46cd889f114a1b8c22a883b0b3e12dc5c78393171a01a4465483b9b36295c0748de70dc734dc46146e191ce231c6d3857d02be23a433fc529071f37143f0830906162cea074ca5701d225141c789610cfe2bec495467f93c20f1c42b438f9b3637a44ff40e981d224ec1c784550b7a16c449f43eb94fa26ba1cfca7d13b50e3e6cd892c81eb116431340e994ae0fac6f58455082e2e3c1c9842b01ca03a407a838f073e057c6d88de505f232e21cfc455082e361c61c85bc871f0e4c22a84f510760e3c0af8db118e6360a1c7c6e10dc6115433c838d073e19fc1c782071b0537b61f285629bd7252c49183c715ee25224e9c4b517250fbe29482a687d70fbc1f58d9b1a6e24d24e8c32f02b90fbe1f58d9b07dd12260ed837c87df274c25b860d13a10fae6cd892e82b30f1c1f583ef099a09f40ac84889bd3283c69b89d69bcf105c1758b8f0856057c1c980e51bcb36c428082630bc2067a6ecc4171b0d37166d88501067536de11082a683eb36c4297833b03ea36526dac5b11265295e29787e31b66295a3f1c4b30a5e02043f14db389e236526d8c59f09e22b8a6d6c11f033d35ee6ba8d1f09a235ea135cd8d02d5080e101826b0155095e108825691e713bc29c85229197232c46f8d3711e536a61c3823f0711369e46e88c71b0e239a6cdc3a717fd36666c683389b2b363400f8d9182e62b8a6c6c3090616007a6c5c2b104dd34e649d8d87124534de1e38b4297ff10642588bfe9a4b0f1c4c04d17878e24aa685cc01091529f6277854514fa3772681c57906aa148c24584bb84a612ea67bc3c715ed33c617c83108afb14ec1e38d8b1906148412983550afa06140af8d8699731b5c13247e185521f841534cb7878e23fc129816b06aa320a5ebc41917ad32ce05481c705e9328e2d3852f0e452d0e25b884f1686057c2be85790a4e17c4411c253104532262bf8310990714ec29085770bdd2c4618a828500ce2c42327c0e5033d0aee19c83530576193a54fc2cd153d31ce102826487db103c03583ec98df0b342b14c398b622562607c27f062d2fe625b8b8697af11e41174b7f8a5614125b8c52d16e122b61058aba805700ac45683dc968f076c26b4ae386a636c419c449189521242563c18504a6149a4dfc0e511c522d618a88b509f925f627882110675238e5cd85bc842713c4109833a919308ac1c98aba8d8b01ac340402b87b200ac20d84a30d8a0c7c29583a1158e08ac01d83fe916b0e4c072822a906723240358832915b18d4015485795ee28c2411c35503091e9e1cd8b8e8e7f26fc18847238b9e3642306c5450c190c3e213830f15751bee1058d828d430dbc17a462781de1bfa28cc3bf115912ee0af8184805700ac1ef437b896e) (ReplayFast.packedGroup 6 0x2cc5af89f28df71fac31546db819e227225dc62b059e1b6c20986fb096220fc20c84ba8df71bec44488668df71bec22a892c8db718ac167841310621f844678dc30db51f8622a86fa882705dc20985668eeb12c425d46db90621dd422d86fa8977082c25d46c991ea34dc31a88cc8c57005420c84b101d20b3c45484bb0c47082c42544bb862e0c44072857f11a208aa241c54510dd104e26389ae859f104c00a8889059d104e08a839d89620d921ccc41911910d96231890685d7083c10e801e859f00543f5845b0db5080e10289e4802b0054100c0e9009e255a00ac0e9129e0054074884a819f05dc1a9850115c62f540bb835304020ce41b284a7083e0b641018dbb07b1005625d801505f2215c42c40b3865e1d1200ac7e1097603a4364896101d2061c19b885910aa005412982cf128900561058abb073a0e64276867d0a46284c140853b0a8e02cc03786230c5600542418435079e104c25b82eb09b2033c18b485981d222a2364c96102ee0d4c129833906aa129c45488990cfa15ec1df86c90be1215669b8bed0416238225dc0e90976253a3cec52b07fd1a4e0bb89af1966159a25dc4bb06061e7430586928f3b0c940f644bb81d21f843ce8961128a13b425d854512b91e761818177094e2fcc1a989af06aa094c659831d077e19f43ce47e181d224e23e7c38f0f651ed628b87ac8df71bec44e41f5873607d23d6cb0d0ac209e4437479d938e0de40ed838f0f9d1bc60f5829d15c11b6e1c787828afb2aec2138316865b0bcc2b74215881e1b6a074c21501d2013c4a34215842a03a44a54215939a1bc410a80e9009e0cb42be887510c60f1c70583510a7617d4440457d89622f5c1c983510bea2aec10588dd118e15f4474432d8b6a0cb443a886310fe21a42be8b8f1102114c6e6432d925e248c5f6832d04162372378c1cd01d2210407484b30de2173c5bf894c8de3273425980e912261bc43cdc53b0f2b266c7054729803a3642378c20b113d183e2538177020b04146c640e9839a03a226dc20b0ccd11ce0af819e87fb119448343cd86162b8a0b1c0410c1d03a6027821501d2058c1e683fd124a34dc4a943fd90ee28644ec89db163a286a1e6c9bb133234dc4d6416381d2058c1e683fd1a6e2c744af43fd963a24a21e6c21502c60f2e58e894286a316d46ea432d878e2ce20fac42f17da0394102832082c703a410a89cd02c607d45268847114a082c6bf825319e20b3e25b816b06a60d540af85f10af2122a0fac21501d227340b189410a760b3a0b1c32d02c612dc2da8555149a22f40fa820b09b21354229835111ae1e6a1a8c147062d0cb64cb89b1116e21641058abb17da031c1c9899f0bb62f5a0d1c40f09b5058e42a8d2510b903a602785cf09662dfc0b1895502c6013c10a80e91b8624f44a9853b034624c2074c163009e085448a80e9065a221416687ac865b013c10a8163122a03a429d832d034618d4435432d809e12cc074853b0b6a0b340d1832d08321194483810112ee05bc09a869a865b12243d441a3896e29dc25d40e990ee03a43da41638b9e12cc5bf85b507c208540d18943065a0d442398dc30796257c6e18937109213b40c38b43097601941e6851d05d6057c45386f10416226455d8281050a0bfc17e839d0596058c03743cb8b9e2dfc45f89c510be269c10584ed09762d0c28e83bf1b7e0a1455d85d900ce0e4c1fe4351865a085425985cf16fe068c4a184b706a20f2c3e681db09ae115c31a8a0c8797085425985cf16fe068c4a1832d06a212dc1e587290aee1db2394c42309da2d0c25d851d05d6057c3f082f91132229a1e5c5cf09662dfc1e5863510e10f2e25b85cf09662dfc1f08b4300ca0f2c306872917ae0e4c55d820b11dd1ca63d787291b8e076c1ae835f09b20df4165854286a31e7445f89c510be082c55d839317ae2c0c4d3432d8b9e12cc5bf8351065a08540d18943126e0bac0af819f01ca2ae43c741a38346211c52689de8347277c4e6879509660b3452687ad1b8624d4175815f114a082c6bf828704a6019c0d147ad896618d43d682eb02be067c0728ab90f191eb624487ac949b12dc276853b0be6340c2f649df842a277c41f4a2188ae03bc60e49df939a1e542598215128214ec705899b041622723cac5b5124220e44e682150f2a277c51088bd16061e6a510c215139a1e544ef84ed0a7612ea50bc46f039112ee25b85f305d6148c1aa84ba93bf18d448747958f2a22dc1058635133e27560778316939b16d4237832b0391272e23985b511ad266e1df82cd050e019c55d839307ed068e1a981a305f22cd24bbc5b50b4a10640898d8d10f1248623988d786660722468c39309f9231629d886e918716b42f8489984162c42448cb9b0be108560bb84a7042a129c0bb85a50b6a107c43c8d8d0102068243cc5cf15ca2b8a082c1050102068a437c4ed0a451f863f08ae290af082c18847bd81de2e9a3d0cdc310dd1a6e26484508cff067c0d082578076047a0fac9c5081e266a027c04f02ee07d40278177094e085620f88ca81d30b34244404f809e16dc07482150cfe013c2db80e9042a095c49d82571b36013c2db80e9060616bc34d89fb0b7a1b8622c838f0f791a6e12b804f0b6e03a41818d9b0d36273465b89fc8d37095c02785b701d20c0c4ef838f0b5e0c0c2de8459196e))))) (q (q (q (ReplayFast.packedGroup 6 0x10c08f48478f2a007a41bc01f02e63662418c25b06891a9626186a4905f173c37d47e18a520cea3e7c3d30add1f360e383388f771eec6998c8b04fa34a23ddc7bb04f209fc64347bb990209ec69347b786b620da1a1c35b068508060ba82008c5f00bc31747b5860607b23d9c1bd01b604d23d6c25b1d051e9e093800d090d1dce3b988348f4b007470e87a19c5e004a311c6230be11e6e16185528f2b129c210817511951dd60b8831e8acf159c48e436d814e02941b647739162096c47a476d8676167c278832101ff03fc00f476b860a0c1c00f47638bda17cc2d9898f06b6270a3afc04b17511d661ad85f08e8f24642a289168e5312c456a46fb895a259a36dc08516451b2622a88fc8c4716cc4ae460f9aa6350c1ba8d128b0730ec65a81451a19159e1ad890a86830d6c1a043a181ae03642d1438f8bb6067a187c2fb12010b3e1ad828c80f301e40d0420188420c7a0acc4ad16d501a600a84ad0136114c3118068820b0cc424740698136114c00a84ad121a026c22980150742056404d8015020a01a45b7888e80d3212422986c900d104161c78159013604145b7895e820b00542c18453095a139425a857d0402159c167815f020a26ba167c2cf1b920c3c46f45838c1e114c2c1801509be12d42b3c069126d0e3e181838f0ace056404d86db08b22dbc3b646db96de21c22b3c09b02b20c0c1c785670c1f24d422c8b6f0f99159e2b3858388b20b3c3c7456796de24da0acc1590ace212c4b08015095a22a4105891d0f36258a100c015095a05dc2c18201135d160e00a8cb309bd0e8652883a08acf00542fb87470135056630783030136114c00a858309be24e425a857d135e057c2b38dc91289026e00a81590136118400a84ad0c4717fc273409b8db6005404d85bf895a243204dc09b02b21b6c2df8015095a26fc48343a1895a0e8433d85d907be0fd22dfc09b0c4616fa33dc4ad09cd026e04d8015095a1b6c486409b8c461bec36d8159002a12b44b08635161e10646e18567022608bc19a809b06120f7c1138d631a5a19ec1e3894481370e4c4b08729128a2aec33d820b078e026c705472991ee238465b88cc8df7005425685f709ce1b6e0ac846100291a4e05380a506dd19ee432820b1199188e0ac860f8cf600522dfc5bf114d122e15a836e82b31fac0ac41f585d607720acc15903ea122c3078939128a2e3c1cd892a8c1f00542d084ad02ee232a245c0150ace12b449c8945082e2e3c1c9842b01ca067c0af848b0cf212d41df8b61064f17641fa420186060c2c0bb860f0cfd07d600a85f70b2a0c9a0acc01502b2188c2b3869303ea289420b820083eb05643118693002a159c0fa87a714fa27aa0fac87d13ba2fb410581f511c11a4e0ac8623002a275c507856713ea12b42348cb70d25159e261856682b3188c36d81588dc3224c10588f68db70054209c5ff095a30220acc015095a104c49c8159144a105c21580e508d2067c20b815f09161b2625a84de82b3056400a84ad08fb11a4486415982b229f444641599272005425681590d92105c53e8a470a7611f2364c413128905660ac89c88d272434508462388d600522c1c0150656123a2bec16f196512ee02e847f077911f63ca842909ee1eb2193c47d1b7d08065078b2913d905664e389c3019f144429c87ac809f12c41914015802a013c0678946822b13bc29140cf819e005402781151b861fac22d8788822b033c00a804f0fd6041e22a893081d3116c3d440cf8402005600a894b01d2041c25880cf05f20562083c0e9022a0054420830f125d03a600a80cf0606227a00ac0cf002a03a417c83110416211a074c015019e0c0c4524015802a033c074830b061216843f584b108a6041c19140e9802a03a43f58455107903a607480cf05f2215a074c0cf060600543f584551135005600a80cf05f2168407483270c4612c427688b4864f033c00a8327060603a436488e0864f12c4185830902ee067c083c113003d033e0678107108105662318a8f120d041e0ac84190eea041a0acc0cf129604540ac8015020e033c497830f0e5202cc5b78880861f082c2be4159819e041c00a8693022a16bc27681591276105c2c1830f17750566067892e822b1fac00a4107819e0c9c08381150db5041e067810711ce27ec0ac86e10fd50e660bb8338820f033c083832787320562083c159019e12ec0838327064a1bec0ee472990d211643b246fb840a2c3428989f90c5711643dd410782b2033c31581070db70c8439482ea820f0dac08380e50a2627e473087868c5712ec0ac80cf0c5604dc08383210a0205dc3e7462b882627c422c87b289771fac0ac4399944623920acc0cf01d223ac06780e9002a28cc08a8321040a12c41cc40cf8c56033c0ac86fb08b6115436d84b709761e843b546db8c561bec22a845b02b2033c25b84bb0db6370c41e46db8ec218d469b875e897716bc10585f106aa0ce4188815f1ba50b3e29d87b482b318ac16786fb08b6115425d8159114912ee4178dc30eb10566276862b0df6116c22980cf059e12ec2588dc3083208bc31a83930ee6056427e44bb8c561bec22a80cf059e12dc30688d4819f18ac25d80cf0f4a12c46e184190db61bec229845b045e1d8c3db839311591b6e16786db09751e9625d80cf0c560b3c36d86fb08b611543d288670416) (q (ReplayFast.packedGroup 6 0x31320d6cc4d019206b431d8c588ca70004007865294a311346244a4d98922ac47044a4b86ea3162511c23518ad27de22c845b13ed0bfe29682e905fd24162b388391446240e48a835b120520e648b835b120910f6222843d0b451ede3db88388893112422581fc94672f341284a2f9a2630a40a18cd4944b159c364ca2506b61b245034a25921e115448949e9816e27a24d4c9a904fa09e463649a998d209ec6704055958601545e5476f9352202c07988c08ec31d843b74a1b96ea1e423bac4a70ee9286650c8cbd07ce317a50cc3e907c6317250bc44702762bc2506c2ad1c8d28261a981bf02d51f7e3a9881101de1f7a42bc8570efd281e1ad89009403076c27f49ff896606824fdc06b01e6065a486c4751219238e07588e293f3116c3f549f588ea2f924f9c3a70ca127c6295856a93db081414849eb9a1a04fc67449df93be27ac6098279182d27ae13d827d1865277e60a8c3104fe30da4ecc41f02cd07262da81c88a0b14b428249c984d209aa4e2c01f02f636623bbc297018a022217fc2170525039e17f80e7062517a62ef85d70bd11b0e2ae8b4a816302c446d46318ee21e0c079874c8253175c2ee857481630e6c4664075817602e45d7403f825201d401f8427016203bc1b585a50b4e1f1c5a487ca831b030416940b18b4e16942d580b111da2d2447840b18b56169c22c80b10eed04a601f80750b4a16a40c681290f6106360a38075169504a656087aa816316ac2d2877b14461de202ac075179d00fe058805d01ca114c0ab80750bbe169c2d4858b169601540c38189164a06f4503844d05ae0ef401f83f30765015609b807500ba29e401280550c3a0f2422980e502ae113409440b180ba04dc03a8a79004a01540c686190c4a2d2c5548bf101620f945fd418d80ba03942298157026e01d401280550c3a0f24361818d164a2d2c0d4863117f51b0e07285df034a1b0c5a58aa9031e04a66038129169525d62c2858b08a1138640d80f313fd03a62eb85dd1b4901d603a807b01d21384475c5d70bba2162074c453137d01ee22985a701d2116447589c900f61f0c3e2c5150f8923ae22c84550c56144c3dc40e988a6169c2d489d91392234c28980e913ed234e4fc845b0f5518ae22a862a89c3169c2d285a90b1e16942d584e114da23aa464c81501de1f9203dc9d90a2e144c03d47bf88aa11643df458f940a28442888a0a89c3169c2d289c501de1f4428887c680f711643e4407580ea114c2d385a50b5224cc4ae895108aa145c4a489c912b501d603a85d70b4a177403d82e10a222a644b142e18b4e16944ab407b80ba144c28a807b0b4e16342eb85a90bba16ac4ec88d305c215b415e82c3058205ac125897505c708145a6407b81ca114c02e85a70bae177422a807b153228aa03dc5df0bae055c22684e080eb039403a845300ba163c2d380ab137e0b8c4ec8455119228ac289807a9193169c2d285a90a2a145c46449d98b4e16a44ec89db8a2a145c50049d98b4e16a440bca030a2628222c7c13302ad0b8e2eb85dd05c501ee02e85df0b0a175c2ee858b13b6114409980ab0b1e0b8c517407580ba114c07285df0b4e16942d485ab102e281447680f3104206940ab8133015601ec03a83b30779205e22985850bae17742c589df08a204cc4f589d9102e15d24f5c58508a6162c228813301ca27ac288805d077a02ac4f685df0b4a069406482f3105527b62d385d70b4a16a42ee803f018a0ecc2ba807b105527ae2c284530b16114409980e50bbe169c2eb85a50b52282c41384270156163c0d2807500f628c45df83b317cd277e02e80e513b711340ab49d98b4a16a42d589d90a22284407988f693b316942d485ab141603cc47849cd904e144441549c98bbe24324e2c5a50b561f2c07788f0937f177c2eb84e682570304095465b8b52196a4ddcbdd05ad26c61348352811f00ec04749a7843614c419d42498492092c02e83348f9b07043e6499f836206a40da8cd893370bf41894997803609aa472c8e516a5207628b881c931f16a42e684a30bc5030e01a80c28c8b1064483822f008619124bbc043045d25ce29d852292cf14bc153494181aa036418f493d896208aa48cc5df033d02be0578052831b0634585818f150906360c68189151123d65c28149027e33aa440c8f50292220247acc350282306a477c01d023123a615f824a91cf0e8408c48e59d6e0b4a46fc1ad198d1916069864491bb185428348d780c6018463a412b854604aa036c1e904f201b2468c1ab1536049a316c0bf0c59233e01b811e919328a450084551475231e2ec8292917b14b414948b781722e2c02948b585822f32456c5b5142d03ee3b5801f01f607b2434c5cd094e14123b2c5a10b2a11423b0c8690eca11543b0476f90e6220c22b876e90d3116c22c88689133094c3094331866225ca447c045003d22162968b9887870e3401983c28253133c0d781288d87036c3614881827e338a43fc3a71719056e197815a90fb128c16b48778a6e2e4a066c139019921d6298812090e3071c5f146a589421a92100c4a70401084e298821287f3128c52543f787f217841fb482f905e0052433cc0f06f9218e174821704a1217e154897d1675217620b80ed085521664bc856a875f14a41d78db68187030c045485786b61df242ac13302b50bb617687309093) (ReplayFast.packedGroup 6 0x84628829f017a024c6088605025a06d462c84050c76319a096c43f0ae6318a010c12f0582319c04c8c5f0572314c03182bf18b20a6c05e8093182204b462781f10042028e0518c628043024c608800503761a7c010801e825b018c023802704f207a402986170c3e198430a82611d4e04b416983590a7a121a097c097015504b614e82d48133315463280dd0132025c2858da318cd026606e809707aa314c21b8ba31c72185c0498c111382014c09b8029025e316c1da8ab08127197c62f809318ca15746268099189204b433a84350a1229a2096cc4d000a141c62c8c57029e380204cc1e30ba6026462681ab053e012c632855d017a07bc631805b025a1014633863b035a316446e868e825b0a7c0258bc8813331340d5829f009602f46328099077231840a0868b0259078e62684d318c2134421f8c6281b718dc1c140a383d610fc6308047012e31542268c491562036c6f181e3014602aa0f1c8e5057e0ae41608c5918a6319c0db80630479028e1508453000a025c62a8c5703c6185c33081e518b208d4627861f0c2a360462980a3189907960538235189e02b404b82311b0207941b38c5285432a3c0138237815a014a0fdc1fb046107e605e823683c704dc09a8ab0838b04b463241b5989206dc526412f800a025c09a4127856608c2049c5cb18a101b609f8c4c800b01b40978dab0c3a0714608800518a2024c62a80db15620ed43368c5a81b702f44e04093824e283406d4005838a30440978dab0c3a190470682a1036a001462a8093024d07160978643086a0edc1dc8c4d18be316c63084d303f2071462a812703c62a22002c2a1000a014a0dac361000b0014114412f80da3124097816d83563132097c06d1892032c097412780da312402482a10196049c15a82b118b2314c0db80630b8610dc72c412780da312415080cb012e02ac30380ad1822313409f81ab024e2a346d58001152d03760f58c5081b70abc633406d8542032c06d8c4b00c205b40da806d18ce0adc16182bd0582315462c8c5318a202f419e804b089a318c56f8c5d0e82101c342406d82da01b462a80db056a316406e8daf08bd01b60368c11008e036c62580bd036a018415084391cb2111c11bcde318c2146c4e0406d81b6312c0b682ad18a20afc62c82b918a60cf462c8c4d06ea02f40368237189d0ab605e81b501b6312c030844d18c6102c1568c110f4e02f45c886c6855b06d42c38c64836b036c53b416d989a154c633843901b6312c0d482ad18a2012c06d8c4b00c20a8404b80ab015a150432581b518ba130462c80cb06e20cdc0b6848107bd06d62a98c670812025c05580ad098231641568c510096036c625806101ba0a840658daf06e2318c19b81b50d0a1d022a9c4c10f363162260c5530981194e1ef83d9094a0c7a302ca690ae7100c62f44c198ce113422fc5eb18c510e606e80db081636bc631443791ca317a157c01d0ae50a86150829b055b007411842a18536007404b8c51055a0a7c1528c6718aa314c13786a30a9d097e0d781ee847b10141578e58838b10e426988e5035a318c20181af08220f840e283d6835b134c632812d080a06b463341f991ca317450c8401082106b6162823d035a07e211ecc65047a316402d863a847b157426988e506ea141c33883c9173a29420fcc2c5182203240a4863b1496015a0f1c097056e181a0e2c481098106f611e84e6812f317c47280970806318c0de82a1182106f662f80970806318c5428c5f012e100c63181c718b207146248c4d03822a4c47284d30282097c468409798be23940fc8c51034e194c62681e31822025c0de8c59038606fc0e38c491526318c26886050cc631845468127055a190c21b8ddf08bd198e0f183b9182118160a085d3877231820dec6530379097e1ba865e837b07e46288c5f11ca025c0d382ab0c09025e62f88e503f231440308097189606f40df8c4904be31620f1cc4d18be23940f180610002003462581bd037e312462c813f1542198a0f1cc4d18be239432981f918a2069c1508e4718c60aac14f84d118b2174c4e0861d07920ddc0f148e5817e3132329c1f918a202a4632850b0aa6319a2e9c1c3189a04fc6244587855a194a21dc1ff04e90a860fc8c51034e07140e38c4918b22fd462641f9989a07e421d423d8bc215d20fcc1f9027e161c2238c48817b02f462641f998ae08f40fc82a11c4e069c0e181bf18922a4c09342a18c2e10ec2e982a08d3f100c58341f983f231322c3cc610a370524626443b8b963042150c1eb18a907e60f580a918aa304462c8375054202dc5118c4f11ca09dc13c8c5303f209ba0f5c23918ad02e60558aa7057e0ad46298c5118aa018c0f58587017210ec28d45cb847a315a2c3c50b0b96319a12fc1b70092161c72c869f1c7e004412f4587801a003c2c348ab8ab622aa54dc37f0b892a6609b813f026a31221b3c29d04f223941b38ea683df100c0f74a8f98ae08d46274a85887e31823d3c50b18c91b1e5428c4e8d171a343458e4b0f4d08b6363822c951310146334a578176014a32fcc55048a315a096c0c102590b5613c82d48c67314c5418c4a8877142c5d1865f087618cc28e8a5718b918ce3198a0d880a317a329c50b0ca62832542c24318ad295e1ef8a5714ef312c0d881b514db3124534c44d18c5295e2498c63035e))) (q (q (ReplayFast.packedGroup 6 0x102e433819687cf250420543e585b625fa1f1c88107c6341c0a18cd087c72204612432186420f9c1f283e3191d0f9e6ad83e919210c866498d6107ce35720cfc7b3033d0aae15583208cef0bbc33b46758a66021414b40ff822203fa338c5ff071519b62518982855b277c3dd81430559198e07786b881bb021406e439986060e622afc5a103d914e629c855e8cc312a44864479874e11e46df85d90bb6294a2c9c5910b2611e443d44318b520e8421884368ad717742eb856a8aaf155c2ae8d4c8cbf3a3c149412b880a04aa32dcd2309a635e2208c05f00ca31e2038c40107ca104474980708c9b14b439b464987360fc2323ca2d148228fc4c08a1c8b4703f412a44218b9a168c0dcc421003d049609281ab133e06e467d462d835618b2321c4050ab610520d8c27b195106a632181a90362334a321cb951981186e0a1861a8c83050c69041b7828634220d9c1b3036206ac0db8cf8836719040d481b319ad190646f8cbe8c7718ec66e81a9199d18ee0d881ab19f918ae1f18520899b18ac2668d1c8c6701240258ce4899b13346bd462b899e35ea314c4051155188e69e8ca704f63522303cd770ab2351a302c3690ba736344d745cb911a224c28888868b9317842ec84e6844714c4111821316750fee1fd8e5707e9170e22b885c8b0f019c4f6457385d226ca111c2a90d56088c15345658aca1f9a06fc20d01bd15961ad87e88aa7106452f454f8a9e232407680eb11b5153e3d8875701e61dea2a0c35b112914f617d8b1a8a370604484450f946a115c5084509934615144d24507996a343409c8ce88313062427f44f584360fba0bec35b1ce104360be82d881fb03f4086801e864f16cc193406989ea01a204dc4f501350f3e23d83ce8a0714cc4c842298bfa08a2057c023015d1306231896c893f128c354448d80be235a239cb930ec5119e6e7862280af052402b445f80321722223c5310e4d10e6519824e82ff10646e1887d02fd10de0208dca8817046408e804307f1102624983de880714b432d43f3802a14cc39143eb8bfa0bc44d943d58b4e2c9a026c1f300990f3e08683a904a90ed62fa850286ff0394239437582be1a920f1c21103c506b62d481ac86e321dc2b743678a620b9435a4359858636040b5419181e606421abc357148e151452443578a760faa19ec9eb18750c9e27785450a1d0b9e263877485af01ac14342d587462e32056c53f01590ab615689a918d50b0e15f8230837f06fc1b742c183a2374215ec40f0ac90ae66e787eb099e0de215bcc8909f50ad615a81a1038e0b0c15b84c902ee0dc215bc2b5058611f42a742b5894e12b45f742af89e636f400d811883070e8c4b3417d82fa060c0e082d6855b019c4d48cdf04fe339a155c01b003a046a152c31b150d0a863ef82a101da03cc3bc42a18f5603ac46a426187fe12941ef83f6847b068401d819e846f036400f42298a5a263a0fcc9bb15e507be06a817e811300ec04441eb8bb6178459041e58b561dac3d085a283c71aac13241c5881e157a0dac52b0bf636220d6c5fb14c105b62968219150105a642f897d0d562cec6db414f8bfa14b4173412f8ed60c82096c2650b3e0c8206ec533053103264498883081e219205ec62b11a502e61e3848c815b14442af40a391ea28ba04fc467120d02661d382550b3a2e3204bc32910c5024e2c8859310f501b62ed8326806314cc36d402187761ca2003c403016a0f9424281690c9a192c0188629079e001c037400f817e191a002c3f31cb900060008c5103d60262000cc5700020a9462982ab18b2008414f8c55000a31240498c11189a04fc056837f001e313c0138a8306ae312a007c001053e08fc62a40018126000406480208003000404f80051892008405680931822283462f8c4d18ce100c007813f18c6314462b8a9b15223162007c0931822100c0514001800a31240498c1100da0002001c30306410006000800f18a2000c031806118a6312c1a48e8e801f00146248093182201b40028c49004202b40498c11008e003c1b980970c2e18741e48c4d035627a4243801180c20652007c001000a3124007816d0021025e01080ad012627046084011802231540028c4901261d7c60840118002315c1bf8003001f018c0308632800700146248021189a06ac05680931822011c0014001804202b40498c11008e00146248c59036e000472c8e3f1c96003c628822900222df2007c0931822003c0138a8e801f00146248c59036e024c6088047004202b400084870c2e025a000c001001e02e462780970c2e38e41148a2318a102e66268093182200340028c49004202b409f849e812f024c6088237004100160498c11000a025c6268a990132037404b8005026a008404c8c4d18be02b405380931822111c2268c6102ba318c0d7832f047e0dbc02b8c4f18b20d7432440998042024c0644021817a3164010812d0126304404b8099189206e4631863b0172319a04ccc5f025a02640498c11088e11346308c63099a07e434681c4817b04bc010c1ad18a604b404c802118a20a7c0498c11017a011c04b814f1cb202ac15e8c67004231443d386ee835b04b404c802118a20a7c0498c11017a011c0318e59029f024c608809918be378c0148c5b076a07e2014c02914ad04be0db81bb14d902e605c8c64825b317c2b98c630132) (ReplayFast.packedGroup 6 0x8ac139412184e61454142812085430e8c403428584e6145449987f30a12189c079878b085e0174238839307790846108845508b61e0a139c271043309cc1d38021129a0864229845b100e1e3a139c02104e6086213dc13102ad09ce4a68455126d09c6010816c84c311ec4034259904a144c40f42098fe62524493884512b2082449f423381ca19b2115c517044b14544a8421980420e044ad4209878e0fb20f5c021114d05b64aa851312b5048613887ea810f33a40a18c3a8043021c01080bd85d202f417f40a188c625aa045c3a707dd008604580870a5a16dc174814f0aea15bc09085db043208346c28097066a02840b68101127a008445a824e82db021c29682e90b6e053c06f812081430f4c31a80a10ea1025e23d80fd0645022e043808b012e0ba459f80bd814215ba04bc08703d6022c296864d012e02f40b640079aa2353c6aa8d01000e32320f5c0870b6e07ac174852d0436053c09041eb810e022c04b864d02db1fac22980f10766201a0aec5b112a1048612481079b020a4a04bc07f02d9022e043808b0a060482045c08b010e19340ae408b810e193402e8097020e022a0eac17903aa0c742d087cc83ab05e416c41bd8cbe092a0cbc02b0639022e2de85b11b6a07543f987251145021e0438197011614a4258887f074e08ac2ce869b0d55022e0cb8529011617ec42c408b832e021c294808b041206ee11280bd843e1db2045c1eb037a065c2d380870a5220bc2d785b70fd61d8405e81bb02d225f400c827301160fac1b483350d9217bc6468d350a1609ec13e8d2f1a8208cc69542118f0e116449742098b3e0c14183820796762e320f5c1970b4e021c294882f0b5e02cc3f586c90bde14242a287470572252a0dec197010e0b543f186ab0b4e14a40c183a30966147c16a85970e2220bc2db81bd077a09041ef856f040214dc25a8472837b14a425987530a3d065e0cb8661010e065c3f58dc3040d065e04385bf074905763f580f1817a144c393408d8a2620e2043c0870bf602342948858813311a426f408d810e19843f58453010e1b6c04c808d01e205742898375037a240c18187a282bb24cc22c8b7481e311fc1948807166e0bac08583b2811b021c3308099010e1b6c0dd808d01e2102c28987eb0542268c22c879881e3021c2fd847f10b217842734099810e17ec3f5845305e21cdc2b785e10a6e274c26e4087810e16bc3f5845301e214a443f816912fa0e9c10880990b46167c06a8ae303d61dd43bc84ce81e31fac04380f1040e0ca40ae40f18412021c31a80f10a26254c3f88843128e24943b486eb0dd2228448a8af70c1a15a40eb86c506be039c203874106fa192c50a40f18dde25444518917124e256442289490dda1fcc15c80e700d6082c16b81d706be0d74142819715760b2c1b8825901e20e5c25c861084131fac059820796ea116c0eac9490a26251a0ddc3d30659021e13083a50a5205a44be808706161e82043c7970fd6021c1d2850904c214a40b4830b01961a540dd8a7d126906ee22a87630dce252c44f87ef0dca21043068af70d322bac104820713f606ec20383c506ba075430843a58fd6041e2848513020e251a043c7eb010e114c13085090a261c9c40383a51b1a1e8e53e89528f43087c57180d5000509c613888d48a13252422a8932879b05ec1e642618fd616dc3cb85af144a17bc13085450d2a1fd46e0894a84c316dc2d78a250bde14242678dc11291021e0c183a3010e0982284c9b708aa1422043c03d010d1e5e2fe87eb05e202cc05e851313661c9e4fb87268ef70ea43b547118a52169c388411182220874107877a8b7f1fac22985be822307740f081110ed51dee07f876b03d9133e2b283790be2133c3f747798ef20de46e081d10f0d1de642b845b140d1dd648989f90efd1a564898889121d057602e810f08f605720dfc30302ca1a540df85008d2b0c0c0b2869502d50aae18282aa8ec7222449141218a5a0ba4090821b0ec60a623a8c7510525027e07e809e8ed324543f88dc1128d1d9e08e8000821b128408646d58daa092a37fc3a102351ad605e8515044111d61d38474845f087c096421184ca0844117447588ea1b2c1328211883a08421d8c0ef161108863df89fd08b61eba108c2210422007a132c265054e167435a412d84ca04b427886c6845700641d886ff0b4e0aa42ce85970b2208aa34dc101127909be328846309461a6c228415584de0ac40aa45a3874e11ec2d1469b838e1a6a3b1ce1f0ebf03143e7475387be10fc10042618a520982043c0870cae1f3a3a8c7fd0529168e154859d09e2168a37fc2a706760ec4355442b9b7a0e821bac9a11012216c3cb899908b203b4035842b082e06541ba89ac88172ddc08e800108161bfc07a880f10d601ac4e746ff90661f72205c7510f4601ac3b342a18a260a8437f881111aa21b420587aa8dff144c37f84590ea61de45ae87688db717ec36d852b12f11c9e3dc84550f510dc61be82c506e10b9e20f82e683f3106c25181f88e4709a414946c7822e1b1a36dc5fb13e110de4bb8322837b17ec1bb82c5037908ae21b822a88170744205464d85d21932363c103003d1ad62f0822e8d530c0c4f28325043a1a9628087b50d3f035408d455385c60372230c4610aa51a3e2fd84ab09cd1a2e04289fe8d0b33bc621813f1a35)) (q (ReplayFast.packedGroup 6 0x87410b8103000e0c0c352408d8d3e1402003c1a9024e016c1b48125043e040c04681bf0482355c003821101e204ac2b785371bb9001e02d83690206049c10b821f011a083c10e81bf0432398c1dd8d51040607b4072811b046e032c06a81b3042a36f40f284410ca627641fb816d000d06fe19e83c30632160a092c127043a085c081805b024a089405481be8457074c0e889b882c314443e841258352049c02d8369043e040c0b08241077202346ab82110d6a04ac14681248423183c1968d1a811b159c11584590119080e18c8506811b15942b3808d045603b4184416180b60da4093821f042e080c1088161011a0cf210cc76b0785049e08182ab07da016408bc251024e0932046c903011a159a081c11708c60a6c0f68103041e086214dc3190ef6102a136c7c103ae1e7a08bc1dd03c2045c3b5422f842a2582112c3030f6a1a7c4d7421188be04d2101c0a9014a10e20fac2150acd07ae1ab8d5883170c840c5880c8363016c1e18e1b0632029412841a9842a1e420b6c18b159a05b20c5c97113ba0b044ce416d8316325a052c0a9014a0bda02dc05b03d603ea02dc32500b607840b681ec80b706a410780ff00b606a419281b10bfe09041c541b18352016c10781b1042e1aa402d83250ce206a410e805b041e06c410f81f5040617fc15c8da8840717fc1de84dd09560eca0fac46900b506c6254821103ea2c4a0d4c05b064a16ac4f281650b42166c2ca859f060a08bc0d486ff00b211342d589e50b3e016c2d08305064a059411785950b3606a437f805908a906a62ff88fb0ce212b470981c709c5016e192805b03da11cc0b6c21d0ed5016e192874500b5036612d85450a45016e239820f01fe11cc10b805b01b21aa2095c7cb1416115c51841258a1e1f4206cc473041e080a02dc473043a083c06c8319043e085c19285ab071617442ed820302360f0c15e805b128212d41c1835509e6230c1d0405b8822046c06a838b0bf20dcc20e805b1cc605b426480ab07060a6c1db86091b720f7c246812b0352267c092863b199633146668b2b1992330c2ac851d0a160e341e8416d9cc602a40d3826d0aa21234095c2250c6605b43b0847b0c4604ac0d88d3e82db05b425d42bd81b20c94239820f07721072101c3250206086206cc4730c1603620b0cc3f1a2a04fc67640d988e60bac06c8325042e087c22f820f043a0f4c17782df0482081445680ab02c210fc22581c7014607942748a1b1ada13ec39387c682c311cc17580d5064a22b406c821f041e08741e982c502c2080c32989d88407080c112c0210972137c4ab420388f635b20b0c47305d603541078325043a0f4c10f88ad058a0c6410b82050b56114c222816108422b5c10189e3057a10ec112888705ae208221dc5110a2e209c16b888c857b1fac41582d71125080e239821f087a080c21d8b59057a28b221ec21f04062d64520416188a609041028161087a137c112895689bf1444267c51712b910f63f584b882c3114c0b0843d09d213ec5ac895689772d6425cc82b1422289c3e885c3146911ce19284b900b211ca25cc32504a2115619282df08a911ee110856106d60d5a110c94d044224dc22b87d088e71dac0ee445583ba09341828230889b0c94128443b96b2279a068c0d10c351076127841185860e0a1e9c76b07a5102e2af8254880f347c622813f19e50fb631c81e0870b093c161838482db05b46be8d4b0ab635d21e9c6c703d90f1612d8872878707740f680411b3d0e5e1ab839685970b2c0f042b181ba19d4158843a86132d9c2dc418982fa06240c04109821203f4184826903df0d4c50481ee87630ba406f852d0e450e9620d88ca872f152c6b743818b561bea1bac0c10c850dc60308410835f0a8c314400f835e003a1afc06507850cb63f481d312250bfe2fd8b708597010c31c41ad8a5a06b2091ca0902450a1614c829705b609d20fcc3d903f109c602183b282170874085422f84221b2a115c90f140e280447e42198d8e0bac0f0420389d2167c10184fa842b00841b541f5864a168420e81f484230ea43638d8513e9082601085ba82db155c30340f58962118c1b284370202363406f801f04d20d4c0cc8290804305b4104802104e20b2a010c0210a2a03d428487ea84130824010816d0a2a11d44998aad0f150826010851501ea0824499894911460ec43c5420981ea0844010851502da25243c5821f050a060c4f28927042a245a07ac16d0412366c07a4209845e05b61158021804205b41048218854304c440140fb86521dac07d801d03e90826010816d041200844af895b05420bfc4948cf712850bfe23f82d58986137a165c0f508fe13942e4844d02d203e440142a188fe0a82138c21f050a0ca40ee4209804205b41388d9b04110ae60e38e12851f1ffc45242858b3e0c141838b3b073d09ce1478a7284e309c407a8209045f0e9c117420980421fac49b84590f1d07ae10e8ad081eb03d410480f503d509661c984ba8243096428a881c81eb09cc28b851501ea048423a895084e7048401080f508ea05b207ac2730a2a24cc28a80f50f16145409084bb0fe60e4c35e4273804224dc01082730b5e25a43c74273824212ec1c98021126e1af43fb4121824209cc104c5151145048609082730a2a0a1431a87f3074e21d4130820907f2114c471878a850b) (ReplayFast.packedGroup 6 0xe400c85fb002a14ac5d6875f07f500e6001801900fa17f40dc802b0036011401c840903e605540c241f3838e0dbc32c88e883ab00741e641b980fa17f401584c70812174a0bdc1f31025030e0618956810720a44528b17141d01f62958858803301f400c84a5075e075435180f7010606e40bd80de80fb006425283af03aa01f413380aa837319cc2d089b103710066123852b094a17342498019052a0ec42f142958b1a0ba43e6833906a62a9c03e829487630ba400c852b01be0e9614c88c7010630f200cc2470926007400c830b138a1f34351871b0bfa1812123c3a5094a1b4c1d78083048d0ebe2958bac852b14ac14a82990f3a09a444743a5800600aa1cfc003114d0e662a787668717258c288895681db03b4075889a86c7099c1b18184870f33dc4524383807603540cc811881b712cc04281a1065e0b9406d8b3e84db2f0c13641b7836e309a0eec1dd0cb635ea1c0c5671a190dfe1a48dfe865b034c01b814b06590cf610a89e082c305843e287c682c3144c0b0432d8006047a195cadb15b2178a026cd9701ba013459f42bb86b60aea194c34711ed033e0eb837d019e2622192c26900d10c661e38c8286132d3410283770c260b1412988bc860f2acc53743059d4a0b142a9430184ce0a52040c5330102007a17bc35506ae17ba175c8010a450b6e10a854e85af1fe40798938859f1e1c3c0840f0f1d0b2e45c8511117d0ab6156812a84db09b447642c7803623ba05bc0b71d5e388215ac87105690a0655a8a7b05010b0605d80b71a310af60d281a101aa233a0a1c141028630b215dc53b190617cc242817c8187082c06142b98fa60a02061c003115103060608a1f0a8609dc1f080c2825704ac34242ad855a1eda155c5db0715089e00e8019044d0a6e3988ea9052906ee0dd8646851b037c1484217842e1a9a142ca47144e27bc67b8a4884eb14a44be83af003d09ce25b84d484df1464018411388c61ca408983a9127909b647b851111e109961c9820500b5097e2ed8386849307fc06542478762007a11bc4af07e908ae0208226844b09a44cb421f85263a3c12340979b0a025a10bc085096629bc10b81a0810312cc0408754843b05cc1a942198f66114210bc0d51091084642483fe841f034c33f420783020dfc738408981120a12101c4eb041613ea0fdc32f05ca2cba0fcc4a30749078e00d81e283db164c23c40f5883203d20f5c41904dd0796001824883c3000c30140bf817e097a0eec4b50999076625183e7131906f62ff888a816b0ba40de4071816a01c2044c03b0111072e0fc898c82b70b9428640a78266056a044c0cb0112029c13a41bf92e20f1c4c241bb93ce28741e38a3e836726744e383c7136906c60fb865c807b00f4139412d945a20840eb89bc81b31aac10340cf858a1afa05ec3a704c9016e27e8abb09d62912004ca0508ae28b2003c01f046e034c2284003817a016c003832b025a000c004821f042a159c3f0859f09d214a419481bb019e1e4448581b116f620a406c882683632dec3ea40cf842a21844e189c701b225ba05ec0bd0005002602d8007025a002419581f4801306cc001864d000e0cac0968215019e06cc02d8369000606c40df8187001214ac49586f512161bdc4ab884b12c20de40e581d904b60ddc4378ae90cfa0b1c2a38301078e38b441840098bf60e0400482450ae906fe0d880cf000e0cac10a8b7b0ff106ce003832b042a253c067805b000e0cac09682150ace371c0d8c00706560ca40d4418b940e244a054c22b0152076c40d412d8606001c195821512ba29f44b040a98f3e08ac4054003800e0cac10a896300b6001c1958003042a159c0c54003842a001c19580a9043e000c0c18357042a25746ee835512c224ac1cc8cf71289016612988f2800702a410f8003074e04b2001c0a9043e000c181800706520cac15581b106b20eac02c41b18d3e0ce41aa818b851a021a02cc007065202a410f82ab00060c0c02d85ab073e364c2ce85910a62016443c40cf80b60854003832b123902a602d8007065608541ab80cf0ace02a46ee8a468153016c10a800706560d5c06783690ace152c05480870a2235ca067c05b000e0cac067818b04a608541ab8957042a21bc4b0418b842e000c181805b02460d4c05382db01ee0a440cc8088819f08544b18127042a0d5c10a895d0a22033c41d884a819f271c067886082db1ecc15d4165842a2472093c21512ad016634f80590496362c093816a825704ac0a48141183d04ae615814319ad049e3498654824b26f4166888682370f94125411184da1d5a003c111000d043650783c512f5042e4578964820710bc212842881f714ec50840cb8eee0a4a003c007021603ea054c215131629044de82cf1475023640b8a10810f08544ae40078206001c18181650f6a299410e808c800f001c24781a9000e040c24780cb042e2cc41f6805914ca016c1b482150ace11a40438e1b015207ec12640cb8352040c00380cb021a087402d836908d2086410a847d0ace178404382410e6d043602d85ab03c2077416583ed01ca16842cd8307007606d410a83d9021a062a065c0cb043e016c1b48905042a152c0f54087810e354a065c05b0196215c08181dd07da01640f0800708d206c43b284b508cd032e081800707da01640f084690362028a003c8ad024e)))) (q (q (ReplayFast.packedGroup 6 0x25c366869d0e5a06540278232812f1b44396806500c608a43a588ff0e910226741870680b71c3c383404f8726019402f806314261d0c40c83ad0e4100ee13b8014807323b446d80b1020500be090889e803f027c1b28003012e00bc1d4804f0232035400f8039007608544ae85b3074e0e4c31a85a900b6221417b8d9880b70b1c072895d00b60814044852d169213e413681811329027e04f85e10072013c01783a90c6a032c6c082e50da9027e017801f00760854132404f82b600e41d88039005e000c00f803b042a0b944ae841908c6013c07283931692144407a809e807700e40a7802f074e007c2318635007602844c680a90375028601c82e5014200ec00f802f074e18d405d80b5037502ee0808039000600bc1d480970c6a07e44238383014617641c48637051902d601783a70153057410440a39d7a0a62050c02f003e0e9c01d863500060ea404b815b0b52046415780d5074207e42d68209037500ee01783a70072000c1d4809702b6118c2d48b0f095217fc26e803b02320abc22583a08077104c01cc01f005e0e9c2318635007200ec10a82d5053900ee0ad8039035a007c04b8301005e118c31a8423099608541cb83570a96257422e84970d1a0b541ee8d67076e35c46b58c410a2202ec2008414807300bc00180a10a5a007c04b83010752118c31a8419042a028c054804f0226040407283dd00723634134810902460e0c0ea403992ba0da42b383af0072353c17d803a8153007c10a80a3005e025c18083a908c602a468980d7086632ac05a80a91b1a0c040b68cd5027a1e4206bc0970602000c10a802f075218d41b2811901aa0f5c68880b51b32171c0d940b586d20e02051c215005e000c04b83010752118c251898d0146076408c80a901c2131c06b8605135e0e02051c463131a039410a8003012e0c0431a810105ce04d40fc817706d2159c6868ce91aa605040aa82dc81430854050801f005e0e4c4ae84f912c5028600f8097005e0e9c4ab80a102ba28ac55e8a28814305742de845b02c216ea00fc003005e0ea41d38393012e056c23184190b520cfc2da846b0d2e031c2ec85db06ca03941db801f003a0b1c10681ff052e0a4c0cc82c502120e74050863f014602d445388a109f2228a05ac31309120c3a051c0a306260bec47c40a3913e22ec16581dc81430da40a1812b120620e40c585110912246a00fc02f0752118c06385db06ca16d420c85d9074e056c31a85a90e52007c06b81b1074101c628581b6805f21d405180970ca2176c063830117fe02842f0846307f218d413b83d7016a19ac2ba832113c6325468a8d650662357c6b4802f09a601c205ac4630779028e23180b5014219441558243077902861728bff0142118c1fc8097016a0d3414481ef0482010410286510bb6106406383010006152406980a3022102d632885db018e025c5ff8461016a085405483011a0a21d418080a91a1e345427b8956816b0b9432885e117fe18d423182990cd60ef204fc51b04e9025e13080e3012e10641e7809f021e272405a410f821e04ba05ac6351b86118c0e580e3042a0e9c1c9811b0b6a25744ab84f900ba0a1429680b48237118c20c811b1b86072c31a809f01c608541e7815b0b5211440ff84b501961764296835112ba2e1c142411b9b86118c31a809f01c610641e7815b0b52113c0ff81fd019617841b286450296093204fc09f08c610cc15082488213007c6c689b0812f025c071c3b7041a10641e7846301fa09ec00f40978c6a370c084815708320f3c6c6811b012e03f400f85e10262038c1bf80ca823718d420c83cf1b1a0edc1ec815b0b520074134835302fe112408d41579bc2384c70f8aa70521042631a83b707b2118c0e381c3093e055c08480a706d1056e2e786350b9a0f7400983690f36056a1d8c5fd0805092605083a9003d06c627981b1003609221d7c95d062600e214ec29d12b904463be8b4d0ee102a605481108287101c0a183ae86472b0c56285e281c3038421b8ac906450ebe610814919b50e763b881810ef903b631880ed0fda03bc3eb43878b3e29f21b5c00304e904860c08900811b0584001826d01de023407580e506d60e74090436b873a2734410408d811a276c2c7416182c21f2426787c2836f06dc66941e1985e190466e4045808a0782039c5f50a5a01ca1a7c21510950cd62e78505094e0f6a14ec9e7143a33dc51f41e9853a07a455743319ada0c06001833485bb1e4c010836b0f25072e20d8dd703950a561bb8b4d058a081444c8292850f0ff42ed834e837317dc0dc401980320f620f1c01d03c509d610a88f683d711840f5400993ee0022133c3fd0bb60d42123c205019d08de35c839318e60c5a0f9c2e506ce086c19841138832044a0eac2dd0601063e10582cd050e0c5c0c78bb6837f17d42b941b98bf2062a0aac1810ee1030e061884a803300641ef40838b0e1a0203ec0990bf626cc262865880ef1514452406d85ae22a201dc1bf132500e6466838711c1006603e80190bf6005401c84a50a5601b403b83fb00fa17ec036801903aa00ec001801504ea00ac20485f5042a006c57182f9096a0efc4ae85b30be20d540c28253042a255c33e808280ef01dc3ce406d800600e403e81b900d900ee00184a5007219b40aa803b0f39055601c852b037208da01cc4a500fa) (q (ReplayFast.packedGroup 6 0xd641c2821501a2029a07ec0fd046a299a07eca79004216942d3801b14c629c42ae8a410b56177452c81070dc1009e01385a50b56156c13a82a30b4e16a445b8361041618845208a03086a16bc5ec837481f72d8c11a8bc681eb03ec50740f18036092a075c5a70b4a0e2a074c5a70b4a0582071c29f045a0d82068c5a506ad02c653787e4814f159c5f0401b8036169c2d285ab0162034413680a7011a0c5c2d385a5042a02c417280c281a302c410a85a70b4a0b9406180d08163085400d80b10b4a152c1ab8c0c8163038c2d2821512ba006c2c2858d0b1602c411c823f0baa365c07483e502662c7c3e684c717de159c5bc850b17c103a62d2895d0b4e16ac13685cb01d2142c29f8b5104162902074cb6d04160b82058c5a50161038e2f482150036169418080b19b2e0d5c5e840a788e20174053867680ab151402a4061946e14ec51c40558a7e28f200dc01b048a01542d78bcf00ba01ec2de40558036091412082e90b4e16940618b5a8037006c2d2806105e202c43c882e90baa177c2d385d70b5217742d5824d14ce089c5438055142e0c8a058c0b1004203465b4823f179d02c61788061003608142ea824c80c30bc417980e90266069c2b585dd0bae16142c685a50b1611c458f85c501621f340fa8b1914d62f6c57a82c101a1006e11d80e308e208e4178823b0566177c2c685d70b4a16a42ee85ab14ce08c400d801d023e0c8c16d80eb15e204ec030836910ae2f02075c5df033d038e15982390462038c42a865881c7007400d85a90b56047c02a40e186b60a5206bc247062d03162d98a5a81830d9c02c895c817f227c30989008177262c10588b0816b053c0df844705d2086c6c081e4816307046d240a988d624ba050c0fd09e20aa4218833a807b00f40628e5d054d01162d481f7008a08ac12a400d801a0302007c00d001d027e00680be812f00340d74095801a121a00bc00d002d0246006839081132d34480407f8bae0e242ea4079854a0c6c0b1406582a21eca031c161044203c4004851112b901861598d810245017e415853b1051016e182877c80a315ec17c857f009f25cc53d8a5a809b0a0c6f68524808723343f2806b106900de1218037077900ee0f081410292308a01bc31b074e0472006c00d041216bc0064011823a16a4473400d8086013c01b86ad00061b3c02f800d01d6004201bc003008600ec006803700c2017c199819501ca0a1a021c0430dce1a0c006404388d600da006c00d0d6d00ee006804f00c2017c35d86cf0d3a1c2201bc03b009e1c5c00686c100c2017c0ca81930d0603940e8873d0d6611dc01b403b801a1b04027871700c2017c39a86830e7a065407287fb161e1cb201bc72d0d3a025a006c00d0e92003403c800d012e003401b86cd001a018403280630e9219f43a18a7f03be1cd43ca8222806f0034030806300760222006c04f08d60032009c0ef125d003600680150dba040436f400d802601341b8805f00ca018c642800d006e32641b68c7e806f0194026805f002601446528043006d0146009804d00ca017c0318c85163a1532026c04d07bd010e0268013008607041b8868b07ad010e02684c8801b0034021816f0d15010e006868b001a010c1a4848b167d010e112817301020036009805f00ca016c006804d008612d41da80e3013e327420786f28087016c032805f00263284026805118f9003602683db0026017c0068001009a018403281a518fa12c40288ca100861ac46e486ae80a30184032805f00c63274268872f03be1ce2021c06500be04e40a38c710886327a01bc5eb1941003602d85cf00260dc40cd806500be31f40318c85069209a42d28091001a025407f8837006e010c60c8c9b00a2178c64885c10a6a327c638814115dd016e1ed804d8026129c56e800300b6004c29985cd094e141405081710536019402f804d016202a464c807f194902a62e684a70a0a016c00980a1092a02a2058c06100c61c0474188a4815317342538505014205d42d285b501be0ac2050c4a700c2017c0318c750a9a0bb463d8c770bd6179c050807f8a7601fc38a40a18e021d64389405b8b9a129c282801300c2017c03180e10152016c63a82ed014231da02dc0e100b602a2050c09f0d1201fe1ad870280b7173425385050175004e009805b00fe17d4296808500c20194031833519fe0a2c2ba407f80b614b443480f50161016e06b80b500b61c5403080630142004c042807f0f2a042202dc08500b5038603080630df23a0c00186ce80b70194031868900b502c638680a980c2018c1a289008027019403180130bea03840588177010a02a2080c06100c60d1207ac06100c6214438583450df9038e03087190e7202e439740e1802617d406bc06500c602c4042809f10a21a2439940bb82ee02a205ac06500c602c639c88ff0e7502a604f806100c61a2438a80a1868a1c0a04fc06500c61c7a02dc8ff0e39004e0ce85a50026016c2f1401380ca017c0098e2f1539004e24d87a50b9a0214721837f07b6004a027c04f020a1d2402780798d221d0c03e8c0b0e95013e03c804f039a214439a4079809e1cf4397833f08ca1fec497404f839a013a02dc00300a1013e00186d900b61d24001804f0d82129c00a817706c601e4605874b110a065c2c687cd0155013e027809780061b62027c06100be) (ReplayFast.packedGroup 6 0x5dc0044155894e00220a9c4a3001105462508008829b107c00440c183e603020a5cb1d01e1052657984c8828f0b3429184e905710516001810a82830bec051413d8216082c087413b86aa021c575822e82730c2c10e40df8a66037c1f283a4808f075c0234135842a1382024c215009103d610a80f48177085405d40c1842a0302021c215008501b610a806c80bf085402f40c3842a030a099c215073104c610a82d6825f0854194412d842a1dca094c2150dc1049610a8346821b08540864123842a0d5a064c2150191048610a876e823f08544b7411b842a26e208bc21513ad044610a892a821f0854432410b842a2332084c2151339041e10a89ee820708544064101842a230207ec215116103ee10a88a881f3085446d40f1842a24e2075c21510e503a610a889281c7085444140d1842a2182066c215146902de10a894e816308544b840af842a214a053c2151329028e10a890a813f08544bd409d842a1c1204bc2151015025610a8804811b085441a4083842a1f92040c2150ff101fe10a881480f708545084079842a1caa03ac21505e20d5a030c2010011015602a806080df017423889d080cb017423f89d080c727640044053896605cc108404b82e6021429980a3010101264b1864f12c1011e4338988807f2e0c0044001800210aa01cc00105fd00d60008158805300045d0402780020fca012c0010369008e000882e8043000443c401d800207f2007c4a50011003600f892e80130024237833f1222000c44e800d0f0a003c0ed801d00122edc1e5400f801e24ea00ec00f127620fc00f892d14421e1200dc35b0611003e2358008801b272c004400b82d6061417c815f01060c42004c2151289001e0798315040a01740f181168003003c000801b0bae17742b8805d004e001c2d385a500122ef45f58bfd181a2f442ae807b0486290427b8b6c8013001c2d4800f00ba000400d85d70bba15c42d28357021601ec22c8bb900162fea003c0010036175c2ee856d0012003c2d385a50b52001c601805d065a0234569400980122d140008009180a006c5d98c030ab22c0402482a3001e06ac1db8be917ee101404b83e9001a2a8a004c43f000e25d2000c00f0042090c00783b9000200fc6018001042a003c1db803f0036175c2ee85750b4e16945d9800916c9000610a800f0036169c2eb85a50bba00040038bb316ca300c1db857500132fdc5f4855d09ee2902003c3b9001d000601180070002003c2ef85ab0b520af408e40018bba006c0038299004608542ef85a70bae16942d4832b00021d8439b85ca800f169410a80230f22006c2d385a90bba009c0148039000e2adc27b80090e6e152a003c00f006a114c2c285a90b560474467801d004a001a01cc00f0bbe175c2d485dd06560cb45a58141160900a600785a915960cb459e814115f1009e1db800e8003006c55b8abf04fe0002012c021001e006c15a807e8043003c01083b9001e01745e58bcf0036169c2d285a90252018a011c05d001d008600783b9137d003e475801b004e092c10a802300ca012c04f800f065e17a42d28025040a00a41648021003601d409b89c10c2e011c2d38039145a014c09681cf012a103456780f901bd00e62d2806e805316940b240258096003c19785e9026e01940108023004e00a410a809f040a00942d2801b00ea169c03c8277013a00e40538956807303942d485a70b4a16ac44f803f03ae02c401c40a78cce0adc2ae80e31701027e3618b40813b270430f86150b4a16a42d5890f11820b4c079809d053e02dc5964079840a1694029806f8cce2572029c5a70b4a0492007c0650036008403a8023004e01bc01280530c2e011c2d280790aba156c5a58b89028a0a7c3c8800f172501e62d385a5011a2fea037c0650042008c01385a90b5600a40378b41159e2fec54380d315fa04fc074406f8bbe175c2d485dd0b5615745a5832b17122a1c069849d160901962d28057842a258a025c01b004e093a010c021077a29c40138a5d0096008c14f805700ca10fc53a4065813e295202bc02314e2157453c4021805208141c98a710046169c2d28a790aba00845248abb148100a601380f08047006c5d78a6300ea00a430e83c90046019402b8187174a01bc2d2801b0b4e05845dc406f8036054c0a68bb315da18b4599405780ca006c5d78a63004e2dcc03a80230b5216ac08e801b175e01d45d28153029a2ecc5768b33176206ac1bb805680cb006c55f8baf14c601d4032801b175e298c03a80290c2e389c01f801b174a2ecc0a8806e80cb006c55f85a50b5216ac16d801b157e00a430b8e2700ca01be57680cd1665019600d8ba5157e2464032803f1765008e01486190c4a006c0118abf028a2cca011c1370036169c2d485ab023a061c03c8a95004618bc0378bab07c209c203cc1370b5216ac00d825701a62ccc09f8aec8053006c2d385a90b5600a45d585e5015e014c4e08b57152a009409b8abf174a01e408e808504e1009e00d8027175e03ec05382791b022e5a053c01b004e2fec06882350bba041c0804027814e009c6c085a501fa0084075895c81fb006c5dc8b6904f22e7a013cd810036177405382930202009c07e41018b4e169407fc0210b95009e00d8bb916d2009c2a58c0c81a3029c00d8250814f08d40f8801b0b1a175c2d288b50586))) (q (q (ReplayFast.packedGroup 6 0xd400685cf01f600440368043004a02dc25b8d0a808730046c3811080770044006813b17e603ec19c82f900da0c4a01ac003006a00440784035801a03ec04080f301560c4a00fc01f002a00d42f08043007601140028035045e14bc0388145082e361c0af805480e3001401a852906d501561e38319104623fa022c03b0022000c07c403b802203c400f8035002a00ec0d4846d0b91010e0a681590083055c004403b81de08bc18982f914fa021a00fc06b003e00ec03e812700220d3c0408b5d01e100ee00f806b002200ec04080f1016e010424c811080830d3c4fd81d3004500ee008806b061a01b404080b702ca011c1a7401f803e015a01bc32f0079007e01b801f045d00de03580110261007e028831300d5007625a8166803303fc07d40118022007c2318019006e000c1d384c113e621fc045852901ca176c04984e909e20814020817b010e00ec0f5826b0132007201dc0d301b100de0088087002200dc25a803a806f0064008800301f6124405b803702a612dc01dc60d045d00de008801f024e19441c9863d069d0076117808d01fa01dc57f4019803e004400c846108ea007200cc03b08c6007c31a8011000600646cd89f30b3202f404785e102a6024c102822f07b20114085804301420f1c01b8c90808b2f7c01d40198006004400f8127010e00ec0728635003203a4043812709be04cc29f81c48077004400f8463098225ac00ec1270726000c04384eb09fa13e4094401184ce16d44908b1d003e18d400181ed0b6a119419f8419018e11ac2e885db008a19441db801102262b9c00e824b014a122c6cb8e1b132e11441ec814902be01c403d8143007604ac1f1805510721444105828e80f71dc43be88571ce101c63db812b0ee21df40be875c8023119419f80030b6a031c2ed865103920edc20c843703da007c2e880450c6a2c7407280110232191404782c70b3e035403d80a50472122c6cb89af073a050c01d812b037220e42b281d300e101ee1258d8105860d6409f404b8096021a03cc09501e6027a034c15500f201ec0348aab045d01a603d84b100f2178401a8155013e243c1ad806880f712cc001810b0bc200d40588109169a0bec2f083411d4a038413c810e80d317c42bc806880f3000c2568155096e178401a890102360d6c44f80bf06ee0a545a6827901c501a66c7822e806b173c0068015006a05940028021045e00a402b853b028e094c09c8168809708bc0918114804702cc0d44005804e00140018127005218d4078802301f500c61668280800b049c006809b08a600c400285d90cf500c6018814500520034093809b006212b41058453062e1cfc0728427120e045a018c031045d01260018100806333dc0434029801a0d3a011c023001a01a2011c20b02220e6c39f4021801a008a002c157001a00142ce859f0b220082002c027000a05640ae400582aa003400280090afa08f40148d8d06a500a61ec8dbb154e3662002c155001a16841a9850115c60f641928dbb024e06840028262804f003400a4019819a038c26d889e801b08bc00c800d0826009c541815702de057c2e7802906de122c30482bf167e05b4018801f04ee0cdc088853b078e02e433c8d451a7634c425f84bd121e01e416886f0806300342e7802900ad009e00f802702d6094c05a81270b9e0034014801902ae0124117815f1b0e13b4293886f077e00c40834049845e105c462807a804f00640ab8027082e03c2013c30301f600641a582f902ae057c11783111b0e081433a81108033003425680b5024e08f46c68353045e094c2418086801b02d4093822f09da00340aa815702760ce42d08163077e2b1a006c019001a02d4093822f0276009c1e38110804f13b456340198d16003605b800d0092009c300800d00920b94025400d82be0064006833d096e007c6e48116801b08bc1e3884f1bb2003205ac08710ea02d4091822f09de084c59d86e3027105760ab815502cd006600c8030825b055c345410d825a0574086825b01de24040bbc457183904ce0878ba7021503a60748ba704e902660a08314807b00f404c41058006041407d8065029e03fe189804d0157015c2bf82f90af6013c117403d8006041407d803d096a01942ff889106aa0e22026c141062500f6172810501fe02ac0268133007a0d3a099c10500d7000c07d404d8bfe060c1d18d9d0b12195a01ec10502220b9405580ff007a04140018475009a173c01a813300d60202026c2e5015603fc01e810505e2000c23a82c500ca08bc2a58123030205dc0538035009a0c5c13e81328157041400181a901fe11d404382f1058a0194297822f024613bc05580fb0302027c05380b10cc618ac2b1415d81d6023429e80ae8157041404382e50b66000c07f84750a5e0b7c177817902fe042c1178a5b06aa0bd467b815d015505fe043822f00ca03c41c3823682f30414178805682ef165c5da8bd281ff041417282f1058a000c093808700ca05dc07f8ba704d905de0bb812704060f040744177878209d2032c00308262f14072810500ca0b6a0bac159037905ce5a6809e820f14ec083401184ce0d442e88010827f0ab41ce403b8076078467a813f188d05c624084c882db12041ee4009863e00220b3c31d0011058e16c800882c3059c004415d82f200220adc4c700110566261800882af) (ReplayFast.packedGroup 6 0xc44f8041008a32ea020c01108ae011c02040358022227c09b811d195a00be0ed81d30069009e0018027002e006444f802f03b62edc416402f802e00a2013c39f002f00640088017007605dc0138017802e00bc00881db026e24dc22b8577135612d4004402f802e00644a64017803200f400b804d08a6010c1868313005e15fc17c857b009e252a026c0110032005c60e892e802f076c27f800b8022076c1868137009a115c47e800b002e103c48f8bb7042e20f2026c01103b6068c5db8a2111fa20f4005891f135604b2010c0250bb60534004815702b6058c010830b01be0f62004c14d008a00942ed80088097055c0aa81a0801300f410c800880470044011403199e200c2020c379007500be020802e8093176c107838e808f076c22b803a8027004c42b4005963a0012022c46f0009010e6df8004808317dc002403d8b6a001201dc013121d00de00988b2806b004c3ec403380260da2016c013117d00ae009877e8053004c44b40278026244a012c0c70009005e00b800b80161fb200bcda1002e1362011c00b0e9d008600989ae803f004c2a08896803b1f6c005c00b1262004c0028003121e2c744e5846b125e03b449b8a9f107a086c29880ce8037272c002401988d60012005c0050152000c00c8013121e075c49b889b031e06241bc883d06fa23f41aa82c50016094c46289348033000c00c8013000a243c44d883d139603b4023401980e6001200bc14d096a12dc0aa804080270734002400f8026227a006c75b04161e22003c15706710016008806b001e001c0068017015e001400d809f045e0b940608127003a23141028253052203dc03380b10046192200bc01f003608bc02886d70031001e13b801f001a028a002c00f020a0d3c006803b061a00140078065001a00dc01e801f002e05044c383150726001c05d4005800a003400f8094802f05440ba400d81e200145218080800b006c0078005082600340108901013e009453f821b0046005c13984d5096a0184111401788ae005a012c005001a008400784130036049c0128023015a021a012c005001a008404f800f05ca037410280db13aa06a2010c005060e0b8c002800f0826003401082e5030e0094197805d0d42087a012c22f024e006c2aa800f06e606a429e8b4d125e03d401681168043003c00d80c1045d00160078413004e0c3400d8555045e00140d4810d009500160028021040a08bc0c1801b0aaa009c007832f00ba094416282ef00ea158c064802305f61eb4574815f06aa097c5a740239202103c0584021804e0076007801d0045001600280c30042008e0d489d502e50086002800f003b050459a806e8037003c02b814f003a006c013806b004203ac04f8b4d04160fac093402180d6009402b800f01de008a00dc003001e006c0108025800603ec02b800f029e007c0264021865e0b6a00ec01b006e003a00dc0570e8a003a00bc1fb0351003e00d800f06d6005c010801b001e04940c08035014d005e00d8021001e0dac0928181003e029a007c165003600840128029008601ac117800f0a7603cc18b801d06b60d7404e8b170d7a039c4cd82eb0afe00cc290838d06be005c3258669151615ec34e87410bd900762f7857b162d003e117809500be040c1ad817d0576320c2f9815f001e0efc00e4029803600a2012c01b004a00a6014809f0006243c010807f031203e2012c22f004214ec0128043013a025400180fd162e01e434c86bd01ce160417e802b05d600cc1ca80910ac619940f44043803600a2015c42d062615fc3154029806a007a012c021004a025c5218048804b08bc29d835b14b6320c18c85f30af60efc25a834302be018a010c021001a007a010c1f5014601ac03482068037000c07d801b169a006c19b81f5004a0594309837704f20d3a00dc01b00d20084051401b804a007c00d802b013d00960128029014500ae35e809480530594012852d03ea0a5200dc0030036040401480d1004a047c015801b005203444878a4f00aa0422014c01b000604041c9802900d2008408f8045169900a6001801b020209dc48780971486007c08f401b829601ac00d8069004200a42968a4f008601561c9839b09ea049a021c0e1016100a600d804300d2008402a802900b201f40444059824e022412c87bd035100a60148b4d015d015600d8043072608141f781270736082c08786db01c5010e1a784cb004e0e4c0218045840a082c1f7812680870504188401b8036010c02a83930006011407d8a21109a06a202ac04300fa049c1cd801b000609640d482db00aa01f40938c1d062e114c347813c80ab17ec08580830e36074455240458006227c09a8181003e2402021c01b000601fc07c81890077007c04f401b804a000c07d852d0076006c03c80d70129006e001801b01f500ee012800301f614b4070864d120100862e78021000a17641ea4039838e05c2016c40f10de07142b1825d09ee00b41f8402b8242060200cc00300560034012814f002204bc00c402b845e00941b9800d04ee021c01581270a62060c34383ab00b2032a015c0870a76137c0628327161a14e42b0829f031a19bc71f81e6804b000c012814d006a009401c8011016e00340408165045e03ec0eb803b096a00ac0b0815f032203c201dc60d010d00e60a88038804b000c01d815f045e)) (q (ReplayFast.packedGroup 4 0x2400080030eb61e1c55a8a9f002600543a64003800e002400080030f1a14c43b880e10efa269c1c3878a801300040154007800200ac004800b000e0004001877100b60024003800b0966000c04281a1002214cc04284b300a60692004c0090002000c3b8800f0efa1d6c0068030801f1dc40068b4c8017006400080090f120b3c056878a801300043c740078002000c00380110ee204743c4802301e61af400c869909ee00ac3c381d71961001e3a68001800600440048007000203bc01d80191b8e003a004c011000e0004077803b06b624dc00c801101de00ec005800e800f0064008889f026e00a444d81db08ae135c44f84b5096e0022000c0190022005c001889f0002007422b8027000e00bc09b811d0049001e001889f003a115c00f8355114a04dc0038034803b004444d40078022227c09b81db005a007401f804b000e0c2c12b401d802200ec44f8d2504de00da000c0170006227c00081db0051000600e80010c1204dc01980170006227c4528027007a008401c853b06f500860108032807b004409b889f11b2115c01ac9ab004100760088137002e000c44f811d003a115c0178025808a32ba000c0450006010400b8035004e00440018137004a174400087b300910006008803d000604dc09588cf00020edc43a4041802e) (ReplayFast.packedGroup 0 0xa006c00c80010f1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25720 : (runProg 6 (evenMask 217) (s25720,get4 s25720 0) p25720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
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
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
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
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h54 h58 h61 h63 h64 h69 h80 h84 h91 h94 h99 h100 h104 h107 h116 h117 h127
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u97 := (R u107 (R u100 (R u99 Z1793 99) 100) 107)
  have u103 := (R u107 (R u100 (R u99 Z1796 99) 100) 107)
  have u115 := (R u107 (R u100 (R u99 Z1799 99) 100) 107)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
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
  have good : Claims4 f s25720 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4975 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z5774 u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1981 7),Z6690,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z3315 u127 127)⟩,⟨⟨Z291,Z5295,Z291,Z291⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6034,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2295,Z6955,Z2295,Z2295⟩,Z3661⟩,⟨⟨Z473,(R (R Z5424 u27 27) u91 91),Z473,Z473⟩,⟨(R u57 Z1254 57),Z6218,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2607 u116 116),(R Z7353 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z4407 u117 117)⟩,⟨⟨(R Z649 u69 69),(R Z5562 u117 117),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1650,(R Z6430 u104 104),Z1650,Z1650⟩,(R u57 Z2947 57),(R (R Z4802 u27 27) u91 91)⟩⟩,⟨⟨⟨Z35,Z5045,Z35,Z35⟩,⟨(R u84 Z906 84),(R Z5829 u115 115),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u121 Z2128 121),(R Z6762 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3359⟩,⟨⟨(R u7 Z316 7),(R (R Z5321 u27 27) u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R Z6084 u104 104),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u126 Z2377 126),Z7024,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3823⟩,⟨⟨Z491,(R (R Z5456 u27 27) u91 91),Z491,Z491⟩,⟨(R Z1339 u94 94),Z6280,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7485 u80 80),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4547⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5611,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u100 Z1749 100),(R Z6488 u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u121 Z2963 121),Z4852⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5215 u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1008 84),Z5860,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u107 Z2221 107),(R Z6847 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3428⟩,⟨⟨(R u7 Z344 7),Z5350,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),Z6128,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2423 u43 43),Z7175,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z4115⟩,⟨⟨Z553,(R (R (R Z5484 u27 27) u91 91) u117 117),Z553,Z553⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z6330 u80 80) u104 104),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2831,(R Z7688 u28 28),Z2831,Z2831⟩,Z4683⟩,⟨⟨(R u71 Z746 71),(R Z5644 u115 115),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1874,(R Z6534 u28 28),Z1874,Z1874⟩,Z3116,Z4887⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5245,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,Z5984,Z1046,Z1046⟩,⟨(R u107 Z2269 107),Z6897,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3517⟩,⟨⟨(R u65 Z431 65),Z5395,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1215 84),Z6172,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2503 u80 80),Z7204,(R Z2503 u80 80),(R Z2503 u80 80)⟩,(R (R Z4325 u27 27) u91 91)⟩,⟨⟨Z606,(R (R (R Z5504 u27 27) u91 91) u117 117),Z606,Z606⟩,⟨(R Z1574 u27 27),Z6380,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z7754 u28 28) u104 104),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,Z4774⟩,⟨⟨Z782,Z5736,Z782,Z782⟩,⟨Z1924,Z6598,Z1924,Z1924⟩,(R u126 Z3207 126),(R Z4948 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4985,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z881,(R Z5780 u115 115),Z881,Z881⟩,⟨(R u7 Z1993 7),(R Z6704 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3320⟩,⟨⟨(R Z295 u69 69),(R (R Z5303 u115 115) u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1103,(R Z6042 u80 80),Z1103,Z1103⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6986,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3670⟩,⟨⟨Z479,(R (R Z5428 u27 27) u91 91),Z479,Z479⟩,⟨(R u121 Z1279 121),Z6232,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2612 u116 116),(R Z7419 u80 80),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4431⟩,⟨⟨Z653,(R Z5573 u117 117),Z653,Z653⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z6442 u116 116),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R u121 Z2951 121),(R (R Z4807 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5052 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5838 u115 115),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z6783 u28 28) u80 80),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3376⟩,⟨⟨(R u71 Z330 71),(R (R Z5325 u27 27) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R Z6094 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2386 126),(R Z7036 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3866⟩,⟨⟨(R Z515 u43 43),(R (R Z5461 u27 27) u91 91),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1434 84),Z6292,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2809 126),Z7518,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4577⟩,⟨⟨(R u7 Z707 7),Z5615,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1753 100),Z6500,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u126 (R u121 Z2997 121) 126),Z4862⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5219 u27 27) u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5869 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u107 (R u99 Z2226 99) 107),Z6884,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,Z3445⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5367,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1191,Z6136,Z1191,Z1191⟩,⟨(R (R Z2451 u103 103) u127 127),Z7180,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,(R Z4239 u117 117)⟩,⟨⟨Z564,(R (R (R Z5489 u27 27) u91 91) u115 115),Z564,Z564⟩,⟨Z1487,(R Z6340 u80 80),Z1487,Z1487⟩,⟨Z2848,(R (R Z7725 u104 104) u116 116),Z2848,Z2848⟩,(R Z4715 u117 117)⟩,⟨⟨(R Z754 u80 80),Z5650,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1883,(R (R Z6552 u28 28) u104 104),Z1883,Z1883⟩,(R Z3121 u116 116),(R Z4895 u115 115)⟩⟩,⟨⟨⟨Z259,Z5270,Z259,Z259⟩,⟨Z1054,(R Z5992 u28 28),Z1054,Z1054⟩,⟨(R u107 (R u100 Z2273 100) 107),Z6903,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3524⟩,⟨⟨Z450,Z5400,Z450,Z450⟩,⟨(R u84 Z1221 84),Z6184,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2507,(R Z7248 u28 28),Z2507,Z2507⟩,(R (R Z4345 u27 27) u91 91)⟩,⟨⟨Z621,Z5514,Z621,Z621⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z6394 u116 116),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2913,(R (R (R Z7761 u28 28) u104 104) u116 116),Z2913,Z2913⟩,(R Z4779 u115 115)⟩,⟨⟨(R u1 Z817 1),(R Z5744 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1937,Z6614,Z1937,Z1937⟩,(R u63 Z3230 63),(R (R Z4953 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5016 u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z894 84),Z5786,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z2052 u36 36),Z6713,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3324⟩,⟨⟨(R u7 Z302 7),(R Z5308 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1123 u94 94),Z6052,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2334,(R Z6995 u28 28),Z2334,Z2334⟩,Z3696⟩,⟨⟨Z483,(R (R Z5435 u27 27) u91 91),Z483,Z483⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6244,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2667,(R (R Z7447 u28 28) u80 80),Z2667,Z2667⟩,(R Z4453 u117 117)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5581 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1678 1),(R Z6456 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u121 Z2955 121),(R (R Z4811 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5200,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z969 u67 67) u91 91) u115 115),(R Z5845 u115 115),(R (R (R Z969 u67 67) u91 91) u115 115),(R (R (R Z969 u67 67) u91 91) u115 115)⟩,⟨Z2171,Z6794,Z2171,Z2171⟩,Z3385⟩,⟨⟨(R u7 Z336 7),Z5338,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),Z6108,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u126 Z2393 126),(R (R Z7080 u80 80) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z4019⟩,⟨⟨(R u107 Z523 107),(R (R Z5467 u27 27) u91 91),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u84 Z1438 84),(R Z6304 u80 80),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2816 126),Z7622,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4633 u117 117)⟩,⟨⟨(R u7 Z716 7),(R Z5628 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,(R Z6516 u104 104),Z1758,Z1758⟩,(R u57 Z3020 57),Z4866⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5231 u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5964,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u107 Z2238 107),Z6888,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3471⟩,⟨⟨(R u1 Z398 1),Z5375,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1202,(R Z6152 u104 104),Z1202,Z1202⟩,⟨Z2463,(R Z7188 u80 80),Z2463,Z2463⟩,Z4287⟩,⟨⟨Z582,(R (R (R Z5494 u27 27) u91 91) u115 115),Z582,Z582⟩,⟨(R Z1497 u94 94),Z6350,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2876 u103 103) u115 115) u127 127),(R (R Z7736 u28 28) u104 104),(R (R (R Z2876 u103 103) u115 115) u127 127),(R (R (R Z2876 u103 103) u115 115) u127 127)⟩,Z4745⟩,⟨⟨Z770,(R Z5712 u115 115),Z770,Z770⟩,⟨Z1894,(R Z6566 u28 28),Z1894,Z1894⟩,(R u126 Z3195 126),Z4901⟩⟩,⟨⟨⟨Z270,Z5274,Z270,Z270⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z6010 u104 104),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u107 (R u100 Z2277 100) 107),Z6911,(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,Z3548⟩,⟨⟨Z457,(R Z5410 u115 115),Z457,Z457⟩,⟨(R u84 Z1226 84),(R Z6194 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2542 121),(R Z7267 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4357 u27 27) u91 91)⟩,⟨⟨Z629,Z5540,Z629,Z629⟩,⟨(R (R Z1605 u91 91) u127 127),Z6404,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2928 u104 104),(R (R Z7768 u28 28) u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩,(R (R Z4784 u27 27) u91 91)⟩,⟨⟨(R u65 Z840 65),Z5761,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6666 u116 116),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R Z4960 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5038 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z902 84),(R Z5824 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6725,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3352⟩,⟨⟨(R u7 Z310 7),(R (R Z5316 u27 27) u91 91),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1128 u94 94),Z6066,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2344,Z7003,Z2344,Z2344⟩,Z3756⟩,⟨⟨Z487,(R (R (R Z5439 u27 27) u91 91) u117 117),Z487,Z487⟩,⟨Z1322,Z6258,Z1322,Z1322⟩,⟨(R (R Z2689 u20 20) u36 36),(R (R Z7456 u80 80) u104 104),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z4527⟩,⟨⟨Z683,Z5602,Z683,Z683⟩,⟨Z1720,(R Z6476 u104 104),Z1720,Z1720⟩,(R u121 Z2959 121),(R Z4833 u115 115)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5209 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1001 84),(R Z5854 u115 115),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2186,Z6823,Z2186,Z2186⟩,Z3413⟩,⟨⟨(R u7 Z340 7),Z5346,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),Z6116,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u63 Z2409 63),(R Z7134 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z4067⟩,⟨⟨Z547,(R (R Z5471 u27 27) u91 91),Z547,Z547⟩,⟨Z1458,(R Z6314 u80 80),Z1458,Z1458⟩,⟨Z2826,Z7675,Z2826,Z2826⟩,(R Z4659 u117 117)⟩,⟨⟨(R u7 Z723 7),Z5636,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 (R u99 Z1853 99) 100),(R Z6526 u116 116),(R u100 (R u99 Z1853 99) 100),(R u100 (R u99 Z1853 99) 100)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),Z4883⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z5239,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1030,Z5974,Z1030,Z1030⟩,⟨Z2258,Z6892,Z2258,Z2258⟩,Z3501⟩,⟨⟨(R u65 Z422 65),Z5379,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1207 u20 20),(R Z6162 u116 116),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7199 u80 80),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z4307⟩,⟨⟨(R Z595 u80 80),(R (R (R (R Z5499 u27 27) u91 91) u115 115) u117 117),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1556,Z6360,Z1556,Z1556⟩,⟨Z2885,(R Z7740 u28 28),Z2885,Z2885⟩,Z4768⟩,⟨⟨Z775,Z5726,Z775,Z775⟩,⟨(R (R (R (R Z1920 u69 69) u97 97) u103 103) u117 117),(R Z6584 u104 104),(R (R (R (R Z1920 u69 69) u97 97) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u97 97) u103 103) u117 117)⟩,(R u126 Z3201 126),Z4939⟩⟩,⟨⟨⟨Z287,(R Z5287 u115 115),Z287,Z287⟩,⟨Z1077,(R Z6022 u116 116),Z1077,Z1077⟩,⟨(R u100 Z2282 100),Z6926,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3610⟩,⟨⟨Z467,(R (R Z5418 u27 27) u91 91),Z467,Z467⟩,⟨Z1235,Z6202,Z1235,Z1235⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7298 u80 80),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4371⟩,⟨⟨Z641,Z5548,Z641,Z641⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6414,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2940 57),(R (R Z7846 u104 104) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4794 u115 115)⟩,⟨⟨(R u65 Z849 65),(R Z5769 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1973 u104 104),(R Z6680 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u126 Z3303 126),(R (R Z4964 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4976,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,Z5776,Z859,Z859⟩,⟨(R u7 Z1986 7),(R Z6694 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3317⟩,⟨⟨Z292,Z5296,Z292,Z292⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6036,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2306,Z6965,Z2306,Z2306⟩,Z3663⟩,⟨⟨Z476,(R (R Z5425 u27 27) u91 91),Z476,Z476⟩,⟨(R u121 Z1268 121),Z6224,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2608 u116 116),Z7362,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4411⟩,⟨⟨(R Z650 u69 69),Z5563,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z6432 u104 104),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z4803 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5047 u115 115) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,(R Z5832 u117 117),Z909,Z909⟩,⟨Z2136,Z6763,Z2136,Z2136⟩,Z3372⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5322 u27 27) u91 91) u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),Z6086,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2380 126),(R Z7025 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3824⟩,⟨⟨Z492,(R (R Z5457 u27 27) u91 91),Z492,Z492⟩,⟨(R Z1340 u94 94),Z6284,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7486 u80 80) u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4565⟩,⟨⟨(R Z703 u94 94),(R Z5612 u115 115),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1750 100),Z6492,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u121 Z2964 121),Z4853⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5216 u27 27) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1010 84),(R (R Z5863 u115 115) u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u107 Z2222 107),Z6852,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3430⟩,⟨⟨(R u71 Z361 71),Z5363,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),(R Z6130 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2428 107),Z7176,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z4203⟩,⟨⟨Z555,(R (R Z5485 u27 27) u91 91),Z555,Z555⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z6332 u80 80) u104 104),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2833 63),(R Z7693 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4687⟩,⟨⟨(R u71 Z748 71),(R Z5645 u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1876,(R Z6536 u28 28),Z1876,Z1876⟩,(R Z3118 u116 116),(R Z4889 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5261,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1047,Z5986,Z1047,Z1047⟩,⟨(R u107 (R u100 Z2270 100) 107),Z6898,(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,Z3519⟩,⟨⟨Z436,Z5397,Z436,Z436⟩,⟨Z1217,(R Z6174 u80 80),Z1217,Z1217⟩,⟨(R (R Z2504 u80 80) u104 104),Z7211,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,(R (R Z4327 u27 27) u91 91)⟩,⟨⟨Z609,(R (R Z5506 u27 27) u91 91),Z609,Z609⟩,⟨Z1581,(R Z6382 u104 104),Z1581,Z1581⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7755 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,Z4776⟩,⟨⟨Z783,(R Z5738 u115 115),Z783,Z783⟩,⟨Z1925,Z6600,Z1925,Z1925⟩,(R u126 (R Z3210 u94 94) 126),Z4949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4989,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z882,(R Z5781 u115 115),Z882,Z882⟩,⟨(R u7 Z1997 7),Z6708,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3321⟩,⟨⟨(R Z296 u69 69),(R Z5304 u115 115),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1105,(R Z6044 u80 80),Z1105,Z1105⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6988,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3689⟩,⟨⟨Z480,(R (R Z5429 u27 27) u91 91),Z480,Z480⟩,⟨(R u121 Z1280 121),(R Z6234 u80 80),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2620,(R Z7428 u80 80),Z2620,Z2620⟩,Z4439⟩,⟨⟨Z654,Z5575,Z654,Z654⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z6444 u116 116),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,(R u121 Z2952 121),(R (R (R Z4808 u27 27) u91 91) u115 115)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5054,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),Z5840,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6784 u80 80),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3380⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z5333,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u7 Z1146 7),Z6100,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2388 126),(R (R Z7072 u28 28) u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3868⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R (R Z5462 u27 27) u91 91),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u84 Z1435 84),(R Z6296 u80 80),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2812 126),(R Z7522 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4581⟩,⟨⟨(R u7 Z710 7),Z5625,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1754 100),Z6502,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4863 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5220 u27 27) u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5956,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6885,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,Z3446⟩,⟨⟨Z387,Z5370,Z387,Z387⟩,⟨Z1196,Z6138,Z1196,Z1196⟩,⟨Z2454,Z7182,Z2454,Z2454⟩,Z4243⟩,⟨⟨Z574,(R (R (R Z5490 u27 27) u91 91) u117 117),Z574,Z574⟩,⟨Z1490,(R (R Z6342 u80 80) u116 116),Z1490,Z1490⟩,⟨(R (R (R (R Z2872 u103 103) u115 115) u117 117) u127 127),(R Z7728 u116 116),(R (R (R (R Z2872 u103 103) u115 115) u117 117) u127 127),(R (R (R (R Z2872 u103 103) u115 115) u117 117) u127 127)⟩,Z4723⟩,⟨⟨Z764,Z5709,Z764,Z764⟩,⟨Z1885,(R Z6554 u28 28),Z1885,Z1885⟩,(R Z3123 u116 116),(R Z4896 u115 115)⟩⟩,⟨⟨⟨Z267,Z5271,Z267,Z267⟩,⟨Z1060,Z5994,Z1060,Z1060⟩,⟨(R u107 Z2274 107),Z6905,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3545⟩,⟨⟨Z452,Z5401,Z452,Z452⟩,⟨Z1223,Z6188,Z1223,Z1223⟩,⟨(R u57 Z2509 57),(R Z7253 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4347 u27 27) u91 91)⟩,⟨⟨Z623,(R Z5517 u117 117),Z623,Z623⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z6396 u116 116),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R Z2925 u104 104) u116 116),(R (R Z7762 u28 28) u104 104),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩,(R Z4780 u117 117)⟩,⟨⟨(R u1 Z823 1),(R Z5745 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6626,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u63 Z3231 63),(R (R Z4955 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5017 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R Z5819 u117 117),Z897,Z897⟩,⟨(R Z2053 u36 36),Z6717,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3325⟩,⟨⟨(R u7 Z306 7),Z5310,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1124 u94 94),Z6056,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2336,(R (R Z6996 u28 28) u104 104),Z2336,Z2336⟩,Z3727⟩,⟨⟨Z484,(R (R Z5436 u27 27) u91 91),Z484,Z484⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6248,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2668,(R (R Z7449 u28 28) u80 80),Z2668,Z2668⟩,(R Z4455 u117 117)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5582 u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1712,Z6460,Z1712,Z1712⟩,(R u121 Z2956 121),Z4824⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5202,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z997 84),(R Z5848 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2180,Z6795,Z2180,Z2180⟩,Z3386⟩,⟨⟨(R u7 Z337 7),Z5341,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R Z6110 u80 80),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2394 126),Z7112,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z4043⟩,⟨⟨(R u107 Z526 107),(R (R (R Z5468 u27 27) u91 91) u115 115),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u84 Z1440 84),(R Z6306 u80 80),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2818 126),Z7639,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4639⟩,⟨⟨(R u7 Z719 7),Z5629,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1763 u97 97),Z6518,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u63 (R u57 Z3029 57) 63),Z4876⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5233,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1023,Z5968,Z1023,Z1023⟩,⟨Z2242,Z6889,Z2242,Z2242⟩,Z3472⟩,⟨⟨(R u65 Z415 65),Z5376,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1203 u20 20),Z6154,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2472,(R Z7189 u80 80),Z2472,Z2472⟩,Z4291⟩,⟨⟨Z588,(R (R (R Z5495 u27 27) u91 91) u117 117),Z588,Z588⟩,⟨(R Z1498 u94 94),Z6352,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R (R Z2877 u103 103) u115 115) u117 117) u127 127),(R Z7737 u28 28),(R (R (R (R Z2877 u103 103) u115 115) u117 117) u127 127),(R (R (R (R Z2877 u103 103) u115 115) u117 117) u127 127)⟩,(R Z4746 u115 115)⟩,⟨⟨Z771,(R Z5713 u117 117),Z771,Z771⟩,⟨Z1895,(R Z6568 u28 28),Z1895,Z1895⟩,(R u126 Z3197 126),(R Z4933 u117 117)⟩⟩,⟨⟨⟨Z272,Z5275,Z272,Z272⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z6012 u104 104),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u107 Z2278 107),(R Z6912 u104 104),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3550⟩,⟨⟨Z459,(R Z5412 u117 117),Z459,Z459⟩,⟨(R u84 Z1227 84),(R Z6196 u28 28),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2556 u97 97) u115 115) u117 117),(R Z7288 u116 116),(R (R (R Z2556 u97 97) u115 115) u117 117),(R (R (R Z2556 u97 97) u115 115) u117 117)⟩,(R (R Z4359 u27 27) u91 91)⟩,⟨⟨Z631,Z5544,Z631,Z631⟩,⟨Z1606,Z6406,Z1606,Z1606⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7796 u116 116),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩,Z4788⟩,⟨⟨(R u65 Z843 65),Z5765,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1957,(R Z6668 u116 116),Z1957,Z1957⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R Z4961 u27 27) u91 91) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5040,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z903 84),Z5825,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u121 Z2115 121),Z6750,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3353⟩,⟨⟨(R u7 Z313 7),(R (R Z5317 u27 27) u91 91),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1129,Z6068,Z1129,Z1129⟩,⟨Z2345,Z7010,Z2345,Z2345⟩,Z3757⟩,⟨⟨Z488,(R (R Z5440 u27 27) u91 91),Z488,Z488⟩,⟨Z1328,Z6260,Z1328,Z1328⟩,⟨Z2731,(R Z7457 u80 80),Z2731,Z2731⟩,Z4531⟩,⟨⟨Z685,(R Z5604 u117 117),Z685,Z685⟩,⟨Z1729,Z6480,Z1729,Z1729⟩,(R u121 Z2960 121),(R Z4834 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5211 u27 27) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1002 84),(R Z5855 u115 115),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2187,(R Z6839 u28 28),Z2187,Z2187⟩,Z3422⟩,⟨⟨(R u7 Z341 7),(R Z5347 u115 115),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),Z6120,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u63 Z2411 63),Z7141,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z4071⟩,⟨⟨Z548,(R (R Z5481 u27 27) u91 91),Z548,Z548⟩,⟨Z1459,(R Z6316 u80 80),Z1459,Z1459⟩,⟨(R u63 Z2827 63),Z7677,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4663⟩,⟨⟨(R u7 Z725 7),(R Z5639 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1859 100),(R Z6528 u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z4884 u115 115)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z5241,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1032,Z5976,Z1032,Z1032⟩,⟨Z2261,Z6893,Z2261,Z2261⟩,Z3503⟩,⟨⟨(R u65 Z424 65),Z5380,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1209 84),(R Z6164 u116 116),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R Z7200 u80 80) u116 116),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,(R (R Z4313 u27 27) u91 91)⟩,⟨⟨(R Z597 u80 80),(R (R (R Z5500 u27 27) u91 91) u115 115),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R u63 Z1557 63),(R Z6362 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2888,(R Z7742 u28 28),Z2888,Z2888⟩,(R (R Z4769 u27 27) u91 91)⟩,⟨⟨Z777,(R Z5727 u115 115),Z777,Z777⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6586,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,(R u126 Z3202 126),Z4942⟩⟩,⟨⟨⟨Z288,(R Z5288 u117 117),Z288,Z288⟩,⟨Z1079,(R Z6024 u116 116),Z1079,Z1079⟩,⟨(R u100 Z2283 100),Z6931,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3611⟩,⟨⟨Z469,(R (R Z5420 u27 27) u91 91),Z469,Z469⟩,⟨(R u57 Z1242 57),Z6212,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7304 u80 80),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4383⟩,⟨⟨Z644,Z5549,Z644,Z644⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6416,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2941 57),(R Z7849 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4797⟩,⟨⟨(R u65 Z851 65),(R Z5770 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1974 u104 104),(R (R Z6682 u104 104) u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u126 Z3304 126),Z4971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4977,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,Z5777,Z864,Z864⟩,⟨(R u7 Z1987 7),Z6698,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3318⟩,⟨⟨Z293,(R Z5299 u117 117),Z293,Z293⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6038,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2310,Z6976,Z2310,Z2310⟩,Z3666⟩,⟨⟨Z477,(R (R (R Z5426 u27 27) u91 91) u115 115),Z477,Z477⟩,⟨(R u121 Z1270 121),(R Z6226 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2610 u116 116),(R (R Z7401 u28 28) u80 80),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4413⟩,⟨⟨(R Z651 u69 69),Z5564,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1654 u94 94),Z6436,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u121 Z2949 121),(R (R Z4805 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5048 u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z910,(R Z5833 u117 117),Z910,Z910⟩,⟨Z2145,(R Z6779 u80 80),Z2145,Z2145⟩,Z3373⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5323 u27 27) u91 91) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),Z6090,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2382 126),Z7026,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3825⟩,⟨⟨Z493,(R (R Z5458 u27 27) u91 91),Z493,Z493⟩,⟨(R u84 Z1431 84),(R Z6286 u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7487 u80 80),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4567⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5613 u117 117),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u100 Z1751 100),(R Z6494 u28 28),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u126 (R u121 Z2992 121) 126),Z4860⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5217 u27 27) u91 91) u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1013 84),(R (R Z5864 u115 115) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u107 (R u99 Z2223 99) 107),(R Z6879 u116 116),(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,Z3441⟩,⟨⟨(R u71 Z363 71),Z5365,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R Z6132 u28 28),Z1182,Z1182⟩,⟨(R u107 Z2434 107),Z7177,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z4215⟩,⟨⟨Z557,(R (R Z5486 u27 27) u91 91),Z557,Z557⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6334 u80 80),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2836 63),Z7722,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4709 u117 117)⟩,⟨⟨(R u71 Z749 71),(R Z5647 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1877,(R Z6548 u28 28),Z1877,Z1877⟩,(R Z3119 u116 116),Z4891⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5266,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,Z5988,Z1049,Z1049⟩,⟨(R u107 Z2271 107),(R Z6899 u116 116),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3521⟩,⟨⟨Z440,(R Z5398 u115 115),Z440,Z440⟩,⟨(R u84 Z1219 84),(R Z6176 u80 80),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z7225 u116 116),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,(R (R Z4341 u27 27) u91 91)⟩,⟨⟨Z618,Z5511,Z618,Z618⟩,⟨Z1582,Z6386,Z1582,Z1582⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R Z7757 u28 28) u116 116),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,Z4777⟩,⟨⟨Z811,Z5740,Z811,Z811⟩,⟨Z1928,Z6608,Z1928,Z1928⟩,(R u63 Z3228 63),Z4950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5010,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z891 84),(R Z5783 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z2038,(R Z6710 u116 116),Z2038,Z2038⟩,Z3322⟩,⟨⟨(R Z297 u69 69),(R Z5305 u115 115),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1108,Z6048,Z1108,Z1108⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6992 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3691⟩,⟨⟨Z481,(R (R Z5432 u27 27) u91 91),Z481,Z481⟩,⟨Z1288,(R Z6236 u80 80),Z1288,Z1288⟩,⟨Z2631,(R (R Z7444 u28 28) u80 80),Z2631,Z2631⟩,Z4443⟩,⟨⟨Z657,(R Z5578 u115 115),Z657,Z657⟩,⟨(R u1 Z1666 1),Z6448,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2953 121),(R (R (R Z4809 u27 27) u91 91) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5193 u27 27) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z942 u20 20) u27 27),Z5841,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z6791 u80 80) u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3382⟩,⟨⟨Z334,(R Z5336 u117 117),Z334,Z334⟩,⟨(R u7 Z1148 7),Z6102,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2390 126),(R Z7073 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3999⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R (R Z5465 u27 27) u91 91),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1436,(R Z6298 u80 80),Z1436,Z1436⟩,⟨(R u126 Z2813 126),(R Z7527 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4583⟩,⟨⟨(R u7 Z713 7),Z5626,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1755,Z6512,Z1755,Z1755⟩,Z3018,(R Z4864 u117 117)⟩⟩,⟨⟨⟨Z141,Z5222,Z141,Z141⟩,⟨(R (R u84 Z1020 84) u116 116),Z5960,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z6886 u80 80),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,Z3449⟩,⟨⟨(R u1 Z389 1),Z5371,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1197,Z6148,Z1197,Z1197⟩,⟨Z2459,(R Z7186 u116 116),Z2459,Z2459⟩,Z4247⟩,⟨⟨Z575,(R (R Z5491 u27 27) u91 91),Z575,Z575⟩,⟨(R Z1495 u94 94),(R (R Z6344 u80 80) u116 116),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2874 u103 103) u115 115) u117 117),Z7729,(R (R (R Z2874 u103 103) u115 115) u117 117),(R (R (R Z2874 u103 103) u115 115) u117 117)⟩,(R (R Z4736 u27 27) u91 91)⟩,⟨⟨Z765,Z5710,Z765,Z765⟩,⟨Z1888,(R Z6560 u28 28),Z1888,Z1888⟩,(R u126 (R u121 Z3156 121) 126),(R Z4898 u117 117)⟩⟩,⟨⟨⟨Z268,(R Z5272 u115 115),Z268,Z268⟩,⟨(R Z1070 u69 69),Z5996,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u107 Z2275 107),Z6906,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3546⟩,⟨⟨Z453,Z5406,Z453,Z453⟩,⟨Z1224,Z6190,Z1224,Z1224⟩,⟨(R u57 Z2512 57),(R (R Z7255 u28 28) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R (R Z4349 u27 27) u91 91) u115 115)⟩,⟨⟨Z625,Z5518,Z625,Z625⟩,⟨(R Z1603 u127 127),Z6398,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2926 u116 116),(R (R Z7764 u28 28) u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4781⟩,⟨⟨(R u1 Z828 1),(R Z5748 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6656 u104 104),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R Z4956 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5019,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z899,Z5820,Z899,Z899⟩,⟨(R Z2055 u36 36),Z6719,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3326⟩,⟨⟨(R u7 Z308 7),(R (R Z5313 u27 27) u91 91),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1126 u94 94),Z6058,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2339,(R (R Z6999 u28 28) u116 116),Z2339,Z2339⟩,Z3732⟩,⟨⟨Z485,(R (R Z5437 u27 27) u91 91),Z485,Z485⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6252,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2671,(R (R (R Z7451 u28 28) u80 80) u116 116),Z2671,Z2671⟩,Z4459⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5584,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1717,Z6472,Z1717,Z1717⟩,(R u121 Z2957 121),Z4830⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5206,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z998 84),Z5850,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2183,Z6802,Z2183,Z2183⟩,Z3388⟩,⟨⟨(R u7 Z338 7),Z5342,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),(R Z6112 u80 80),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2401,(R Z7128 u28 28),Z2401,Z2401⟩,Z4059⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R (R (R Z5469 u27 27) u91 91) u117 117),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R Z1443 u91 91),(R Z6308 u80 80),(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R Z2821 u117 117),(R Z7643 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4643⟩,⟨⟨(R u7 Z720 7),Z5630,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 (R u99 Z1846 99) 100),Z6520,(R u100 (R u99 Z1846 99) 100),(R u100 (R u99 Z1846 99) 100)⟩,(R u121 (R u107 Z3047 107) 121),Z4877⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z5236,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1025,(R Z5970 u80 80),Z1025,Z1025⟩,⟨Z2254,Z6890,Z2254,Z2254⟩,Z3498⟩,⟨⟨(R u65 Z418 65),(R Z5377 u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1205 u20 20),Z6158,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z7192 u28 28) u80 80),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,(R Z4299 u117 117)⟩,⟨⟨(R Z593 u80 80),(R (R Z5496 u27 27) u91 91),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1553,Z6356,Z1553,Z1553⟩,⟨Z2878,(R Z7738 u28 28),Z2878,Z2878⟩,(R Z4747 u117 117)⟩,⟨⟨Z772,Z5714,Z772,Z772⟩,⟨Z1897,Z6580,Z1897,Z1897⟩,(R u126 Z3198 126),Z4935⟩⟩,⟨⟨⟨Z284,Z5285,Z284,Z284⟩,⟨(R (R Z1075 u69 69) u117 117),Z6018,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u100 Z2279 100),Z6920,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3551⟩,⟨⟨Z460,(R Z5413 u117 117),Z460,Z460⟩,⟨Z1228,Z6198,Z1228,Z1228⟩,⟨Z2560,Z7289,Z2560,Z2560⟩,(R (R Z4361 u27 27) u91 91)⟩,⟨⟨Z632,Z5545,Z632,Z632⟩,⟨Z1614,Z6408,Z1614,Z1614⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R Z7844 u104 104) u116 116),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩,Z4791⟩,⟨⟨(R u65 Z845 65),Z5766,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1971 u104 104),Z6672,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u126 Z3301 126),(R (R (R Z4962 u27 27) u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5042 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z904 84),Z5826,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u121 Z2119 121),(R Z6754 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3355⟩,⟨⟨(R u7 Z314 7),(R (R Z5319 u27 27) u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),Z6080,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2346,(R Z7022 u104 104),Z2346,Z2346⟩,Z3795⟩,⟨⟨Z489,(R (R Z5441 u27 27) u91 91),Z489,Z489⟩,⟨(R Z1336 u94 94),Z6272,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2735,(R (R (R Z7481 u80 80) u104 104) u116 116),Z2735,Z2735⟩,(R Z4539 u117 117)⟩,⟨⟨Z687,Z5606,Z687,Z687⟩,⟨Z1732,Z6484,Z1732,Z1732⟩,(R u121 Z2961 121),Z4835⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5212 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1004 84),(R Z5857 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u107 (R u99 Z2217 99) 107),(R Z6844 u28 28),(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,Z3425⟩,⟨⟨(R u7 Z342 7),(R Z5348 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),Z6124,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u63 Z2415 63),(R Z7158 u104 104),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z4099⟩,⟨⟨Z550,(R (R Z5482 u27 27) u91 91),Z550,Z550⟩,⟨Z1461,(R Z6318 u80 80),Z1461,Z1461⟩,⟨Z2828,(R (R Z7680 u104 104) u116 116),Z2828,Z2828⟩,Z4667⟩,⟨⟨(R u71 Z742 71),Z5641,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z6530,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z4885 u117 117)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z5243 u117 117),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1038,Z5978,Z1038,Z1038⟩,⟨(R (R Z2263 u36 36) u43 43),Z6895,(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,Z3505⟩,⟨⟨(R u65 Z427 65),Z5390,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,Z6166,Z1212,Z1212⟩,⟨(R Z2501 u104 104),(R Z7201 u80 80),(R Z2501 u104 104),(R Z2501 u104 104)⟩,(R (R Z4315 u27 27) u91 91)⟩,⟨⟨(R Z598 u80 80),(R (R (R Z5501 u27 27) u91 91) u115 115),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R u63 Z1562 63),(R Z6364 u28 28),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2897,(R (R Z7743 u28 28) u104 104),Z2897,Z2897⟩,Z4771⟩,⟨⟨Z779,Z5730,Z779,Z779⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6592,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,(R u126 Z3204 126),Z4946⟩⟩,⟨⟨⟨Z289,Z5290,Z289,Z289⟩,⟨Z1082,Z6028,Z1082,Z1082⟩,⟨(R u100 Z2285 100),(R Z6940 u80 80),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3613⟩,⟨⟨Z470,(R (R Z5421 u27 27) u91 91),Z470,Z470⟩,⟨(R u57 Z1244 57),(R Z6214 u104 104),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7306 u80 80),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4391⟩,⟨⟨(R Z646 u69 69),Z5559,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6420,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2945 57),(R Z7851 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4799 u27 27) u91 91)⟩,⟨⟨(R u65 Z853 65),Z5771,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1975,(R Z6686 u104 104),Z1975,Z1975⟩,(R u126 Z3305 126),Z4972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4983,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z869,(R (R Z5779 u115 115) u117 117),Z869,Z869⟩,⟨(R u7 Z1992 7),(R Z6702 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3319⟩,⟨⟨(R Z294 u69 69),Z5301,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6040,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2313,Z6978,Z2313,Z2313⟩,Z3668⟩,⟨⟨Z478,(R (R (R Z5427 u27 27) u91 91) u117 117),Z478,Z478⟩,⟨(R u121 Z1271 121),(R Z6228 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2611,(R Z7407 u80 80),Z2611,Z2611⟩,Z4415⟩,⟨⟨Z652,(R Z5568 u117 117),Z652,Z652⟩,⟨(R (R Z1655 u80 80) u94 94),Z6440,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u121 Z2950 121),(R (R Z4806 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5049 u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z915,Z5835,Z915,Z915⟩,⟨Z2151,(R Z6780 u80 80),Z2151,Z2151⟩,Z3375⟩,⟨⟨(R u71 Z321 71),(R (R Z5324 u27 27) u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),Z6092,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2384 126),(R (R Z7029 u104 104) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3854⟩,⟨⟨(R Z514 u27 27),(R (R (R Z5459 u27 27) u91 91) u115 115),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1432,(R Z6288 u116 116),Z1432,Z1432⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7508,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4575 u117 117)⟩,⟨⟨Z705,Z5614,Z705,Z705⟩,⟨(R u100 Z1752 100),(R Z6496 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u126 (R u121 Z2996 121) 126),Z4861⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5218 u27 27) u91 91) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5866 u115 115),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u107 (R u99 Z2224 99) 107),Z6880,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,Z3443⟩,⟨⟨(R u71 Z366 71),Z5366,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1184,Z6134,Z1184,Z1184⟩,⟨(R u107 Z2440 107),Z7179,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z4221⟩,⟨⟨Z559,(R (R Z5488 u27 27) u91 91),Z559,Z559⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6338 u80 80),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2839 63),(R Z7723 u104 104),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4711 u117 117)⟩,⟨⟨(R u71 Z751 71),(R Z5648 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1879,(R (R Z6550 u28 28) u104 104),Z1879,Z1879⟩,Z3120,Z4892⟩⟩,⟨⟨⟨Z247,Z5269,Z247,Z247⟩,⟨Z1051,(R Z5990 u28 28),Z1051,Z1051⟩,⟨(R u107 Z2272 107),Z6900,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3522⟩,⟨⟨Z446,(R Z5399 u117 117),Z446,Z446⟩,⟨(R u84 Z1220 84),Z6180,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2506 u80 80) u104 104),Z7227,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,(R (R Z4343 u27 27) u91 91)⟩,⟨⟨Z620,Z5513,Z620,Z620⟩,⟨(R Z1600 u91 91),Z6392,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2908,(R Z7758 u28 28),Z2908,Z2908⟩,Z4778⟩,⟨⟨(R u1 Z814 1),Z5741,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1931,(R Z6610 u104 104),Z1931,Z1931⟩,(R u63 Z3229 63),(R (R Z4952 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5015,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z892 84),(R Z5784 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z2044,(R Z6712 u116 116),Z2044,Z2044⟩,Z3323⟩,⟨⟨(R Z298 u69 69),(R Z5307 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1114,Z6050,Z1114,Z1114⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6993 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3694⟩,⟨⟨Z482,(R (R Z5433 u27 27) u91 91),Z482,Z482⟩,⟨Z1296,Z6240,Z1296,Z1296⟩,⟨(R Z2635 u179 179),(R (R Z7445 u28 28) u80 80),(R Z2635 u179 179),(R Z2635 u179 179)⟩,Z4447⟩,⟨⟨Z663,(R Z5579 u115 115),Z663,Z663⟩,⟨(R u1 Z1677 1),Z6452,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u121 Z2954 121),(R (R Z4810 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5198,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z943 u27 27),(R Z5844 u115 115),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6792 u80 80),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3384⟩,⟨⟨(R u7 Z335 7),Z5337,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z6104,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2391 126),(R Z7078 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z4011⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z5466 u27 27) u91 91),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u84 Z1437 84),(R Z6300 u80 80),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2815 126),(R Z7588 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4623⟩,⟨⟨(R u7 Z714 7),(R Z5627 u115 115),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1757,(R Z6514 u104 104),Z1757,Z1757⟩,(R u63 (R u57 Z3019 57) 63),Z4865⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5227,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5962,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u107 (R u99 Z2235 99) 107),Z6887,(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,Z3469⟩,⟨⟨(R u1 Z392 1),Z5374,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1198,(R Z6150 u104 104),Z1198,Z1198⟩,⟨Z2461,Z7187,Z2461,Z2461⟩,Z4263⟩,⟨⟨Z580,(R (R Z5492 u27 27) u91 91),Z580,Z580⟩,⟨(R Z1496 u94 94),(R Z6348 u80 80),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z7735 u28 28),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,Z4741⟩,⟨⟨Z768,Z5711,Z768,Z768⟩,⟨Z1893,(R (R Z6562 u28 28) u116 116),Z1893,Z1893⟩,(R u126 (R u121 Z3157 121) 126),(R Z4899 u117 117)⟩⟩,⟨⟨⟨Z269,(R Z5273 u117 117),Z269,Z269⟩,⟨(R (R Z1072 u69 69) u117 117),Z6008,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u107 (R u100 Z2276 100) 107),Z6909,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,Z3547⟩,⟨⟨Z456,(R Z5409 u115 115),Z456,Z456⟩,⟨(R u84 Z1225 84),Z6192,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2518 57),Z7261,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R (R Z4351 u27 27) u91 91) u115 115)⟩,⟨⟨Z628,Z5519,Z628,Z628⟩,⟨(R (R Z1604 u91 91) u127 127),Z6400,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7765 u28 28),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩,Z4782⟩,⟨⟨(R u1 Z830 1),Z5750,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6664,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R Z4959 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5036,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z901 84),Z5821,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u57 Z2089 57),Z6720,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3351⟩,⟨⟨(R u7 Z309 7),(R (R Z5314 u27 27) u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1127 u94 94),Z6060,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2342,Z7001,Z2342,Z2342⟩,Z3754⟩,⟨⟨Z486,(R (R (R Z5438 u27 27) u91 91) u115 115),Z486,Z486⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6256 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2677,(R Z7453 u80 80),Z2677,Z2677⟩,Z4463⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5600,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1718,(R Z6474 u104 104),Z1718,Z1718⟩,(R u121 Z2958 121),Z4832⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5208 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z999 84),(R (R Z5853 u115 115) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2185,Z6818,Z2185,Z2185⟩,Z3412⟩,⟨⟨(R u7 Z339 7),Z5344,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),Z6114,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u63 Z2404 63),(R (R Z7132 u28 28) u104 104),(R u63 Z2404 63),(R u63 Z2404 63)⟩,(R (R Z4063 u27 27) u91 91)⟩,⟨⟨Z546,(R (R Z5470 u27 27) u91 91),Z546,Z546⟩,⟨Z1447,(R (R Z6312 u28 28) u80 80),Z1447,Z1447⟩,⟨Z2825,(R Z7673 u104 104),Z2825,Z2825⟩,Z4651⟩,⟨⟨(R u7 Z722 7),(R Z5633 u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 (R u99 Z1848 99) 100),Z6524,(R u100 (R u99 Z1848 99) 100),(R u100 (R u99 Z1848 99) 100)⟩,Z3071,(R Z4879 u117 117)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z5237,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1027,(R Z5972 u80 80),Z1027,Z1027⟩,⟨Z2255,(R Z6891 u28 28),Z2255,Z2255⟩,Z3500⟩,⟨⟨(R u65 Z421 65),(R Z5378 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1206,Z6160,Z1206,Z1206⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7193 u80 80),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4303⟩,⟨⟨(R Z594 u80 80),(R (R Z5497 u27 27) u91 91),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1555,Z6358,Z1555,Z1555⟩,⟨Z2884,(R (R Z7739 u28 28) u116 116),Z2884,Z2884⟩,Z4749⟩,⟨⟨Z774,Z5715,Z774,Z774⟩,⟨(R (R (R Z1919 u69 69) u97 97) u103 103),(R Z6582 u104 104),(R (R (R Z1919 u69 69) u97 97) u103 103),(R (R (R Z1919 u69 69) u97 97) u103 103)⟩,(R u126 Z3200 126),(R (R Z4937 u27 27) u91 91)⟩⟩,⟨⟨⟨Z286,Z5286,Z286,Z286⟩,⟨Z1076,Z6020,Z1076,Z1076⟩,⟨Z2281,Z6923,Z2281,Z2281⟩,Z3609⟩,⟨⟨Z461,Z5415,Z461,Z461⟩,⟨Z1232,Z6200,Z1232,Z1232⟩,⟨Z2576,(R Z7294 u80 80),Z2576,Z2576⟩,(R (R Z4363 u27 27) u91 91)⟩,⟨⟨Z635,(R Z5547 u117 117),Z635,Z635⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6412 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2939 57),(R Z7845 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4793⟩,⟨⟨(R u65 Z847 65),Z5768,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1972 u104 104),(R Z6674 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u126 Z3302 126),(R (R Z4963 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z5044,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u84 Z905 84),(R (R Z5828 u115 115) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6755,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3357⟩,⟨⟨(R u7 Z315 7),(R (R Z5320 u27 27) u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R Z6082 u104 104),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2347,Z7023,Z2347,Z2347⟩,Z3821⟩,⟨⟨Z490,(R (R Z5454 u27 27) u91 91),Z490,Z490⟩,⟨(R Z1337 u94 94),(R Z6276 u104 104),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2738,(R (R Z7484 u80 80) u116 116),Z2738,Z2738⟩,Z4543⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5609,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1735 u36 36),(R Z6486 u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u121 Z2962 121),Z4836⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5214 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1007 84),(R Z5858 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u107 (R u99 Z2220 99) 107),(R (R Z6846 u28 28) u116 116),(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,Z3427⟩,⟨⟨(R u7 Z343 7),Z5349,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),Z6126,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u63 Z2417 63),(R Z7173 u80 80),(R u63 Z2417 63),(R u63 Z2417 63)⟩,(R Z4107 u117 117)⟩,⟨⟨Z551,(R (R (R Z5483 u27 27) u91 91) u115 115),Z551,Z551⟩,⟨Z1464,(R Z6328 u80 80),Z1464,Z1464⟩,⟨(R u63 Z2830 63),(R Z7687 u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4679 u117 117)⟩,⟨⟨(R u71 Z745 71),(R (R Z5643 u115 115) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,Z6532,Z1871,Z1871⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z4886⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5244,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,Z5980,Z1044,Z1044⟩,⟨(R (R Z2267 u36 36) u43 43),(R Z6896 u104 104),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3506⟩,⟨⟨(R u65 Z430 65),Z5394,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1213 84),Z6168,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2502 u80 80) u104 104),Z7203,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,(R (R Z4319 u27 27) u91 91)⟩,⟨⟨Z599,(R (R (R Z5503 u27 27) u91 91) u117 117),Z599,Z599⟩,⟨(R u63 Z1563 63),Z6368,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R Z7746 u28 28) u116 116),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,Z4773⟩,⟨⟨Z780,Z5735,Z780,Z780⟩,⟨(R (R (R (R Z1923 u69 69) u97 97) u103 103) u117 117),(R Z6596 u116 116),(R (R (R (R Z1923 u69 69) u97 97) u103 103) u117 117),(R (R (R (R Z1923 u69 69) u97 97) u103 103) u117 117)⟩,(R u126 Z3205 126),(R Z4947 u115 115)⟩⟩,⟨⟨⟨Z290,Z5292,Z290,Z290⟩,⟨Z1088,Z6030,Z1088,Z1088⟩,⟨(R u100 Z2286 100),Z6953,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3632⟩,⟨⟨Z472,(R (R Z5423 u27 27) u91 91),Z472,Z472⟩,⟨(R u57 Z1245 57),(R Z6216 u104 104),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2596,Z7337,Z2596,Z2596⟩,(R Z4405 u117 117)⟩,⟨⟨(R Z647 u69 69),(R Z5561 u115 115),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1637,Z6428,Z1637,Z1637⟩,(R u57 Z2946 57),(R (R Z4800 u27 27) u91 91)⟩,⟨⟨(R u65 Z854 65),Z5772,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1976 u104 104),(R Z6688 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u126 Z3306 126),Z4973⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25720 ok25720)
