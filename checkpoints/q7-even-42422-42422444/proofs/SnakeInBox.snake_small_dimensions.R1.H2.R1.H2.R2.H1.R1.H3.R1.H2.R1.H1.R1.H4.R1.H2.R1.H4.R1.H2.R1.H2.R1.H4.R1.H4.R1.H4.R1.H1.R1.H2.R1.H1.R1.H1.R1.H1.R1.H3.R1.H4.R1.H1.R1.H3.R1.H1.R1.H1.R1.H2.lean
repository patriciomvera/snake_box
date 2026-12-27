import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s38996 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954862082686615563) (lf 7305577262904345001996) (lf 57349)) (node (lf 774711505958748292) (lf 8486276985408123666472) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1679437) (lf 981901279213862996) (lf 1679437) (lf 1679437)) (node (lf 2007253) (lf 134700106776596) (lf 2007253) (lf 2007253))) (node (node (lf 756683911430455428) (lf 981890281211904064) (lf 127553281196052) (lf 756683911430455428)) (node (lf 3020251173) (lf 1116985074618384424) (lf 3020251173) (lf 3020251173)) (node (lf 121510330671253) (lf 1117012562409111610) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227925) (lf 1130494776941264932) (lf 3227925) (lf 3227925))) (node (node (lf 10403111059) (lf 1117015861950873696) (lf 1044953871141240858) (lf 10403111059)) (node (lf 134152566751380) (lf 9150503889449974857772) (lf 134152566751380) (lf 134152566751380)) (node (lf 123710025195727) (lf 9150566957436944203852) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473751) (lf 1103500669115629636) (lf 3473751) (lf 3473751))) (node (node (lf 86322065875085) (lf 954863187030343708) (lf 8781505956480817807402) (lf 86322065875085)) (node (lf 5033730115) (lf 954862082821095476) (lf 5033730115) (lf 5033730115)) (node (lf 1117024664621465768) (lf 136347495776356) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 954848891969896476) (lf 127552475889672) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 1335429) (lf 12214919226) (lf 8191048000041778364428) (lf 1335429)) (node (lf 8486322021408760414342) (lf 100066832891944) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8707854107422429315212) (lf 1035947773277290586) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1121531563521933528) (lf 137998775877654) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 95118293049477) (lf 981896878281670732) (lf 855766396733489174) (lf 95118293049477)) (node (lf 1062946280693858444) (lf 819754099771080748) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1777753) (lf 8265060184905422045248) (lf 1777753) (lf 1777753)) (node (lf 3195173) (lf 1130496976098770982) (lf 3195173) (lf 3195173))) (node (node (lf 14295474325) (lf 1117019159478976523) (lf 999907975236206624) (lf 14295474325)) (node (lf 8120606761) (lf 94565114347564) (lf 8120606761) (lf 8120606761)) (node (lf 123709958095064) (lf 8265123246295321624660) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359079) (lf 138004280197194) (lf 3359079) (lf 3359079))) (node (node (lf 4228112407) (lf 1035913683047759900) (lf 1044946176036126768) (lf 4228112407)) (node (lf 55531042086981) (lf 981883681927544884) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856929839) (lf 1130493675550572552) (lf 62129856929839) (lf 62129856929839)) (node (lf 864783491727163403) (lf 7453232278088559411208) (lf 864783491727163403) (lf 864783491727163403)))) (node (node (node (lf 2483101701) (lf 131953610252400) (lf 7453232280287582666764) (lf 2483101701)) (node (lf 128104447402149) (lf 1008898681950650408) (lf 128104447402149) (lf 128104447402149)) (node (lf 14966972615) (lf 136351656640618) (lf 14966972615) (lf 14966972615)) (node (lf 3187075) (lf 1130493676758532122) (lf 3187075) (lf 3187075))) (node (node (lf 1187975) (lf 1080980467862077524) (lf 7969849206241004863510) (lf 1187975)) (node (lf 91882494582086001678942224) (lf 100067101556780) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1794139) (lf 1116998268757917760) (lf 1794139) (lf 1794139)) (node (lf 3309873) (lf 1103489672254357546) (lf 3309873) (lf 3309873))) (node (node (lf 14563860629) (lf 756690506016423964) (lf 7231979450987862016036) (lf 14563860629)) (node (lf 532525) (lf 1080963978207559732) (lf 532525) (lf 532525)) (node (lf 1892455) (lf 119853881704534) (lf 1892455) (lf 1892455)) (node (lf 3441009) (lf 6124949611188743929864) (lf 3441009) (lf 3441009))) (node (node (lf 1335331) (lf 918820093004709916) (lf 7969885260326791331908) (lf 1335331)) (node (lf 126457193447558) (lf 9150666023434607001652) (lf 126457193447558) (lf 126457193447558)) (node (lf 1974385) (lf 1130522262853320712) (lf 1974385) (lf 1974385)) (node (lf 1080956277062172683) (lf 7969849198544423469064) (lf 1080956277062172683) (lf 1080956277062172683)))) (node (node (node (lf 13221798021) (lf 123154631229498) (lf 8781532961585907662860) (lf 13221798021)) (node (lf 58827831877675) (lf 918826688732299304) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 1117004865827602490) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 137999849668640) (lf 3227913) (lf 3227913))) (node (node (lf 139273) (lf 136348502523990) (lf 127553683849242) (lf 139273)) (node (lf 1080969475564830864) (lf 1080958476085575724) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 14832853197) (lf 1080969471202246720) (lf 14832853197) (lf 14832853197)) (node (lf 3260747) (lf 134705745100848) (lf 3260747) (lf 3260747))) (node (node (lf 85232590957989897477251082) (lf 819754098697338908) (lf 7969849215037097885734) (lf 85232590957989897477251082)) (node (lf 1581121) (lf 8043645206227906461748) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 9150593986731289870426) (lf 131407143297191) (lf 131407143297191)) (node (lf 3219847) (lf 1044917586049024008) (lf 3219847) (lf 3219847))) (node (node (lf 29140078370853) (lf 1080949679992897564) (lf 8781650087062056714310) (lf 29140078370853)) (node (lf 58829979623499) (lf 1008911881861857344) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056437) (lf 1103473177566429196) (lf 2056437) (lf 2056437)) (node (lf 94567328940076) (lf 1044946173351772168) (lf 94567328940076) (lf 94567328940076))))) (node (node (node (node (lf 286727) (lf 1008905281637974068) (lf 1044916486805815308) (lf 286727)) (node (lf 1368103) (lf 810740295796162600) (lf 1368103) (lf 1368103)) (node (lf 5167947789) (lf 116560447225940) (lf 5167947789) (lf 5167947789)) (node (lf 8121147495) (lf 1130496974890811412) (lf 8121147495) (lf 8121147495))) (node (node (lf 614411) (lf 105559827677191) (lf 1044931880505704468) (lf 614411)) (node (lf 97318390292645) (lf 1008898682219397160) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002017000365523092) (lf 1080987063388209210) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277079) (lf 1130507971080994852) (lf 3277079) (lf 3277079))) (node (node (lf 14161240211) (lf 9060565092) (lf 882796790993436704) (lf 14161240211)) (node (lf 105015642841239) (lf 981879282807259180) (lf 105015642841239) (lf 105015642841239)) (node (lf 123160269373598) (lf 112157300392012) (lf 123160269373598) (lf 123160269373598)) (node (lf 3440987) (lf 1103512763743715396) (lf 3440987) (lf 3440987))) (node (node (lf 120956816408724) (lf 100066027929628) (lf 1044953872214982698) (lf 120956816408724)) (node (lf 14161584323) (lf 954862084163272756) (lf 14161584323) (lf 14161584323)) (node (lf 58830516477995) (lf 1117024657037197418) (lf 58830516477995) (lf 58830516477995)) (node (lf 1035913683047514123) (lf 6493992579054663139336) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 1335431) (lf 105565330604043) (lf 765688905285763084) (lf 1335431)) (node (lf 26940786663461) (lf 100066833121320) (lf 26940786663461) (lf 26940786663461)) (node (lf 647239) (lf 123157516943456) (lf 647239) (lf 647239)) (node (lf 136905574121688) (lf 1130500273559961622) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 6346382602072256233604) (lf 112157300195339) (lf 7305649325995941199894) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 7822230229749414133804) (lf 7449485359) (lf 7449485359)) (node (lf 6510288983) (lf 8265096213702441074752) (lf 6510288983) (lf 6510288983)) (node (lf 3211559) (lf 1103489671985922086) (lf 3211559) (lf 3211559))) (node (node (lf 117108525670533) (lf 136348770959466) (lf 127558247759904) (lf 117108525670533)) (node (lf 171531867422760) (lf 1080958476085968940) (lf 171531867422760) (lf 171531867422760)) (node (lf 1859683) (lf 1008922871877861460) (lf 1859683) (lf 1859683)) (node (lf 3359083) (lf 138004280311896) (lf 3359083) (lf 3359083))) (node (node (lf 12819095707) (lf 7822284264148849655836) (lf 1071984266475061296) (lf 12819095707)) (node (lf 116561924366530) (lf 1008905279691817012) (lf 116561924366530) (lf 116561924366530)) (node (lf 61030076833871) (lf 1130496974085505032) (lf 61030076833871) (lf 61030076833871)) (node (lf 92368037134376) (lf 8781397851398063046664) (lf 92368037134376) (lf 92368037134376)))) (node (node (node (lf 4630618117) (lf 105557411708939) (lf 7305676342096147333132) (lf 4630618117)) (node (lf 97318121808009) (lf 1080956277062320168) (lf 97318121808009) (lf 97318121808009)) (node (lf 794703) (lf 105558888153146) (lf 794703) (lf 794703)) (node (lf 3252619) (lf 1130507970409906202) (lf 3252619) (lf 3252619))) (node (node (lf 1695883) (lf 119855827861590) (lf 8191237156723686408214) (lf 1695883)) (node (lf 97318390276241) (lf 1035927981396901932) (lf 97318390276241) (lf 97318390276241)) (node (lf 1558297154224209946) (lf 8855419045659984740416) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277113) (lf 1130514568553513002) (lf 3277113) (lf 3277113))) (node (node (lf 118757323341960) (lf 819749700650762268) (lf 1044942876695887908) (lf 118757323341960)) (node (lf 368669) (lf 954862082686664756) (lf 368669) (lf 368669)) (node (lf 13208400238163494748198) (lf 1035951066443415638) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391859) (lf 8190984947447971807240) (lf 3391859) (lf 3391859))) (node (node (lf 11208532131) (lf 8486457122796149047324) (lf 1044946177378304068) (lf 11208532131)) (node (lf 5973270597) (lf 12214517818) (lf 5973270597) (lf 5973270597)) (node (lf 132507192074417) (lf 138004279656456) (lf 132507192074417) (lf 132507192074417)) (node (lf 810742494416699403) (lf 7305793433487435923464) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 188423) (lf 7114014727) (lf 8191264172823892541452) (lf 188423)) (node (lf 90068884478223274941366282) (lf 8855355982071061905448) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 1080980466318344250) (lf 14295916691) (lf 14295916691)) (node (lf 3195149) (lf 138001460477984) (lf 3195149) (lf 3195149))) (node (node (lf 9731940489) (lf 1035947770123173978) (lf 7453232287984164061210) (lf 9731940489)) (node (lf 12148170915) (lf 8043645201829859950636) (lf 12148170915) (lf 12148170915)) (node (lf 15101304989) (lf 8855392030659290234956) (lf 15101304989) (lf 15101304989)) (node (lf 3490125) (lf 1130511271360757822) (lf 3490125) (lf 3490125))) (node (node (lf 711654513434574986) (lf 7822230220953321111580) (lf 7969885243834116915238) (lf 711654513434574986)) (node (lf 4362592305) (lf 864790091615698996) (lf 4362592305) (lf 4362592305)) (node (lf 8781695141208057757862) (lf 1080983764853407834) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408255) (lf 6125012661583527231496) (lf 3408255) (lf 3408255))) (node (node (lf 55528894275589) (lf 1080949679992946716) (lf 1071984268219891786) (lf 55528894275589)) (node (lf 99740291179273090748661770) (lf 1080969475899916352) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056439) (lf 1130507969470382092) (lf 2056439) (lf 2056439)) (node (lf 1080958477629521964) (lf 1044957168468213768) (lf 1080958477629521964) (lf 1080958477629521964))))) (node (node (node (node (lf 548875) (lf 1035926879402246196) (lf 1044917586317459468) (lf 548875)) (node (lf 10847144907794660253702) (lf 810740297675210792) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 112713566560397) (lf 123157516910678) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798679) (lf 1103490770289606676) (lf 7986798679) (lf 7986798679))) (node (node (lf 1663115) (lf 1035933474257108999) (lf 1044957169273520148) (lf 1663115)) (node (lf 97318390243469) (lf 9150593959243499175976) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106488855) (lf 126450951569466) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244315) (lf 1130512369127571492) (lf 3244315) (lf 3244315))) (node (node (lf 10182836931262867980292) (lf 131950724382820) (lf 999895880608120864) (lf 10182836931262867980292)) (node (lf 855784546461073558) (lf 1080958476085805100) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1843297) (lf 1117004865827848268) (lf 1843297) (lf 1843297)) (node (lf 3440993) (lf 1103500669249847366) (lf 3440993) (lf 3440993))) (node (node (lf 1302559) (lf 1116992773615976476) (lf 7231979457584931782704) (lf 1302559)) (node (lf 15235342531) (lf 1008905279020646452) (lf 15235342531) (lf 15235342531)) (node (lf 16175177933) (lf 1130484879457419272) (lf 16175177933) (lf 16175177933)) (node (lf 1116978478823964700) (lf 7969732104954111623176) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1597579) (lf 12214919254) (lf 909804095509102604) (lf 1597579)) (node (lf 26940786663433) (lf 1035927981128466472) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989323) (lf 1117015865104990304) (lf 6375989323) (lf 6375989323)) (node (lf 2007277) (lf 1130512368188047382) (lf 2007277) (lf 2007277))) (node (node (lf 253969) (lf 116557292945492) (lf 7453232285785140805654) (lf 253969)) (node (lf 4228243495) (lf 810742497637990444) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769429) (lf 8855392024062220468288) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162411) (lf 1130514568285077542) (lf 3162411) (lf 3162411))) (node (node (lf 1252017190627065862) (lf 819747501627473948) (lf 7305658340891777351716) (lf 1252017190627065862)) (node (lf 4228341787) (lf 918834391621926964) (lf 4228341787) (lf 4228341787)) (node (lf 15504007363) (lf 1080980466318475348) (lf 15504007363) (lf 15504007363)) (node (lf 3506539) (lf 1130534363252768862) (lf 3506539) (lf 3506539))) (node (node (lf 14966841503) (lf 864776897073512476) (lf 8781532989073698357310) (lf 14966841503)) (node (lf 954875284410613892) (lf 98963160858676) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449927727) (lf 1130507969201946632) (lf 7449927727) (lf 7449927727)) (node (lf 92365687947271) (lf 1044928581165465608) (lf 92365687947271) (lf 92365687947271)))) (node (node (node (lf 10000343173) (lf 116553870163979) (lf 8781415867995595816972) (lf 10000343173)) (node (lf 792726454291169416) (lf 864783493203755048) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7584096333) (lf 1035933474257109050) (lf 7584096333) (lf 7584096333)) (node (lf 3318163) (lf 1130514567479771162) (lf 3318163) (lf 3318163))) (node (node (lf 927828394321723526) (lf 123154631229526) (lf 1044943975268007958) (lf 927828394321723526)) (node (lf 132503030833297) (lf 864785690750566444) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245001371) (lf 8855446067257749012544) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277119) (lf 1130534359763107882) (lf 3277119) (lf 3277119))) (node (node (lf 14496727176) (lf 7822194192156302082076) (lf 1044946175230820388) (lf 14496727176)) (node (lf 4228341807) (lf 98962757861428) (lf 4228341807) (lf 4228341807)) (node (lf 128108608643239) (lf 131948912345174) (lf 128108608643239) (lf 128108608643239)) (node (lf 3252619) (lf 7305577260705321746440) (lf 3252619) (lf 3252619))) (node (node (lf 11476983971) (lf 1008892084881113116) (lf 1071984267817238596) (lf 11476983971)) (node (lf 5973270537) (lf 126456051843130) (lf 5973270537) (lf 5973270537)) (node (lf 132507124990128) (lf 1130484879725854732) (lf 132507124990128) (lf 132507124990128)) (node (lf 94567328596012) (lf 1044942874816839688) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 1237127) (lf 136348502523962) (lf 1071984264059142156) (lf 1237127)) (node (lf 94569476931722) (lf 954855487093506088) (lf 94569476931722) (lf 94569476931722)) (node (lf 1744981) (lf 7114244154) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 138002265882656) (lf 3162383) (lf 3162383))) (node (node (lf 1204243) (lf 119856096428122) (lf 7231979445490303877146) (lf 1204243)) (node (lf 1482805) (lf 864785693569187884) (lf 1482805) (lf 1482805)) (node (lf 8265136760400524181660) (lf 112156897624140) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3375445) (lf 1103500668712976446) (lf 3375445) (lf 3375445))) (node (node (lf 981871590588432522) (lf 810733701544968220) (lf 8191327237512327004198) (lf 981871590588432522)) (node (lf 532513) (lf 918833285802065972) (lf 532513) (lf 532513)) (node (lf 136905372803303) (lf 1117015860944076896) (lf 136905372803303) (lf 136905372803303)) (node (lf 9328607239) (lf 8191047997842755108872) (lf 9328607239) (lf 9328607239))) (node (node (lf 99517145063587) (lf 819749701456068648) (lf 99517145063587) (lf 99517145063587)) (node (lf 120410416455883) (lf 981896881167351884) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056419) (lf 1130514566540247052) (lf 2056419) (lf 2056419)) (node (lf 100067638149131) (lf 5682263784414951669772) (lf 100067638149131) (lf 100067638149131))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080962874132037643) (lf 6272586616372495335436) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 8486313014205142695976) (lf 127005875314855) (lf 127005875314855)) (node (lf 1062970472097464516) (lf 131953610063958) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136356019617974) (lf 1130525562193559572) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 81000834017446539126980612) (lf 1080969472745799744) (lf 7010456384819777716246) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 1035920280386322472) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151174) (lf 1117024657037197370) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244321) (lf 134705745002532) (lf 3244321) (lf 3244321))) (node (node (lf 12147925139) (lf 126450951569419) (lf 999903577189629984) (lf 12147925139)) (node (lf 1107989974220062870) (lf 981879283881033772) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510288929) (lf 116554944135252) (lf 6510288929) (lf 6510288929)) (node (lf 3391845) (lf 1103512763877933126) (lf 3391845) (lf 3391845))) (node (node (lf 6375612447) (lf 85767678803996) (lf 7969876242132420296752) (lf 6375612447)) (node (lf 5704884293) (lf 1080962874132316212) (lf 5704884293) (lf 5704884293)) (node (lf 1957999) (lf 1130488177992351752) (lf 1957999) (lf 1957999)) (node (lf 774711504212951080) (lf 6272640657369000624136) (lf 774711504212951080) (lf 774711504212951080)))) (node (node (node (lf 7158066364012550996100) (lf 12214919268) (lf 7231862344203410636812) (lf 7158066364012550996100)) (node (lf 2751766537) (lf 864783491727310888) (lf 2751766537) (lf 2751766537)) (node (lf 7449862223) (lf 126456051875942) (lf 7449862223) (lf 7449862223)) (node (lf 7449862207) (lf 138004279771158) (lf 7449862207) (lf 7449862207))) (node (node (lf 385035) (lf 1008922874092453972) (lf 7305703369191469744150) (lf 385035)) (node (lf 35737416622121) (lf 9150395803058917769260) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101272277) (lf 105559827857472) (lf 15101272277) (lf 15101272277)) (node (lf 3178801) (lf 1103512761730449446) (lf 3178801) (lf 3178801))) (node (node (lf 12282159251) (lf 7822176177757792567324) (lf 1044926384021225508) (lf 12282159251)) (node (lf 483381) (lf 1008906384169500724) (lf 483381) (lf 483381)) (node (lf 195719848542244) (lf 1117009263874359380) (lf 195719848542244) (lf 195719848542244)) (node (lf 3309935) (lf 5534653800828964536328) (lf 3309935) (lf 3309935))) (node (node (lf 10625756950164884652048) (lf 9150449837458353291292) (lf 8191327250706466537534) (lf 10625756950164884652048)) (node (lf 98531217821735768159698950) (lf 8855473082258443518004) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957436235982) (lf 1130512367248523272) (lf 131957436235982) (lf 131957436235982)) (node (lf 1035920282332479528) (lf 7969786148149640167432) (lf 1035920282332479528) (lf 1035920282332479528)))) (node (node (node (lf 11074117765) (lf 119852807700491) (lf 7969849200743446724620) (lf 11074117765)) (node (lf 1044931881915941000) (lf 8486367057400671240232) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12396716473472877428752) (lf 954875276826345530) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 3514795) (lf 138004279803930) (lf 3514795) (lf 3514795))) (node (node (lf 3288473613) (lf 7114244103) (lf 738675003700281370) (lf 3288473613)) (node (lf 132504104607889) (lf 1008900880973905964) (lf 132504104607889) (lf 132504104607889)) (node (lf 9224362949183415074970) (lf 1116998268758032448) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260743) (lf 1130512369932877872) (lf 3260743) (lf 3260743))) (node (node (lf 50031738740763) (lf 8486276978811053899804) (lf 1044928583178731558) (lf 50031738740763)) (node (lf 12886466742) (lf 1116991671687921716) (lf 12886466742) (lf 12886466742)) (node (lf 135805324288199) (lf 1008926170010091610) (lf 135805324288199) (lf 135805324288199)) (node (lf 3449251) (lf 6124994647185017716744) (lf 3449251) (lf 3449251))) (node (node (lf 15235113123) (lf 981870487788011548) (lf 8191327255104513048646) (lf 15235113123)) (node (lf 729097) (lf 918839889314283584) (lf 729097) (lf 729097)) (node (lf 974931) (lf 134699569905676) (lf 974931) (lf 974931)) (node (lf 94567060389932) (lf 8191246156226359771144) (lf 94567060389932) (lf 94567060389932)))) (node (node (node (lf 9740061023700435124228) (lf 954868679756480523) (lf 1044919785877618708) (lf 9740061023700435124228)) (node (lf 1417261) (lf 1008898681950879784) (lf 1417261) (lf 1417261)) (node (lf 12544182333624451366932) (lf 119853479051322) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3293455) (lf 16443572256) (lf 3293455) (lf 3293455))) (node (node (lf 10134659219) (lf 1035951068658057312) (lf 7969876230037792391194) (lf 10134659219)) (node (lf 3557072917) (lf 918828887755554860) (lf 3557072917) (lf 3557072917)) (node (lf 6510338135) (lf 8265123241897275113548) (lf 6510338135) (lf 6510338135)) (node (lf 3490133) (lf 1130534361105285182) (lf 3490133) (lf 3490133))) (node (node (lf 2214830107) (lf 9150395794262824747036) (lf 1071984265803972646) (lf 2214830107)) (node (lf 1581246) (lf 8486421107193269551156) (lf 1581246) (lf 1581246)) (node (lf 136355549880550) (lf 1117015860944126048) (lf 136355549880550) (lf 136355549880550)) (node (lf 810733698323546123) (lf 747672307484590088) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 99517145063557) (lf 774711500656181288) (lf 99517145063557) (lf 99517145063557)) (node (lf 927853687049044106) (lf 112162400714828) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859763) (lf 138004279689228) (lf 1859763) (lf 1859763)) (node (lf 864790088797028363) (lf 6272559594774731063308) (lf 864790088797028363) (lf 864790088797028363)))))) (node (node (node (node (node (lf 155653) (lf 98965106901044) (lf 7453151215494289850380) (lf 155653)) (node (lf 810740302977712260) (lf 774711501998358568) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5167996997) (lf 1008922876978135124) (lf 5167996997) (lf 5167996997)) (node (lf 2007221) (lf 137998641659924) (lf 2007221) (lf 2007221))) (node (node (lf 106507) (lf 1008911876090232839) (lf 1044925283435839508) (lf 106507)) (node (lf 24741897609229) (lf 8265123222106065813544) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406084) (lf 123152013983802) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162391) (lf 1130496975964553252) (lf 3162391) (lf 3162391))) (node (node (lf 12013723795) (lf 1117015860944044043) (lf 8781650062872800903194) (lf 12013723795)) (node (lf 1098977826827436180) (lf 954857684774584364) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025195679) (lf 1008918473428697164) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490135) (lf 1130525565414785092) (lf 3490135) (lf 3490135))) (node (node (lf 121506572230805) (lf 100066027814940) (lf 1044942877098541098) (lf 121506572230805)) (node (lf 5033746499) (lf 8265096207105371308084) (lf 5033746499) (lf 5033746499)) (node (lf 136355549880488) (lf 1117024657037197412) (lf 136355549880488) (lf 136355549880488)) (node (lf 85770967367708) (lf 1071931485487104008) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 1597573) (lf 12214951994) (lf 8781343810401557757964) (lf 1597573)) (node (lf 1035927981128999046) (lf 864791195288076328) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1062970472097415308) (lf 119858982109274) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 136905708437736) (lf 1130493676490096662) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 112710479093893) (lf 1008918476045942860) (lf 891795194289324054) (lf 112710479093893)) (node (lf 3288719403) (lf 810742494819418156) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348821) (lf 918839883811356736) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260709) (lf 1103478676869480486) (lf 3260709) (lf 3260709))) (node (node (lf 12147925125) (lf 131948912394251) (lf 127556636950560) (lf 12147925125)) (node (lf 8120705065) (lf 1080958476085919788) (lf 8120705065) (lf 8120705065)) (node (lf 15101313244) (lf 8855419056655101018196) (lf 15101313244) (lf 15101313244)) (node (lf 3408231) (lf 1130534361910591562) (lf 3408231) (lf 3408231))) (node (node (lf 6375596055) (lf 85769020981276) (lf 1044953872617635888) (lf 6375596055)) (node (lf 55531042021381) (lf 9150566944242804670516) (lf 55531042021381) (lf 55531042021381)) (node (lf 7584211047) (lf 1103473177297993736) (lf 7584211047) (lf 7584211047)) (node (lf 864783496760524840) (lf 7969741112153366380552) (lf 864783496760524840) (lf 864783496760524840)))) (node (node (node (lf 4630585349) (lf 136351656763512) (lf 7969741114352389636108) (lf 4630585349)) (node (lf 97318121824393) (lf 92365688094760) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040714439) (lf 1117024661198012528) (lf 16040714439) (lf 16040714439)) (node (lf 3195139) (lf 1130494776270176282) (lf 3195139) (lf 3195139))) (node (node (lf 1302673) (lf 1080980468130512980) (lf 8191210135125922136086) (lf 1302673)) (node (lf 91882494649641645491191824) (lf 981884785868357676) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232909840411) (lf 8265123235300205346880) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178809) (lf 1130511270018580522) (lf 3178809) (lf 3178809))) (node (node (lf 14563860617) (lf 756690506419077148) (lf 7969849213937586257956) (lf 14563860617)) (node (lf 532509) (lf 1116992775226589236) (lf 532509) (lf 532509)) (node (lf 61029808136231) (lf 1080983764853276758) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457393) (lf 7231754255613330292744) (lf 3457393) (lf 3457393))) (node (node (lf 2617548835) (lf 9150503880653881835548) (lf 8191246189211708604484) (lf 2617548835)) (node (lf 126457663250566) (lf 105565330604090) (lf 126457663250566) (lf 126457663250566)) (node (lf 7584210993) (lf 1103503963624030216) (lf 7584210993) (lf 7584210993)) (node (lf 1116985075625295912) (lf 8191210127429340741640) (lf 1116985075625295912) (lf 1116985075625295912)))) (node (node (node (lf 7231862348606289805445) (lf 6711361547) (lf 7453376395475658784780) (lf 7231862348606289805445)) (node (lf 58827831894059) (lf 8043699242826365239336) (lf 58827831894059) (lf 58827831894059)) (node (lf 5839151123) (lf 116554004594746) (lf 5839151123) (lf 5839151123)) (node (lf 3260681) (lf 138000118136864) (lf 3260681) (lf 3260681))) (node (node (lf 3288604689) (lf 136347495612427) (lf 6125057707475405668378) (lf 3288604689)) (node (lf 1466419) (lf 1116987273641410604) (lf 1466419) (lf 1466419)) (node (lf 14832853149) (lf 1116998268758081600) (lf 14832853149) (lf 14832853149)) (node (lf 3342667) (lf 138004279984176) (lf 3342667) (lf 3342667))) (node (node (lf 85232590957989897410068490) (lf 810733698726395932) (lf 8191210143922015158310) (lf 85232590957989897410068490)) (node (lf 532543) (lf 8265006135112823734324) (lf 532543) (lf 532543)) (node (lf 135805189808295) (lf 1080983764853358682) (lf 135805189808295) (lf 135805189808295)) (node (lf 3416479) (lf 8781325793804024987656) (lf 3416479) (lf 3416479))) (node (node (lf 55528357437477) (lf 1116978477548732444) (lf 1071984267951456326) (lf 55528357437477)) (node (lf 58829979639883) (lf 105565330899008) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007267) (lf 1130494775330652172) (lf 2007267) (lf 2007267)) (node (lf 1035922479140667403) (lf 8191327221019652587528) (lf 1035922479140667403) (lf 1035922479140667403))))) (node (node (node (node (lf 548871) (lf 98965107015732) (lf 8781316788803793485836) (lf 548871)) (node (lf 10846892702916925472774) (lf 7084360464600666636328) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1495237412451287052) (lf 1080980471016194132) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147479) (lf 1130500273425743892) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155211) (lf 105562176782400) (lf 7305793440084505690132) (lf 1155211)) (node (lf 97318390292621) (lf 8486511172588747358248) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002018649834291348) (lf 1117015860944044090) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293463) (lf 1103489671851704356) (lf 3293463) (lf 3293463))) (node (node (lf 7748434236364146507923) (lf 131948912345095) (lf 972868784883023904) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 1008900880974135340) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008928926708908190) (lf 1080976068271964236) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277151) (lf 1130534361507938372) (lf 3277151) (lf 3277151))) (node (node (lf 120956816408716) (lf 1035927980323160092) (lf 1044957170749915178) (lf 120956816408716)) (node (lf 15235326147) (lf 8855392017465150701620) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545429098538) (lf 1103458883646619656) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 85771235967004) (lf 7231862342004387381256) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 1597575) (lf 105565331218496) (lf 855760899175350284) (lf 1597575)) (node (lf 2751782949) (lf 981884785599922216) (lf 2751782949) (lf 2751782949)) (node (lf 778319) (lf 1035951071812173920) (lf 778319) (lf 778319)) (node (lf 2056411) (lf 1130507970141470742) (lf 2056411) (lf 2056411))) (node (node (lf 7526974222789667537028) (lf 1080976069815566412) (lf 1044925283570057238) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 810742496698466348) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 954868680830386240) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227943) (lf 1130511269750145062) (lf 3227943) (lf 3227943))) (node (node (lf 117110136348821) (lf 1117024658043895920) (lf 130857453862944) (lf 117110136348821)) (node (lf 171531867521064) (lf 9150666019036560490540) (lf 171531867521064) (lf 171531867521064)) (node (lf 6913040483) (lf 8855446078252865290324) (lf 6913040483) (lf 6913040483)) (node (lf 3391851) (lf 1103512765085892696) (lf 3391851) (lf 3391851))) (node (node (lf 14966579355) (lf 864776896133988380) (lf 7305793463174249873470) (lf 14966579355)) (node (lf 954875284410613892) (lf 8855446060660679245876) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449960527) (lf 1103478674856214536) (lf 7449960527) (lf 7449960527)) (node (lf 92368305569832) (lf 7231889363602151653384) (lf 92368305569832) (lf 92368305569832)))) (node (node (node (lf 2483200005) (lf 112155286781959) (lf 7453250294686092181516) (lf 2483200005)) (node (lf 128104984289445) (lf 1116985074618155048) (lf 128104984289445) (lf 128104984289445)) (node (lf 7584096335) (lf 981890277923356730) (lf 7584096335) (lf 7584096335)) (node (lf 3260675) (lf 1130511268944838682) (lf 3260675) (lf 3260675))) (node (node (lf 1302663) (lf 119852807929867) (lf 1044942875756363798) (lf 1302663)) (node (lf 132503030833321) (lf 100067101720620) (lf 132503030833321) (lf 132503030833321)) (node (lf 1558295504352788506) (lf 1008911876358930496) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309881) (lf 1130522265135022122) (lf 3309881) (lf 3309881))) (node (node (lf 14496743572) (lf 774704901707366428) (lf 8781532974780047196196) (lf 14496743572)) (node (lf 1564735) (lf 98961818337332) (lf 1564735) (lf 1564735)) (node (lf 13208400242012120989734) (lf 123152416637014) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3424627) (lf 1044912088490803208) (lf 3424627) (lf 3424627))) (node (node (lf 11476967587) (lf 954848890023739420) (lf 8191327254005001420868) (lf 11476967587)) (node (lf 4765294601) (lf 119858981978170) (lf 4765294601) (lf 4765294601)) (node (lf 132507057856689) (lf 1103512759717183496) (lf 132507057856689) (lf 132507057856689)) (node (lf 810742500255236140) (lf 7453367386077380771848) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 319495) (lf 7114014731) (lf 8781559983183671934988) (lf 319495)) (node (lf 90068884532267570048622602) (lf 9150503887250951602216) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698569923) (lf 119852807929914) (lf 14698569923) (lf 14698569923)) (node (lf 3244301) (lf 138001863180320) (lf 3244301) (lf 3244301))) (node (node (lf 11879456909) (lf 1035947767908483083) (lf 7969741122048971030554) (lf 11879456909)) (node (lf 12148170899) (lf 8265006130714777223212) (lf 12148170899) (lf 12148170899)) (node (lf 14832804045) (lf 9150539935839179931724) (lf 14832804045) (lf 14832804045)) (node (lf 3178833) (lf 1103490773108179006) (lf 3178833) (lf 3178833))) (node (node (lf 8043492070650799079562) (lf 810733700605444124) (lf 1044943976341749798) (lf 8043492070650799079562)) (node (lf 4362592289) (lf 8855301945472603127860) (lf 4362592289) (lf 4362592289)) (node (lf 9076843046387410583718) (lf 9150666044325327929434) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3441023) (lf 7231817306008113594376) (lf 3441023) (lf 3441023))) (node (node (lf 88253503491431971867082756) (lf 1116978477548781596) (lf 1044957173836922968) (lf 88253503491431971867082756)) (node (lf 99740291233317385855918090) (lf 1116998272918945856) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023651) (lf 1103489670241091596) (lf 2023651) (lf 2023651)) (node (lf 1116987274648551468) (lf 8781650052977196253192) (lf 1116987274648551468) (lf 1116987274648551468))))) (node (node (node (node (lf 286739) (lf 1035926877187244043) (lf 693631310576697356) (lf 286739)) (node (lf 10847144907794593103878) (lf 8043591156435308150824) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886871693) (lf 12214632534) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712130791) (lf 1130512368053829652) (lf 16712130791) (lf 16712130791))) (node (node (lf 42334217805837) (lf 1035933476472012864) (lf 1071984264596013076) (lf 42334217805837)) (node (lf 130304007577765) (lf 1035920280117870632) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641470535) (lf 1080990361923141690) (lf 52232641470535) (lf 52232641470535)) (node (lf 3277083) (lf 1130514568150859812) (lf 3277083) (lf 3277083))) (node (node (lf 10182981046450943836164) (lf 136348502524004) (lf 127555160375328) (lf 10182981046450943836164)) (node (lf 1107989974220161190) (lf 1116987273641639980) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338137) (lf 9150666036628746534988) (lf 6510338137) (lf 6510338137)) (node (lf 3490145) (lf 1130525565549002822) (lf 3490145) (lf 3490145))) (node (node (lf 2214846491) (lf 864776894657544220) (lf 7969849220534656024624) (lf 2214846491)) (node (lf 14161633475) (lf 98962758090804) (lf 14161633475) (lf 14161633475)) (node (lf 16175177901) (lf 1103464381204840456) (lf 16175177901) (lf 16175177901)) (node (lf 774711497837576199) (lf 8191093033839028895752) (lf 774711497837576199) (lf 774711497837576199)))) (node (node (node (lf 1335443) (lf 119858982379610) (lf 127552744325132) (lf 1335443)) (node (lf 2751782921) (lf 100066833285160) (lf 2751782921) (lf 2751782921)) (node (lf 7449731147) (lf 126456051843172) (lf 7449731147) (lf 7449731147)) (node (lf 2007261) (lf 1130514567211335702) (lf 2007261) (lf 2007261))) (node (node (lf 385041) (lf 116554004594699) (lf 7969741119849947774998) (lf 385041)) (node (lf 7449468967) (lf 8486313016404165951532) (lf 7449468967) (lf 7449468967)) (node (lf 8120901717) (lf 9150539929242110165056) (lf 8120901717) (lf 8120901717)) (node (lf 3195179) (lf 1130525563401519142) (lf 3195179) (lf 3195179))) (node (node (lf 10256777031044682629126) (lf 756690503197851676) (lf 7453232293481722200100) (lf 10256777031044682629126)) (node (lf 3959775259) (lf 954863188640956468) (lf 3959775259) (lf 3959775259)) (node (lf 15504007331) (lf 1117009263874310228) (lf 15504007331) (lf 15504007331)) (node (lf 3162479) (lf 134706148212846) (lf 3162479) (lf 3162479))) (node (node (lf 999903581552459926) (lf 8486367050803601473564) (lf 7969885257028256448574) (lf 999903581552459926)) (node (lf 116561924366468) (lf 1080962874132430900) (lf 116561924366468) (lf 116561924366468)) (node (lf 110620845065368920025317422) (lf 1103489669972656136) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 92368037249064) (lf 8781415865796572561416) (lf 92368037249064) (lf 92368037249064)))) (node (node (node (lf 11074084997) (lf 9060401210) (lf 1044931879968833548) (lf 11074084997)) (node (lf 1044931881915957412) (lf 8043645199630836695080) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 925793) (lf 105560230330426) (lf 925793) (lf 925793)) (node (lf 3350935) (lf 1103500666297057306) (lf 3350935) (lf 3350935))) (node (node (lf 1187857) (lf 9060515926) (lf 1044946174291296278) (lf 1187857)) (node (lf 106114751733905) (lf 954857684640153644) (lf 106114751733905) (lf 106114751733905)) (node (lf 9224371956933029675210) (lf 9150593972437638709312) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 1130507971886301232) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 8043555121041219354652) (lf 1044953871812329508) (lf 1269787)) (node (lf 4228341791) (lf 1035926877187293236) (lf 4228341791) (lf 4228341791)) (node (lf 135805726957799) (lf 136347495727190) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375481) (lf 5682272789415183171592) (lf 3375481) (lf 3375481))) (node (node (lf 12013854883) (lf 85768618557468) (lf 8191264204709729747014) (lf 12013854883)) (node (lf 729157) (lf 12214681658) (lf 729157) (lf 729157)) (node (lf 132507124957360) (lf 1130485979237498892) (lf 132507124957360) (lf 132507124957360)) (node (lf 864785690750451719) (lf 8781532959386884407304) (lf 864785690750451719) (lf 864785690750451719)))) (node (node (node (lf 1368199) (lf 136347495383051) (lf 1044917586854330388) (lf 1368199)) (node (lf 11544125578) (lf 8855392010868080934952) (lf 11544125578) (lf 11544125578)) (node (lf 46734814781461) (lf 131948912230458) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211535) (lf 134704670638112) (lf 3211535) (lf 3211535))) (node (node (lf 1543675923) (lf 1117012562409111563) (lf 7969849208440028119066) (lf 1543675923)) (node (lf 3557187621) (lf 8855301941074556616748) (lf 3557187621) (lf 3557187621)) (node (lf 1826911) (lf 112157300277324) (lf 1826911) (lf 1826911)) (node (lf 3391829) (lf 1130522266477199422) (lf 3391829) (lf 3391829))) (node (node (lf 1286173) (lf 8486313007608072929308) (lf 1044953871946547238) (lf 1286173)) (node (lf 4362477601) (lf 8043699249423435006004) (lf 4362477601) (lf 4362477601)) (node (lf 132506789404841) (lf 1035951066711900256) (lf 132506789404841) (lf 132506789404841)) (node (lf 123154362793995) (lf 1044919785072312328) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 99517413499043) (lf 774711498777133096) (lf 99517413499043) (lf 99517413499043)) (node (lf 120410282221763) (lf 1008918478931624012) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056403) (lf 1103500665357533196) (lf 2056403) (lf 2056403)) (node (lf 98959939239947) (lf 666609712812425228) (lf 98959939239947) (lf 98959939239947))))) (node (node (node (node (lf 1106053) (lf 1116991672695062580) (lf 7010456379322219577356) (lf 1106053)) (node (lf 127005875298467) (lf 810740299017388072) (lf 127005875298467) (lf 127005875298467)) (node (lf 990904631520952460) (lf 136351656640598) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2039929) (lf 1130534358286712852) (lf 2039929) (lf 2039929))) (node (node (lf 95118293082253) (lf 1080969471201902603) (lf 8191048005539336503318) (lf 95118293082253)) (node (lf 1062946280693907620) (lf 8855473075661373751336) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215151126) (lf 7822338327135587500096) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277089) (lf 138004279885860) (lf 3277089) (lf 3277089))) (node (node (lf 14295408787) (lf 1080990363466727526) (lf 891820483057057824) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 1008900881242652716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457315872) (lf 116555346788436) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424613) (lf 1130534361642156102) (lf 3424613) (lf 3424613))) (node (node (lf 2080595991) (lf 981870486714007580) (lf 1044942877501194288) (lf 2080595991)) (node (lf 6778626117) (lf 1116991671688151092) (lf 6778626117) (lf 6778626117)) (node (lf 62129856929895) (lf 134699301470216) (lf 62129856929895) (lf 62129856929895)) (node (lf 810740301231980584) (lf 6494001586253917896712) (lf 810740301231980584) (lf 810740301231980584)))) (node (node (node (lf 1089541) (lf 126456052113510) (lf 7305649320498383061004) (lf 1089541)) (node (lf 3288670217) (lf 918826688061063208) (lf 3288670217) (lf 3288670217)) (node (lf 13893198023) (lf 1080990366620844134) (lf 13893198023) (lf 13893198023)) (node (lf 210014640652382) (lf 1130534358420930582) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 385055) (lf 116557293060180) (lf 7969786155846221561878) (lf 385055)) (node (lf 62125695672361) (lf 100067101327404) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711885013) (lf 1035933474257289280) (lf 16711885013) (lf 16711885013)) (node (lf 3211569) (lf 1130534359494672422) (lf 3211569) (lf 3211569))) (node (node (lf 12282224791) (lf 756690505076899868) (lf 8781397866791225835556) (lf 12282224791)) (node (lf 483373) (lf 100067638542388) (lf 483373) (lf 483373)) (node (lf 1603336999258325028) (lf 1008926169741606998) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342703) (lf 5682227753418909384712) (lf 3342703) (lf 3342703))) (node (node (lf 10625756967207516225564) (lf 8043699236229295472668) (lf 1044953873557159998) (lf 10625756967207516225564)) (node (lf 127007486173379) (lf 9150620987438333214772) (lf 127007486173379) (lf 127007486173379)) (node (lf 16108085454) (lf 1103492968507588616) (lf 16108085454) (lf 16108085454)) (node (lf 1035920282600914984) (lf 1044931879700398088) (lf 1035920282600914984) (lf 1035920282600914984)))) (node (node (node (lf 13221601413) (lf 119856096297018) (lf 7453367388276404027404) (lf 13221601413)) (node (lf 1400875) (lf 864783494545932328) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 112155958018106) (lf 1728595) (lf 1728595)) (node (lf 3383707) (lf 1130534358689366042) (lf 3383707) (lf 3383707))) (node (node (lf 139277) (lf 9060565078) (lf 747682203089240090) (lf 139277)) (node (lf 864788446778294416) (lf 94564711350316) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 9224371956382669815962) (lf 1035933474525855808) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3457353) (lf 1130514568956166192) (lf 3457353) (lf 3457353))) (node (node (lf 50031738707987) (lf 774704904928591900) (lf 7969786164642314584102) (lf 50031738707987)) (node (lf 12886466718) (lf 7527136372163099492404) (lf 12886466718) (lf 12886466718)) (node (lf 128108608413863) (lf 8486511200076538052698) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473785) (lf 7231799291609604079624) (lf 3473785) (lf 3473785))) (node (node (lf 8338730055520019054755) (lf 9150566931048665137180) (lf 1044953874094030918) (lf 8338730055520019054755)) (node (lf 1477229060987322376) (lf 954868686333313088) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 811091) (lf 137998104789004) (lf 811091) (lf 811091)) (node (lf 981879282806915079) (lf 1044943974328483848) (lf 981879282806915079) (lf 981879282806915079)))) (node (node (node (lf 9731907717) (lf 105562176667712) (lf 738671705165398036) (lf 9731907717)) (node (lf 26941055131685) (lf 92365688324136) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531270608053633044) (lf 1035947767908483130) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326223) (lf 16846225440) (lf 3326223) (lf 3326223))) (node (node (lf 10403094675) (lf 1035951066443415563) (lf 8191237158922709663770) (lf 10403094675)) (node (lf 3557072917) (lf 8043699245025388494892) (lf 3557072917) (lf 3557072917)) (node (lf 6376087639) (lf 981896875664425036) (lf 6376087639) (lf 6376087639)) (node (lf 3359063) (lf 1103490773510832196) (lf 3359063) (lf 3359063))) (node (node (lf 15944730714125) (lf 100066027585564) (lf 1044931881982099498) (lf 15944730714125)) (node (lf 12953567408) (lf 918833287144243252) (lf 12953567408) (lf 12953567408)) (node (lf 1117024664621465768) (lf 9150666047623862812768) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 85765799510027) (lf 882780298318970888) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 99517413499013) (lf 8043555127638289121320) (lf 99517413499013) (lf 99517413499013)) (node (lf 981897982156300426) (lf 1080976072969683020) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1728691) (lf 1103512759985618956) (lf 1728691) (lf 1728691)) (node (lf 864790093830291508) (lf 6493920523659648335884) (lf 864790093830291508) (lf 864790093830291508)))))) (node (node (node (node (node (lf 286725) (lf 98961818288139) (lf 7969660049559096819724) (lf 286725)) (node (lf 810742502000967812) (lf 9150359772062875484200) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5167996941) (lf 116560447176788) (lf 5167996941) (lf 5167996941)) (node (lf 2023543) (lf 1130493676355878932) (lf 2023543) (lf 2023543))) (node (node (lf 221195) (lf 1008911878707740736) (lf 8191120062033862934548) (lf 221195)) (node (lf 3288703013) (lf 981877084857778216) (lf 3288703013) (lf 3288703013)) (node (lf 9003002018649834406036) (lf 1035951066443415610) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211543) (lf 1103478676735262756) (lf 3211543) (lf 3211543))) (node (node (lf 14161207443) (lf 126452897726564) (lf 1071984264998666266) (lf 14161207443)) (node (lf 134152566636692) (lf 8265096202707324796972) (lf 134152566636692) (lf 134152566636692)) (node (lf 123160269373646) (lf 1008918473831350348) (lf 123160269373646) (lf 123160269373646)) (node (lf 3359067) (lf 134705745264708) (lf 3359067) (lf 3359067))) (node (node (lf 121506572230797) (lf 981884784794615836) (lf 1044943976610185258) (lf 121506572230797)) (node (lf 13356277955) (lf 954862083760619572) (lf 13356277955) (lf 13356277955)) (node (lf 61030076801099) (lf 1117019159479009382) (lf 61030076801099) (lf 61030076801099)) (node (lf 981870490002604060) (lf 6125057697579801018376) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1138823) (lf 105565330604039) (lf 738667307118886924) (lf 1138823)) (node (lf 1035927981061849222) (lf 918834390816620584) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 1080983769551077466) (lf 1695823) (lf 1695823)) (node (lf 136905708437720) (lf 1130494776001740822) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 112711552835717) (lf 112156897542155) (lf 127553415413782) (lf 112711552835717)) (node (lf 3288719399) (lf 7084360466799689891884) (lf 3288719399) (lf 3288719399)) (node (lf 5973401685) (lf 9150503900445091135552) (lf 5973401685) (lf 5973401685)) (node (lf 3309861) (lf 1130500274633703462) (lf 3309861) (lf 3309861))) (node (node (lf 14295408773) (lf 136347495776263) (lf 999917870841004064) (lf 14295408773)) (node (lf 171528109326376) (lf 1116987273641754668) (lf 171528109326376) (lf 171528109326376)) (node (lf 15101313240) (lf 1008922871475208276) (lf 15101313240) (lf 15101313240)) (node (lf 3424615) (lf 1103503968992739416) (lf 3424615) (lf 3424615))) (node (node (lf 6375858207) (lf 1080949679992553500) (lf 8781623053369664536624) (lf 6375858207)) (node (lf 117111747289283) (lf 1008905279289163828) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584211023) (lf 1130494775062216712) (lf 7584211023) (lf 7584211023)) (node (lf 954855489039663144) (lf 8191102041038283653128) (lf 954855489039663144) (lf 954855489039663144)))) (node (node (node (lf 1409392645) (lf 136351656640523) (lf 7010528436916257636364) (lf 1409392645)) (node (lf 128104984289447) (lf 1035920280117526568) (lf 128104984289447) (lf 128104984289447)) (node (lf 16040845519) (lf 918839882200645690) (lf 16040845519) (lf 16040845519)) (node (lf 3219847) (lf 1130496975293464602) (lf 3219847) (lf 3219847))) (node (node (lf 1695889) (lf 1117009264881107028) (lf 7305793441184017317910) (lf 1695889)) (node (lf 91882494649641645491159056) (lf 1008906383632629804) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1558297154224275530) (lf 981890278594658368) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211577) (lf 1103490771766001706) (lf 3211577) (lf 3211577))) (node (node (lf 14563844233) (lf 8855193845887406506012) (lf 7305793448880598712356) (lf 14563844233)) (node (lf 434221) (lf 864790088797077556) (lf 434221) (lf 434221)) (node (lf 13208400242012121219142) (lf 1117012562409111638) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3482023) (lf 7305541231908302716936) (lf 3482023) (lf 3482023))) (node (node (lf 2885984291) (lf 954848888681562140) (lf 1044943978355015748) (lf 2885984291)) (node (lf 1035941177349128326) (lf 112162400469050) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 202317723713584) (lf 1130525561388253192) (lf 202317723713584) (lf 202317723713584)) (node (lf 810742494416699399) (lf 1044939576281907208) (lf 810742494416699399) (lf 810742494416699399)))) (node (node (node (lf 1105927) (lf 9328951354) (lf 7969885229540465754124) (lf 1105927)) (node (lf 58827831861283) (lf 8265060171711282511912) (lf 58827831861283) (lf 58827831861283)) (node (lf 14698586323) (lf 1008922871206674490) (lf 14698586323) (lf 14698586323)) (node (lf 3293449) (lf 134701985955872) (lf 3293449) (lf 3293449))) (node (node (lf 270353) (lf 1008926169741606923) (lf 6272640667264605274138) (lf 270353)) (node (lf 3959857203) (lf 7822284272944942678060) (lf 3959857203) (lf 3959857203)) (node (lf 15101305045) (lf 9150666030031676768320) (lf 15101305045) (lf 15101305045)) (node (lf 3375437) (lf 1103512762401538096) (lf 3375437) (lf 3375437))) (node (node (lf 120407194837147) (lf 7084360458003596869660) (lf 7305793449980110340134) (lf 120407194837147)) (node (lf 4362592305) (lf 864790091213045812) (lf 4362592305) (lf 4362592305)) (node (lf 9076870068535266394310) (lf 1035947768177016922) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359103) (lf 693629111553441800) (lf 3359103) (lf 3359103))) (node (node (lf 55528894308389) (lf 1035913683316555804) (lf 1044953874362466378) (lf 55528894308389)) (node (lf 58829979607107) (lf 1035933479626129472) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007251) (lf 1130496974353940492) (lf 2007251) (lf 2007251)) (node (lf 94565113888779) (lf 1044953869933281288) (lf 94565113888779) (lf 94565113888779))))) (node (node (node (node (lf 155659) (lf 98962757812235) (lf 6272568601973985820684) (lf 155659)) (node (lf 88859811084653856798556166) (lf 7527082322370501181480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793849541) (lf 1117009268035223636) (lf 121509793849541) (lf 121509793849541)) (node (lf 974951) (lf 1130507970007253012) (lf 974951) (lf 974951))) (node (node (lf 1269899) (lf 105559827677195) (lf 1044942875622146068) (lf 1269899)) (node (lf 130304007577771) (lf 1008898682622050344) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232775721031) (lf 7114358842) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162395) (lf 1130511269615927332) (lf 3162395) (lf 3162395))) (node (node (lf 1220629) (lf 131950455947364) (lf 1071947978161569824) (lf 1220629)) (node (lf 105015642742935) (lf 94564711579692) (lf 105015642742935) (lf 105015642742935)) (node (lf 123160269275294) (lf 1117004865827799116) (lf 123160269275294) (lf 123160269275294)) (node (lf 3318163) (lf 1103492972668338246) (lf 3318163) (lf 3318163))) (node (node (lf 990878240020267148) (lf 100066027978780) (lf 8781650071668893925418) (lf 990878240020267148)) (node (lf 13624729795) (lf 9150539922645040398388) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545428901930) (lf 1130480481410842632) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 1080949681536499740) (lf 7305649318299359805448) (lf 1080949681536499740) (lf 1080949681536499740)))) (node (node (node (lf 1204363) (lf 112162400985164) (lf 882782497342226444) (lf 1204363)) (node (lf 22542605918217) (lf 1008906383364194344) (lf 22542605918217) (lf 22542605918217)) (node (lf 909391) (lf 123157516992608) (lf 909391) (lf 909391)) (node (lf 2056429) (lf 1130511268676403222) (lf 2056429) (lf 2056429))) (node (node (lf 7527046280383705464964) (lf 1117004866834595916) (lf 6272640665065582018582) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 8043591158634331406380) (lf 4228243499) (lf 4228243499)) (node (lf 8120901719) (lf 8486457142587358347328) (lf 8120901719) (lf 8120901719)) (node (lf 3260711) (lf 1103490771497566246) (lf 3260711) (lf 3260711))) (node (node (lf 7822230220957683957892) (lf 6346436651858344083484) (lf 6272640672762163413028) (lf 7822230220957683957892)) (node (lf 1405189058732654632) (lf 100067638198324) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 7181475939) (lf 9150593983432754987092) (lf 7181475939) (lf 7181475939)) (node (lf 3441003) (lf 1130534362850115672) (lf 3441003) (lf 3441003))) (node (node (lf 12819095703) (lf 8043645193033766928412) (lf 7969876249829001691198) (lf 12819095703)) (node (lf 112163408068740) (lf 9150593965840568942644) (lf 112163408068740) (lf 112163408068740)) (node (lf 7449960495) (lf 1130500272620437512) (lf 7449960495) (lf 7449960495)) (node (lf 981877087072370728) (lf 7305676339897124077576) (lf 981877087072370728) (lf 981877087072370728)))) (node (node (node (lf 4630683653) (lf 112155286781963) (lf 8191120057635816423436) (lf 4630683653)) (node (lf 128104447385737) (lf 7527136365566029725736) (lf 128104447385737) (lf 128104447385737)) (node (lf 794701) (lf 1008911876090232890) (lf 794701) (lf 794701)) (node (lf 3285391) (lf 1103490770692259866) (lf 3285391) (lf 3285391))) (node (node (lf 1695879) (lf 123154362794070) (lf 7969885235038023893014) (lf 1695879)) (node (lf 106114751766673) (lf 1080963977670688812) (lf 106114751766673) (lf 106114751766673)) (node (lf 12765570287405265141786) (lf 8486511185782886891584) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162431) (lf 1130525563669954602) (lf 3162431) (lf 3162431))) (node (node (lf 118757323341960) (lf 7084324429206577840156) (lf 7969885242734605287460) (lf 118757323341960)) (node (lf 35738356244527) (lf 981883680853540916) (lf 35738356244527) (lf 35738356244527)) (node (lf 131407277777123) (lf 1080987063388209238) (lf 131407277777123) (lf 131407277777123)) (node (lf 3473779) (lf 8781280757807751200776) (lf 3473779) (lf 3473779))) (node (node (lf 12013838499) (lf 8855392004271011168284) (lf 1044953873959813188) (lf 12013838499)) (node (lf 729159) (lf 123157516910650) (lf 729159) (lf 729159)) (node (lf 132507124990184) (lf 1130534357481406472) (lf 132507124990184) (lf 132507124990184)) (node (lf 100067101212679) (lf 7969876220142187741192) (lf 100067101212679) (lf 100067101212679)))) (node (node (node (lf 581639) (lf 9329000506) (lf 1044953870201716748) (lf 581639)) (node (lf 90068884532267569981440010) (lf 8265096200508301541416) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698569875) (lf 123151745466426) (lf 14698569875) (lf 14698569875)) (node (lf 3260685) (lf 134703462531104) (lf 3260685) (lf 3260685))) (node (node (lf 11879456905) (lf 1035947770391609434) (lf 8191120065332397817882) (lf 11879456905)) (node (lf 12282388643) (lf 864785693166534700) (lf 12282388643) (lf 12282388643)) (node (lf 14832803997) (lf 981896874993303628) (lf 14832803997) (lf 14832803997)) (node (lf 3211601) (lf 1130512370872401982) (lf 3211601) (lf 3211601))) (node (node (lf 981871590655615114) (lf 8043591149838238384156) (lf 7969903258232626429990) (lf 981871590655615114)) (node (lf 35738356162593) (lf 9150449850652492824628) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870068535266164902) (lf 123152416669792) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473791) (lf 7305604282303086018568) (lf 3473791) (lf 3473791))) (node (node (lf 88255274414891845003001860) (lf 9150666010240467468316) (lf 1071984269159415896) (lf 88255274414891845003001860)) (node (lf 99740291233317385788735498) (lf 954875283403079756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023635) (lf 1103490769752735756) (lf 2023635) (lf 2023635)) (node (lf 100067638149127) (lf 1071984263790706696) (lf 100067638149127) (lf 100067638149127))))) (node (node (node (node (lf 548883) (lf 98963160465419) (lf 6051225687487578062860) (lf 548883)) (node (lf 100616656707747) (lf 8264952085320225423400) (lf 100616656707747) (lf 100616656707747)) (node (lf 121509793800333) (lf 126456051843158) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130743) (lf 1130514567077117972) (lf 16712130743) (lf 16712130743))) (node (node (lf 80999653353768227677749252) (lf 105560230330375) (lf 693636808134836246) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 1080956277062664232) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641470487) (lf 131948912394298) (lf 52232641470487) (lf 52232641470487)) (node (lf 3178785) (lf 1103500666968145956) (lf 3178785) (lf 3178785))) (node (node (lf 10182981059645083369476) (lf 136348770959460) (lf 882809985133166624) (lf 10182981059645083369476)) (node (lf 1107989974220161174) (lf 8265123224305089069100) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332690018337) (lf 981901273039814740) (lf 53332690018337) (lf 53332690018337)) (node (lf 3514795) (lf 134705745281094) (lf 3514795) (lf 3514795))) (node (node (lf 2214846487) (lf 918820090991296540) (lf 8191210149419573297200) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 1035926877187522612) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906480301) (lf 1130485978969063432) (lf 15906480301) (lf 15906480301)) (node (lf 774711503944515624) (lf 1044925282630533128) (lf 774711503944515624) (lf 774711503944515624)))) (node (node (node (lf 1597587) (lf 123157517230176) (lf 6125057699778824273932) (lf 1597587)) (node (lf 3288670245) (lf 1080963977402253352) (lf 3288670245) (lf 3288670245)) (node (lf 6375989319) (lf 131953610063972) (lf 6375989319) (lf 6375989319)) (node (lf 1941725) (lf 1130525562327777302) (lf 1941725) (lf 1941725))) (node (node (lf 647185) (lf 981901273039798283) (lf 8781397859094644441110) (lf 647185)) (node (lf 7449600047) (lf 810742498040643628) (lf 7449600047) (lf 7449600047)) (node (lf 8120967257) (lf 981890277923536960) (lf 8120967257) (lf 8120967257)) (node (lf 3244331) (lf 134705745018918) (lf 3244331) (lf 3244331))) (node (node (lf 1252047977422446598) (lf 7084306414808068325404) (lf 7969741127546529169444) (lf 1252047977422446598)) (node (lf 34638576050203) (lf 100067638427700) (lf 34638576050203) (lf 34638576050203)) (node (lf 55531981545509) (lf 1035944469642133588) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211631) (lf 138004683096174) (lf 3211631) (lf 3211631))) (node (node (lf 53330676293661) (lf 864776897476165660) (lf 8191246185913173721150) (lf 53330676293661)) (node (lf 1630279) (lf 1116991671688265780) (lf 1630279) (lf 1630279)) (node (lf 132507192058063) (lf 1130511267736879112) (lf 132507192058063) (lf 132507192058063)) (node (lf 92365687947275) (lf 7231916385199915925512) (lf 92365687947275) (lf 92365687947275)))) (node (node (node (lf 13221568645) (lf 5771837451) (lf 7231979437793722482700) (lf 13221568645)) (node (lf 1044928033423917192) (lf 8265006128515753967656) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 794641) (lf 1080969471201902650) (lf 794641) (lf 794641)) (node (lf 3449251) (lf 1130522264061280282) (lf 3449251) (lf 3449251))) (node (node (lf 1140957193) (lf 126452897726550) (lf 1044957169407737878) (lf 1140957193)) (node (lf 132504104607913) (lf 94563771826220) (lf 132504104607913) (lf 132504104607913)) (node (lf 9224371956933029675162) (lf 1035933474257403968) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211591) (lf 1103489672657010736) (lf 3211591) (lf 3211591))) (node (node (lf 50029725442067) (lf 8264916049926136627228) (lf 1044957170347261988) (lf 50029725442067)) (node (lf 11732417495893935505438) (lf 98963160514612) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 131407277777095) (lf 131948912394326) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408249) (lf 675614713043927048) (lf 3408249) (lf 3408249))) (node (node (lf 15235080355) (lf 1080949679992782876) (lf 1044946177512521798) (lf 15235080355)) (node (lf 565257) (lf 131953610063930) (lf 565257) (lf 565257)) (node (lf 132506990739632) (lf 1103466580496564236) (lf 132506990739632) (lf 132506990739632)) (node (lf 864785690750451723) (lf 7453376393276635529224) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 1630343) (lf 918839882200645643) (lf 6051225691885624573972) (lf 1630343)) (node (lf 94569476931722) (lf 9150539916047970631720) (lf 94569476931722) (lf 94569476931722)) (node (lf 1531272257522516036) (lf 136347495612474) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3244303) (lf 134705073340448) (lf 3244303) (lf 3244303))) (node (node (lf 1812111379) (lf 123154362826848) (lf 8191210137324945391642) (lf 1812111379)) (node (lf 434213) (lf 9150449846254446313516) (lf 434213) (lf 434213)) (node (lf 53332690034775) (lf 1080976068271849548) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424597) (lf 1130525565012131902) (lf 3424597) (lf 3424597))) (node (node (lf 18143888236565) (lf 810733701947621404) (lf 8781623047872106397734) (lf 18143888236565)) (node (lf 12953567408) (lf 8265060178308352278580) (lf 12953567408) (lf 12953567408)) (node (lf 136904835915945) (lf 9150621011627589025888) (lf 136904835915945) (lf 136904835915945)) (node (lf 756690508365234204) (lf 8781343808202534502408) (lf 756690508365234204) (lf 756690508365234204))) (node (node (lf 99517413531813) (lf 7084324435803647606824) (lf 99517413531813) (lf 99517413531813)) (node (lf 120410416439491) (lf 112162400665676) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056371) (lf 1130525561656688652) (lf 2056371) (lf 2056371)) (node (lf 98965375107124) (lf 6051198665889813790732) (lf 98965375107124) (lf 98965375107124))))) (node (node (node (node (lf 1138821) (lf 1116991671687872523) (lf 7231817308207136849932) (lf 1138821)) (node (lf 819747502366670982) (lf 8855247895680004816936) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1062962225558880396) (lf 1008926175513018458) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 206716307161176) (lf 1130488178931875862) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 112710479126669) (lf 1116998269764829248) (lf 1044919786011836438) (lf 112710479126669)) (node (lf 1062946280693907596) (lf 1080956277062713384) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511405016791359471638) (lf 918839882871832640) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326241) (lf 1103512761596231716) (lf 3326241) (lf 3326241))) (node (node (lf 10537312389) (lf 1080990361923141643) (lf 127556502716448) (lf 10537312389)) (node (lf 4362510377) (lf 8486511174787770613804) (lf 4362510377) (lf 4362510377)) (node (lf 123710025212121) (lf 1080980466318360660) (lf 123710025212121) (lf 123710025212121)) (node (lf 3457381) (lf 1103500669518282826) (lf 3457381) (lf 3457381))) (node (node (lf 4228112411) (lf 1008892084880883740) (lf 7969885249331675054128) (lf 4228112411)) (node (lf 6778691653) (lf 8265123228703135580212) (lf 6778691653) (lf 6778691653)) (node (lf 7584211051) (lf 137997836353544) (lf 7584211051) (lf 7584211051)) (node (lf 100066833522728) (lf 7231871349203642138632) (lf 100066833522728) (lf 100066833522728)))) (node (node (node (lf 872488965) (lf 12214919274) (lf 1044925282898968588) (lf 872488965)) (node (lf 97318121824421) (lf 954855485616898088) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972619) (lf 1117019163639873638) (lf 14966972619) (lf 14966972619)) (node (lf 210014640652350) (lf 134700509429786) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 81605370723245044590002182) (lf 1035944471588290644) (lf 1044931880639922198) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 864791195556511788) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711950553) (lf 105560230510656) (lf 16711950553) (lf 16711950553)) (node (lf 3244337) (lf 1130500274902138922) (lf 3244337) (lf 3244337))) (node (node (lf 819742003734659206) (lf 8043537106642709839900) (lf 1044928583044513828) (lf 819742003734659206)) (node (lf 483357) (lf 1035927981933772852) (lf 483357) (lf 483357)) (node (lf 1603336999258325028) (lf 119853479051350) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375473) (lf 630578716770140168) (lf 3375473) (lf 3375473))) (node (node (lf 10625756967207516225552) (lf 8265060165114212745244) (lf 1044957172092092478) (lf 10625756967207516225552)) (node (lf 113263053914246) (lf 1080962874132480052) (lf 113263053914246) (lf 113263053914246)) (node (lf 131957436235982) (lf 1130514566271811592) (lf 131957436235982) (lf 131957436235982)) (node (lf 92368305733672) (lf 7231979435594699227144) (lf 92368305733672) (lf 92368305733672)))) (node (node (node (lf 11074183301) (lf 123151745236999) (lf 7969876222341210996748) (lf 11074183301)) (node (lf 32438747504683) (lf 8855301938875533361192) (lf 32438747504683) (lf 32438747504683)) (node (lf 5839167571) (lf 981896874993221690) (lf 5839167571) (lf 5839167571)) (node (lf 3178761) (lf 134701180551200) (lf 3178761) (lf 3178761))) (node (node (lf 2214731785) (lf 7114244107) (lf 855768595756744730) (lf 2214731785)) (node (lf 1080961228892078224) (lf 1035922479140782124) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 15101305051) (lf 8855473088855513284672) (lf 15101305051) (lf 15101305051)) (node (lf 3162443) (lf 1103500667773452336) (lf 3162443) (lf 3162443))) (node (node (lf 85231410240267290920763402) (lf 8855211860285916020764) (lf 1044931881713664038) (lf 85231410240267290920763402)) (node (lf 105565935550622) (lf 7822284277342989189172) (lf 105565935550622) (lf 105565935550622)) (node (lf 127008828350631) (lf 1008926170412744794) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506553) (lf 7305586267904576503816) (lf 3506553) (lf 3506553))) (node (node (lf 1351717) (lf 1008892085552283676) (lf 8781623065464292442182) (lf 1351717)) (node (lf 1663051) (lf 105565330784320) (lf 1663051) (lf 1663051)) (node (lf 1666396739890462770) (lf 1103472078054785036) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 981879286095626284) (lf 8781541966586139164680) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 11342520453) (lf 105558888153099) (lf 855765297221861396) (lf 11342520453)) (node (lf 3288703019) (lf 92366090977320) (lf 3288703019) (lf 3288703019)) (node (lf 1531272257522401300) (lf 119853881704506) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3178773) (lf 138004682096672) (lf 3178773) (lf 3178773))) (node (node (lf 12013707411) (lf 123154631311456) (lf 1044942876024799258) (lf 12013707411)) (node (lf 99517816152213) (lf 918828888695078956) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376054863) (lf 981896876067078220) (lf 6376054863) (lf 6376054863)) (node (lf 3408215) (lf 1130512371275055172) (lf 3408215) (lf 3408215))) (node (node (lf 18143888187405) (lf 864791194482769948) (lf 7231979454286396899370) (lf 18143888187405)) (node (lf 1581232) (lf 8855355988668131672116) (lf 1581232) (lf 1581232)) (node (lf 131957033582760) (lf 1080990361923141732) (lf 131957033582760) (lf 131957033582760)) (node (lf 85771235573788) (lf 891787497707929608) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 6641602578041397330052) (lf 8264916056523206393896) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 981896882577490058) (lf 1117004869988712524) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9224480056518695862450) (lf 1130534357749841932) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 918833285130780683) (lf 7010429357724455305228) (lf 918833285130780683) (lf 918833285130780683)))))) (node (node (node (node (node (lf 548869) (lf 98965375336500) (lf 8191020978444014092300) (lf 548869)) (node (lf 810742502202318980) (lf 819754099502645288) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 42336231399437) (lf 1035944474742407252) (lf 42336231399437) (lf 42336231399437)) (node (lf 991351) (lf 1130494775867523092) (lf 991351) (lf 991351))) (node (node (lf 352267) (lf 1008911876090232843) (lf 1044928581970771988) (lf 352267)) (node (lf 26941055082509) (lf 9150566937645734903848) (lf 26941055082509) (lf 26941055082509)) (node (lf 9002984002601856041108) (lf 123152416636986) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227927) (lf 1130500274499485732) (lf 3227927) (lf 3227927))) (node (node (lf 12013756563) (lf 126450683117579) (lf 127554354970656) (lf 12013756563)) (node (lf 105015642841255) (lf 954857685714108460) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008928926708908190) (lf 9150593979034708475980) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391835) (lf 138004280148036) (lf 3391835) (lf 3391835))) (node (node (lf 86321998758028) (lf 1008906382558887964) (lf 8781541985277836836906) (lf 86321998758028)) (node (lf 13624713411) (lf 8486457135990288580660) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 9150666050922397696102) (lf 61030076604459) (lf 61030076604459)) (node (lf 1008892087498440732) (lf 6272631650169745866760) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 1204359) (lf 105565331185728) (lf 747674506507845644) (lf 1204359)) (node (lf 1384489) (lf 954863187835650088) (lf 1384489) (lf 1384489)) (node (lf 647243) (lf 1117012566570106970) (lf 647243) (lf 647243)) (node (lf 1121531563521933528) (lf 1130496975025029142) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 112711552966797) (lf 1035940071326973963) (lf 7231862349700968775702) (lf 112711552966797)) (node (lf 4228259887) (lf 7527082324569524437036) (lf 4228259887) (lf 4228259887)) (node (lf 66526426882133) (lf 954868679890862144) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162407) (lf 1130507971215212582) (lf 3162407) (lf 3162407))) (node (node (lf 14295670933) (lf 136347495776267) (lf 127557845057568) (lf 14295670933)) (node (lf 171531867521076) (lf 1035922479409578028) (lf 171531867521076) (lf 171531867521076)) (node (lf 15101296856) (lf 8486511196778003169364) (lf 15101296856) (lf 15101296856)) (node (lf 3457383) (lf 134705745428568) (lf 3457383) (lf 3457383))) (node (node (lf 10671579287) (lf 1116978477548388380) (lf 1044957171152568368) (lf 10671579287)) (node (lf 117111747289221) (lf 8486511179185817124916) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449960551) (lf 1103475376321282056) (lf 7449960551) (lf 7449960551)) (node (lf 954855489308098600) (lf 1044926382142177288) (lf 954855489308098600) (lf 954855489308098600)))) (node (node (node (lf 2483134469) (lf 105557411708935) (lf 7231889365801174908940) (lf 2483134469)) (node (lf 128104447402121) (lf 92366090747944) (lf 128104447402121) (lf 128104447402121)) (node (lf 1071978770998051014) (lf 954868679756480570) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3227907) (lf 1130500273828397082) (lf 3227907) (lf 3227907))) (node (node (lf 1302667) (lf 1117009263874179083) (lf 7969876227838769135638) (lf 1302667)) (node (lf 106114751766697) (lf 100067101671468) (lf 106114751766697) (lf 106114751766697)) (node (lf 1558297154224275482) (lf 981890278997311552) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227961) (lf 1130512369530224682) (lf 3227961) (lf 3227961))) (node (node (lf 10067542152) (lf 6641602571436743295004) (lf 8191237164420267802660) (lf 10067542152)) (node (lf 434205) (lf 918833285130829876) (lf 434205) (lf 434205)) (node (lf 13208400242012121219110) (lf 123152013983830) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359091) (lf 7453115184498247565320) (lf 3359091) (lf 3359091))) (node (node (lf 2886000675) (lf 8265096193911231774748) (lf 7969903274725300846660) (lf 2886000675)) (node (lf 581701) (lf 116560447045690) (lf 581701) (lf 581701)) (node (lf 132507192107185) (lf 134705744773128) (lf 132507192107185) (lf 132507192107185)) (node (lf 810742499986800684) (lf 8781505937789120135176) (lf 810742499986800684) (lf 810742499986800684)))) (node (node (node (lf 73735) (lf 126450682773515) (lf 1044943974596919308) (lf 73735)) (node (lf 90067113590792198824411146) (lf 918826689671823400) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916739) (lf 116554944118842) (lf 14295916739) (lf 14295916739)) (node (lf 3178765) (lf 138000520839200) (lf 3178765) (lf 3178765))) (node (node (lf 401425) (lf 1008926172627337306) (lf 7231871359099246788634) (lf 401425)) (node (lf 12282405043) (lf 864785692227010604) (lf 12282405043) (lf 12282405043)) (node (lf 15101305037) (lf 954875278302806092) (lf 15101305037) (lf 15101305037)) (node (lf 3440973) (lf 1130534360165761072) (lf 3440973) (lf 3440973))) (node (node (lf 120407060603027) (lf 7527082315773431414812) (lf 7969876236634862157862) (lf 120407060603027)) (node (lf 4362592289) (lf 8486367063997741006900) (lf 4362592289) (lf 4362592289)) (node (lf 9076870068535266394278) (lf 8855473103149164445786) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3383707) (lf 6051225685288554807304) (lf 3383707) (lf 3383707))) (node (node (lf 55528894341157) (lf 8855473069064303984668) (lf 1044957172897398858) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 105565330948160) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 1130500272888872972) (lf 2007219) (lf 2007219)) (node (lf 94567328989228) (lf 8781623031379431981064) (lf 94567328989228) (lf 94567328989228))))) (node (node (node (node (lf 286731) (lf 98965375451188) (lf 7453160222693544607756) (lf 286731)) (node (lf 10847144904496058220550) (lf 7822230227550390878248) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130305886871749) (lf 119858981978198) (lf 130305886871749) (lf 130305886871749)) (node (lf 974935) (lf 1103489670777962516) (lf 974935) (lf 974935))) (node (node (lf 1400971) (lf 105562445217856) (lf 8191264177221939052564) (lf 1400971)) (node (lf 95119232770189) (lf 8855446054063609479208) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775720983) (lf 131948912345146) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195163) (lf 1103490771363348516) (lf 3195163) (lf 3195163))) (node (node (lf 46732801187861) (lf 131948912345099) (lf 972874282441244704) (lf 46732801187861)) (node (lf 135802505322647) (lf 94565114232876) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610177917086) (lf 9150621000632472748108) (lf 122610177917086) (lf 122610177917086)) (node (lf 3408225) (lf 1130514570432561222) (lf 3408225) (lf 3408225))) (node (node (lf 120956816359564) (lf 1080963976596946972) (lf 1071984266072408106) (lf 120956816359564)) (node (lf 14161600707) (lf 981883680853770292) (lf 14161600707) (lf 14161600707)) (node (lf 1630361895557480490) (lf 1103463281693196296) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1116978478555529244) (lf 7453223270889304653832) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 1335435) (lf 116560447463508) (lf 891789696731185164) (lf 1335435)) (node (lf 3288670247) (lf 100066833236008) (lf 3288670247) (lf 3288670247)) (node (lf 5302214727) (lf 1080987068085960800) (lf 5302214727) (lf 5302214727)) (node (lf 2056413) (lf 1103490770423824406) (lf 2056413) (lf 2056413))) (node (node (lf 7527046286980976582794) (lf 1117004867103031372) (lf 7305658333195195957270) (lf 7527046286980976582794)) (node (lf 7449468971) (lf 8264952087519248678956) (lf 7449468971) (lf 7449468971)) (node (lf 6510288981) (lf 954868681233039424) (lf 6510288981) (lf 6510288981)) (node (lf 3309863) (lf 1130512369261789222) (lf 3309863) (lf 3309863))) (node (node (lf 1237015) (lf 6641584557038233780252) (lf 6494001601647080685604) (lf 1237015)) (node (lf 4228341803) (lf 864791196093382708) (lf 4228341803) (lf 4228341803)) (node (lf 7181492323) (lf 116555346903124) (lf 7181492323) (lf 7181492323)) (node (lf 3457387) (lf 138004280361054) (lf 3457387) (lf 3457387))) (node (node (lf 14966579351) (lf 8265006121918684200988) (lf 8191237178713918963774) (lf 14966579351)) (node (lf 116561454579844) (lf 1035926877187637300) (lf 116561454579844) (lf 116561454579844)) (node (lf 7449927759) (lf 1103486371437723656) (lf 7449927759) (lf 7449927759)) (node (lf 1008898684568207400) (lf 7969759126551875895304) (lf 1008898684568207400) (lf 1008898684568207400)))) (node (node (node (lf 9463472261) (lf 116557292929082) (lf 1044928581433901068) (lf 9463472261)) (node (lf 128104984289417) (lf 7822284270745919422504) (lf 128104984289417) (lf 128104984289417)) (node (lf 925773) (lf 105559827677242) (lf 925773) (lf 925773)) (node (lf 3293443) (lf 1130512368456482842) (lf 3293443) (lf 3293443))) (node (node (lf 1695903) (lf 123151745466379) (lf 8191246163922941165590) (lf 1695903)) (node (lf 132504104607917) (lf 1116992774689718316) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610245066907) (lf 1008911876761583680) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244351) (lf 138004279935018) (lf 3244351) (lf 3244351))) (node (node (lf 14496743560) (lf 7527046286976412385308) (lf 8781541981979301953572) (lf 14496743560)) (node (lf 4362592315) (lf 1008905279020417076) (lf 4362592315) (lf 4362592315)) (node (lf 128108608643271) (lf 1117015860944044118) (lf 128108608643271) (lf 128108608643271)) (node (lf 3506547) (lf 7231790284410349322248) (lf 3506547) (lf 3506547))) (node (node (lf 15235063971) (lf 9150539909450900865052) (lf 1044957172494745668) (lf 15235063971)) (node (lf 581641) (lf 12214632506) (lf 581641) (lf 581641)) (node (lf 1085498367919587504) (lf 1103463281961631756) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 94561892663307) (lf 8191237149027105013768) (lf 94561892663307) (lf 94561892663307)))) (node (node (node (lf 1122439) (lf 131948912001035) (lf 1044957168736649228) (lf 1122439)) (node (lf 11544125602) (lf 954855486690852904) (lf 11544125602) (lf 11544125602)) (node (lf 981901281160872082) (lf 6711590970) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326221) (lf 138001997414432) (lf 3326221) (lf 3326221))) (node (node (lf 96766755176584) (lf 119853881704455) (lf 1044928582373425178) (lf 96766755176584)) (node (lf 12282388627) (lf 8486367059599694495788) (lf 12282388627) (lf 12282388627)) (node (lf 14832738461) (lf 1008918473160179788) (lf 14832738461) (lf 14832738461)) (node (lf 3342673) (lf 1130514569895690302) (lf 3342673) (lf 3342673))) (node (node (lf 981870491076804746) (lf 8264952078723155656732) (lf 1044946175365038118) (lf 981870491076804746)) (node (lf 532529) (lf 7822338320538517733428) (lf 532529) (lf 532529)) (node (lf 9076870067985174806694) (lf 1080987063388242016) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506559) (lf 7969687068957837836296) (lf 3506559) (lf 3506559))) (node (node (lf 95119098552483) (lf 6641602578033813061672) (lf 1071984269562069086) (lf 95119098552483)) (node (lf 113813212455107) (lf 112162400550988) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023603) (lf 1130512367516958732) (lf 2023603) (lf 2023603)) (node (lf 100067638829108) (lf 5534689831825006821388) (lf 100067638829108) (lf 100067638829108))))) (node (node (node (node (lf 548899) (lf 1080962875676033076) (lf 6125012663782550487052) (lf 548899)) (node (lf 127004935774371) (lf 810740298614734888) (lf 127004935774371) (lf 127004935774371)) (node (lf 130305886822541) (lf 12214681686) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781943) (lf 1103500665894404116) (lf 16577781943) (lf 16577781943))) (node (node (lf 81000833945388945089052676) (lf 1080969471201902599) (lf 6125012669280108625942) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 1116985074618499112) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641372183) (lf 136347495776314) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211553) (lf 1130525563267301412) (lf 3211553) (lf 3211553))) (node (node (lf 10537312403) (lf 126452897759334) (lf 972881979022753824) (lf 10537312403)) (node (lf 1107986125593821334) (lf 981879283478380588) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510338081) (lf 1008922871206690900) (lf 6510338081) (lf 6510338081)) (node (lf 3375461) (lf 138004280164422) (lf 3375461) (lf 3375461))) (node (node (lf 4228128799) (lf 954848888547131420) (lf 7305793455477668479024) (lf 4228128799)) (node (lf 1613893) (lf 98963160743988) (lf 1613893) (lf 1613893)) (node (lf 131957301805228) (lf 1103466580228128776) (lf 131957301805228) (lf 131957301805228)) (node (lf 774711497837576203) (lf 8781388844198808289288) (lf 774711497837576203) (lf 774711497837576203)))) (node (node (node (lf 1597603) (lf 12214632455) (lf 6272631652368769122316) (lf 1597603)) (node (lf 26940786647049) (lf 1116992774421282856) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731143) (lf 136351656640612) (lf 7449731143) (lf 7449731143)) (node (lf 137455329968348) (lf 134705744887830) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 253963) (lf 1008922873824018516) (lf 7305676347593705472022) (lf 253963)) (node (lf 1450033) (lf 8855247897879028072492) (lf 1450033) (lf 1450033)) (node (lf 136904298930389) (lf 1008911876090413120) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260715) (lf 138004279902246) (lf 3260715) (lf 3260715))) (node (node (lf 10256777031044682629126) (lf 7527028272577902870556) (lf 8191102056431446442020) (lf 10256777031044682629126)) (node (lf 532539) (lf 981884786405228596) (lf 532539) (lf 532539)) (node (lf 195719848542276) (lf 1080980466318524500) (lf 195719848542276) (lf 195719848542276)) (node (lf 3285391) (lf 5460866824533992112136) (lf 3285391) (lf 3285391))) (node (node (lf 10625612834976808796176) (lf 8855301932278463594524) (lf 1044943977952362558) (lf 10625612834976808796176)) (node (lf 6912925767) (lf 1035926877456089140) (lf 6912925767) (lf 6912925767)) (node (lf 16108085478) (lf 1103490769484300296) (lf 16108085478) (lf 16108085478)) (node (lf 92368305684520) (lf 7305703361494888349704) (lf 92368305684520) (lf 92368305684520)))) (node (node (node (lf 10000375941) (lf 119852807700487) (lf 7453340366678639755276) (lf 10000375941)) (node (lf 1044931881915957384) (lf 864783494143279144) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 925713) (lf 1116998268757737530) (lf 925713) (lf 925713)) (node (lf 3482023) (lf 1130525562596212762) (lf 3482023) (lf 3482023))) (node (node (lf 2214731789) (lf 126450683002891) (lf 1071984264730230806) (lf 2214731789)) (node (lf 132503030800529) (lf 981879282807029804) (lf 132503030800529) (lf 132503030800529)) (node (lf 9224371956933029609626) (lf 1080969471202197568) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227975) (lf 1103490772168654896) (lf 3227975) (lf 3227975))) (node (node (lf 50031738724379) (lf 774704904525938716) (lf 1071984265669754916) (lf 50031738724379)) (node (lf 106115691372703) (lf 1080962874132086836) (lf 106115691372703) (lf 106115691372703)) (node (lf 131407277777063) (lf 136347495776342) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424633) (lf 6051207670890045292552) (lf 3424633) (lf 3424633))) (node (node (lf 12013887651) (lf 8486484144393913319452) (lf 8781560015069509140550) (lf 12013887651)) (node (lf 5973254153) (lf 136351656640570) (lf 5973254153) (lf 5973254153)) (node (lf 974947) (lf 1130488178260787212) (lf 974947) (lf 974947)) (node (lf 954857688062918700) (lf 7969885227341442498568) (lf 954857688062918700) (lf 954857688062918700)))) (node (node (node (lf 1122313) (lf 954868683179196480) (lf 7010456383720266088468) (lf 1122313)) (node (lf 11476942986) (lf 981877083784003624) (lf 11476942986) (lf 11476942986)) (node (lf 1531272257522515988) (lf 1008926169741606970) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3260687) (lf 138003608223776) (lf 3260687) (lf 3260687))) (node (node (lf 1812127763) (lf 123152013983755) (lf 7305793443383040573466) (lf 1812127763)) (node (lf 434197) (lf 7822338316140471222316) (lf 434197) (lf 434197)) (node (lf 6510338139) (lf 1117004865827684428) (lf 6510338139) (lf 6510338139)) (node (lf 3473749) (lf 138004280098878) (lf 3473749) (lf 3473749))) (node (node (lf 18143888236557) (lf 8855247889082935050268) (lf 1044957170481479718) (lf 18143888236557)) (node (lf 12953567408) (lf 918833286741590068) (lf 12953567408) (lf 12953567408)) (node (lf 136905372803241) (lf 1080987063388291168) (lf 136905372803241) (lf 136905372803241)) (node (lf 774704907143184412) (lf 738665108095631368) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 95119098552453) (lf 7822194198753371848744) (lf 95119098552453) (lf 95119098552453)) (node (lf 8043708269824413548682) (lf 1035940076695896140) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859795) (lf 134705744805900) (lf 1859795) (lf 1859795)) (node (lf 864790093561856052) (lf 6124985642184786214924) (lf 864790093561856052) (lf 864790093561856052))))) (node (node (node (node (lf 1204357) (lf 1116991672963498036) (lf 7453178237092054122508) (lf 1204357)) (node (lf 1035920284480454790) (lf 9150395800859894513704) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1062970472097464460) (lf 119858982060122) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 136905775456473) (lf 134700240994326) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 112711552868493) (lf 1116998270033264704) (lf 747680004065984534) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 1116985074618548264) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215052822) (lf 8043699256020504772672) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3178789) (lf 1130534359360454692) (lf 3178789) (lf 3178789))) (node (node (lf 12147990677) (lf 1117019160485757030) (lf 972886377069330464) (lf 12147990677)) (node (lf 8120705077) (lf 1035922479141126188) (lf 8120705077) (lf 8120705077)) (node (lf 123709958095064) (lf 1117009263874195540) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506533) (lf 1130525565817438282) (lf 3506533) (lf 3506533))) (node (node (lf 6375596059) (lf 85768618328092) (lf 7969903263730184568880) (lf 6375596059)) (node (lf 5704818693) (lf 981883681524891700) (lf 5704818693) (lf 5704818693)) (node (lf 62129856929871) (lf 1103472077786349576) (lf 62129856929871) (lf 62129856929871)) (node (lf 100066832744459) (lf 7305658325498614562824) (lf 100066832744459) (lf 100066832744459)))) (node (node (node (lf 1409359877) (lf 12214952042) (lf 7231871351402665394188) (lf 1409359877)) (node (lf 92919941079177) (lf 981877083783774248) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040714443) (lf 131953610063978) (lf 16040714443) (lf 16040714443)) (node (lf 210014640521278) (lf 137999044313114) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1187979) (lf 1035944469373550603) (lf 7231979443291280621590) (lf 1187979)) (node (lf 91880723694654925561987088) (lf 954863188104085548) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136354476007636) (lf 1080969471202082880) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260721) (lf 1130507971483648042) (lf 3260721) (lf 3260721))) (node (node (lf 10134659209) (lf 8264898035527627112476) (lf 1044931881579446308) (lf 10134659209)) (node (lf 532533) (lf 100067638591540) (lf 532533) (lf 532533)) (node (lf 195719848296484) (lf 1035947767908483158) (lf 195719848296484) (lf 195719848296484)) (node (lf 3408241) (lf 6051162634893771505672) (lf 3408241) (lf 3408241))) (node (node (lf 10625756967207516209168) (lf 8486421093999130017820) (lf 8781650082664010203198) (lf 10625756967207516209168)) (node (lf 1035941177349128326) (lf 1116991671688314932) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040902862) (lf 1103500665089097736) (lf 16040902862) (lf 16040902862)) (node (lf 1080956278606266408) (lf 7305766411889671651336) (lf 1080956278606266408) (lf 1080956278606266408)))) (node (node (node (lf 13221666949) (lf 123154362794042) (lf 1044942875085275148) (lf 13221666949)) (node (lf 58827026571307) (lf 7822338313941447966760) (lf 58827026571307) (lf 58827026571307)) (node (lf 6107603027) (lf 112157300195386) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 137999715434528) (lf 3211529) (lf 3211529))) (node (node (lf 3288473609) (lf 131950455947350) (lf 882790193923620890) (lf 3288473609)) (node (lf 1080969475564863632) (lf 94565114003500) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14832853205) (lf 9150620994035402981440) (lf 14832853205) (lf 14832853205)) (node (lf 3195211) (lf 1130525564072607792) (lf 3195211) (lf 3195211))) (node (node (lf 85232590831888008332066826) (lf 9150359765465805717532) (lf 7231979452087373643814) (lf 85232590831888008332066826)) (node (lf 12819284126) (lf 864790090273521716) (lf 12819284126) (lf 12819284126)) (node (lf 135805726941383) (lf 8855446081551400173658) (lf 135805726941383) (lf 135805726941383)) (node (lf 3187075) (lf 8191029983444245594120) (lf 3187075) (lf 3187075))) (node (node (lf 55528894275619) (lf 85769021325340) (lf 1044957172628963398) (lf 55528894275619)) (node (lf 50032947060803) (lf 981890284097585216) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023669) (lf 1130493675819008012) (lf 2023669) (lf 2023669)) (node (lf 94564711235595) (lf 7969903241739952013320) (lf 94564711235595) (lf 94564711235595)))) (node (node (node (lf 11342585993) (lf 981890277923356683) (lf 909808493555613716) (lf 11342585993)) (node (lf 26941055131661) (lf 1080956277062549544) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307415701) (lf 1080983764853276730) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195157) (lf 1103473179177041956) (lf 3195157) (lf 3195157))) (node (node (lf 14161191059) (lf 1080987064931844192) (lf 8191264180520473935898) (lf 14161191059)) (node (lf 134152566751396) (lf 918828889097732140) (lf 134152566751396) (lf 134152566751396)) (node (lf 105784551419033653416149022) (lf 8855419052257054507084) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424599) (lf 1103492972534120516) (lf 3424599) (lf 3424599))) (node (node (lf 2214830101) (lf 918834390011314204) (lf 7969849217236121141290) (lf 2214830101)) (node (lf 1597507) (lf 9150503893848021368884) (lf 1597507) (lf 1597507)) (node (lf 136355080093864) (lf 1117019159478976612) (lf 136355080093864) (lf 136355080093864)) (node (lf 864776894657298443) (lf 972852292208558088) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 810742502202319010) (lf 774711501595705384) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 981897982089117834) (lf 116560447062100) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2040053) (lf 1130488178797658132) (lf 2040053) (lf 2040053)) (node (lf 954862086109429812) (lf 7231790286609372577804) (lf 954862086109429812) (lf 954862086109429812)))))))
set_option maxRecDepth 524288 in
private def p38996 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197403c529981ee02f4941c6710ce619d432086450c921a5434786870372057c27a8132a50306a458347dd80d608c409887db84161f1e34487c58e6e1ab23cac13100f219fe34186558ebe1972132c7610cfd077e3ca836104ca077c11382070caa2c5c768808706961f6c0ff8e9f03ca08e411a87c715462ad43e587c51b9a3b9c13180ed01a239f421280e5017a19c432086950d8606f4193851924091f6e13281df044e17d42f485e105fe0c0402e820103923aec1af8317046604fc6e6479586b609963ca87da83bf077c3ed826506b51f6e31587dd0fb6081c58b8ed1018606c40d681a91e6238ec72d80f725063c8c91a929884cb099458b92811da1099613285f50bd20d7c18b837d048a3cd294ccf1b092e2c220efcb1703be3b4258bc08f04e5077e58b81df0f2a4a06043807104ca0d7c1868ebb00d6071c155820b0d56192433a837d040e0b4c73e929901a2109494052999cfa18bc045808d1bfa062c72d81770eed48960728e7c962f1e541ad472b8c56143a0efc79503be0d6a137c0f101ee2c5a0efc3610e563cc471d879504ca081c32a862b0bea17a41af831700e608541378ed12532396c07b81e903be0dfc94f8f230122489294fc3e50fce4a7a0efc6850c8a190c34186410cce03dc043806903be00ec00c81c51d3e017402c823f1c3637f46e680d502f602520f4c0690261077e1b080690d061a1432086450d86190c9508205064a07a474f81df00314a861b082f1064907a6102832503d23a7a94fce5b07ca0e0c1ef8adf1e362bfc0ab844112b648ec068529980d218ac2fa85e1011a05c400f80f101f6386c180820502623a7c34182f90c821b0c1924b0b85f2012c0f549f984161e6632886ae8e5713dc27d84f30c5e1caa3cac62f03623cc427d84f70e57148c58542658c5627ec13281b113f23cc2132c26506b5196e3b1872a84cb196c1328e3b0f321e4c103862b0bea17841b0879502e2007c01980fb0402386c1808e9f05f227ba3cace7d02e6396c07b81310d06190434a80e5036d196e3cc89f30c5627ec496816d0cb5099650189f30f3209cc768826304ca1e4c3ca87970c5627ec103862f035a4a3c72d8157125a39f40c5929906fa06b4075835f01a20c342128ebb0416039494ec6af253702f43288678a53306b41ad528f8c564a3a103d2971cf907fe0ff8021040d4a5e0c8862b0326065472d8e3b252b02349475293838e082a948c50f1e614a3e0808170a51b0afc945c0bd25131ae4943c75f0ce14a1631580e7057e1ae43208671017a109c2149278a507396c73e927f24f6021431584c316322b5c131815f0d1e1914339928181ca02f293fc17302ea05dc70d8dfd24fb015c054527b8c5610d421892799e3648d4791527781960d7a4fcc4fb13f149d6061835ea4e701cc938c1c9043949be037926aa4db01cc0e4821e8e871db42e286578cae1d0a935c08124d3030c076926786fa0d6a931c05501014816303863d1e5b481430e4b1f8be217a410c8566962f2c1c72d4b0d81d20202583c62b15db02340b847e18882143a32dc1571cb51956931865b0caa17d42f483168cb7498c5768b250696181c31e87650cb61d4c9338f2d15b618ac58b87e10c5e17cc2f081ad02722c340b884a71cb62c1c0ab84850242255a32acf3524c62bb4592834b0c0e18f43b2865b0ea6499c3b586550e4a08241869269076a156c2a58b1ea4d338ec7968f1b09222c32933c60724cb128430e4aed95da12f42f485e10c492bb63158b17163613dc5768f30a4c72b6c3f0827306be3b440d483331cb549862df80cf06b52bb60d88aed06bd07560e981d50bf9497e25d92468cb319643ae525d85aa0df2576c34b163613cc5768b250c0e49643b2865b0ea612d430e525b8c12187292cc6070c7d495608f8b218c064952576d25109422c340d8834b09e62bb4286860f018a18fc3b586550dfe1c9430a85ff0c462c8458f92450aea0b741be4b218c1e0edc92b85db0a8a169c5904aed95b60cdc57652578c220edc24c525585ce0c02929c1b106b5494630a9246a49f492c28d46218bfe1882926c6070c39492e37987630e1d49260908188a48f17fc312474b8e96177237ac7590de949162ff85710c26188a921c6f10e0b1d9c38246218ae21882920c499247f1bc437dc7670df548f616c80d0a47713bc04e818a8eaf1d5c3ac8710a473129491bc45d08e909c604781cb04e10fde1c683f6a46b024421d838d07fd48ce30182fea4631a9c3af86b88d9b1d7c366522f879a3f6a916c075077948ae39b86888a9f0efc2a785590bf948a606480cd007107360e681cf0bf9489e03a843b0779489621e83fea4471734910c44501a1487e273841e8c4f184c313521d884e116290dc4e7084548662ca86368c5317fc31452178b0615f43098624a42b01bc07682490101484e037824d0101484608c81f300710fde048843b07ed14266de84c31b89141628480cf0a09483e2778636a41b1d5438cc7630e31482e2ca920989ce18da903c5fb0bda069c0d48314a40b1d4c901c7670ec94806900833706862692900c9b7067a31528ffc46708d200e22d0c59f0b4202f28dfd1bf236a150c8b151fd83a208928fdc4f523f3118426251f7895a12d465b51f5895a12d460851f3a3e60c8c51684ab145147ce5ee84ab17c147c622784531a0d) (ReplayFast.packedGroup 6 0x10b497252e3a5c602f297ac095057e1aee33487610d7527e6000800913f2379a970c0f725a927e6157808706fa399c1ac835b01ae0c340c881b1035238a476f8e470fa710e40bb929880131f4c02c808b252e00045009267032206c40d681a925c2002411f82411c723cbc21c92d900d227e47338e471d7a36b407b82af01ba4b52977d2ed017927e603492d901160aa497792fb04f202a4767817313f14bbe0348e3f1b3a03dc06f92d4a5cf1d44343436f99c2169c66e4009a5c2022c94b92d903920164039821f25ce0aa497792f50ab6080413c800900d20dbc73b8f13086e4bea1b7c43900d20aa496c92fb1b3a037c1b7928ca5f7038c1b9928c8013388471a80e306e610e400452f986e639ba97bc3731ced4bd61be862d0b9e4bc4979c3731cf54bc652d859d14b94bbe02c807301014bb634392e98ea219d2970c37d01164a5c0e4805900e6089c10f92e725d2156c040862b25c201a411d8d9d1b3236e46d48dc506e610dc24b8c49196a055c4fc52eba45604c2974c227010208ec6e452e7a5b2399c7238ebd1c523b7c157806901ee10e409886870c9219d405e80dd010236b2972c0bd0b864b8e33c82c30ca3194436052e18476365296fc2411cb14b7696e8e570346387296ec19b033e38d2004c2a90c560afc94686b9001201a403686411c4e38c4358923504d24b6e2c38e32a5b302140438e448fa71f4c9334e8d80d20be419281310d8638163af86828fa718b40459297053601cc00080c3032206c40d681a925b2021c1578e050fa6089c9548e8c9c0b3a1c7118e411cbe3a5c07184392532022c0b981750152015c70247d38002022c94b92d9055e021c0d481ad03620644061862d05361f4c7338e471c523b7c21c92bb1b5a013c054817301ca4a660349298a57701a402080dd250f01e405e92870cb91f4e000808b252e4b640e281a9035a06c40c8862d053609ec073837d055e021c31587d31c7e388473b80f700d210e432280bd1ce219d491a86491cde1a1c24b81368fa70abc04392bb0d72190433886b104d20dcc3e985ab01794aee15792baa5b306a40d681b103223af47228e271d9a398c154808525af03dc034843901c64b5605e92d38cea1924963c6870261191615780870c5610cc2c38b1904d21acc3228673017a038c71f84c31ced3a3611a82391b59280606192668d0b3a346d083cb1d21193650185a71401077e1be8358800318b40ef800101161a14103864d05364a5e0e882768c9b081c03980010116077c315864d252e0d641af82c7019e06c40d4821d1e62396c01b83ff1e46130c51547438e8618f294bc64d040e39f494b86851d3e0c3471d8069258e04c434186410cba4b4c1218dcd0082037403c52d3840e0c3471d80691cfa4a5c96381310d0e192433a864d03be00041458ed1010e18bc07292d306c20d6c0d88f310a4649ec28b80bd151a098c52052d3840e39f494b830d1c7601a496381310d06190434a80e50c5606f428885170a0a3cc2963c0f101ee4a0472d464d8d0a081c0398e9f00021934113823925523732103c6851d3e3aec1158207258d4b4691882bea58f1a1474f8ebb038601ac000808b0c9a077c9638ee705163b4404382ab244a4b4410586ab0ea24a8433a80d1084a02f2968c1df00020a2c76882ab010e01ac0d88f3124f64b3e05e92cd8cea4b2e32486ab25254b261638080a58f1a1474f8ebb0386000404581df0c5a0adc14d827700664a0472d8085258e4b140718e7ca58f0004045827700521934212927b01a206c479852c5854a01ac3c5c78b01791a1634281910002077c1478ed1010e0a4477382a303623cc493d81ad1c7601a473e80e3017a19d432486870352396c353c0f70261195632a86a6a58704fc70d52c1833604c295fc03f00f14af611f8080a5770dcc15f52b98ebe1a9a342c00103be0a4493340019bfa39f406b8083000206c40d681a91e6238ec72d817701ee01a494b81310d061a1432086450d2a1a3c0dc84f702bd00060ef8e7d1bfa09e41ad8361000205cc0bb92a51cb5000606b9297010606dc34a86970c8219143418669012a00040018045007a04c470d8dcd027e38ea95bc7610d1d4ab6316829d05424a0e04786928dc30a84349c1cb04ed19360ef80c306b60b341be426f8c5648d42088f1b078e3c2a12ec15f0d1e1a4c322864d0ce61b8405e800b07cd077e0ef8b171da239f494b826f018606c40d681a91e6238ec72d927b24fe039407b8069010e18ac94180bd04ba097c0ae8c7d0d1a13dc32092a78d2a06e2941c0f700d24a0a4fcc08705460dcc07192b284df39f413792a724cd1e2e4fc867884df2c5c768835f04de0c3475d82ab038e01ac73e92970f16034c1ad836106fa06dc07686951b9a190411986a704151e2e58b8ed103be1df41af826f061a3aec155806b1cfa4a5c9508087255a4ad23bec62f011602340c5878b04c21df295ac35b01a20d8421292b3836e4ac605e92afa50e1a52956c26f1cfa18bc06b80dd1bfa3734045804f251e02a4955c13f031109be1af8e7d252e4a842fa85e91c7601a418b835b06c20df413781310d06190434a92a7036e034c06b80dd1bfa373412192a9809e0202953c173254a396c93f817701d637f2952c62b254702340b6527fa4fe05dc0458dfca54317d42f4807100e60c5c93b529f8c82)) (q (ReplayFast.packedGroup 6 0x2bc43e98b191da638ac0348e69032a4b7c06781ab1dea4cc475f8277252e00dc75383ff054a3bbc044843125f54cc6071808705464e1c77c85bb0b7e17042a0933f266210d475385611dd94e1e21c9386a5bf1f4c58c8e2b1cd206540348ed30fce18ac0b88033006a09dc75f92df1df24e1c212843307fe3bba9c3c2a3010e4bea96fce691c5618bc965844508863bd42918eed0a2e125c6a552cb8c5a16ec2df85730ba949ae13b8ebe96331f4c9358b190bea17a418a526b8bea17a418a926186c24e6c5e94b1986ee2ca2578c1df0f2621ac5788b191c852bc672487e7252e498456f834f06ee2bc2930c62d25be0a6a594d39b18a52c663c981df04120ddc58c47e78c5a023c045829d0fcd2c663c98e4703be39249cc81df1c9217d42f4831327352c3e035929304164c4c72241df8f264e540ef8e468f2721ac2fa85e925962c3c3e9938d03520d6c18b82c705aa086459485b70f262c9a587c86b259618ac930835906be0b1c0d88b191cae13ec587526190d64b2c93082c705aa2c5c5948e4524d6390c15593310a82168c2db8206a4c321ac96585f50bd20d6c0d6831706b606c472b81ad1c3a06440638e3f047a090c93092971c8236640008e4525b210e415792baa5974b2c9cb8e49069e4b2c9cb8e49270e0b1c9cd82cb0bea17a49ce939f84320c4a9cec5b72696396a9c3d3970bea17a49c38acaa7370d3c5f353978fa60de42fa85e9062a2f9c19b92cb95be0b2c1638c5325964e6a9c4c5670ad6110c2dd52cb992a0d641ad80cf035a16ec000939d0b460864648486b8bea17a419d9397271221ac3e9938d03520d6c18b82d50432325464885b70f2521ae13c8b17272e0cec43588691c8a4e7c72182ab038e09b496586b4a73f17842fa823d1c820bfc9cf8b54a73b17d42f4831717a54e269cb833b273a09e4436939b04e639142fa85e917a64e2411e8312a73717842fa85e917a60c4c11e824505fe188c5aa831f192d4e5e19d9397273a4e6a9cfc1e719194e763e985f50bd20c545e9539b86764e5c7248e4706ee4e661b48c52a72f4c242fa85e906fa0d641ad9261035a0c5a9cac1a924cd4e4e30784f90c7d4e4677784331df14e3e0468272a71b06a41af538b838209d29c4c5f50bd2390413d8e4724d24e1e189926b848a3962934c37917cd2ba613d8e408fa7069c3e94797811a18ac3cb49f1811a18ac01e803f1bd238343cbc0fb030205ba3c9c5a300011d963b3876524b1193658b82b70c5617d42f885e903be2ba40008009055249ac4f989fb14061e5c3c9864d0b3a16ac2b3856f246a49a49c3938503521f4c18b89f0a70f05649a6933ea70b39142c38e50a4d327cc2f085f524d24bf417f833913dd49ae15b8ae90012077c950822f046a08ec7408da500a649aa574c2b715d2499a9c0c22f1d614c3e1178e42a5e714246cc4ae9856e033c0d681b10b7e0df4983855725e618ac5748ae709f63cba0efc2b703be4e0415b85f50bd24c3c18b538385460a947505381856e4c241be9260a6ff0e0c00c526186b208649305359886a10c49ac537d846e3a029bdc0e926454de607d9280a4fb030c063927ca6ef4ddc9bc8dd102ea375a9bcc17d02ee37fa9bbce031c7e05ec6ed53758b6e16fc2e0842525c54dce73881951c654d269a48e1d032638829b1c1911cc6064c0ca8e450fa6389a2d7c06b0cee1ab405e85af04251ac63af86b0a68f4d8c9a38de4a6e318ac76492351d8d4dbe047827703824b129b6c1c70a86084a9b5c06b252608442a18ec6a6d31d4435553678262389a9b2c229046236829b1c28704fe3a0a9b0c69926bf1d44330535d8c5636f491a8db8a57f01ac11892bea6b718ac219843726b33ac491a8eaea6af01a405e92ed026d4d5635c82c4a6a7039c05e5351870e108a9a7c0cf06bd4d3607180df1b394d2e66d85a306dd4d260ca819b1c7d4d1e13d8ddea68b30fc2d18c38a6873ac42a18f0ea6831d84334533fa5160b0299ec62b1c8639442a192351c9d4cee0718e60a673480c38b5337866631f299ac05901514cce9559322a663021c03581c7262209a4354932f8ec21aca974d2e90d554cb60359310a65711043955329832605dc05e8097264f19c43af8666a64b036414382c0a647022c02780a8a643167464852ab8c5e4aaa98fc62f009e01440c64ecb879a050c765531d886610dc7874653817a194c33d46498c924c6e33a80bca6331d4436b531780d601b47575315887a143a989c1c104ed4c460e3820ca6134c24987c1ad24cd4c360728e66a5d74bac356530b8d5a03dc975530980124c1e2fa85e9062e077a982c383092e0ee2981c03304ed4ab63158433086e4a3e76d92351db11f4e046928e8c8b48d4789400980124ab458b80010c8a1f4c6f252d780d24b524fcc0f101ee4a0472247d39d7a036404182a906fa398c1ac835b061a06440d881a91c4e3b343e98e448c8b000400492ad0c5e021c15789f906fa0d641ad830d032206c40d4818b25ae09fc982843901b209fc3228e211c3a0dcc98153059cee395c97b930382ee2532322c069055e021c05e86750c921a1c098864501ee395a322c0690c5604c409a801301ee125c32293019c9e48d472852d79bb6374c6fa92d71bad190603480df047602f433886750c82192432e868725ff01e40018130a5fb014c90952e581ce) (q (ReplayFast.packedGroup 6 0x1dc3158e93246a0ffc1c38684a7d715849f38f16a72b1f4c0d58e35035238ac9f18e25272a38e49f3c0cf0aae16fa9f1c1ab03521f4c0c880cf00ce4f9c7108e2b1c6a037415893df27d64f8c05e86750ea21aac989822d1c464edc71381c7042615042df9394a627031c949820b2626389a9f5c7d303524f9c71582b11c4203742fa85e904120c6c033837b1c5208c41b68829272d4f9e03b93e727d64fe606e934d1ccd4fae9f387d3035217d42f482090636054c9d081ab0322033c03393eb046208b47698edf1cce4a0c9ed87370d121a6c9fb93ff27b94fae0c893eb05621e529f6c0c72526082c9898e628f2b019c97f870d0d5e082c00980050f294f9e0d58191018e019c9f393eb05624fe49f692ff0e1a1abc949820b27fb4c4c76652ff80ce199434592fea7f34f9c9f582b10322019c06e80d51bb61e5c9e58e031cc603cc9759292a7db4f9c9f582b10322033c03393ed0e6e19dc356820b0422003c2a080bd0b7e4fbe21c927aa7db4f9c9f593ef27ee4fb29fad2e904214fb606793eca7df1a6c34493e727d61f4c0d485f50bd2082418d80cf0c5628ac9ff863917be4f7416a85bb1cf94fae0d481ab0322031c033862b13e239a477a80dd00f21974330875f0ea21a0c34c8131026a03c427c93f4a7cf054c9d081a9044e08b49fc93eb1d124f9c77b53eba7d6030c11393f905c208b407087d3035217d42f482090636054c9d081ab0322033c03393ef27b61cdc9ff940327fa18e45d08e96a80706aca0093f71e62172479754019cf6172473e53ff8c560d3c5e553fd844e08b40a993a1019e06ac06193f905c24fbc063862f0c5618b42c3863926a23c7a9fdce71246a39ba9fbc69b0d12064406380670c5604c409a80f109ea4fd60b7817303714fbe9fd93b71d9a4fdc76753eb8186089c9fc82e1045a03840d593eb27de4fd49fdce971d3618e42e48e9ea7f308b407081ab019e0d849f593ef27ea3a0c74b938f059e16ec31c8e9ea7eb06ac9db8ecd1d9e4fd49fbc5c927e54fd69db80cf0b764fce31c8ed0a7e3398c9db8e5ea7df054c9d081ab0322033c03393db0e6e1a2434d93dd1cee4fb673d8639278e39f29eec191018e019c31593dca7d7054c9d081ab0352064406780c700ce18ac7348e8901ba4edc75f93db0e6e1a2434d93dd826206dc07893dca7d3145c957c0bd255e06f29f3d3b71d7e033c06180c70c5e18ac31682e11742172477c85871dde4d461fd935107fd4e5e3e98e21035238ac1b681ab1c6a4f7c0c880bd0ce21d7c35c82c50b824e5a9f2c27905b54f8e04380831c4e4f869e58dd2a7bf18ac21884351c6648d471853dd82e605ba9edc2ab038e021c33b86ad017a084c2a085a90b7e49ec79853d981ee066c043833527af05749eac6a725ce1a429e9d26118a54f462e485b6a5073a1c9418ebca79f4f3c72d53b783964eda9e7c3351da14f360e5829ca797022c1458272a79310949ad8ebb278f17242dd53c5a64e02f29e1c761278319cc05e53bf81ba39829dec0f501e6390c3e98e24a7773af419a8ed2a773023c94b53b7811e0a2413a5361a6c206da9c4c5f10bd24e229dac33502b94ece06182daa7634d7c33553af866a099a263c46109ea131a9d6c1a906b54eae19b8b5482db0234317862b05b6030c075816d27532c1c07d818ea5bf0234317862b003e017402c92dea74320f42478dff80ee1f4c2fa85e9028e4de418a492980ce03740ca81b702621f9e9738698891f4e8472389291bfe1f9c71f93a91b32051409f930f06fa38741b98e59091e32f29d4c7e7274208ec72353a1925237fc3f3822727424e96037805101da02029d0c7e7044e36649d092a1047208cc72093a51c854e9e2828e56a7430de49d053a38bea17a4189466f8dde1b4c33753a1a74220f43f393a306b6032c0d682270bea17a418b82391c824e9672c81c9043e156c9c353a3925237fc41e85f50bd2050418a53a187b239529cece41174303ac14882da891f01cc72a848f0922395c72784410ab60f0a494c10d0fce18bc5d0831d06424e740c4892906fa338c4da84bb021e32ba494c62f021a1f9c5d08321273a062417c8e410c5624a425e85051cae4cd49bb89d909ee277299ac08b266924a63178189125227ac9bb933581d60a4499a539d821a18bc2f085e90be612143128d39021e06244f54ba1821a17d42f083010c5e17cc9ce8bbf1742121472a84b317112e863f3939d177e0c8c5b4862b17424e84250860706f20d2c7969258a74313ec5cb539d8c562e842f085e90c4a12f45cb850509f6395a329c6530ddd4e6e2f085f506014e66386864ea72f1f4c06781ab0b7638d49cac6391c754e1e1e78e4ea663007c02792df831e05ba41ec83d24c22ca4934c34b06f1196632c86f8907b2f4c934883d0fce089c2f085f506722cfc17f830126f249c472182331b320d7c0a2813f0362395470e8e57091e305a934d2df24d11c1e3b18706a5bf1f9c1b083590bc218ac2f483231882308c31284bd182e141427d8ef4963319e405e486b9c921f4c71547e783be291c3f3834b069e21aa3f3c1df0fce1da43b187070c56077c5428a7d08c213ec2634af18e061c543b746f38ec61bca3f3c62b150a2bc454f87e724b12bc62f085e90c4a12f453e9393151921ae1bc8a5a8fcf13ec53e41df8c5621ac3c981df0fce) (ReplayFast.packedGroup 6 0x19c9e5828f1d4a3a04153823700820afc03c93dba6be1af2336c6691c86021415c80dd0322031c0bb81b727921a6c19a87371d4219b41398279007a02529e4c0f7010a4b1c0ae526b818e07040e3926a9dd3033c06583cf07aa3bb477493bf870a0ef2963c62b0d1e1d8434b834d8372144428242b986c2037409786690322019c1a685a91c86021435386830d121d7c39b86670cba19dc96380bd05723a049c1c041047201e215cc0dd0186031c03382b900f200ec01e8de3266a02a4752828f27050ae63348e43010a0d8406e80c3044e0ae4752933505b6378c13c9351807a4efa963c0cf0c5617d42f885e926b64d6475d8eb30b7e06c418d8ea727fe0db493083e31d4a3ac49e492350ad516a606e86690322033c06180c70c5e18ac31692c70b5e16a472393a125fe39049db8e4505561e5411382e11cb2172472d935127094bfe06e86690322033c033822d03861e5497f82b30e1a396c35793da8b5306442d792c701ba019c04286a70d061a243af87370cba19dc35685a91bce1a1401e822d00f116be06e8231054a1e522d4c06703221a9c34487370d5a1a0c3af865d0cce4b1c06e80cf0b5216bc3ca807905660014020939d27b7083c9ebc5410b7d16be06e80c300ce089c11682db05c209e49eb85af05664e742e48ecf276e3a6a9ebc085018e070400282771bca4efe0bb80948b5f02140c886ad019e084c2a085bf0b5e4e7676893b71d3d16a603381910d4e1a2439b86b70d5a19dc04280dd019e030c0e382ab017a1e5410982270a820b6c2df827904d2099c9ed85a9066a06c477c52c781ba06440618067258e021435386830d121d7c39b865d0cee1ab435b9395044e08c4116868527960b6c1708ba104f23a0c74d81c70556172413480bd042616a474f46858322033c94181c7055602f410992ad0a8216fc773434d86c219a4317818b069a4b1c042862f0cd2062c0338191258e1a9c341875f0cba1a2439b86ad272a08b411882270d0e1d4434880f702e61a140af815d09864e749418edf04b606c49dd539da7962e8474b8e8303624f64744539581ba064406780670f2a01e415282ab056600140209283041e4f2c2a085bf1da14b1e06e866903224b1c3ca82a50556391c9e58e44a58f19a41138231045a4e52342c17301ba19a40c880670c561a1439b86890d361a9c09a81b91ca2144491a85051c9e125c72b46858c5e19a40c5817301ba04bc0c880670cc64b1c03c8227046208b49ca868501ee4f5a9cad39d1c8d4b1e35686770c5e19a40c580dd0322033c06380670c56010c963923507f610440538efd04e610a476182ab01794b1e02080051d264e541138231258d4e5606e8191019e019c3ca820f05620acc2a08eef0b7e081a342c62f0cd2062c033807700f2089c118822d0d0a3a4c963cba11db51a1606780c70c5648d41fd84110d0a029c5d08273260e4eea1a6c66902e60374097819100ce18ac721808501ee1a9c34486870e6e1d4433b869102ba057c1a68eb1246a3aae1e78eae869b02140c885f50bd2130c75981b106363a9c930834d07c602f2334c191019e031c31585f50bd21f4c0d481ab27c64e54334831b277e3a9c7598e6128163aac750938f04ee09e4019803702de0ffc0b98eb101124b1c1b693ff1d4a4fdc9e587371bc619b404a52c7a8164efc0db89290d364ef439b8e070cda1e5c04a8de28cd34e540d580cf2772504c4f894090cd127c631780870112398c9b884970a46145c4674669a8264ee49ca81ab0352064403386691d7e398c06e93dd017a19d44f8875100064b1a9eed3b91cc6033c31782b51da216fc2b085231d8e145c24b835118d927c69ca93b91cc603740d48ebf2826064406180c700ce18ac33886750ebe1d44333865d0d2a1a1c03c813127ba089c078836106da05bc75e817305b6506c13c80948cd303849ca81a90322019c334800313e204c415692ee8cd30384a0993950352064406780cb018e019c315866902de00cc01a80f107fe04c434186890ebe1cdc32e86770db201e405e8227055a0abc10f8eef1df215042b093051dd919a603b941527f206a4a0a941f02e6504c9ca819100ce02f4338867528361d7c3a886690d2a1a1c13f81352832399aa0fc2ad05463b4aa0ac17328264e540a993a1035606a40c880cf00ce18bca0a80e1283602f415682af04c639a477c85bf0ac2148c776941d8a2e125c636541ba72a064403386710cea1d7c3a886950d0e04c409a80f3282e506627c81b8a82f376c3cb8e02a82b05cc0a993a10352064403380d50cd209e412f80bd0ce21d7c32e8079044e0de40b6466981aa504c9ca81a90322033c0658067012a19ac33487510ec21a1c3398135017a125c15682af1dda3be42b083c2a8274ee49ca81ab035206440338ef51cee3b3406e8087055a504c05e86710cea1d7c3a886950d0e0dac9ee54138356033c063862b28223c0e78f923507fe3c4c1c383cb1e055046067842f08663c4c798940f8ac216faa06c5871e3d3aae9f19359272a06a475393bf02a64e840c880cf00ce021c15680bd0cea1d4436b8eab1d62161c75d85bf0a824c1475785551d6d502e01e803f1bc61e5c7034eaba7c6033c063862b246a0ffc757838707963aaa9acc62b26b1502621c843524f64fae9f585bea80f0ad4768540586da0b12a01c0cf018e)))) (q (q (ReplayFast.packedGroup 6 0x3bb293dc5a90d6e06b493d82b1054a4d46769929d8d9e3bda93dc5a90d6e06b475382a70b3e3a92781c1770a2e24fa2d4c6b7035a16a4725ce4b05660ad47534e4b9d760ac477c45a981c21adc0d682b90cd2064406380670b523aec72d8e7d1df23cc493d8085017a19c43af865d1c963b4413b81cb267a3a7a725c6691cb602140c8806724f602f433987610d661a3c06780c3018e18ac19a81c704ce09e493f816109863c8c91a83ff1e360e1c1e58f0a8b53038435b81ad057219a431585a91d663bd472b8e4b1d9a0cd47818433086e19163228f1e9e07392c76681c70cd2395c0428191019e031c033862b017a19cc3b086b304da161c7814e4b8cd2395c0428191019e032c06380670c5609dc01b81c103960ffc74b8f1f045a10cc71c85410a860efc78945a981c21adc0d68e4b253a4d442d493df278e08c41169282a7bf06b431c926aa78f10e40c88067010a02f4338875f0d7206b471c8639018e3afc769827304f2168c16053518d6e06b433486391c914a7635b81ad1c960dec21c86690322021c94e8e431c9238fc72381c704620db4a0d4e4b8872038433480cf018e18ac9a893a11c864f1c9c2923507fe393c1c383cb1c954f1e3348191019e032c063806704ee4f2c9db80370382375c7208083045a38e42a08543077e393a9a8c43901c206440338085017a19c43af865d253a4d44730933d27e14d4621c80e10322019c04280bd253a19c43af86670d6e06b431c8085018e3afc13993cb04f24d446f453958c723afa735c3cb1cd54a7635b862b035a4a7491a8639266f0f3c776529d8c5618e499b8eee9c5b161c63e46b7857204dc3348191018e019c70e8e251c6a021435b93df1c5a389c13b80370396388c116929d1c760acc9ca8e3901be03549f08e28a72b033c06585410a860efc718529d826e19a470e82b91c6a031c067862b1c5a389c13b803707fe38cc2618e250396388c116827327be1adc042819100ce18bc2df85bb0a82038471c82a51c520b2c71085230a2e2a0a71cd29d041938b609b82b91c6a4f7c71286b70cd238740428191019e019c1558e2d1c7616fc2a08e39041a1abc386867901c202f271cc2311c521b3c71c4e2d826e0ae471a86691c3a18ac7168e33266f130c989c587266d38b606780c70c5648d41ff8e31070e0f2c71647638466083215cc1370cd217d42f481b1035e0c6c7158e1d1c4a0ae4118822d1c52388c71c93b71c4e0cd43678e3b0ec6169c5e94763826e06bc71282b9046238a471c86cf0cd238740d88e2b045a388c9db8e27066a1adc04282b11c4203740c880670ec638ec31585f10bd209b464886b30ade1d8491a86731c6610cc05e4763835e04dc71282b9046238a471c86cf1c7608b471193b71c4e18ac2c38e33246a0f3c71846cf819e4f1a15cc137035e06c47158e2106d60ae235bc0c70382071c13b8e268573019c09b81af036238ac3348e1d1c4a388406e80850562064406780c70c564c4c35786ab0e1a1d4433c86cf017a0d5419a8e2704ee00dc1ff84271c6504de0c8806705724e543b18137056208cca12942b01aa1adc9f68ddb0d564f2c3a88e630d9e4f8aa15c233056206443ca54298c5610cc21b93fa8d6f50941a5837b0d6d509e13c8272a82b505410854258cd238faa11c5c91cb150862c38ebea8370acc03380df017a19c433a875f0ea21ae435582c5041a17042cd85412695506615280cf0b7e16ec2a085c1041a505691882c4826f0ae43e28e77272a19a471f8233026d504e13b8e628ec70ae433494130f8a1d8c71f47c5836239a23b1d39504660ae409b8e768e931d8c3a485dc826f03dc9ca82b9019e019c317862b0c5a04dc73884c30f8a0a9415582b31cce398c73e8b17279616ec6ed82cb083e101453147c580ce064498593ec826f064406780c70c5648d41ff8e6f006e125c13b81371cc61a2415587c52525504e1b09395057219a435b8e3ea8130d3c51046b7810a0ac40c880c300ce1a9c34487370d5a1adc9f68227046208b473393f105b64fe60e3833527ef09e413353dd8ea21a1c35353958572398297fc62b17bd1a1627d8c488b5318e4753459f819e16ec2e48eb685730ae42cf85a903623acc3348e4301ba064403386838d4e1a0c3af86950b5f145c0de45a981ba19a40c885af0b524bfc7238e41276e391415582330f2916a60c885af01ba019c04280f70d4e24a4341868902ee1d7c39b865d0cee1ab499e85a90d094cf6033822d0cdb010403c45a981ba06442d48ddf276e08cc6f282ab0f2916a611993948b3f3ba40c8866d0b5e0ae406e80c700ce0ac43ca8227045a167c139933d01ee1a9c494868702e605dc3a885a90d9e0dec1aa83351bca4cd4741533d8cd2031c13992d90322030c03393a11c8e396472282dd038e172472d842d0b0e02f499e867526d2084a2cfc66d032203741588795045a16bc09785f50bd20c6c15c8669019e18ac2f8859f2742391c72093b71c8a16a416785bb1cb64e142c39235267a15bc2ce8c3a8b3f064406e82b10f2a08b406780670c56021407b86a712521a2434387370ea216a433b86cf06f60b3c05e83550b760cd40ab939d1846167c612466d825e19a40d982b901ba06440338e431d4e03dc353866d12521a1c6f1817302ea1d4470386cf24fa4f7475082ad27c70cd41aa53dd84f2) (q (ReplayFast.packedGroup 6 0x6c41e78669026e4ee496c8191019e019c31580bd0ce61d8434786b3276a48d4a0792f1069a057400980f704da4b6c71d434d9c3205e497886710ebe1a540d881910c560cd41a68e68a5e319d43a8868725e14ed67188ec71dda03dc9da417982f24fac9fe5403a85239f29fec3cf085a4ff21dec37f07794ff621392788c8f1d4432353f7a6e210cc76841799c3206c409b93b927d605e493ece6b285905e670c81af27d6055c0b983cf057619a409b93b925b2064406180c700ce18ac05e86730ec21a3c35986df1dc6384c91a81791cfa1f147388a390b0e0fa41358401012609e40578dda9c2705cc737817502ee384c6f7933524fa4fdc7484ee38cd204dc9dc92d90322019c05e86750ea21a1c7714e19879e19a409b93b925b20644033942f0b4250440d993eb00020abc05e86750ea21a1c70c92998d4e38d270cce19026e4ee41e7942f0cd250440d993eb00020abc2d092d9032218ac26193fd246a39c494c8e32a7fb0f3c334813727724b640c88e6f253238c270cc669026e4ee496c83cf0b420644033942f282206cc9f58001055e02f433987610d6618ac0b9815727fa386478953fd82ae05cc334813727724b6415d83cf0b420644033942f282206cc9f58001055e02f433a87510d0e19cc3b086b30c56130c9fe92351ce205d40bb8e151be24cd4a01927ca7fb05540c88e3109f64ff2a08c137079e16849dc942f0cd24b640c880670c5606b4a188335055a02f4a1a86730ec21a3c35993eb02ba004c13694111e263cc491a940ca8230f3ca1945a1819e18aca1b93ef1e2650442d05437a81e10ac789543582e604dc9dc83cf285e06b4a1882ad066a19a496c819100ce18ac05e86730ec21acc9f594351e263cc470cce77246a05d40bb8f1f1c3237d42c3927d04f209aaa1ad4312867130c31c92798c5649e29f5c3cf026e033c9f554318c563bb477a923509863bbaa17d37109863b32a16cebf055e3be295dc23925754e0e0338dd3266a4e0c711540384f219a409b93b925b2099c13581c51d3e161ca0154139cf63b42a03ce6302ea38229fbc1c527ed4ff60338132a7cf04dc9dc866927c34e849efd3851cb54d662c383eca69718e479152f18cd204dc9dc8e450322019c0d78ee38d4e389a73dc6391d9939ae15694068b531f1473b42bb826e0aec2d48ed31cd600222d4c137057616a49568ee71cd74f9c7714a39855a0cd400a801702c60f9413645a98cd204dc9dc92d905763af4156819100ce02f477186750ea21a1c33482bb1c8e04dc0c8806727ce3b9c31c8edf035e1a9c71445a58c723b7a15dc5a5026e4f9c15d8e7a8b4b0aec09b80091cd216a409b93b900120aec3348e7d1c7e398c1bd833518a6161c2d2466d84f60afa2d4c137057600241b48e688b4b033c063862b1ce248d41ff8e6f070e39aa2d0d2351e3d0af624b935685770dcc2d48137019e16ec004837b26b20aec9dc82b90cd24b640c88067057a08ec94242bd8cd204dc9dc92d90322019c2d2823b25190aee06785bb026e4ee415e82bb0b423be475f92f104f63bdc1208e888b430aec15e80cf0b7604dc9dc86690b42314c52d8b29279e08649a545a185760af406785bb026e4ee42d08a390b3a3b4413d8e9f04823cd22d0c2bb057a033c2dd8669026e4ee496c819100ce4f3c13085a125e219c476782410ebe3a0c32e866ca6b304dc06785a90b7600241bd93b90cd218ac9ac83731992315467082611da2391475f863902b6055c76681af1252389a9acc1372772033c2d485bb00120ae41bd86690322019c1b992d925c6315467085ab279e3be22d4c62d0b52174298ed31d1e3610bc79152899dea06bc715466180ce010411b80790cc21d4435e82c1280a09ec75f527b8ce202f235bd3b91d9d16a6316813727ce17522cfc36d066a2b4215cd41f054e3afa09bc6690322033c06380670c5e0ae435b81ad0b5216ec2e0927b026e390c7308ea71d664d6404280dd0b3e0dec752836d25c609e41398ea10a460cd428b8c4c8b3f04dc2cf85a8826f49ec06785a90b7e150415c8669018e019c09b92891cae39dc04280dd27fa4f84a098edf06da50640e081c727bd504e06785bf0c5617c42f486cf0ad648d42138f1ea7fb4a242d482b904623b7c9fdc6cf1e5d4f860c880bd0cea1d4435580c71c724c449fe53df84ee3b32944d27b019e16a42df85410cd2064406380670c564f849448e3f01ba4c049ef8277006e07041ff8e39011239429efd2d91c8a071c71c53018c5610c421a9300a5134f8493d80cf0b5216fc2a0819100ce18ac0429289278e038471c8431086a4fea9e3c0c70382071ca09529fa53e19c2944c0dd010a4f8493d80cf0b5216fc2a0819100ce4a240e1842b1c714a2606e808527c204dc93d80cf0b5216ec2e082b90322019c9e3942d27be02f41b69289058950b606785bf018e10c421a942b06da50640e081c704ee4dc2a15cee30aaa3b629f0c137046208b49efc6690b5250942cc80cf0b764f7c9f054259c8e506e3678e58a7c3500473353df819e16a42df82b9278e3b8c2aa83cf1db14f1e06785bf0c5e18ac2f885e90d9e15ac74d8523246a4edc28b8f211d9e130c9a8c33518ed04de93d80cf0b5216fc2a086b7035a0ae409b819100ce21ac734926b1dea021406e93c71c7208c49a853c78c5610c421a8eef246a) (ReplayFast.packedGroup 6 0x19c33a87510d0e1aac9a582bb1ddd19a60ad84c31e464fbc0cf80851c2619a43ee4e1381be035476d93cb1be11f76033808f252e09dc7588029006e07040e582b31d2608b471c8541077e4d0a15dc35f0fba0aec75847dd80ce08cc94946698192056c2618f2327de067c0428067252e09dc75881cb05663a4c05e822d00824a7a0adc6690b7e056c1e78f130aaa3cba334c15b088619861e78f1285770c3435393fc82b70aec0ad81370c5e18ac31686610cd21f74048923507f60ffc01b802b00460e1c0688423013e03ac965820125751f7633485bf0b76056c15d86610986067c04281370c5e3bbc709835b27fa03dc3ee89f90a4639c4430c51710c11f7631685d51db6155c1518eb1038e1f724fcd2a1247919a60ad82bb0cc2130c0cf80850c5e110c21f8f0f1c264ff424b84f70a4631b2330c4c3033e021433085bb0cd204dc7778ec906b60384215808f252e09cc75882cf1db608c49b74661810a054c09b862f0192109421f8eef1d920d6c070929704e609dc75881cb1d2608b49b78edb27960b1c6f88e71031605dc49942bb869604dc317862b0c5a0aec12d82ad13f2024491a843f07f60ffc2dd80370056008c1c385c101a2108c069809f01d64b2c10083cf1d2239bc3308ed893f30aec15684c3033e021403380e1085602f433a87510d5627e42df8541079e3c3ca078eb1038e084a500cdf1053a167e13f859e93f3110c1e78f0e8577130c0cf8085057619a62d08ee885773b24047929704ee0f3c0e081cb0575056e0ac815702b627e43348e35026e3b8c77a835b06c224a473b40258052009413b46698c5a2804048862b087e0fec31783ff070e108c011802b006e168491a8669098604dc068809f01d64b2c1008ee925770f3ca188e911db2193613d864c9dd30f3c9b84a018cd2130c4fc815b02ae04dc9fe8eef06b60d844948e708c830a8c32049f982b6055c0ac813700e227e47718ef506be0c347598233026e0d6c03380e11dd2280478f4ee9810a109c7748ecd05564b3a774c42707ba02140a9862f0c5a023c139936f1dbe4f2c1638df5083e062c20289369dc7021419a8ecd011e4a5c2d082771d663c7c0e081cb05623a5c116804100ce03842138e39017a150433985bf0ec2110c321937f1e2527e60388669079e50c409b835b0986056404289f91c262806048843f01a216ec16c8a009c2710ac70949f98cd2130c0ab8159085627e2709c13700ce3bbc070835f061a3ac4155878b838e08cc3c549f980e204dc317862b0c5a27e4048843f07f616841ff8ebf070e108c06880eb140127e60428153026e18bc3168ec91dde023c94b827306b6038413b8eb1038208cc9628edb27960b3c163818b083e2514291893f08a224da334c4c302b2021419a83cf285e023c94b82770382072c15d85a1811e09dc01b862b087e0ffa15dc0671e1e3ac4749844301c210ac158822d0b7e150471c4179a8223c8a09bc0e1026e19a4067862b079e05e47279235281e4f9a0bcc179079e19a409b93b925b2064406780670c5616840d881af25b64fac15d92c7246a27e4709868f0ec219cc05e93b527220cd463e93c90b5639f2709c15f02c203dc19a8e2a93f3033c09b83cf03624b6c33493b925b2064403393f725e202f215dd3eb0b4206bc0d88179079e19a409b93b925b20644033862b13f20aec7099235276a4e4407b833527aa058a709c42d1e350aee4fc93eb019e04dc1e785a103624b6c0d78179057619a49dc92d90322030c033862b017a19cc3b0868f0d661b7ca198e13246a3b8c07b8163066a3ba2771ce2b1c6628e49ac4e139dda0cd470949f9a7d6033c09b83cf0b4206c496d81af27724fdc77145a182f20f3c334813727724b640c880cf00ce4fac95d92db035a00041578e2713f216849ea815e8b4304dc9dc92bb27d6033c1e792db00020abc73182bb26e216840bc866925b2030c063806702e6501c0bb8de5266a015c74180ab008208e420080790cba1d7c36e85ad07d54aee9f5813705760f3c2d081790cd24ee496c819100ce18ac05e86730ec21a3c36f940d035a000495d815f002a03dc7188e27246a4d6471952bb8c5650e491a82bb286a19a409b93b925b2064403380bd0ce61d8436f8179257639c4a1d9358a57718ac91a81730cd204dc9dc92d90322019c05e86730ec21b7c338875f0cba05e415d8177270650ec9ac8df1266a4aec749543b819e032c1de543982e60f3c15d8669026e4ee496c81911cde38c40bb8def266a4aec748543582e619a409b93b925b206447318e2702ee379499a92bb1d05503633987610dbe1acc34792d9032218aca06816102be0054a1683351dda3be491a93591ddd50360c880c3018e18ac0b9942d286650347768e69246a05d40bb8eef1c1a37a42c3805707d61004055540d8c560cd47098c7d246a18e4a0654339cfa3be493f833504f2058c0098266a85b504c75f54298cf602f2a08c6391e3d500e19a8587069209aa9fece35098638ca70ccf31098649e21a6cf1b0c723c4a0bcc3cf026e0644067862b1c3206c40d7817925b60d349fe92c7246a503c9c88335276a4f24a0153b59c7610cc71952c7835e06c41e78669026e4ee496c81911cde4b1c9da53fda7723b1ca0793f6a5b74b6c15682af1dda503c77c52dba7723afc763940f1cd50d360bc8e19035e))) (q (ReplayFast.packedGroup 6 0x55404280670c5610943b18ef51dda067c91a84431dde392c70980bd0ce61d8434786df287a00540b1833d02bd50f69ac83e71d7e10149e58de88ec710941e78155010a019c315819d287a392c05e86730ec21b7c1a69235287e1d8ca219445a6b25042a21c6391e3e3b341f393cb080a37d23b1c3cf00ce0554a1e8425010a067472580bd069a510433a87510d5603341bf8017078215043b1543f8ce61d84359868f033a021493c92c7147250faa20ceb30c723aeaa1fc6730ec21b7c347819d084a03140648155010a49e496383e7066a1004201840502c23c2c6fe817300b602aaa1ec19d084a0324042843f08863c3c75782b1017a19c4339875f0ec2199c34786b30dbe3bf41f3800714724fe676393cb04e637bc13c80989dfb0ac406280c9010a100420184051dfa37bc9e5805b1d8e4fe4056543b9d424f2c6f153518c5e148c0aa862b1e6239f4963851726a150e66f493cb1d7d501e06685f50bd2501ca0ac3130279501e0ce80c9010a00cc07880f904ee058c0af8335280d05560708154a4cf04dc933415b826e019c316835b0b7616fc1b085c10baa15042aa942b1d5e08c4a0a41558c56056c09b81550a1d50d60a98193269239a49b5c30d06bd4c86075940ca5e318ac974c09107fd324e31592f0857717042d18c9282ab0aec0ad8441088a0f3c776815526112a7654d85a71539055609b82bb02b611041e78eed06be11147098425010a019c737819302aa4ee41868ec7264238c20aac15b08820f3c15d8e6f03261114709843d084a02140338eaf056608cc0aa80bd25d24daa990c2af25c1325664985a31929324e9908c92a8674cac737542f8b0e2f4a15dc0e10575503603980d0a8073b449e58dfca70717c42f49382a7931a3c35993c8a76b4ed42dd52cf812218ac1ff838700560fec31680d101d6486a15dc2bb0c564b3c0ad52f1826e143a15dc15b026e18ac15d84250a1d4b2e1b68c529d2317c42f485bb0b7e4cac97842bb85760ab40ce815b010a04dc033862b017a19cc3b0868f0d660f3c96593c91d213c5ea0785bf0aae3c5a9fbd3d50a1d4faea0785bb0b923c5a9f3c0670a8238e4118942aa7ab11042228f1aa7930cd4156819d010a161c136826b00260d240ae53b58b7e155c2ea53838b7616fc978c5c90ad50aee0ad92f105754dfe9d88098a5e318ac967c13726290aee0ad81371df24b3c0ad81370c560aec9dc92f085774b2c15a819d02b64dfc0aa83cf05753a463f08f0e8577056c0ce80850576377e09b862b0fc23aba15dc2b500ce02f404781370c5609cc13b82790382072c3f086710ebe1ae434f82b51db23a44118804103d60cfc15f4155811e021403380bd02b604dc9db93cb04e609dc13c81c102aa4cac78786730ec2190c338875f0cce02140338e911bde010415d4155810a019c05e86730ec2190c338875f0cce377c02093831d62378c1c18154a707019c2a1822d1c71377e33987610c8619c43af8667010a019c7498ddf070600f40aac15501294dfe09b862b25e30f3c3f08ec6a597056c77c92caa59f4cac98e52cb826e18ac1e787e11e354b1e338875f0cba3b4404792971d764cf49ce479584621e52962c429084e3c3a95dc2a705623a9294fc62d0b7616fc2aa85d49e07019c7578ec71db2023c13b82310382083277cc62b026e09ba330c62b04df1114287415b84de056c31592350cc1056e137815b01ba39da774ceb31e6217c42f48f130ade0f7e2a18c9082b7056c1378f311e3e10cc0428153026e019c1ef8ef518e23b341578ee91d660d7c18692dd25c24ff2774c15b04de3cc46388ecd055e1e2e04280671cee064c3c54c71810a019c04792971d6609dc15981c103963a5c116820b0d5e1c3433c80bd0cd3064c73b43df82b609bc7988433010a019c0ce82b5017a19cc3b0868f0d660f7c9dc8ecd0b0e0cd4a01826d002605721efc15b04de3cc42198085033a019c15a80bd0ce61d843598eb307be3b342c38335038e09b21efc26f1d66056c7988433010a067403382b5017a0f7c76f82310b86192615a80bd0ce21d7c35c836505890f7e04786730ec2190c338875f0cce09bc0428067279609cc13b8df504f2070401e82bb8fba02541ef815582aa0062137c0e102b64fbc042819f04de192470982af00ce02f4338875f0d2a0aec3159235026e13dc1e78eed06b60d840de8e6e8c93056c15d86390c5648d41e78f1a84df056c9f7819f010a04dc1378e130c924ee4a178ebf06be0d6c070830d06c2389c73180f7092e24a49ab81570b5a31c2324c64902b609bc70982bb0122054c09b862f01c209cc13b81cb0cd2392c15482b306b63a9474082c72796378c291818b1cc208e478146698c56024413b803707fa100413982790bd248d42f8856f27de067c0428067017a19c43af86670dd61f7433480a709ee1164771c59d0b464c840ab89e49c27000477c46498c560aec91a815b27de067c04280671da23a8415980e10c921aac159823326d509be0ad80e104de4ee49f9426f82b60d2c72582bb27de067c0428067017a19c43af86670c7209ba3eec03d013119a61e78dee84df0244042862b1da209cc13b8279006e072c1fe8e9f080209bc02080991bf90aee0ad84c31e4619a476482af27de067c0428067057602f406e8e708577056c2618f230cd23b24157819f026e) (q (ReplayFast.packedGroup 6 0x23c40ce8a3891e318ac7098eed1d7e170c91a88f09473021403380bd0ce61d8436f86b30d1e4ee4003862d02b617441e7815502a618ac781844114713c0e3158f1b1d8e170c19a8c7e98f714ec003862d02b617441e781550b4a110477e862b02aa0f3c0ad80070c5a174429d85a5246a392c064808500ce31ec7098ea71dde170c1188d69267e161c13c8c9384e63afa63dc155079e056c003862d0ba2169422080c918f609dc0e09441010a019c05e86750ea21aac118820a98f7021403380bd0ce61d8436f86b30d1e001c316815b0ba20f3c0aa81530c5628e671686390c8349e476893cf147231fc22783e68b4b17c42f48f1b0ade4a6229dc00702b60f3c7698ed91dce14ec64985a48a77001c22085a482b70f3c003808502a604dc29d835f259e056c9dc8d67061a111422192dd1c621904763415b800e4b3c63d815b054a4a7c7574c7b810a019c22284431d5e3c4c11882a5033e4dbc05e92cd1d8d14ee1e7800702aa021403393130a764ee46b382b9088a110c77e8eed1d8e02f419a86730ec21a3c3598163002609f4133453b879e4c4c09b862b26a222841e7931326a2001c29d8c79a53e3bb229dc3cf262616640038155010a019c315862d054e02f433987610d1e1acc9da85d51e060cd463e816307aa004c133827b27ba31ec297860d0a8a1c843b387170a7631e29eec55527ce3aba781c007010a019c1e79313054e02f433a87510d564d4494f85bf0a823c0a9dac3cf262616ec9a8c007010a019c064844508863bf47578eed056208c405e86750ea21aac9a885410b6e170499f827904e64a4c76353519d5e019c9888f02a627001c967ced908864a7a94cc5c30029359e31693b491e33bbc2c38d68802b18ac6b485a71acd001e09b8007002a10943158429085a109c3b192790a16503c9678f0e802b001c09b8015033a50d2450c50f1df9005600a8007277204dc31588a106be0c341e788f126260004287808500ce3b3494c82af25dd4c4e09b862b281e143c78948f1879e2284003813706be0c341ad8361069600549dc81550c5e18ac27988f10a46384ca0785bb1cde27e478bc51711cd228600a8007026e0f3c4508f1726263bd49958eeca6274ee40aa81370c564b6e2878e2d8c563c4c7668f31246a0cd47168f1e914302140338015000e0f3c96d80bd27720554315935111424c4a9a8c01527d6001a450c4f30c724d42341c4051141005600393b9010a04dc033801506960d6c1af943506c20c341e78683000223c49f482af017a19d43a88687253211043538e30a533019c94c48f1810a019c47882af017a19c433a875f0ea21a5434386a727e123c603388f11c4e4f7434c468380ce11142218f131c621a0c73747e78fce06f29acc38326b14fc62d78e209a83357427c8d4098d718ac63b84f918d500561e78015033a3bf42208eec802b0f3c00393b9002a055431593f126273afc7768e13246a4c4c77753f1800e4ee400a927d010a019c05e83cf02aa18ac316943f0c724fa419a8c7d0b0e16742d38c7f18f617342ad8f13087a3c3a9f4cecd08823b1a00ac007277205540428067088a110c77e83cf1dda3b1c19a82ad017a19cc3b0868f0d6605840b1801300293bf60ce819f1de91e2e31785170a461e2a3d6ce69055a398a3c5c62b18ee357413183511d7d001e09b80070b5b1094214872b0ec5001e2d68007026e0d6c0aa862f0c561cac291878b1cc23acc28b8d5d11ce27e42dd8d5f0b3a00023c5c669026e0d6c1a581550c561e2c70985bb13f20b5411987ac98e3019c63845ad826e0f3c2d68193286619a22d6c3cf000e3bf4000813706b60d840aa808500ce18bc31593e91d5e398499585231d66145c6ae81bd0b5a4ac29f4c08500ce0acc05e86710cea1d7c3a8865d0d5631c61198079000a082a3c5c2b3010a019c05e86750ea21aac9f8813706b60d849f4878b18e23b329f8c0670466082c94981c327e14fa6042806705664fa2963d3f501793bf600384450c5e148c22180c9026e0d6c0aa862b079e3c4c7578e6f0a2e08cc63b8d5d15060b1c1398b1504c23b1a334c19f0cd13aae155929291e316bc73148ed81a218ac047942111e123a67098ea70c5617c42f483b50a8615bc47488ed01a137e61678272802b0d241334007800e005409b862b0a1e110499b43fb8ec21b7a003c015026e001c2128429085a109c7489278800f005409b862b000e143a1dec08f01a10d3604883fa800f005422084451c963aac042819d00ce02f433987610dbe1acc338875f0cce10f422080c902aa0f3c9ea8f0f1dfa0fac1f38587000e4fe200ac155010a019c31583cf002a1d8c1a68ef51dda067c03a92351dde37e47258e13017a19cc3b086df077a50f26fcc5bb0b923bda3b1c62b0856109c322434d802a0f3c3b18e4b069a51043159235010a067403380bd0ce61d8436f8155258e37e4a229350a58f01d4042819d00ce02f433a87510d560dfc00b8eb7877e15041094df98ce61d8436f8155010a510c9634763826e18ac9c185bb0b7e01d491a85c90a8251243b18eb7033a0554042813700ce18ac15880bd0ce61d8436f8f211d9e0f9c20283351bf2216c07580d08ec71d8c75b5449811e09cca23c2d101a11d8e00b819d010a019c15880bd1c7219cc11687611e423a6c34786b314724edc7674015879e) (ReplayFast.packedGroup 6 0x18ac046813702e203ec706936f257e19743af8671054a022403380bd084a10c463f41558ec60b040aa853b0c5648d404883dd000e04dc1e792791c9e05c401a83ff087a191229dc43f1acd055631582c1000e04dc0aa93151e0505563b192bb0c560b0491a83dd000e0f3c0aa8e4f1d5e037c3e987948583001c9d0929905824ee499387d326a24a6416093b9264e18ac046813702e203c43b1936f0fa639ac033853b1c663b2404388a1017a10949f78eb78a1e3c7a450c06725a514ee94c82c127724c9c315808d026e05c407880350ec64dbc3e98e6b079e019c044853b017a10942188433252114ee00393a12772019c33a87510d0e14ec2c393668a7701cc78d8f350ab60f02160c3cf25321d8c725853b0fa60b040d081971c410b063b19299079e392c29d936f0fa60b049c2815485834a647258763079e14ec04687d326de18ac09b8171006603c4947800727423adc12d82c10c8210cc1f188a085834e3c13c80890c56023409b817101e24a940b9936f0fa6019c05e86710cea1d7c3a886670cba1a1c97692dd0582502c04a8de300f20a3c9be42c18112019c05e86750ea21aac338875f0d7209e400393a104620b042cd8210a5bb019c0988e289d6f18ac046813702e203c401a80270fa64b7475b453b800e04dc72d93271c8e39447278e43011210cc29d932b1e0514ee11880df011e001c9d08067017a19d43a886ab258e082c2cd81c10a754c4e9898e3aa53f3b6c75e85871dcd4a3e13b928ea5331d8c94c8d670ec64a641e7929f0fa64dbc95d862d0b7e16ec2ea855528563abc9b887958f2a38c294fc007253e393a9c2ceb10f2a38ca9b8c007026e18ac2878f02a6df037406f8e66a59f155c72c52998ec6001c09b80670c56032421284450886038478192990fa605c401980f104ee0ae41e78f0f1c62022496a42b9a83e0ae475e5299800e110c9c34763800e4e8431587632532384c9678587266f3bbc91a9336a59f4a649674eb780ce38ec7688ebb1e3606840e392ed0d121cdc3568eb6a5bb18ac046813702e203c43e980072742019c04484330b0e389c09886890e6e19dc05e80dd1cc53a469958e90a5334a6431581370a1e1d8c94c813725ba4ab6317862b25594c9e00393e0a5b7389c4948e62a533109406680c90ec6001c09b80670c5603841e792991e064dc49dc8e6b264e1f4c0b8803301e24b6c9b793b9000e4e84223855b28263cd42c386458c7219129b8c007079e4a6478187631c964dc294cc0c9000e4e8409b93d5265610f494c85871e1d4dc60708425019204dc033862b264e1f4c0b8803301e209dc947936f87ba48d49b88e31010e4b52947c425000e4e84033928f010e02f433a87510d0e4bb42c381311c654bb603381311c754a3e21280c900ce4a3c04480bd25da4d9a993c0e1084a032400393a100ce18ac7278e5b246a4e1472893b7279609cc0448e411bae09e405e8041080a4c9c04c5351834238ec71993138b0e389a981ced10a863a8296ec0071cb63a4631c8e568ec7001c09b862f0c563a4496e8763000e4bfc1e793030b76001c09b8073281e503491e8e4f05ae0b440b65303a5ba16ec2e48763000e04dc2fa85e9270601d491e8a3906361f4c72c52ff8c5e18ac316808d011602446eb841f0d06394296ec3cf000e11147818443084a0324070813700ce18ac94c8e4f010e0ab43e98171017a38c407892d2a5b717d42f4831504494b361588ea08ec7001c09b862f0c561d8c748ce49011a4a940b8802701f63a442219336a55b02349528171004e03ec748d2db01a11d8e07092cd000e04dc317862b079e1d8ca078e4f011a4a940b8940d01f64b6a3b1c62b01c24b349c19235079e16ec2e492ad055a021c003813700ce3a447818763017a19c43af86eb1e4217242e080e10b32001c9d083e1243a3cbc28b9400a59b001c2228f030886109406492ad055a021c03380bd0cea1d4434383cf000e04dc033862b1c9e1f4c0b88e3101e204c2956c007026e18bc31592cd2772391404692a502e203ec956940d25b703ac0c752ad800e391404692aca59f001c09b862b1c923afc785c08d1e154b3609b92cd270616fc2dd80750aaa512476752cd81924ab622183cf2533001c09b862b1c9e3c2c763528f800e04dc3158e511d923c2e98181709e0706840d28e350fa6395a003c0e1000d3be67538e130c5617c42f4856f1dda150c6b24ddf86da312a63fc50f1de931ee9d1837714734ffc97f48f186da4bfa322c62b0c8922862fa85e91c263b44047929706f639f41b6831325fd19069568ee68b4b10942d0929f258914ee13a8279267d001e0038429085a109c3b18ef924f1056e19a8bca82ab18ac9474007800e056c98480070c5a056c2e883cf02aa04dc315853b147216949dc88f10c8218e496d464182b616949dc927d010a019c0aa83cf000e18b42e8853b11e2067405e86730ec21b7c359868f02a618ac32045a5947204dc31588a102b6392c29d80070c5a17441e78155010a019c2d28e131d4e23c42e192990462023c2a0933f1c7209e49c545a582b6392c0428067017a19c43af86b90a76001c31685d1079e055431585a50b8618e463f834f058a08c46ef8eb28b4b056c0aa83cf000e18b42e8853b0b4a01d451c83d5277e3c2a51cc53b000e18b40ad85d1079e055463d93b924fa))))) (q (q (q (ReplayFast.packedGroup 6 0x20b479186390fc23c7a416c5f50bd20c6c1da83350c562f2c5e984c30b0e4fdc798472b8a76056c2fa85e9026e0c6c2f8856f0e563bbc7538eed1c26150c2c38c388e5717a40ad85f10ade14ec45085f5026e0c6c19a872b1e464d0c5e8472b8a76056c45085f50bd204dc18d89f90e560cd4341862b17960314066862f0c5a2f4c2c383e1178a107c79a804f1047093c0404683800e50bc6e6453b82b622842fa85e9026e0c6c3158ebf1da20af43f08e7a87bf02041278566857b17c42f48ec70ade4c0c0bcc33117a1056e2fa85e9026e0c6c003862f0c5a056c2478e491ca23664722806f01da05e422180d1011614ec97f41799c3a0b047278e57092e0cbc5e4415b826e0f7c0bc8075076a110c99585f50bd20c6c317862b0c5a056c07680d10116107c15e8eef28621a0c6f442bd866a208a0bcc5f50bd20c6c12f92d90c560b0415e8eef1dda3bd40bc8e2a857b0b049c18335084a4c5c41993fd105a03dc7878f1f12520af2419c62b179520b621284c327fa39dc07b80e525a9056e2fa85e90636001c3158db125e6056a1efc5f50bd20c6c003862f0c5618b46d48ec900de03b41ef844301a2022c41f88330a77107c1f0882c87bf389c31582c11d8e3b340bcc4970986303a09bc53b026e22840bc88e726560ed41ef80ed00e2216c777943111da384a436c5171ab9216e99583b51142216c322833501da01c42c3886d01a1216e19a932b076a03b4038862b1c32216c06848e982ee37f2430c62f10c1239e2f485f10ade0f7c0768c711dde3a9c7768e1311d2150c2c388e698e318ac6388f230c723ada638c62b0a1e27e619a89f90b0e18e477449f98c5e3cc426188618a462182450d3df091d05e629d8137084a097c96c817926564c5c4508eb11e1e24a479189e5817a19d43a886ab26d922862f481370be24b6429d83df02f24cac2b7825f11423a9c7768e130a86161c77c88e79922055c95589e491430cd42f485f10ade4c5c21288a10b0e4f2464887610ce602f40728e610a8639ba450c425018a3aec73e81c701ca02f433987610d1e1acc133827924fe057407a92c282f305e43178523084a097c4508ef51d663cc473b806b01ca4f0c9e448a18c56130c4308e691c26145c2c38d5c90c318ac19a863918ee145c73e417982f23bba1efc0070c5617c42f48da51b6236f46e683350b0e31f4979932b0ade0f7c6dc413780e2097c003862f0c5a21842478e511b3238fc07680e5026e4e0c068932b01164bfc2918e57083e0f8428b88a290c314ec45093830b7e4cac2aa8f2f0c5e4cac29183b500e2001c47392f32862130c07683351ce2218406848e78c5e4cac2918071000e18ac63583351b6239a4076851711ce0342450c53b04be111409b8661125222840728e769253039473848a1866a18bc29184c318d519860728e688b5b001c0728d9c8a7714ec2d6862b0a1e50b22d6ced1000e36a49ca8ecb27d114ee0038da901da3914764807104be18bc3158e6301ca04dc33080d10a463b342618f1684bf097c15682ab1d4d097e9668ebe826f110c98b8445084a4b6405e813706f2097a1ffc24f1ded097e2128443262e02f433a87510d560314064825f1c862c3c113942305c1097e2128443262e02f433a87510d5619cc3b086b30d1e11142fa85e90626097c11392931d4e3ac475984c31471097e22280c505c20b6c2e4827904be0cd477b425f84ce004c0e381631d62130c7594155a71216da09bc6730ec21a3c75f8ec91c8a3b342619406800f04dc0aa825f0a760d6c1af8361061a001c1ff93490b5a10f4956400782aa04dc1ad837d1142055429d813706be0c341ad836127724ab400385ad088a0002450c1550a7604dc1af830d2692097a003c25f000e4e849b1858726e516b6315808d026e05c407892a502e61f4c12f85ad1252068c73b45ad9c42066471a453b84be055400381370bea17a41af83170fa638fc0cc8e5726564e1a160c4452705097e0aa825f058216b429d80088b5b055412f80e1058204dc1af830d06b60d849dc80910c5616b4952817111424ab40b980f1087e4b6c15780008b5b097c3159235000e4e1a160c25f0c5648d40aa8007026e17d42f4835f062e1f4c9c3425f81c20554160813706be0c349dc85ad04be04dc0aa8dff06bd097e0aa813706b6001c9d093271c8a0a8c131825f1c8e31c42dd89f9059e1f42638ce3f1c3a18bc22284431cae148ca0e8e4e8b5b0554160813706b616b41be88a18c56023409b817101e24a940b9815506be0c341ad8361277201cc03392ad25b603142128087256a02f44508e208b5b0b049dc80071ca24b6409b815506b60d8400380670c5638fc21380bd0ce21d7c34a81bd0a22145c9d342c182aa17d42f482c10b5a1d8e3e98317271916b606e80071c7d0b060aa81370bea17a4160835f0b5a1f4c18b45ad8172001c7288e43054a0aac7238e45276e4f2c58b8e411bae09e4020933d080a4dfa1ffd26702a90b060aa8007026e019c2fa85e906be0c5c3e98e511c86022416085ad01790b0633886750ebe1d4432e86ab18e105563158155266e001c0aa886b1c9218ac046813702e203c43b1936f274202241608ea727723afc15c85871c261e541ff8067114202f23cac425085e503c77642c1800e055443582c107ff065473442c18ec6055476980071c92) (ReplayFast.packedGroup 6 0x5840ae80f727f91b5621380bd01ce4c32323c0e92665191631785230c563af47318ecd02f30db426185171985024e09b837b0c5e18ac316841f031609bc316829d0c5e18ac2918179066a1b54261899b18ba31dc6258ad7012606d46ed41798c5e148c75e8de51cc63b34202836d0a2e32820adc0071b520cd4315826f0c8504de09b80c70322056c7248e511c86022403582b12836228472d93b7279609cc2198e411bae09e402384050a76035c71f415b826e031c00381791b62056c75f864504ed056e0bc86471c2604dc77780071b62056c1da80c3019617d42f485870e560c6c43087c51796013c4118ef6979718bc6f4818b02ee2632474ceef0c5e18b46f4841f031610140bb89c090c318aca188c228e57001c6d880c3035e0ffc41f468380420202323c179253a04da0bcc137018e001c2fa85e90e56392c3238dbd02f20c6c3418ec904ee31f479046839d6201ac791808503220cd40e38bd30b56169c10986af0e1a24a458c41798e56191c7918179026d191e09b80c70d0609dc01b827304f24f2c9db85e90e56056c0428191019e032c2f8864718fa159c1df4683826e17d42f4886106361cac0ad80cf0186032c2f886831796013c4744bf18b0e4f4a5e5c5f50bd20c6c317818b17960cd45f8858724c20de46294bf19cfa37f40bb897a979737947318177066225ea430c72b02b60ed409b80c7035e239c9558bcb0042013c13b88609797033c06180cb0be217a4474c081049e159c1e148618c56504c19a88611c5a18e44cd88e91cf921862618e191cee37d42c381771345216e26188608e5704dc3678f21026e033c2dd80c70c5e17d42f4862d0e560c6c42d93cb04e6107c167818b14720af40ab88ec90b717d42f4872b063604dc06785bf0a82056c12f87e113b20cd442d49f98a4e141242dc0cf019618bc316885a93b302140c880c30196001c6d48e631d42013c21380e500d620cc96347e18c5e18b420f818b0fc20cd415e47e19cc61f846f2485b857a4efc20c472b826e4e8c39584c306f228e2395c1af27f51b566fa8e7702ee10144ca46438c5e148c003862b25e637146ce85a98a2e31da15ec62b17a62f2c1f08bc482b7021409b8191019e4c5c9c1931d1c96056c7778ea71c263bb493583830a860af471580f70e56161c75f9439276e3a2402380190c861d8433986d5017a4c1406b85a88e570af42fa85e906363a9c06793831c263bb42a185f10ade30e215ecea7019e4e0c7098eed0a8617a42f8856f0c5e18ac09792891cd2130c77c85871d7e50e49e581770316275a0adc5e9026e033c9c185f10ade031c2fa815b1e464d0c0bc831b17a230e419a834f0b3a3b245f28df9187505e60d7941082b704dc06793831c9617a40c885f502b60c6c0bc93cb0e560af419a942e8d07001c6d483350d051cae2f485f10ade4c740428e3b1e3639f49e780f701ca2f441db935682f317a42f8856f263a4c5c317862d083e062c0bc872b1bc639843f0c40502ee25fa395c62d0c5e107c5fb89d882f337f40bc8405066a2f120adc137019e4e0c725931d262e02142fa85e9035e27e4a1693b706260de451c84c31d2e39dc9e5815b1be905e60429403273a39f40adc40501b6011c994413782b605e47248e5b1d2204dc0bc815b1cb6390c72893cb0c5e17d42f885e90c5a15bc72785430fc20c6c20f89d882f304dc0478277000e05e46d8864598fa3bda0bcc08502b604dc047827700520084139827927964edc12d85f50bd206740bc83b526562fc4395831b18e231f442d86451e45216e31685cd0c5e107c42d8c9193b231fe2d3934498fb03b40148021104531c607683df8be217a41ef485b8c56500c70c885a97e3001c3238dbc8e5704dc9e5862f0bea17a4189813f031a0de49bb88ec8c8f001c6e684331b4a01ac395417982b604dc2fa85f10bd215bc3f0831b0c8e3c8c9a181788c8f18b431793cb083e023c139827904ee17a42f8856f262e070412d86472796096c4ec8bf717e250ea4ecc62b13b230825fbc5431bde2fc620285a717f1276661c83e117ed191e0428e3b28064e7478d80f70c8d23b64bd834f12f91f8609b808f0fc209da473c0071b9a20b631c8dc482b704dc0478277279618bc2fa85e90c5a107c41684450886056c72b8e4f1ca2375c3f084050636387424b8bee82b704dc4168443088a18b431793cb083e023c13b825b0c56056c77794391dea3bb43f08405098638ac24b8cec905b023c13b8029289216ea0adc08502b604dc047827304f209dc9e593b7262e0b04962882d0fc2239c7588e331e1e37c478f82b101ee125c06d935691cf0b042f485f506364e0c0629317010a4f2c0478277038200a4010827304f24edc47380f711da130c9648a3891db3c4c74b8df50c8f0e0c023840501b6026400c86470cd5239e316862f083e18ac9fe8dd310b710145f8482d800e1cac6de47e1806600a42fa85e928291cae0038da51b4236341588047080a036c29dd3c5013104de2f885e9026e056c450819d1dfa3bbc7538ebf1c264cac2c3856f1dda3be42a181591921056e29d8e4902b63c0a29dcefd02b74cac16041378bea17a409b831b02b6228429d872b105a3bbc70985870fc120fe0038db1076a01d4315943101020144027931f26ee27623f0c3b50c56308c3f094309067089c040482d8c56)) (q (ReplayFast.packedGroup 6 0x4ee409b83790b5239dc766833506d609ca2d4d3f3066a18e4139836b1cf904de77e809327724b642f0862b0bd204dc076850b0b3e16a4321824306f20b6c17082790b92188c36a80e51cc639dc19a84c31902312c1918a3e8dab02f433987610d661a3c79784c31d9e0cd49d7801302c5190e15687ad1d9a130c3c545a9884a10bca1b459f8c5e148c0368ec71e2639bc19a851710b9142e221940e86df18ac7418e971cbe0cd426185a8826f001c6d483350c85024e0498e51026e392495d8e4706f638fc1b6850b0b3e396c72385f50be217a431685d10b860dbc5f4856f063619260d7932a8b3f392472184270112167c071819700d602f433b87370da20db497182790c922c5c7224649891e09841aa450b826e024c7238e3f01c639241b6819706f6390c0358e5101124aec2fa85e91cae4c0405e86750ea21aac189930f10562c3a049c0931d4e04dc76982a500d63bbc0428e690326038c2858e13272202f4338875f0d720dcc11786418b860b12285ced31cd2038c0c9837b1d4e0a94035808506e608bc3208ef5088a142c05e842f18f1142e22280e3054a19c43af86b90a160b12320c0850c5610c4261928d1102312c663827904c2324a2cfc4450a1717042dd42bd869e0af20b0c33517e1056e63f8c3a8127024c09b92bb033a02142fa85e906f60584063815b1d623b6c7918e7100d60db4071934b1e3e06bc18d8b2917860cd42d5859d1d92509c971415b82c204dc1bd85f50bd2056c0d7831b0a16399c1b486408a1717d42f4831b06ce19020adc13702b62f2a139c62b1896314c26182678b0e3cc20b0c13701264aec0ce808502c23ac476d8f231ce20db41398edb1ce20db4791837b0c5a3b2419a8c530b3a174462a4161826e0dec049816104ce056c0bc850b06d24cac2cf464186622f0a2cfce7d1cc217c42f4856f0dc239ba285d2bb033a0214315836d01c6167c75d935b0c92142c320869b0e6e19dc05e932b262d192675d85f10bd218b422085d10ade1b522cfc36d033a02142cf827380d6023c139827925c9167e1b6819d010a167a320c5110379167e035808f04e609e4147928504523a7a0adc1370126167c47386410f8a03a4027815b01c610cc035806f033a02142e188330c911b862a1833118a1056e0ad8f308b3f0dec317818b0b3e19060ad8e768b3f0db40ad8df502ee0cc44c94267a576067404280070c5636b475286411dce056c76f8179009e03a4287806b000e36b40378e67011e110413b8ed9038203942a188331c7105e6047862d0dc209ca0b0c13706f6024c95d819d010a17c42f4862d02f20584360806f0b3e022c07480d10882174498b856f13b20cd439586730ec21acc13381c727923aea133c0e9009e099c136827b0b0e3a7c9098f3493b33b44731836d0dab170c1b7459f826e024c1bd81790c5e18b414e818b13b2167c09b809306f605e4317818b13b2071c03592bb033a021463887610ce61b52638c335010a1acc9e4826704fe37f24ecc62d053a398c6f2836d02ee25343f0c33b13251b060038dcd1b5236742c383352595058609b809306f631c44d688612576058442d8eb282f34aec94f8ea51d7a4eec77388690c724f2476f87610d524cac9b68ed88127024c0478277039609cc13c81372576067404281791d623b6c7498e7100d608a41b680e30b4a4a320bcc1370126023c13b81cb038200a401081790186033c2df85bb0d821f8463d825301011f860038da51b3a4d349b2806b06da5062360c0290042001c3168ca11b5905e6316808f04e609dc0e582a1038200a413c92bb033a021400385a502f2111406880e90d8236b20bcc37b25760674042862f0c561ad436080e901a2110c29193170fc239840bc8eb28fc302140ce92bb0daa19d43a886ab0ce21d7c35c82130a8216dc2e0815b1cee3a5c071822928091b060038da51b3a4d349b2806b06da4a3235ac62f0c56399c76f84c30a46145c661834f18ed024e09b80930d6a001c6de80cf0b7616fc06180cb06f639c45008ddf1e411ad604980cf0b7617042df85410186032c09b92bb033a02142fa85e906f6374c0d7831b14721f844ec83351bc6013c04082271bde1ad4730933b1c4a0db4a02806918a61b041f1929a8d6b0cd40ce808500d6071c98886af0d561c343a886790d6a09b413383e304f202f499180e302e64f647104defa57606747528e2900d64c2c9884de3800e36b46ce836d1785377e0278c7a93b3033c2df8541257627623f0c5f50bd2024c06580c3019e16fc2dd8dd3035e0c6c3f0459f9cc2167c6f14dd3826e0dec3168861135a013c650c5d518f715cc0404c71826e0dec3224093826e17d42f480931db63b2419a831306ee0da45e146858c56312c3428f1e94033b2476d862d140130e633b80bc97ef02f433b87370da24f8a5e5c15b1dbd26b6317862d053a062c4d6833517962fdc2618e770b3e37d25fbc62b18962b5c1b6827f1bb52f2e3158e671bce3b7c0bb84c3133526b63158ebd1bca398c766817706da130c4d64861800e18ac6d48dad1b3a4bcc19a8dde8f8b056c759409381263a8419a81371d4a18ac1bd8e6106da312c261826f1d651cae213935282b7130c63d4093826e056c95d862b06f6024c137816181d201ac0ce80850c8a0cd40e386d50ce61d8434786b304ce09e4991864702e6) (q (ReplayFast.packedGroup 6 0x17c40ae83310d06093c1bc8567057a4e3c9e582cb0c5e18b420f836f02b50af604987d30bea17a418d815d0d06093c1988249044e0af20adc15b1e450af6725809302a61f4c2fa85e9063620f431682bd053e1e5c1df93731ce23a4c7198e1506d61a160798e8c8d07024c3e985f50bd20c6c0ae859f0ce703b4324c06f0101167e028808d0c5e18ac998415b8b3a056a1b7c36f14710efe98981a11d9e161c70d922501e607040449313084e4b52198c0930fa617d42f4831b02ba0cc41138249049e0554165938f057b0de404981530fa617d42f4831b107a097c15e8e7107623b2215eca390fa607040a9883d0c5e18b404483e307c23b3c1df81a1057a107c3cb864925261abc386859e8c9306847308e071d024ef41b58e8c8b3f19e434580bd026203cc0728e02877f38841d8c36b1786098455e433181261f4c2fa85e90636054c41e808d0c5e18b419893cb04ee107c0198b070d9e0de451c8f2106df0f8415e433181261f4c2fa85e906360574076806f0c5a0dbc1bc833105b50af615e8bd886df024c3e985f50bd20c6c0ae82ad80a648520e0c06900d63892009c06b01e2004c5838213019e4f5a0aec153107a02340038da51b7a36741588197016a37342c38da904ee00cc58381ab105902d6044806b000e16b421380bd0cea1d4435580b5042607040e382771b5102d600385410b6e17246e4409381264ee405a8e511142142c727842f07060574156433386722b42156ce470a16393c0368e492772391415680071b324b6471f819701c60db41998227047e2ba49464333a7724b647248e3f032e142c727806d1c8a0ab472380e3017a19d43a886d70ce21d7c34a836d000e366403985f50bd20ccc0e4821d043e0c542a081bd02860ee42548e548667391c2858e4f00da4ee472292d91c8209ec967937482bb02d404993b91142057472c4331a5520a7a15dc037076109ce003815d1b9109ae08f939a82bb155c9e84137888a503205ac1371dde024c9dc8ebf016a057470985871cd23b4c1bd862d0ba2170c1b98ce082bb39a49dc8ebf0c5e18ac6b384450a463bd42618517066631da09bc0b506f6024c9dc8073000e18b40ae8dbd1db639c47648a0106da0cd402780e918a61a1409b8f230b3a169c62a8c5118f6173a0b0c1c9040105761358093016a0dec0ae819d27720ae4316827306620cd41b78649048e08fc14d83bf084e0584074862f0c5a022c0569323083206241c28121075d058604993b9016a0dec1358331066a18bc315862d083e058442b886907c2212a0b0c093277202d41bd815d0c9208fc123822704d60cc419a819d05724b6415d821902c23cd21dfc62d053617a411392d90be24c742b2859f057603a4991862f031218ac0a289f885773cd415d83be8c93024c05a837b02ba4ee41358331066a0dbc1398073010218ac322c0c3018a143a198c62d0ba23af47688e6306da170c1988c5484e7191442d83351dbe39dc1b68272877f0efc2d48e6701b2376a2d4c0e301ae379a2cfc06d108e4be476c43bf817a19c43af8667077e399c7438de702ee011c1418094877f4d1c99f436f8c5e18ac3168051009e4c7c02a93770842266c4d183e1132909ae04980b506f605749dc82b925b201cc3168d67018a11144d686450d6a013c13585b70baa091c040426b8c5e148c9dc850b0b3e109c0ce80730102089c10c823f14720dbc26180e704f64bdc946415da772001c6d688610d8204de2228d66816b02d4777809327723afc0ae8e130b0e001c6d880ed048639a403992a911d102d609b80b50b52001c6de80ed0126090c0ae8f2327723b240ce927d25b218b434789290b9a10b405e826b077d16a6034806d1c66192478743bf81da090c33986770ec21cdc35986d1275e1b549f2426ba7723b240038dbd00e607040e2821f1d26014c63d40b582ba024c9dc92d90b5209ac34180b501da090c9dc927d00e61a3c2e092250b0e4f243b087350b6615041df468381da090c9dc80731cc6035c9548de4877f1a0c10f426b81264ee496c813702ba16a4076819d24fa01cc31686b7066a1a3c2e6826b0dbe1104411855b00460efa36fd31d017a01b443485871e3509ae19a80ed048601cc33986770ec21cdc35986d10daa0b6c13c826b275e07040e2821f18f6014c2c38e9e8dab06741b093e28d6f090c9dc80730c5a1adc763868f0b9a31f42ad821e8d6f03b412193b900e60f1c36a468f81da090c1bc82e08b5306749dc927d000e37346d484330b0e0cd443493c90ec219cc2d680bc82bb04dc22285bb0b923bdc09b84450b7617247908093026e11142dd85c90b324ee496c84ff048603b41bc82db0d6e0cd42d4815d01ca50020aec27902ba50022d4c50b088a01a403687711c6206bca06415d866a0ab4213819d0b8216a405e86710ce61d7c3b086eb0d1e1acc13593af0026058c0ae83e1036a487236ad2631d85190e07280db1bb516a6156819d17ed13fe0038dc8826f024c9dc92d900e6001c3158efd026e36c47778ebf1cd23bd412180ed0862130c27f8e1324fa161c477883f1dda4d6436f87610ce602f406b92a91bd113fe77a8431000e36c473493b90a161984776878b0a2e01b405e86770e6e1c2c27f8497091a38ac0a18ef2826f024c9dc81371d920cd478f8e710c5e18ac291851718ee13ec63641378126) (ReplayFast.packedGroup 6 0x4f2c58b82ff03160b1c09f827326ee050c31281710bea178417f815507c2259c4e18321126d0556315896d127a0c844ed40bd816a17a42fa831702aa02f413140158c56005464a81571dc627a2131c62f031617842fa813f06024ddc0b8c9a3067225d200ac0150b4635920aac0130bd217d418b92a10c8e004c0d680ed009e4b241ad40bd802617a42fa8317035a18bc31585f10c5a062c05e932b058215bc00088a10b0e3a847318de51d8e05dc2a189d707c2107c4df40bd8c5e062c05a85e90bea0c5c31680bd1c7e395c6eb841f0a46145c2028171137902f63178013031602d42f485f5062e06b41ad862b017a05541318e7682ab18bc0c5862b02aa098e261878502e304fc9bb415581923b3412f81711be902f60098669016a03b42f485f5062e06b4950808901a210940aa8e611cee398c6ed806b0556130c2c382070886190c73780bd080a0e0c33d83e702f31b4c3714155802619a405a85e90bea0c5c0d6835b254217c40bc826305aa093c0aa82b98ace0004133c59d0029098e00985e90bea0c5c0d692a1016a03b4068862f0316022431581df0b0e081c2218643262e04fc9bb899b04c64ad20efc62b1d4237940bb893d04563b3c97e8e8282f303b4334808909863acc7668df500d60aac0bb80d7256902d600985e90bea0c5c0d6835b2542001c317862b1b3236746d280b5011e4edc9e58b171b42062c6c681df058e0b3c166822b02ee034449e894525e616742228dcc816b001c6d2806b1b32004c6ce81930bd217d418b81ad06b64a840448da9055605e40ef808b01d602d40688001084a099c99585ad13ca36e2133c00725e6001c6e28d9d0c5e18ac291886c83bf001c6ce8d990c5e18b40c58d8d02ee107c20289c082f3001c6d48d991b3a064c31780930b0e022c0648dcd031636340b8c5bb02ee0b3c3be877682db001c6cc8d9d25e636846c680f7008e05dc06b809502be057633381538ebe1a32049c0071b4a36a41558587016a3732009c0070bea17a4316809302a61f4c0098377062a20f40ae8dbd1dde3b6c0378369178605c49dc8ec904c205b414e829b009e03a495e417182ba39c40ae80131db64e0475883770bea17a404987d3062a38cc7778369178620a40d08069054e054c41e80e302e23b249c7827925f616ac2d28f2282e34a4c13092d082db2af41a78aba82bb022404981530bea17a43e98315107a004c1bb816d03be089c0ae886b1cd23b4c034819502e23a9c9dc823f05723afc744858704f6384c3ca92fa82e30dcc0a9886b032a01a4044883d0c560a945ef8bc307c64bec13c8261271e3afa0aec1df044e024c009816d0112054c2fa85e90fa60c5441e83770c5a28e41f183e102ba4ee411f82b9053605c415e81791cbe398c1b4827b157905e60d080690572054c2fa85e90fa60c5441e837702f21e5c13342bd9cce0ec475e4267834201a41df417181121f4c7108e29057a0db4133415d8126054c2fa85e90fa60c5441e801306ee28e41f181df044e05b4044808d03824aec1b7815d03ba05c40c8831b065e0cc41f28693077d0f960c88e611c064fb407992ea877f038c1b6928d017a2f0c33a82610ea2382434381308663024c317862d0f2e107a197ce6725060dac1978bc286371f4c7108e2901c64e5a0b8c153107a0dbc2cf808d0c5e178431585f5254a05c401980fb031e0c04053820483bf024c009816d0126167c03781df01860202139c62f0c5a107a0efc0930b3e01bc046862f0c564a940b880fb161a063a0b6c5f50bd21f4c18a8377011a001c6d88dad04e60a9c1b4816d14464a5c1178da482bb0dec3e981c10bea17a418d82730112089c0a981df257628e41f183e507c20af40d083bf01860cc47338e611cbe4f1c9f686af0e1a19e432780bd01b2505c079815c8663068495d87d3038205e43cb833101c60db405e928d0ce209e43af93230d2a05cc0db41798b5205e41ff836d268e4a321ffcde71d0e3af414180470a750efe3e981c125760af4046862b02e203c407d83bf1cc2397c70181c30096082c00c93990d5d0efe315808d02e203ec952817303424aec3e981c10662038c1b692b2866307047528e0b1d0e070c3ed8130857b1f4c7108e291c46065c071836d251a09e413d938f1c4d09ce044822702a6077c3e9808d000e17d42f48db11b5a3654153806903420dec9a68d9d02da0db49c7929704f20c6c94683e311e1099e9dc806d112a38c4285931282db02243e980071b5a4d346ca8d9d00d206841b6816d1b2203cc13381ab1b8a10c496a4267800e1f4c6ca8069011218ac9528173036e1a6c39b8677017a1094218850f1b8905b60038da91b5a18b43cb8d8d053a09fc1978ad0826303cc09840138126054c009816d044e1e4c121826682db004c9dc807301261f4c0a985f50bd218b41bc831502da20f4938821d053e099c01080eb0101099e00993b9000e36f46d482730b0e373212fc2671d990576025801882b700d400f83ae8027024c003815b1b623bbc1ff80071b6239a43e985f50bd20c6c046862f0bc218ac00993cb04ee00cc583816f0356063c77a8379028a3bcc312852123e614546184013811239a40a9886b032a3a9c3e981c10bea17a418d883d04be3afc2c38e130cc2109c05e86750ea21a1c35580130261056e04981530fa617d42f4831b107a)))) (q (q (ReplayFast.packedGroup 6 0x1d7430e458d8b3a1632264c4f7099123c63aa861c91df07d43af412982520ffa474c4b108ee04340c748e788ca122a434c8690815228609084849103021404484dd09ca220244ac2cf06f9220647584cb117d21b616785d090bb0224043885c90d70b1c1bb48698742241a430c089010e241c48c885d8a5a163a265c45f0995216e04484330d1d215e277923b01a2022c0c5484b89c2134a423c1b70e4e025241fc34d25d220f61c3921a906720f40cd8832907b20f484c81a321e920f60d0819d034a426a419c19f033a430a415c04500d2035c4158131105b3814333482b82fa0252411c60304051f76274818e8fb7013c05547c7834e04040b447c58b2a108239ac73505b91eb608381688ecf03b402a87668f2f06840f4479583fe080417483008f27036c024840901311e2e215842923a51e1627686368efb13bc056439187220e3c2fe47778f8e07a23b8c2330b3d1d9e12786488ec70dac0e04761888602023afc2e724651d6607a87208ea310b4835474f835a0d7a385c0710e151d3600e86488d47188c351474b81860d6a3a3c4eb0c6d1d1614a86368e77164c14f47398362488239bc08500d24b8239ac5910c6d1cce07c813c8e5f01841d5472b807e01e2394c1b9012e1c9e9a086968e4b014c324472180960be4088471d87160eba38dc03d02ee070238ac4410df11c4e22083c28e1b142c3e382108e1706b40684703888248b236dc6db0b3d1bfe2048096803348ac00c46f9870a48b2377c38507551ba601b83ac8dc717fc31b46e19c0a19f236fc49702651b7634792a68db71ab431183248daf167c3e3850a8dab1a0c2ee46d38e0a1312368c0e90c911b3e1c283ae87170e2c1c485fc852f0a5c31b467f80f219fc285431981b2011c14386ce86230c442f7831884bb022412e40938046024a367c08325e914ee041853a8d9701ac71c46c980d64b1a2a7c0750a9d1b1e09192108d8313cc4f846b7854e5012098c19502611ad60378dde8d6701d441146af81061f72003c00725e51aae1ec922e8a13001c284407980ce01e2105c06b04150266041809884d3021c134415f810a057a0b1c08502c50256041809487d302241f443b980da0ee2107c06b041d084e0358212841b01ac106421180d60842099c069026504d6034813487cf02241f343eb81120faa04bc083012d09b6043826c87db02241f646a78eb21d2a352c7590e491a863ac86fe8d371d6438d46938ea21b1a340c7510d011a3e3af927a8d1b1d7c39946898ebe1b72343c7150e251a0e38a87028cf71c5437c46798e2a1ba233bc7450e5d19d63a287268ce31d1436d46698e8a1c722d2c7670b4919863b387288c9f1d9c390464b8da61cea323c6d30ddd190e38687388c4f1c3436546258e1a1a92311c7370d91188639b869a8bc31d8435045dd8e9e17722d4c74d0bb916963a385dc8033192c00c41c181ba019c0e0459f80d63aaa285c0f700d24b0226dc4ed249113662ff8626815b022c05643038c060c0a10ec07304390fe604883f887fb02441fe422580e60892110c0730441087e039821e844701cc1114277811e09da13ac08f04e91216300848489ab18ac26a44d78c56135a269c62b09b1122e31584d2827b01c409e40ab811602aa054c08b015102be04580ae8913180424544878c02121a241c60109050ffe30084888603180c18043058c060c121f2c5ff0c4505ae046816a82d302340b4416f811a05ba1f1c62b09b50f0603a83c0878701d41e1401587ba00521efc00726b90f163098620877f0e3491343b180e647f21b7c0071b990cc60038dc4865f001c6e0431b800e36f217fc0071b710b060038db4857b001c6d642b9800e36a2139c0071b49099e0038da084c7001c6ce425f800e3652103c0071b31077e0038db083834d8403c417181be4afa0b6c595053502f605e817702ea400a05ed03102f641fa05ac5950831024e01b8204810301d41e24015802617d42f487630026022431780b506be49d493b8359018e033c0c881ad036202049db93cb162e09dc0c58279059e00842dd8001017a0f7c0498015091d024e00980b524ea49dc1af80cf06b2020458b82cf0b76031c13b8021011206440d681b1276e4f2c13c80bd07be00040498266817b001c0b68d948127004c05a835f019e0d640408b17059e16ec00080c704ee00849e581b124ee49d400392f304e60f7c6484081816a18ac0408c230102123c00980b506be06b40e081b10322001c31785e10bd24bcc9fe84c31d663b3415586a717a61a240ab8737131a1ab40c4811f2526051459f862506423102040c013016a0d7c0d88191019e031c1ac927724ea024c05e804f03be05c445085bb05aa02020efc013016a0d7c06381910126033c1ac85f10bd2077c00980b506be031c0c88093017a013c93b9275010105c626193fb04bd02f600980b506be0adc05e9425114102f63178013031602d41af80c70322024c06783590be217a405e817103bf0b5412785bb057105c605a862f0026062c05e835f018e064404981b1019e0d6493a862b03be161c10385bb0a460b3c0b8899b04c2254a0b8c17104c5077e0ef8e6284c739dc0bb8df482e318ac6358261162a055627c8b08817b004c1af81b10c5e18b41f084c31cee37d40bb841f12fd02d6009862f0bc217d42f48317035a0d6c05a80bd276e) (q (ReplayFast.packedGroup 6 0xfac005801710b605641364c77a7620252638c0f301ee3fc2635c10715d9319e030803897e314c430b85fc962b03142dd49d7818a261e10f88eb8042192245fc1a7020204f23c4c43b0f11229e0ca92ef02691d3e07580ac8e7b13bc4eb44818c2a12042f783010e7a0cdc19c8b2f06760ce419e874f130e251a3a7c33d067222fc4b0473d8e9e1cf4453474f8c2a1204475874f0bde0c0439e8b4e8e9f12f40a5874f06f1229e47585ef09020c0430a8347114e22fc635899c914f0d141a38c7911ae252a39ec8eb0902185439e8347068a229c4a5898786f20d7c06181a9035a06240c3814709de013c05648a78e7a0d1c47584810c2a22fc4bd473d91d6184c24088a70bde0c043028b4b09f2319c5f8896306922a8c6388377059e2c545ab873d0b46261a638c96306922a8c1a593930eda195c1be8b15856e0b3c58a8b5697e30de41a593930ed21bcc3838bf098cf17bc240830111d618542ef85e90c6e319c551834912c60de4622d38d031123ae24085ef06021854475833f16592fc627684ef09c62d245a38bf1169923ae2f7848106022d1462288eb189931161a28ad1068e264c6248613114e18142ef85e909f231dc31d87690de61c1c63886370b26165462a8451188931de2d38c5298e313b427784e3188e31146258bf188ba128c23a840323f523ae2f78481060223ac5a24987a40618ea475c3471326235e25e874389d2149a240c98717e218545968bf10902185419f8bc289032fc44c388d7021a1854302848102420de41be834b056e0d7c0d888eb0e860b3c6388c7717aa31e65a7834515b131de56a8345169531c65a4834515a51d0e3a18c7318d22f54644448197e21854240834712f531ae30a8c6a89032fc44c3810d0c2a2d2c4b18349154612045a48bd5169e31ae1bc835f036231ac25e862898d7187c2924481930e2fc42ef85e9097631445a784810c6e319e2c9859516ae11445a3448196962d3c27c84df09d612042828b4716a212a41cd91ca97e3261c30a833d06722fc4090896098a313942934bf1930e0ce419e861517e225825fbc0510c912fc646b898717e20cec19c810d0c2a18141bc837d06960adc1af81b111d631441678bf7166623ec59a4c51955e2aac47d8aa897ef2eac3a1c5a30e852fc619c83370c2a2cba4c3c6150bde22844c38b2996520cdc19e897c965325ec1a18bc2961b13e492b4b09932e0d0c62349878bde48cc09388d7021a18144c38349067a2c245868b2915aa2f5693488fa9653181446b81270bde48cc4c38349067a2c2458681dd06fa043415b82cf24d223ec6378b29179714ac29c4b298e3e1c6433d873f161e31cc58ac5a30b892c3e22e84a308ed2c360ee8c6315a613e4633852b0a721c5c90193930c760d2c2d18377059e31a2584c6050c2a235c2f7923303ba261c19e834916122f3c295837906fa14e41a582cf0e2e2f5490185a30c792c2656c84bd137b0de41af81b10a49261e2f781271142043430a837906be06c44de8983130e0d2c47d898095d314ac2d185390a8e28fe3278716937b12f429248fb88ba23ea4c5c45d094613e49278476920f1da429587190a71235e30a86130bde235c19e89071142262a490c4a3123b13e448cd3930a361a1c3b7490786722cf247dc4a3272611dc37a876a91d712f4274852091af184c45348bf86f20df416682c706be06a40d68187028e028432448a78c2a2f42450c11f0601220627688a090d3049c180486789ca18da430c4e509051b9e07d81688dcb167431e412b90c21b9c09588eb10ce248437284bd11f51b9625088671242021404484f709921c2437a86a1097622fc46b845f2472183c330c3c7093104ae43389210bfe18ac2718637025624744de8595089e229a2c6c465090504ae2c684e30c5604aa2c6c4e30c56219c49085ff0b1a247431b859313791636271862b10ce24842ff86370b1a23ec2288b0d114d16362c68867124202240418661117e2c3443488a68cc312dc4fc458d8112021c37286610b1904ae43389210bfe0224041812b0c6d1f8e22285bc8f130e3404046e7947e23ec3738881117e13ac58446e7920e219c49089190dce1f8c43389210bfe1e24475862b0c6e16542c988a7089e247251fc52709ca220445f4919917e120c2f69246920f241c1cb89190a5a217429b88138d361cb23c4c085011228fc26546e78dce0d1440946e78dce0d2408f87888767017c1d643a98752008c1d94a3988220e1c1d546e7947222fc4408867124217fc042808915d2132c475862b0c6e28e445f808901062c3445383990dce102a586c59513792ba651c88bf147f28fc58a870891032ba447d888109ce1c2445386f507322c3a574c08501122ba42658b0c8dcf1b9c58ac6f5161f48e446b4ae995d22c3647584e1161311344534ae98e121bd4257845f08ea28fe1ce8906947328e427584e5114e113447d4a39890a17b443392471241219e43384ad11ad280627b851a93f3137c232848490cf219c4f8c7552499219e483865b10cd27a637987190a6e176c23a44cd89f613324f2c45d0de611d24ecc46507fd275e053818e90cf217448c48618f120cf4433412b90c216442c989070e62229c3f18679025526fe30186368257102c1a4834507421e24409812b117d16362c68918937b1f8c19d8866935b11dc4a9c67b1253) (ReplayFast.packedGroup 6 0x7944ab4eb383c2078c4b84eb1925a25040f3892e9d5f0b6c2c982e0910b13a44424763832e1d8a755c1ad06b93a9e011922c9d4b3a9445b84ab11613a9625884a7119938ae2a18e2a8efb030400d877d01513a86277818e9d3f13ac1ff4e9388be11d243bc1c310ed103e015801b081e0eb2748c7550de648e2746c4d102d53a2630084be9d0f05f4741c0d7108d3a060d186de9cfb0e7425291c09cef0f548e24e6b85660aac8c3469180ea006c01488231d1d1a060be80d7012d044e022817b02250eae340869082bb00ac00d84e507550136026815c9cd316540544e619ef60f1c7be4e5780ea01bc725cfdb078e3f42723c4f3019a032c038806f0056009c315825f25e22c1c24b8007119138ce013801b097204b2648c2870131194e329845898ff168c2a2491ba38a0f5c8ed490587960f448e648c187aa3bea44cc5431c59224e0e386ca91170aac99643ab89ce0eaa442c5930c6d21de1148e328c9b06540de431b8c9a0ae200ac015063521061e7911a90770f648ed46d98db24c64915931b001a04ca41cce4b1f4d205e301920e90231e3c0da889c8adb172c2c145698ada17ac2b4480b832a436a3fbc6070c751fa62ca80a708450e0e1c183e68f7f066c63f47b98196009c907816a8923079c29f403f8fd200fc2bb84910f67399c41a4491892212ec3f4803f0aea187c250807300e20c5c3df82e30f6622dc46688f511f211743dc47b3892212ec3f4803f0aee15d425084531182243448d88df120a39f41ce852b0e3e0be429e403f89221fa401f80750056006c01484bb0f66202c442882710ee21ec2298e59113215c41d7888b04061fdc449839d076e4512405c49109761fa403a807300de00ac00d831d0f7e20d4417883108a621042b8883b10720ebc1db839d1cee3f223dfc49109761fa430f84a100e601c472c831710121ffc40182e308a6117440b8571101620443dcc52b0da91ece3f4849109421ebc3d287bf0f661ea43dc8917873a11747239256920b01c4037867b11572c3c0868146807f124425d803f0fd3395c730403f807e04342488c911cd200ac00d83af094217fc06680cb00ea01bc48285710f7e230448688df089a0e7422e88ab08ee0b0437b86691bc61fa42ca863709c2141c7e783cf23852416248803f021a324473484a1122e24144698e6b1175245e01f810d192200ac00d83af00ea01bc0148917117a22c446083b70aee22543d282010fae078c8a283d51f19245e24884a1073a11f437b86f10cd21bec48b8e718a5614da48bc8d50922128422e92571c0e245a734c491094222dc47a88ff073a15c446688f908ba495c91f84789923124401f810d0942114c45b88f5073a233422e84790dee1bc433486fb0a6e32441e78e70807f00fc015801b075e39a273ec8ff1236237c735c45d24ae48fc587403f86c239ac01f807500e639ee1e783d51cc6459201fc03f01c2186c11980790cc6188c1954e7784664592735ce6b1ce30334065806f0056006c28683af1f9d39be27089be9cd70334065807500de0f1c2868fd89cd301d473483cf07aa422a734c07500de3d441e38f4e8f7f15d42b887be9ccf114c4204e638056006c1d74e6180ea01bc72fd1df079e3fa2248c49100ea01bc72b8fe3079e47623dfc4530f7d124672b92470c2a20c41ec84909cb3185471f47f78fee0794445449180ea01c40378fe31ebe12447ec4e57819a032c2864e558c2a0f92725c2291f75392627186369c8f48fc23a4e41859e080271fc07300e20b9c18b4e3b80e638ec11d8239225d38ee039806f1f3608d47c246d58c221b5492b4e398042087271ac369045e0b12719c2a50d9538c62fb85fb03b5057606d819f02f6130c37f815d1c3938b60e18e2b85660832714c55b191138960e8828d04e9388e06285be9c43065c1b592b29c3b03d40bd815e899f133c5764e1b83aa087270cc0c1017e0e1c02f80389c2b041409e464b8c9616ca6dacdb50b65384e30192189c1b062c3ee80fb15d9382e039821f005e0342704c4670759381e1ce8e038a5a14da6ffc4e90a4537f61cd8536800316dc0004df9873a27a2239c5db08e614f26fac18b0312015c05644c589ee13126f8c69b0e8137be163837c9bd317ec9194de78df6126a6f1c1e30a7d1c6e0c9871a9bbf184c1f24ddb897a491a6ebc3a10a6d17762ee8dd38cf611d26e6c4ef083d372616a835f06ed37161ce84749b83031c6dec35f06f136e6045808f059e36726dac643163136c61f084c49b5b117c23b4da58122023426f8da49b5348fc23b4da588ca134a6d0c03d00f115362a685fc9b3b164c14e4d998cd214da6cac52d0a7133860fa829e998f3384663907d02f640aa670cce121b93646156837c9b1b00b400e86030c0204b26b3d0f3222e05dc82c4d6581160234274818a8d4f1a9c3b54ce1a0ee05f480d4cc782ea05dc7fe4ca183a2087a64ac1c9047a087a649c05b0159297e537839b14bd32462eb85db093107660eb81d90bf932260e48241043d31fe07b935698fb44540bb90f098f70224218868e880f43a420390e698f308b40e181ea90b7048c1824765835205a231ec60d0c791d4622183c28d131a247dd823322b91a26117823b1f4d0fa63b2875284db14b429e4159880a100c7ff4017884e1d42005c4330b0e0abc06d8405012e199c358868907d2))) (q (ReplayFast.packedGroup 6 0x1bd43a044c588be1312853d145092e429a966c3b712094b2e2958bcb0e2e19a4901864f0eb63cd4482848d24b54b262f6925ea58f12643508708a58b048424452c38b221b8a69ec4f71a7927f60f381e513f94b0630b85330bf94afe02b80eb01514af627d84f71a9d4aae2fb85ed25554aee1918a10a4870d1c92152b5864228ba959c4ed02420ffa956d20d0c3927ee0f389faa557086c2b752a189f6351a1d9c4df08ca0eca628c4b918a1259695089648767120c4fc8387076521b62c9886ca5530b2c15052a788ba4a961ce84749ba7374c38f526183ce07944fa4965a4c2251c1a08964a5430cfc1a392a09b8b12bc6e252a3873a3a2a950c34512992bd619f8af4a53f0e1c7965299a5322d8a94ec5a70c1a18ea935c3a113d111d693586f708e92bd61a28af495d70d14575529b86822ae294cc341155d4a5e19f8cd2a5270cfc66c529189ce148a947c31f14ad4a362ef85e30ac94a26273851e92d32aa41a48968a44f489c38f5285869225c291dc4a724753c6e27c863a8a5f14bc2d38f1aa50712b468d46618d0619ec307845d09f2198293fc617062d48be9178e06a4fb0b542e8527ba47a0df293cc61524c549c616b80d0a4d719a47015267863e26c2931c57707c949861a483431549493e1a28950a4930cfc1a28ae4a4870d144ab50c3981a430c599523f8642295280dc31f20353d4691f8f5112f148fe1a1834716d948ee29b922fa41a4932913c67b08f9296e18f8a5a94d70c745354a4d86422932912c323141948869228bb699470c7c65152198596175290ac3a1246d484e1c6843b07f1408e8d983c72359406e18e8a909ca301c472847f3a036408c31c90208ef31de41a383390ef51de63bc833d0fe54846256861ca3fb184c2b751f38ba20b2c2bf4a35864228d28efc32114652a7e54f8ce28eaf146c3ab861c9a7b13e469e412989d60e9c094472d8e5a1a6c70151c58976120a62ac33918a9461e0198276a057033c81550e7867e439a88dcb4f066e2d8a87ac323141d439e19c8c5698970cfc19c8c4aa1b7008c10150c3863e2f6a845c33f196141fe18f8be2a0fb0b1c1504e0d89f62e42474c4ef0eaa1bcc474496d867a25b24bace0d12e9151e1158546a0ef19ec38f5031887e40ae13b803725d13eee2d192049efb0c7c6564f51867e26e21b2c3650b893be677c84769e9f10fc2dd4f358c1a168c31d42299796171411485469e6313dc27c8d148cc3198423a44c5898a490c23a4f2f89f63522796c061075d3c8e1a3897c953f0c7418f8a9e829312fc0a44f2199ae0c7454a47338e66053a642cbcb1909311e7908339067e311a790cb49066e2d7278fc4ad24093c6e1db85449e2f16744234f1389f2146a48cc1b512313c3e0878b0e9e070e7491c4efd895e2e4277cc67b0eba493277bd22d0add3bd6097849a9de712849234ee98cf6182c4944ebf8a5a1d22746c31f17cd39d618f8cb89cb70c7c65e4e5180de051a6c1c31f1b0518f62d1863c9c9f35e418f8cce9c8f0c7c66548a780d2229a706c339068e268a4bbc977067a2d5a409c8130a71296e1908a5a98ff31fc7064e458952346a721c1b519c925be4b78347067226724b7cb4f067a25ba3c3c809068e1e1a63ccc790a26146473a4e3592d20cf45a4499386720d1c19f89929c1b259419e8b4499232d4419e897098ff0d0c19b896298f339cc28b8f2492eb2d5419e8974924713a4706491b835e04f224ec60b093924163068c7e8f731f243dc48a9854e38d2320c0e70c81044e07a8112914b011c6484819920a246a40ac04118f11bfe06d86fe899b118426646b781c61ada3f4c0611d7d1a060d58e8c808b011434047e589de1fa2398c1ad26d51ad607486b4826301a409846b381da1aca357c0d50d5d1686042862b0112394491a8e4f010e39149dc8e430b42396c2f885e90e611f7e315816f006a4a8c06792e90352004a3e4c0cb00de01d417f862b019a391c2878330899f06ac26746d1809e1b4233cc0590409102e3e4840b0cf11cc62a1856f0255102e1a287e50e620224041881508161f7a40ac7310112020c2c9840b121d1f9649185930fc91f263e4867888e70adc1bd42fb88fa11d417d84728f93113c398c731114a16541a287de8e630d143e485950e621f923fec2b706f91f26454873190ba14b4396869b05ea14e233cc7310cf21f24406881510ba14b43fe872c8cf3022404185950cf11ff634d82850a711cc604480831dd220642c88679902a1ff4406840b90ba1cc433c839b08153ba640a8ee9102a196c39f859d0b8937f62958dfc9ddf15d46ef4eed8a5a37f2774c85d10193b9e019801f04053b8e0e482209dbf17e42b54edb8bf60c5a76cc23d24e51cce39981509da710fc2dc4ed1838608ac1054da980ba04b224ec45d09392c265848337067a26a2457c337067a26aa24ec49d094e36a224ec4a708ba12723c8c81f122a1e44457810f0742383a767c4e509093b2e30b83c09cef0f3c73b483b81da0b82355c83b0d563f9241dc3cf10753b1e82f8fd118ef00f463b4df19be21712267c109099d3b0e0e182b104151f6e07487da9d7f092c1448ebd8396080229dc0db085a14ea75dc5330071211e3038f2d0c7502ee05d80b302ee0a0c02388468ec315543b04eb783a209d263bc0d518ee01e2759c0dd00f13ac67588eb3128e) (q (ReplayFast.packedGroup 6 0x1c40378147024e12fa032c07100de051c03885a9120201d408690a300ca0c7c4048127093a22da032c07500e201bc7ae80dd0f5e429c3b980cd0196019428690cf033213f40de86990d2a4d7c9b4868f267a167c15290a9216e4edc85c414d8b522404305807100de053408687871d4a22da3c3c07100de053409381210f0d1ebe038807500e642bc03783cf1eb116a601f90a70f5e01cc03890cd106a185493c8e55062e23fc2ba82e311f223d429588cd0c220edc24a85a90cea2412866d0cd1caa20d2866c07500e201bc015801b27f63d741ea83d9218a433425d83aea7f7429c3d7857511f20edc46650a7906a4fec480803f044e01d4038802b003600a472c92511012080c47a81e50976233445b83af073a429a9fdd3fb11f218241908809106a0b9c4348301116e04344668ea59d4a4ff622e89ac8b171c6432d8bcb04b7162c0ee825b05354fee1908809106a38fe30b8e3e845314ac3b4876b0eda1c64352865704514fe630b856ea7ef3a9446284a3120120fe1a68591107d4fd62b0821ea7e72c841014ae98c1a2ba2320c2a90c811f1605387c4a66313b499848a581b222922c6c4df0b191b6630a8dda883b01a436c441b883a18d420d53c7832a4f1a9f8c079000a08329f7c0850f7d4fb616680d0a7d707d491946598cb24a6a767c4b91d9d4fa60da851aa7cf16fc2e643e987d249329f1c05b00be061a9f0c0cf0b751086045809108414f7e046809109a5206640c8fe4a7bb04e418b53d98c2e086496c40e981d202b29c5d38b23260dcc88b52dba5b62ce29ebc5f90bd60c5297ad2f5030d4af630b856a88d311942348aec831b13b4090818c9a8b0bbc5764b7fa57a35146b04b5b84ee0a7a535ca6b16fd29365268b5aa7ab0b9c5f853d3866e2a8a9c1c4b327054f2604893c88637047c0c742bd857a004c18d8266a7a302fc16d53a98c6e4ea40c553cf8a1a135a37fc0490dfd4de69bc8378a79706a457653c9870e00e256cc34506722b629e3c0f302654f1616782a086372c5c18d42698b0e09a2940c037006618ac5769281019e4f0e9788012a77f17ec18053bd892e1efa724c62b1c9105960b284d4a77704ec0d953b594ea12bc54853af8c2e46542fe40ff81fe2faa9d3c38527414e8ea048a229237246c0a34a8195020c74660501ba0362d7c985c32114a143d698590f516b94e8617482eb007146561769194a73f01cc9c352bb835e053a8cac2ef00713f6e7b084971fb5406e18f92ba9a8b13e46a24f319e6246525b1d01b16c54e7622e8d3aa73705940c4539988c213ec92b51bda34e46f41b69128a62b4c5418f938ea7134e246595397814e37329cac11f06094e461a78bc8a71f4c5c65984af19a54c5e2599316a7170da41b5910ea32b345c27d8d20a22344441b48373223144468ca836b22214e2653a831d171903fe1a78bd681fb03f407f85fca6d7181c9b547c589de1f1291fc4e30915406e80d923f19a52d8e5d68a1506462d8a9c3c07101964c661ad8310946f4c3451b8b42a61b4c3498c536fa6de32c29c2c4ad172d2c0e25984ad16054a0e2599282a70712b46534d15896612b468a4f5b9eb60f3c8625381917e06222c7c25b07ba163a1aec0c306b92a7e54f8bbea6ff079c0f28a04a6fb160c2b253778bde491a9bac38507814dce22f845d1a8511ce1a584729d1b3a3418f8b3e9d1b3a345b453718c2e159a9b7c31f17154db69a5923296572cac0f38bc0a68b4d14749536b8c1e306a3fec7fd0b894d9e25e85269bc70e746f1507fa0fe2cea140c28124994d9623392d89d7714c475d53638a66085c2b55361a58200e29aec4ad17214d6e1d283fea6b300dc1004af195e2126a9a9c1e3241949a69349392a6a30dc428d534d825e0c426f3cde70ea54d2e0f881f9007109f62ce827c9c8f391c5d25349863e2e129a3cbdf063e2cda140d26b0ea909f613e873f0e32196c6ca82810b151cb6396858aa41b18749068d94a68b41dc13646d38da61c5a94cc31d15112bae575929899f30e6c67c534381463a824fdc1e513f54cee99c8d94a58713bc961533782aa0d145c74813a7260d9c28d428580ba058213ec52d0b8a09f414288130b152bce5798b6aa66713dc27c8d4282ab13dc0aa5331824212ec2424af3868a2bca2c5c52d0b154cb6257839d08be11d223dc47b20ee380a995c4af25494ca683b853ea38f04342508476a0bb0e648e3840520b94c9e062850ca64710f41a6531f89f23cd298ec43d07f148e6305895324714a6e1cc92388577008415d4af595ea4a6c5b65319940e0c8c5975317896a32a298ad31126272eb42578b8ca62312d42598b82a61f28dc986c31f0642288a985c31f0642293a982c08b0122107a696c06f00e2053a68fcd2d095e12d468f52ffa24e145c8f54d2d9a5a12cc97f5303831222fc0a54d2d9a2e12b46965301a45a15a297fc4a51a9d347e2548d1ea59313b409084bb2592121297dcaab06822d7a97cc5bb0ac92e3e27c84f7171d4bde505834113dd4bd645f8146a5e7144c28c9118a5df445c28b91b8831b0234045818ca5db182c5ee4a37946e0c745f552eb8c163042575c33f15d54b1627692c4a5cb115471052e38242063a970c617273d4b7627d87f6a5b730c418f8be0a5b315ac2b392d5888648b2969c4f90956211a962c4bb25894b462ba84d8a59f) (ReplayFast.packedGroup 6 0x371aa08c1431e4d503e16386d0a8170a2c9bd5409939e180c5af9401a8020de2a03c34b09e6273c1f454058a4612fa732c36b06d23992a01c517033206f29d8d3b10d5d50061a58492a7ff0f5475453fb8ade15e24f1c3cf07aa278c78a530b879e3c52744c5ff1d112a06540831f26154fde2e48582a7bf0f3c78853db8ade15fa77ec6010c063bf45c053d5896a29b29e1c1c3045a083a9c3cd3303ca29d2772c5ff0c0628da4feca15174a078c55741e193fa2c6c0f08a888397180c0298203039607fc31886d1055a0a724f5c6010c06349453681e51705278e78280612515276e1e78e8e939f180425086330bfe149c68f49c385660a9477246d38bfe18044f589e313b6273c36989c2a67703a40a852f38bfe180468f52ef80aa1b3a945c6010d9d488e0678631244549063688150a38b18cc2f280c927be141a47fc0e711fd45c699d86e485930b24150425b856e096a3c2c6010f0945762b78e1b060e17f28a7c21d03a648ca07ec0fd007144864f488f08dd3008437450cd85d248ca41cd0cd10723e52866d0cd046208b489f50cda27208dc8ae4f5d80ce3d7215ec62d05360af27aec06900da3d7285cc19b03263d521b6c429085a453a18cc36d054e0c6285bc6350315395e4ce82371cad14a6300862b0a512bc63078af10c7d42be22e860f272613e42518af082d71374274816aa15318d414e40e9809e03a2853d3c3070e004a369c45f0a5a0e8429b83e10da5428e70384b32559426691b902d88ba49026d8c4611b61407622285ba9da71724769501989da0ffa78fc19701ca50a26ecc5770c5137566ec8e3d02fa37526ecc17b02ea376277ccef902f605d48164ef9a03a05f486f4a05952e287c0f38a048e4f07840f18bb4808b035c0be80450e4e06fa4cec0411339219e30088669d4b16747cb4e6f80620eb2733c557043d398e13f82a3057d395e9ed82be9be3065c84c499d846e01e24aac4b902a123d600f88f4923f06ac0b44907861a0dd2480c087010a406247fc2a92516190247cc591162923d601a83ac91c303b41be47e7832a1f9c0f448df8a82070c10648cda5e64bba45bc1ff02c222ae173805d06012276280851e90f72f6418f8b3090bf01841024853a74200e408c8300906b11742538ef88d4f1a9c31f482d8c56138c37148118c064f5233bc127060911ce33b84730ff920261ce84b310074ab429f47fd8b4637c45e547b3877e15ba3d7c9af127e1ebc1638955067626723d7c37d135d1e761ab83748edb19d43b647878a6e1dce1e389048cef241c31e425b8a5a19a433b825b0a711d1e2ce860706f20d2c372876d0cae1ff231dc62b1cdd186603093c883ab0754110415f81ea064c0af45eb808a20b409845a98596081224ec07100de237a207c5910e8d00fe207803f1a5a019424e85a9094213e41f445a980e601c43c3449d80e60c7c24e9387104d12760328321093a1e7492e8e66893b13e42508834881f00fc696840f0c36128406680cb0a1a01cc03884bf10620c4418b88f5069617ec1f488ab0bd500fe01f849d100500fe45b803f0b52206a27ec77300c9127619c8852881f103c2508d2c881f1ecc2078619093a00fc27e84bf0c76103c30c849d019a032c286803f00ca01d4038806f2242237c408463b8c3212743d9803f1086185c1db891e89fb0334065850d007e01943d785ed00ea01cc27e91d922e2231431d876f0d0e4fa4440878e8f67186424e803f11c1127630c8065116e238430a849c8f5f019444e87b3007d186620787af0c3201943d9c4f910f51ebe18f861900ca13e44014619881e01cc0388619063e1eba30cc07300e2217c413459f81e6118c24d440f91f2167c404840f0642186c41a86190f661e7241ac835119923e603284b5081d1ece03a80730f6615a42cc88468f6715cc3d948f5819601c4037802702d2237e0908146919b01cc03883109193055c263459f8b3e22de27c80648b3f17ac404840f00e201bc41883210f52167c0a748ab89be13522cfc07300e20c441a5861711aa103c30d85df00de006c01484a11f76237c16a8251097e081426f85930b3d21c622e849890bf0c4441ac34b07d12026032880309f2103c255807300e21ebe1f4878786960c443f7440f80ca103c40d88030ee713e401f44fd80ea01cc3c3440f80ca103c27e8773019a032c28688c511c24fdc03a80730f5e1e1e8b891d90f0e18ee302863b0a86210c30b891e8f5f103c27e84be8f0f01c403787690de622aa27ec4fd0c3e01d47318e771cad17ae03284f909ee232227ec615019601bc399440f8bda019406680cb0a1a13f431a85eb0ee613e427b88c90916103c8e2477389f223822f5c03f0b5113f627e85a9867221c22cfc7c90c6d14a626f863689fb019401f87c909f213dc46484df0dc5127627c8830892b043c23e406580ca2332249c4f307d1019603288f90b52240403a807300e220d430b8311029a0d2c2b785991e3d053603980710bf217ac18b4065829a2024032885e829b20d42d489010ebe077447a852b0a7219a43ad84ad24b5019641a807300e20c441a580650b52240430582e511ea12b4295925b07d21d5424a874880cb01cc0388065093a202441a83110696217c172814d09421ebc2d489010c1601d4039861d07d248143a984930b32150c2d288f90a524fe224ec14d0b52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6e619f83450665013e33381b9009e366a2d4c57f0b9906e62ff860305960b3c51b804f0372273c73941b9859606e40278a910bbe179c0a18e1f062e0c546d786d11cba3804319818f0eca38f46ea850b0dc21d620dcc2cb05a22fda027cc79009e051c16782cb0cce013c63c8d931dca1abc0398a910bbe179c1688593062a16a4369942f043e06e401b842501011b4e10d8ee68b53177c2f38c79059e0b2c333804f1dca0c546c986af00e62a4416885931b6e10a40dc942f043616a402e88228b531abc2c993b9053d06e60ca80e50c02180c045828b1d8206046d381731b2e021c07b850b25ae4b9c15786991b9606e439c85171b85013e50f814505960b3c2ff8603146e0b2c3578a1f18f212840398a910c66177c2f385e505a2164c13c831506961924010804f00aa087c77389eb031e108c3b28de709e606c42d4843d09a637ec6ea83e90da537ee1e38e0e9bcf18cc2ff8601280936be0298dfa98f3287c357866705960b3c13c8143025e12847728141061a363c6d7836b0032065c63c8d9f174237ec6c5803b1d0d31e66d785ff0c02180c17c8b5d16da11743058dc70b92372c31c8de72499287e31985270d5e01cc74e92f30c66149c50f82cb05a20b3c7728c79027616a48e2844124463c443b383c71e013a7650f82cb05a22fdc0a54dfb8c0607241014a81806e0202357c6330bc6177c2f385ff05960b4416786af00e22a04772813b0b52032450f83131d12148c91184410e724f6a50fc2cf0596199c2ff86031b7e287c9c34a818d5e17fc30182cb059e04fc0a18a1f15024e1c70b4a818d5e0b3c1658143143e04bc2ef85e70bfe180c51b8b6306260d2c00c86010c062a0485790f4950342bc2ff86010c064e2250fc6330a4d27ae6f68e2f105638423b1c4090a751abe16582cf2859199e35786330bbe179c2ff860305960b3c51b85270a46199c0a092530629199e31986af059e0b2c29186030bfe28dc3338077028e01c409d83cf0b52110470846678cce17fc3008603059608e417c8a17143e283c508860b2146286a357c6af00ee2a442ff86010c061d8c76094148ec73a240b982cf0596180c2ff8667047228dc0208077029e04ec4f58e730ec60d6c77849eb8bfe27ac5408efc8d634a3c50b46af8bfe0b2ca13857f0b92199c07083cf0d621abc020823900f11abe1e783d50c0209e432f93410d5e100420283a91dfe0efc77d46b18a8237ec6f6855b1bc208b4348d33d0caa38b2333c5ff0596164c9098667284e0f542e486b10afd199e9098ddd01aa020c2c9829f00ce18cc2ff860105960b4413c94270afe172474e83d5079e10b47458e8f0d220ea42ad8401083e39fc357843b0566199c1de81910d1d484e148921307aa50ac74552138522276a760c057025928e602d860114711ac63198279051250942118ec11e120f3c1578efb2842156c90986671d523bfc35881c704d116a630182d10b26511c1de808b0b520a7a9e1c511097d3b9e9fa855b0b992a4616586031dce2a4401a801f278618041d783d51d154f0e1658a9101c200d400f8601075e509c2ff857f2786197499e93fea78717fc2bf854127864ffea19855b27fd50ce1e788c0a7874ae49e153878a322d8a548c2cb003e0b44324943493d717fc3008603152227ac25184ab171927ae54885ff0c0650cc4f54a918bfe4e1c4f584a71ae2079454853878bfe180425184ab270d50b62ef85e70bfe180ca164c798bfe180c63c8b62a86f177c2f38316a86b0b3c165801f1dca04e401a85df0bce17fc3009427075e15fc6d983c71b6e156c18b5433894e2eb2a18c0550c9150be6508c95053d50b618b8a36a84f0b2c16885930b9a509c1e383d51e2a371c324802325a9509e16594270da2504c782942b80b64a2aa13c5930c66180478283a9284a107c14f8387075e008413b54258c6618041d48061083e508e1c383aea843108c6f58efb24261abc2028efea83f44e411c8fa6a83b2ce456281e71851506e1a78bcc9417282c9308a5682634b9c0985419897a14123fac021006e0eba3e8c31f0f351f2e3e887f506761f2a6cec73b0b523672a0bc45d094e11da670c08b011e33823e8c339068a1f4239dc08b011e1cea2d4c01d005e16a410153cf8192031c048808d279d483e2ca920ea1b317bc2fc8564a0f7086412b4d9d8116023c6ce417ba04a43640bd907a9dbf17bc76f474d817e1d327d4cf990b0e3ea2a04c1f52729501e2c986e2804b0a7c01283bca78f182c956491f806a11ac425891f09154ab69568e029ccb048439e480781d602aa3f6c6350b99006617b801881e71b440a340198bfe180c5cd89cf0032180c1be8b5f1cca180431985ff0fda0dcc0798e728fdb1804301837d16be399431985ff1dba03ce25f804b8926148a00cc8070c062cd4086801902a20c8ca0486330bbe179c2ff8601097e148ca03831304320914389941280330c8ca0489cf0bbe179c03e82430492093c00c9411062d00661b089cf0bfe180430190c316761fc43f6839d1e4e3ad473c8e991e0a050c0e1804b075e38dc1bf80f300324f1aa04c6031421201e4e79409282e03b403786330a46180430185e5100e2e045c98b5f17220de41a58b3506ae493406883e90eaa2e3c38c848b07e22dc45cb83a11c05505e31994090a4604342ff8601282b12fc0a85413a616) (ReplayFast.packedGroup 6 0x402c0cf84c30b0e50a40bc838087d70f3c1e68bf71e6d0e062128035003e0fb41f5838108020eb47ff4c718a9a402261cc4c10a1d2a0613b8ff891d704e40828103006637446e7822511d640044cec55d0ac617f2475c033043a2a4474e4823806a48b216bc8eb05ae402c15793b91ff10b5e16b8443088a10fc800900720060f3c41142d791d6009c0168033026a034413b8ff905463fec74385b905ae087a475cff70556461c7fc48239b5e3cda3dfc03707811e5e17692ab25811b7e034806b1baa3fba359c443026a397400e86b320111afe7fb9001038638ac356922b26d210dc159806b1fe614543459005028637ec9118fee8d170f34800455386c214547f9819925621efa134c2af04d10e367f982c3200610f40488135071a3fec076940d0b923fdc2a1900a871b15041c685530cdb08d47fa4553991208bc7fb438d83a217047f98dfb0a8210a428a806d071a3fd464483731fee0b1435e86b926d238f21c6c1d10b8215047f982c3200610a428a806d00de154c1c68ff91c46402c2a18ff7048e32822a9c43d012204d4068438d810e09ec99f42a78e064024107c0230d663fec1c6900301120e147ff84271ce607447f980e30e2637ec2aa855b20163fdc2e1806b0d1e0dcc1179354826b06441538ff70a2a3fcc09a9007035e06c40d58fef1ffa3fc463882b1010a4b5c22486be826b3fcc28b842b0a2a0a9c7fb806b032204d47f781ad034e3ff47f882b1010a30e4310866c826b10ac36f8f37026a4004067820f03523ff44118552841f0a9c7fb86df1e6e1e5c1528ffb055a3fd40e18ff1026a4004067850b04561a2c3cc820f104715041e147979fe20214638842b0a2a064496b46df826a40040678e0e8d7f0dac3f3466d86d606f22a9c2a71fee14542a98191056204d480086c9044e3a9a2a9c1352002033c0449003071a48b228ac0e51fe504d674e81351fde04de0a18ee6826b10a41538ff703223fcc0728135092e401c0d881ab1ffa3fc463882b1263504d67f980e5085204dc7fe81a91fe24fbc1538ff7054a3fec09b8ffd08520f3c79b82a71fee0ab47fa822b026904de1e78f370186402497e81371fe90da61c6876083b3076413b42a791d60a9c7fd82431e6e0da49ff899d1ffa401c33186211fe60dac3df42a7854e0ec60718ff286d323ac0d693871fdd0a9e15383731fe50a9ea018e0511d6064415386bd0d7e4d7c310899d1e6e08fc7f98ff5037a0ec41b4900087631b7c7fe85150762401a28ac1af03563fbc638879687633fcc28a9005026e37721b4c8eb27b60da42b0900b270e154a1b4c0cf15020892153c2b727b623ac41193f5054e40041b48ff504b2156c1d88ff9054619b2153d3f52806381447586df1ffa0da479b82a71fe91b7e0c881ad035206c47f78c710dbe401aa01c65d133a3cdc9faca9111d526764759009048a09047fd8ff5130f037c4ce436984824022153c0df06d20a9c72b827904f6261a9edc13b1fde4e1c47549879d6e3fe2475c98727ea4024a0188eb1f9b156c10f4ea7819e030c7538648930f06b40d78ffd200e4f6c7e648239046261c11390090ab6500e80080c32862224a4c3c2270186261a411cf372012500c6448822a80740242ab900b2426154e7f781ad035e154a9ffc1af27eb484c7f753db82763a1c11153879522484a98dc08525ad4a3e14482dca42704bc0a34ed3835a04f2411c2391fe91efe07094028b5f0dcc2d741b7848e275a09acff301ca01bc09a85410a86402c80482c320061efc0768ffb054a0dcc76881b70d591efe21f80910e72034480381a9092e3fc404287bf054a3b4c7fd413583863fcc072819500de083c356922b036e04d40f4882306e6125c63882b31ff6401c046900b01da1ce209bc1370c4f08d48048ffb04171d9c449413780da3fcc0ca842901ca082c7fb836b036e04dc3458627242504de7f9819500da04d40f48497001a31c48038c39011a06ac15382b51ff6402c0768136836f3fcc07281950c42188c0db83470649082e0e1822b0562082c918c6ad26d248ac911d31b001a07a2909c2f50649471612183749f9b18e480549f7873a27da77ec2111fed3bc67f7830d1ff93b9e1e69004841b0714155822d04193b960768e9d879e3cda743c557201139ce1e9900493af156c4eb80809ccf02fc3244e5d80de03b40684e3d8d1e003c1054e39832e0a9c3474e1f80ee03ba707c6f91c030f547ff4c67a006024406847658716319a161c06d084e022407283c7079a3ffc80280550ece3fec0e88dfb0d1e1a5435c8c7908a60dcc16282c3045e08d413c8ff70eca3fd26fdc1951bbb050c7f74dd5861a3fda6d7c08920120f1c7ff87671ff607447f980e5085201b40cc868f1b5d074615182a505523fe47fb900b03a2091c7334daf9fe6145c0cc83c71ffe40243b38ffb01ca365e34a8c7986e606f25fbc143200923ae47580c5006e02042ad9008968b072411f821e9523091c8044a1f848627ae71c864891270f1c7ff45538aa63ff2411c361275a3fc404286c88d97021c44940058d1e1b2c32e80051d65084611782b30a863fcc1b98641246208423b2c23f02c1154e31c90068a9b154c2a6409b8136063a3acc3c7079e3f32370c1b906760d045a246d397c60d3c5e746af97ca0d3c5e846678a561522199ce8b081237720b2c4e302c9)) (q (ReplayFast.packedGroup 6 0x487a3f4ca9f14b6286c1918b688fc32d045f4831f18851f063e08d870b4e36223e0c59d0b4636123dfc2d710a51eee0cc819707d11e8629982768f3314ac79a876d12091dc627584828ec34ddc919474d8a56375a36fc0e9028d05fe0bf851a8d972c843af812302c11b26255920c8d7f039496b46b3872e4f1a356c34f27251aa65ce8b7507c22ea234ac4ed031d1a2e0ff82030b264f32340d083220e40f48559151080a17aa336c39d073633a2332c45d0c1626b20e0c19503811946328894d066e252a328c3410fc1189e03a93a68c4b05a40b781ab091516e62028fca8b5f16bc2dc8a668c4300f402380491f1516f61c8922c8b730e6452f45af873a297a2a9c5751ca9153e99c8e028a9b108c27092e908351456121821e8a0f405c872828321c513468e683d51fc9112e8e28310887f0b9c4089360886f015c0554435a7222f7220ec453089a33fa1f6d41f046608ac7ca41658a0605921f5c033003e08021dcc59124110ec62c981f725510e3623393d887030e9c74f42d791561d7a162c2e702460c0a13dc595054102060409053207a09ec82742c39a7e13e46ad42a7a666357a13fc5ed0bf60c52134c75907aa3f5a118c2ab0d950836232860713f20ffc25081e9872e4ab20e8c4a72429071e557833b169d05e69c08146826700e48ff83a5203104162ca9396810302048bd8283227d0206143827f2279009e0d48186802302040088f371c3e009a040c08120023b940134081804e03140824027804e40040408133088207448034135a5721dc2099c027200204160088e0f1e6d02060088f371c02009c8008385004e400491680111e6e019c08283b101023fdc1528027200210ec80182310882401c63d86b90886402c2e182c506c204d4099835b1ff904ce08280811fee0a941d880111e6e019c01390010876400c220900718f61ae4221900b0b8622a2040d009026604141d880111e6e019c2ad8e290e263fd48038041046e10ac040900b0f7e0aa411281790f12400c04492868103156c09a8443010104167fd90090266071c7fb855b0209071e0088f37046604cc03a81e9026a08347fa82c31ff2222c354932f038e319c1068ff505863fe40f4888b0d524cbc0e382a7026601d4804813501a21eec2aa900b0b0e1ef20e3c1c70556021c1538ffb0266004479b8067084a110421d8443200e400c80582690aa64f92161cffb2012004479b87e91c010836099807503d2004479b813504190a9e7fd813300ea07a480480111e6e04d4113824b048a3fd47fb820d854e197495c820d1c5a3fe4805844307790a9e0088f370a2a4cf2107c4e50751082e45b8ed883d3004479b81e9079e40020f4c0111e6e15041ea93751ffd07460cc8ff2834b172417041378c4a1992040c07501a200c40404133a002009e74e8011a0123fcc09b8fef00d2065428a8011044e093c123824d1ff63fdc7fa81d106e63b4435693690f3248ac31086bd03d20b5c162800d08962c62008c5151fe604dc7f7819500d2082c7fd81d1034a402c00890010aaa1d843c4820f2006401c63d85171b2d00460d2900b1fe60b0c801843f026e3fbc01381350022125c8038133010a3fc434084d10fba141a099c20b1ff6074409b8fef00d23fcc0ca851508521a3c34a8011092e401c0d2900b0586400c21f813518f2144428640119fe604dc7f7851504163fec0e88429114e082c7fd81d1026e3fbc2148ff3032a145420e83cd200a069480582c3200610fc006801102660ee497385410b721a641c685af200d06961058ffb054e40047739001034a3bf2153c42d04163fec0e885151fe604dc7f7819500d20dcc15390070a2e0b5c34a868f001a1f9a105cff30e9a145409b8fef032a01a4076820b201610b415686491fea008c0a583812002275c7fb82b324623b421c0c3b5034a189c35f420b9fe604d4359820b20020b0c80142d7876231e2105c43f1cb904de0a190050d16050c8028ff3054e401c0cc81371ff61d9c1e98ffe826f082c0e882b71fe614540138135026e40041b98143054e06f480385250d2a0efc09e900318f61b7c1ba888284173fcc28c8bf6834b2a447f982c320060ed41058ffb112601bc013805528624f2406281c90cda400477e90091fe60b0c80180910b860aa4037842900da145409a8a91034a19440a18fef032a0dcc58c87c124f61e820d2cff306e619020bcc1a3034a3bc2082d009048a1efc7e64101870a1d82013c105200210a428a81011fde009c0ca8ff2804f04047f782d701e24b5c1c0900702f23fc4013802d026a0224801843d09a21914068438182023fbc0d181052002125c16b80f10a2a4d5c01980871501084621a93bc82f302140808fef03360b5c28a8105200210a407892d68213041c084899c820b208c220900702023fbc21281a30a2a03c416b843b2006022496b4101806a05e4080922d20010406082900b042200b4013813502f2034406988eb1fee04047f8808505ae150c21b8ff303261b22082c179020a040c6e88dcf18e216fa108c179020a040c01a8dd11b9e4024108854f20010846016813502f223ac7fb83eb201608447fd8e5d07010fae081810502f237446e788eb1fee40242a685bd0b9208bc7fd438184663cda0bcc8eb1fee14548c38ff9084a01ac0808ff1010a0b5c1f59001088210ec22190072006) (q (ReplayFast.packedGroup 6 0x54c9b5811482a703240a9441d8976239c0f4cc8106722e8a089c4bb097230c207ac4fb093100ee01d84b9097601d491680c90236044c20e80f5094211c417183b508c2182c27d84990dfa1a0c38387490ede1fdc2c291f881eb128423885fb01ea181c6a392ad072e0e6c74f8cee81eb181c916844107824b541df84a109ee17ec229844d03d221b42078cf115f24d4c42380f50ae62982207c5f50c02103a0f4ccf51d3e07a46a84471878215042388d4b11b2237427b84530c9511c61da860b02bf118427d815e883b0f042a0922d084a12841da841d124e355c4928d7908c213d430784990dfa1a0c35087070ede1c442639393177e280415a819d01ca114c6da441d877e48b422088e70192128417183b500ea054c230841d16fe183c24c86fd1d7e35c220ec075245a0324220815325aa128430782e3076a09dc08a41538bf6353c0a98381274231d419c8b9a82270efc916844111ce032496a82e30bf60ed403a81131d3e0e041cb9195274209dc20e8c4108e2330419f8b9a88e31284230936b022a322c5bf8cd31ae20d3c29686a6883b3a34250841d18264dac956441d8942182c96d811588c213d424c86fd0e0e1d248fd85850b124632089c4a105c60ed408a8113083a11c4305846109ea126437e86830e0e1d243b791fb0b0a1fda238c4a10c0e13dc2268c9d06cf0fa41b38756883b0ed40b1844d19e5058e305846109ea057e24c86831251044e0a98113089a34420a9c44d19ed044e27a84610c1e044c24c8ca50d061dbc31f834f18c104561df922d0882239c25083b5022a35e46a78b7f1a0e183c0894115877e48b422088e709420ed408a8d4b199e13ec303846109321bf438391f9063e1aa41738c2c822b045465b831f17220b9c608411589420b8c1da860b08c2045427d84990dfa1d242968d02822b182c25083b50229044e2308112822b118427d8113a58e36c201dc075245a032408d83bf0882239c25d84b9094200ec69d8d6111ce17ec6ae8d59278e0e5c74f8c7881eb479c2c38277231500ee25d83bf245a0324220807502362fdc2508c67108e0efc916844111ce01d425084bb25aa032408d8bf7083a319c3038425019e03142fd83b500763a7c1c08397007231c413b8c6b01e2040c41983e90c3a0ad43ad867107b6115407a90ed2136021c96b40f580ce02149e092b702c6057c19a90848077239c303811b094217ec238827718f631ac644803b232a03d46748113033a0fa207accf901421d5c2268175137500ee4738c7b094231ac64480f50c0e17ec238835f19fe044c6748cf910da4d1c17893a10076045433e815302bf057c3ab4cff833a064c88c4cf999264acc0574c7ba10a31ec8474ce9a0d231ec8264c89a1da43fc63dc587089a33f2633c8e7019217ec2268d0107024654613441d877e48b422088e7083a114c6b5441d877e48b422088e70bf6107474f839708a635a46a193c71ac51076473841c97ef01d491680c9077e110447380c5097612e463384a118f631e45fb4c7b89f211346764c7999f23562638c0cf019246541af411b8236049401c4c6791ce12ec25c84a10bf611fc74f8381072e46545fb84f9181d2fde6ac8b7f1a764f1c6ae447f89d611fc0928121083639a420c4661894a19825dfc60f1e35247e1f9891e81b3036473146678c12199a44ec4dd11390e0e21783828c77165431d4a1f81da287a370c2790dc12ef6275935a976f022c990483b848620ea0afc17502bd2ec61158ec29753164c9e248e789be239a480c08312012e5e0d392948f23180c3c84b898b262d6a5bdc6131ded2da6271939a96ab0bb49604b4f870a0e3c1ff4b3f877e107a1d5d347184d044e70e83ab02252c6603481a116312ad602d838708220eb21dec1a907791d662f68eda84d309a41e6875884d309a41e983d91f9109a613491c0955f14ac91d4a9f874212c489048e988ba23a225bc4b727562da2441c5930f0912de44184b695230b4c1be4a1b873a42624ebc3b709f24262441c89511051a2e2c982cf0d164f124a6c94d246d09fe22d8ef504fd12de5de84b708a62ea2325c4b5249a1d7434383e9108e0ad4224851b0c963c7a0edc21b03b512de25b8a1b1bb62efa25bcb9714362efc4eb84f3096e2ef43098bb7076e1e645d842298b4608a479a4a81929a3c0a50dc6070c36275c27984b7177a31445c48a81094249943a98b97153e480c22e83e90fd2286c79a834b167e04bc5484a81972e31445c484a715022a7ea0089d6950331445c484a708ba186c4eb84f316d21fa450d812f15022cfa50dcb6913ae13cc50d8af095230c4410c8bb695030fa41a5836b27160c44122912694bf12e444048eb878e23aa52dc60f2421286e1a78b5493af12dc5de852309ce113c5bd49ad9dd24a6a321c6430b6512de4ba84b71bfd253683b85369153184c92344b7896e22a49c28bbe896f12dc4a685cd11522efc92687550e3226b42b98bb1176e14ac29b839d18a22e224d6c8a9177e49343a9920309e649641a583790fd125365cb859911522efc2798847115212b45df48eb8a561512455c4e70a4d22a636c8b3e896f13cc31a859117622dec5cb860f11522efc293839b094212dc5c49099076e4882454c59116f62ec445484a1050212e45c448a98c6a149a449c4b30501220e55a833b16a9208e1d483af00b6) (ReplayFast.packedGroup 6 0x38947578593016a25ba05ec1e113f902d61218a1f077e135c08586d100a606dc3af8379061a02d47588680816b02f405a80fd02120a0c87740bd883602f4089815702622bec67e8cfb19da298c68081e30d91044e05e841b0262044c630413188063be40ac411394760c845a3410981fa042486f851721f504263c9866b136e4384098907881fb404c28b9020816b05d483a40818ac206dc2e982430c92014400f86d102d201362e68635031d002608580530012090c02683bf010218c43198419020603a2040d22d088210942b0800904860efc11f806f00fa085c026808b007215742b1810b036e03f408480b5034605cc040811307ca12fa040c03901e213640408d1f239a468c88091ed23d6479407382a90986067c201825c816b29343ed937b09ce02d20d1c0530fb64dec2ca8103a7720a6a026c04d245902068ff8a60809b15840048243087608fc10b807d245211040678219021606dc040813f0286385445f810309b21494243899d1a3e385c78e8f251e0237cc0268e528103042c21d85610012090c11f821700fa1104064855d0ac606dc029806f0102051407e84d90a4a00ea040c2170876158411f84410192158c0a580810226068a0bdcb8507322dda0bac17b02fa05d480a41a38296158c1f284bf1bfe0c14150837d12c9044e300811323fe2672040c63507ca2e8ca0240098ac2014c08581b70da227ac10d800901da20ec16e864906c21d7c13c801d003e014404081430606033c21d84410d0211640d1837910da05a44db806916b618d4712852309ae0c1c17c8011210241e484380bb0ec50c1e5c78e0d17390c0e03793ed058b0d5c1bc408182960c341bc404589ba1394237403b8c02347c79340098ac200ec00489eb060e086c2ae856300a606dc0408303008902060a28b4509b21804319837d0a4e3c9c73c8ee106e64e3a022c9eb00761b4408581b700a60c342b082c5008a02048899089217a466c20485ea858b0efc3404081846a0b1404090d721960efc20485c3083629a2162c235210244ac2e182f9143902060348287046a020c1b981951056424c21688fe808b414c0089033207a40441b98195046a1a1201dc9eb036e395402989eb245a031432482c500a2110408586d1077e06dc2b0856306ee086c633804502860c54340803b1d6e02043f48519124e08d48bd91a90b0e4682022c525008a144c5b14c6784361b44029827705312d160288e6701f927ae91680c513d52b4e5548a6b86722b4a22cd0d5225241bc4159090808b46f4022423f8012004a085c38500aa01bc0859375047e086410d8649017e04e401c423f80aa0e140859375075e4a2c916813f0286033c09e81031c2a1214317899c82174dd411f805525160e1403783af0df20324062843b0c92085c01c811b23fe11644ce810b271a004a22cc11b0226052a11fc055047e192410c9374847f0e14062922c80a7072411f821d168a11646338d9100a619243a58a6a88b3014c0e4823f0405026604c845898cf08fc02981c9043a04fc9f94c238106022480f4bfd818e0d6a337c5c323390266337809897ef021c041808920952e8e8ff83fe842302141084b079452306c1918bdc94d7185c3df4a618236121a3dfc2e706291b2630586c8872702441c987be940318ac2fe846d88da2802526c4e903112806235803893ff0d0c19e8bc293ef30dc517832317c527b6498897d064626421c9c393102126de8659011213a41cc86a804d21a526ce5358ca49357129c2588a788fcf03dc3f3497984723aca338c6151de61b644d786711366491422989b68ce326ac4dd89a90c220edc4f689b724f224d44d88979073a0f6e29586f7045b19a433886750a7a0f6c116854893db1b6422989ae9377185492f497993523c0c4d54977867a0ce44bc480b9fb63fa20cdc80b0326066c84f480b9016425a0d0d0b91eca06547a9419d833a066c0ca81a121b906764bb8193033a42824bbcdf1212925ae0fa8304836f091c0db855b006e087a4a5c1a90f5924a661583b71821249e4fb89fe924b14ac0f2853c8a3347448c185872391068e0cc81a32149144e28992fe81fb01bc02880fc808b42448f591cf225241bc28c84090089237619c894a91b30c341124763a11a424c0248762914b0d24569487b835a0de49d9486d830e063c27193ca90671eb408380cb09c2247c9d047f7810e020c824443d835610f4583803525e11d5e2f785f90acd173e2b985ce8e0f16f42b746bb8952118427a86d48d5312840a546a7914a1aec992467d803a39ba096c035004604b2325c0610d9d18fe0f781f70071162606a8da08b0b035c04c44c799462dda24cca9719b20c745da447f949a0c7c91244719aea4a746bc441d90f62ff2207cd7b1c8627b20ebccd71b062eca0afc5ef0bce057a0e9c97706720d1c4d2416382063b4a0afc5f50bf607620a9c62509a5041e083816e82270ed425084b9077e48b422088e700760ba40e982ed0226054c9758c1102be307207ac46101e9054e2fc85ef07824b6425083bf245a110447383c1076a054c0b18c23166e0c8427c8a2b1e2e15cc612415397920ce459a411596960cf44b5411380760bb408984bb022a11345fe4115877e48b4062844100760ba40eb82ed0226128425c84bb083a11fc2298115081e362208ad2d5245a110417183b500ea)))) (q (q (ReplayFast.packedGroup 6 0x6240748409972e051a201c127164100a6014840308123d1a340c4ed090a122423386808d8f0b8414c4129825204ca344cb4f1dbd1a061d6866580b6063a1c6c5f7071918fe2fb85fb0e0d14860d48188899f13b452f81210972148426781888037006c5d1461980362802236c01b08d90e4e00d83928bd7006c31f411b8036046a1dec01b0779176600d92708b73006c75d443f803610fa2b6c01b0ec913f600d86188267006c099449d80364eba237c01b27d9116600d88528877006c9e443a180364e821bbc01b2329097600d885684b7006c39c41fd803648f20dfc01b0d8d034600d80d08073006c01c41bb803647fa057c0af01d617420aec3a1155d053608f873c8293165437141318c060b9c2de410987422a7c2eb85d91ba614da065d26b11e1030692891c7164102062ca80a7053d01d632b825b0b8901ce8e791c9098643f2038c01b26d901be92593e880cb164490d403f874a1dc2015c21b26e100a62dc8f428037006c340803f00363964418801b0d0213f400dc02900e60194015801b0f5212ac305861d0eaa1bcc037810d01821162037c073005601c403780810291006e039801b00ea092c0658131021203040a68780826301cc0ae40cb80ea006c1258131058e01cc01480cb02bb11bc01f40cb80ca12c492687550de6032c0868109860a00fa065cb0f0fb20d243c14073803601d409880cb00e6092c3c98108829b0cf44274109805234b4250924d00ea04c403982c71ca204342f581090ffe0d143eb41098eaa1bcc23e839d02620b54098890d0e8e2422039c02b005239440868d2d094217ac3d486650f4900a603a802b0f8604c416387eb029a0d1440d401b821201d4098802b0f860b1c039806f04aa006c0148205029b01d4098802b0f860b1c3f5846f06921e3a084cd2d02620de4250810924ee2c843af8e3f021a049c21d4109894204c401f8e511c6650046ff40cd89ce26fa040c131093a00fc04080cd067a1dd2066c10902610306093803e80eb0df4098402b82620df4066802b00ca030403a8073089a22b4275814d046639ea0a6c02b00ca0304066844d115a13bc3c7863509c218cc3dc8131029a0b3c3be807300de05747b48f4102ee3de20aec02b00ca0304066844d115a13ac46284af00de08ac0ae84bf1f210576098814d059e089c00d80290401053601580650182114c49540cd844e01cc03780cd0d1206ec4108582819b089c3e4807300de006c01480cd137e15b40fe83ec819b030411387c900e601bc0df83ed108615b412e402b80560334060802b1256139c22788ac80570304015878f02620d2444a87ea805704c406082270f9200ac00d802909d20df406688950fd6244c10086df03c615b44338637118a0ebc95140cd844e01cc037801b0052160c1f6872d040503060988839105601c40378377064234b40a380c106f20d2c06688311c7e209a066c82b00de01c40a3810d06ee182c06693fd105d033641c83211a5a01bc03881470182089c3af8e3f0e5a0574113807500de15fc0ac40c182621f243f78e33029a13a431b837d0182164c0664839905601c403784bf029d20ae2f5807100de00fc0938146904f235490285a711b520863e4801b005206fc0ab82008e5b04c43e4801b00521cb44df47938ebe36f23c6c239046644da3b1c22b1f251cb61be81fd85260802060c227018201cc037801b00520b740fe85cb07d909760a68636837f006c0148202829b01cc0389436819b053411380cd00ea01cc03782930b760fb49fc857a837709741198e3a816306fc05881ba88df01c4037846e8dbf04c4039806f003600a43448e4107d90986130872c8d0b0e742958a808d0312f469645eb897234b22e9c4df13b1158e2bd883884f7029c13d455d8dee144e2958d9888df047c0a34131a73e208419b8130887710ec46a8835117910ee92d87550e321bcc21d44598f52505c3d2443b83ba2f2c469941711750dde25984ad11610c0e29583b70a6e28fc482425d80de38ec115823f845e3e22116c583042f22a42be41578b2626fa098c0cb00e601c498c88268217490c9428ab0821304240378955007d04264348305010204c40ab8b2105d612e4084934b093a019406582171b92042a10bc5c108a6042e19e878c821325ac43485fb177a042409884bb0102042c4b588690bf62ef40848b21042e182c56083491305085e182896b10d217ec5de81090262128404081dd042e0cec19e894f0736255a10bc33b067a200c4ab41e1855a051a0dbd15904663ec20d1c127060a21a4175837d055a2c840a3819f9da60de20bac8950b05055e0938b211b8104c6093830506fa0ab40a8410b867a0cec4af408198a2020205ac39b1005020643485fb024e020474f80b50bde497c18281dd0262049c74f81271642055c08541599cee392a0abcbc507362f3a098c44d18c1044e13b829c821712d45e788030c162f2207ecadb0692267a040c0b5024e0c145908dc110d20bac2fd808101f904260938b2109da06240c788bf0dbd03f6030882100722ef42268bc4816b049c5908bcc81030ba443440538a5608b2026c4ed091100260048561036e48b4220804d0b9a18d4291404da45a03142b08009036e174c121864900a21b440268009245a03140678441036e02042b085d3048619240288a1f248a014c3af85cd0c6a) (q (ReplayFast.packedGroup 6 0x4842268bf90e7a2b2c19d8bd281570b440558b8886cf12c41b38be3068227dc5634367896222bc1b38b2909d2047c9ca818903ba22fc354920c829b053437046b38686260a258c4b10c36430c83f8607214512c61b389f520fe0d9c4be84b90242236c359804c86cf1b844d28367130227dc5f084b113e127de19b83231652502451049f1a45e2f8a4c0cbdb06860c8c4c09409144d26961b388af23ea27dc37043678c364b6c25a836713e2196c38c89a5037214b47018d95072e07742c7897c915f182c30d88ae92fb29ac7918b2e86cf0d9c5944949929225f21b3caaf06ce0cdc3709409064628821b3caaf0c0e0cfc59a8b39095613e41b34aaf97b22f8c5f08bdd25da12ac5574adb894e032a568c8e9195d2af6047808b053d1b9e3d686e6948b0e5c3f249ff93fe27b2500ca4514012aee25984ad1701271625689c4956f12b468e4ab1896a12b46a44a018c06164c4b581f505964fac1dc812305420b4405548af915e2c1a4fbc1270c3625ac33b8a0113ed2abe1cd92ac954b0e1c91f4a5f89d2063c050873d14be12e4704804c954713a409084b926052a8664e926b194d055e31584dd02ad2a7e2268b7c95031f9421d810485a3164c168815f0535282e9308a0b03c62a92535c343067e2582531c71924d634d46fe8ce6938327044ef4a6188a6340a4a8c343068225424a4c34306822522475c59b11d51e462ff8790821312c408440f58c1e03d2114c60d0451082e167820a91ab0cec46a402b8a6600aa4bcc04112f1247e270891e8613021461141638612058a4dac467177900160358004932f019c943443f8c0610fa3c8cd8d0f21038e0718e388417092c105495d895a4f1a495c0df1cad22964958c3c8b1f02042c787c481fb22bc452861705ce0864477875f24aa0c4c0ee895b01fa0d2c92e895d0c0e45c2452c8a5115e068c30d89b5132e347a4dac8a5115e068c92e8def134727f44ae48a5915e068c30d88a51142047c9ca8997097e05440a5824902c60dd24cbc11f06f213a462248a5915e068c4cb895b114a48bc07e49979bde22ba452c997067a22924cbc997067625424adc95b06920cec4d1495b95be0cf44ad48af936a12844578651114217ec440938306822c0a457c1f5281219dc2598b088f9322bc3e48a60936b26d432892550dc126d60fa94090cee26d4584922f132525f64be8349157926be4d7833d189929864578c48949b333c6578b0f197926a65728349135126d65268c53067a26d231fc5ed0c7d29361a18337134527064e080cb13950b269f581f5058e057c0b6409f8b2a027c1644a478bf217bc2fd83951e9e15ba522c5f527d528d61ce8bec94270e741cd8c588d6712b43594a0183ba48324fec7472505027604e8ea093eb049c9df8ece8743462436d917280e30e8403849f387de4be24f7cb8b067231a24f5ca1d067229224f2c33b068a2d5a4ecd2f7068a0cfc4fa49b7936e2aa419d8b48936f0d1453549b1a4922aa41a08b5c93572e6419f8cbe934b2f8c4b8c33f167505e60bc84ef12e1255e8458b8a81fb03f419d833d12ad264e4c9899f0686313a4d0cb5706762ada4cec99d18aa2daa4cec337067e2d5a4cccccb067e2e924aec999134a0cec4ae4999867a0d245704993866e0cf44d84971a5ea2a440564965946a2d02038c459006601c24b1c1b106bd1d3e148874e92bf0de44a3c733035a053a42dc1f910b5243648689470676258a4acd23713a925560879416929f2a3c2558a7e81f3054407c814e8eaf17ec2f78e1b0ead208669e8820834f069c0c08146876302841d84943932631fa49ac33b16350b0e16184f71e5d24b64968959067a2b72496c34906762682478c8f1126a0d04496492b97ca0c7c59e4927929606a4373c6e70601244e489833b06722a82489cabb068a2cb2458c8b116a20cec55846e18dc20d0419b8aba8dc32f0c19d8abc837306e437093d3154924361a4833d1545242601a845889a7134c4fc48ff95e60d0419f8ab691e30d241a189f491b72f7418f8b3491ab0d241a2896291a7291c19e8942918b12b42598d18917b0e6468548bb96460cec64748b186720d1456d48ad8b72159a434c05900ba063a225c44b028d219e236848a90af030c16e485394320ce4522484f86422ee2421c9ab27a9140e26e85030a4520ee52a833f142912161ab8484907313e49f44831863e2e1a417ce310035209e22e84f915e2209c47d482b91f642bc413c10d24251ee618f8b948ca319443dc833d06922b42410d2a11ab1206e0a5814f023a19223f5c7eb068a0ce44f947ff828e50c41ff47ef85ce1d7c45b831289a7119426f815301f6134a3f5ca09067627ba3ecc9fb14251f5e06193268f930d0c4cc45fd8c0218ac23285fc8f8706d449d470793ca1da2244c48b0c6617f2242c13b0621120e31885d4823713ac244848509060e9408d448989d6119c0dd811b074e12222fbc5330bee14c408d8484853b0a6c383829c8f730d0c32847a98b221732094c12102511e9607d816e85df0bbc9ee45018a0237fa3c9ce7517251e3e93389708f070d0c1a38b648f0304e401c41bf85ce2c840df92328efb335418f8bae8eeb09ec082929f0fc91d962c885d48e730de41af81b11bfd1a5605384ef03151a0634080a70d2901d62ce80748e5b139c709470780b2080a36fc121031e) (ReplayFast.packedGroup 6 0x162436782c895e312fc4af4389871221ea56fc8e10c9121ee04b85828ab31564320c391245216f21f1c2e70c0604c41c892288513053c43d8732836f06dc22b409786c2025c13a83e307ca17bc919830100ba39546ef8ee30b6e0df499a82890c82508c9db84568c8305641df83c3018a4a3c22b428980ba16dc178828904e219024fac233079e45aa144c2f1051219061fa9375075e0e1c32043f582b20efc0db83f5071506de11981b722f2161c8b742759b2209d21f1c09707c615f20f6c23b047208cc8974153826a1a8c1c388991192070c115832d0d8a1b0c2f08e0503da011c0a948c99f1e3e5c2c38f868d47278448886210ec6070c11581ed0d460cb23b1cf8d078e3e2a09ac53b070e1d8c2c2832d007a01043619037026a40d229dcadd0b0a00f4164c04105910f8e29d875f06f2228c1f140bb91923da47cc8f4101763de23c6c3cf22610f8e29d8305246617ec04b875f0bde180c2fa837902be048c51085f922ba1b3c1f1897c8ec708e4119913b225a161c89943e3a46617bc30185f90bf617d48ae83bf0ebe386c4a5876109420d84178827912c60f8c56f82a713ea1e343b1889895bf2b7c44c872b15e208ac7524adf8b3a2b7c0208239065a1b1431185e10cc62054759910c95bf0f548a5453b86f20df4579812302322b7c04b853b017e031416685b902c2080401b8b1516f524467ce83c71f3d14ee56f8613248e2bcc0a082fd0a76155c18b88a3a69e16ea29dc37d012e0b740fd81f306c22bcc08c8adf0c26491c0a082fd021a4cd4178853b062e0d5c19389270aa238a43618e051146081c461c50b04bd228e5108613248e1284301871d07262beca06841b1186113c22988a29187230c551891095f7180c06486190a0a111a29dc2dd03f607cc30992730a7617c43d980148a77184c3018afb0b7a47f42dc80c706bd01267ae89e103421cac44c8029078e0124735853b1fb92bee30180c9245216e41c8893495e70c040b1814695e327d42298a89073a29b2570c3a91c2610548544adf812e15f2108cf4d1ec63dd47ee8feb01b608422cbc59715bb08cc565c3d5079e45924fbc3d5207d27867a183c71e8923267a080db1191260e7d78fe70b0e3f7a496cfb5078e3eda464cf591ed23e7c1088fa491333ea47d04833844a095a141cfab05063e2a04bca21012d06f606e81bc81670cb436186232572198c75980790b1202cc8128ed1204d1cae7d58fd30b0e3f2a2cdc3d51eb5165e19686230cc6038403c4585865a188c3318eb30b121caa283c1a1065a1b0c702859b02a6035c0de43f58cc6188c19640d980be0184182409781b23bbc113836105e2216c548832d0d8a1b0c34986232682381495c86990cc6025c31483e51bde16dc2f780a924660c040a282710716115c1df8e4a871716241ea905e812f0fd404b838a87eb093413ac761028a0c1204bca9110b63bbc11383611bde02a413a859706fa092c12292330ebe0c142fd85f50bf20ba40af8dc102820de43718459129613c42c283bf07ea16ec06881910a0e054c2cd809701ae11340de458593060f8a13ac40110b62a446f780a9044e106c04883bf00e200dc2db837d04960914919830504ea20cc0a080970a0f16243958eb312f20b260219038812f054c2cd862101ae161404b81770a0e3dd47b688991ecd054e79c850b1e75036677793750752089c1b082f110b62a44164832d01520ebc36186930c4600dc1c38e050d321af433188c902a612843b0824b049a09c41ec83cd1e8a3edc06c8fac91930b24777862907ca16dc2f78301028a09d445dc4570c830f3c56544579fc23ec42c38fec82a7054c130c24f06f9054e1d481530c5e1384130838b8ec20e26125837c84c3216c1d7803107520b2454880a91dde4dd411386030c3e0e2c419826082a72a441d482c910b602a47779375044e0d840a98761049616dc1c48589079e41921c4cfb90c823f9a0a9c85b075e0e1c54883a9059202a420f862d071200d40188eef26ea089c301861f071620cc0a9826184c20c140a084570b121cac4bc83cf20751cae1e7902e88af0d840d0859b08ae278415385051ee205dc7a4445788ae114c0de459b9eaa142c7b2426190b60ebc01883a910660e1c1648eef26ea0e5c0ee82fd0a0a09844f089f7119222ea130c92d0b36114c13040118b121cac0084acba3c647542c39184958f0b041e382fe854f4ccc1534aaf8bf20e52551c39d244e381a52fd01d0a4928861be86d9097a1d84156895e93ef34ac4fb8d6e854f353427d82a6926b180c2b7915d1db237a2130c301060a17ec2fc81dd07c60e541cb826113ee24d464149f7a54a4d149ce4261960a34941308c649193380c38b870511924dcc99548c99a3a31a44648d2293c327844ea92a7139927d65398a95254e29fa114cd291a3629c469a8d2f09f208a24f8c4a51aad27764ee84af094a352a4eece451a5126b62298d4b1a5235cc3428d6c934b35dc6aa88fb1a6d26361ce93291e05260e38983949303260419e845313b926062298c8692fb0df4457c3790d53215c1af44b18242297a253c91f06ed0d9e5f885b909390b46304860b197505361b38be7029a0d0c4c6414d85a2053425842d186ce2fe41688c171546302425389ac89630d9c74642d186ce305c3058c2d095618743ae82d10cc23022168c367185a))) (q (ReplayFast.packedGroup 6 0x3e6059821704ae025c07c80b3164204341148097072602cc4ee82170c2e0b9c16b836105e205843f78317057f0afc7f243938b0603e605980f88717417468288fb19e5085e10b80b301f2025c2c18151021a13fc114872d075213441bad28313e234e2114c5b70b0627748f687c10c0e18743aa86f309a20e5c23e82291a6d085e05980f912be160c28340f9842e18a206cc09712b502ce059830501b202cc91982e90ebe025c10e83ed146503662c183790696025c25e810d13022692059c0b301b203e4129d359075d03e612980b3075203e425f84ff0e5903e607c82538166036404b86030afa160c1d483af006e00d4100863b02de094c2fa82e705fa09dc0f08ae084a70ebc1c384bd0c261c7424794190a12350419840b38c0602cc1be837915e60bf412982dd018a13fc0ac83c30b7a185c4be425384a6186c25f837915e6046402e82fd016613fc25081f30e5a025c27f860302b21904302837513820cf45e943758c0a185c30e89c1067a1d546468a6318bd094e0ee809704a6355c69c898d1b01094e05980f9812e12f46ef83e50bde0c040868379069626b44d240b3816603e42c1857d0c2625f407ecb2105ce22dc0a0831681f3160c2be80f924e603f431685f50c5618bc180814106f24c1c9a79335002a07ee211834c81fb160c2be80f924e607ec0f980fd04a60df41afc30105d607861bc8ed303c1094e30182fd0232156207ec61301fa0c042fc82eb0ade16ec523922881fb04641bc837d06be228c49a80c70b7103e625e861303f607cc178809706c22c841738327021a05041bc86c3062e0df41a589271c0a154499a8293134a03e4461848e81f30b9c04b86130c061b8c1c9841b09e2114c47e8618819b01841d483af0e5a4d6204bc097019a0dd46c892330ebe0c14174812311c2192407e80f9044a094a07ccd91060a048c3af88e10c92089c0a2861b06c20bc412182c7162e0e844de8d1e819b025c07c92330ebe0ba41ba80cd01fa089412a40cd812e03e41ba8305024648cc174875f06c20df410e80cd07da0ea440385af06f2447482f8fd112961c6c87e40cd860a48cc17482eb0bea1d7c30d8603043a0e2c066872d09ce057c39a80c511f21d5c1e181591c3222ea1c5cd1f097e3f94893915322e6251c4bc91bb0cba4ae45d843758166025a05dc0bb1f090b2619286db0d863ecc7d692b91c550a261448524857f09c418683f4851313743224257928e0a241ba41f995ba07e4192423da08e416c2c3906083f3166c34986990c9a07c61ea8840836f037c15282bf0d7a4d7c9b493f081f3025c05982f101f203f40f881f5036e053c11e89a303f108f612b88d906e907e61138361047a29d20dbc0f903ea07e404b80fd0166186c25f837d266a09c40db83a928464dd42738523203a22ea0dbc0fd044e02cc1b082f10b6e056419283bf0c46115c331838a81f3025c05984ff0c0606dc0a7815101f2043417e805d05920de44af830f0e3a11ec1008037039a0114293447b92be0df405984ff03e61cb414983e3137e137440c88c513fa345455b866d08be11ea164c1b705910fd68c48b0322e50b260a880970166186c02e82c9075e0e1435541b7812e02cc1be837915e60bf402e8119036e2bea1c4c3c102b106de30d84bf016613fc0f9872d06fa4edc0598389192a0ea42db8159077e06da1c4c3a906fa13fc30183891db205641df86410abe06de0db85af0a310e261d484ff0c2e0e22059c61b0af203f42c1409787ea0c143af8731028a26f41fa9233060a048c39888e10c92051404b80b31a3e0df411385ef0bea17ec1b0860305e2090c0ec83a08e630d841fa875f012e0c14091923305d202cc1788731044e096412a832d05a60b1c75b86930c46089405486990cc62bc411385f90bde0d84288837906be4d3c45192f903220efc58a84568e631d7c182810d24660ba44af84a1043a0fb443d43f58166025c1b086030e62089c0fc81f103ea2c14548837d06f202a4156823d15e609c417e811907ea257c0a7830f14be1f1c58387c1225641c47f6871b22092c1e58d8b1f0a622c1a1fac36106f22bcc28882f1044e0cb434986990166025c0a083f50f8216dc89590d71fda037432643f586f22bcc08c8a91015202cc58d80b307e92c6e914922d0b7615a21fac4ff06c2180c1788531160e0fd41d4838509ce15a480e8522962b16240de9032960b36445824b078c8215aa582c097097e1cc4059814f160a095c1ba8907128d2c1604b84bf1a3e0d841788731044e0cb4311866301664cd47f2858920d91cc604b80b306c20bc46c8873106fa32549db87c10b6e463c8bc8fed160708cc36d4afb84020b7401b80c5075e48b40ac4a75a76e0e82398c73106f921ee53a8aa3152d1cc6059809709fe4cd42838ed915e20de457993b705fa017408c887b0e5a0ea4398487b84020b7401b80c5162a4c02398c4ff06c2180c17881f30e620fd60ac83bf0abe0fd422b47318c820562283c4ff0c062c8416b82e70c2e046438e82c906f2141c0a78a5f0e6200ac1f185688a0f13fc173860305ae185c38e8b210232050418b821b07130f8c0ac42c99a3e058e25f84d081670df41c4809710f60b1c42d82d3015209141278579044e0d84178832d0c46198c34986990ebe48cc2fc85ef15e214441bc892702c6228c283856f0166) (q (ReplayFast.packedGroup 6 0x53411d81930af21f042db91d083274fac17485ef0bea17ec0fa885b0c060bc42a08193038a45020c9c19303c1071613c8227100e09dc82a917d008e07140f5869f0bc24ae432f888b0b12457c50f8fbc83271f6c0c980ba815708a49f580ab0006216c17481fd03ea19dc4b5810d06b203fc0a684bf1a3e14145bf91b881ff1b4c07f825704be0e7423e86f70cf619a43ae861d0bae14da055c22903ea19dc9f582e900060d6442d814d015603fc1d48269047708ec11e8d3284d347c4207911484bf03fc259825797b60d3c5e342538a6248d44f941fd83fa247c016845884932f2c1368d84847b0e641ce8d0c84770e6c1ce8cea8453000c328421792a226a2108cfc1079e46ca105cfc1079646ca0fec91f09c24f3c01c41fb802616dc984824b049213fa0fcc051060907860ec829883ab45cc11791a2839b22f469841bd9a5e0e6468441a1986a30fc5518c0a833f18bc315862d0026429c0fd419b8b0613fa0c9c2590ab609420b5c607100505660c98195040e1f4c12f4153818a0b7209bc4c31fc102ee09a83d5017504d67de83cf235503f61ea83cf232d03de26883d307b23f42014c44f14c9000e00180291b220c12001c11f0005035627684ef075100a6001811f005102ee1e38fbe8007068c00140a9817e0b7204bcadd0ec501ae7f4823322ed017e09b8814808b3f3c1e38fd8802f28d45fa400b80be0eba001c097002e002c04b86030052000c091875f246617bc17483e50bea0d8444a925d06fa0de412b82d9043a252c25f80a907da0ee41d485af0087447487e905f0e363f42001c09700524974001402995e60de2001c2fd02320174005809706c2180c44a837d06f2000c314814f04ae00a40218d1f008a16fc2228524808b18a468f87ed0a4d010e17882be80530c3c18680430ace17c4014404381ee1aaa014c56900561902001c09706fa4cd41bc889504e2011451081190282010c2e38029120202ec3a8859900160a14250834b00ba0d841788159284600544df851d27ce109403592050005010e04b80450016225405d805d0fda148c38980428177025c005889506fa011414282fd00ba180c05d80d501ef0efc96a855f002a0e4206ac097112a002c02e8042817715a43f685230882080401b922c808b011425f406b9f4e3ec47c08f4b1ec2202c15580d7114d000e4fa8585065a000c01e86c31c0a397c8088e8120cd011604b800b1bbe39541bc889500ba054c021c25302b1002e04b800b002f3644182805124ba2b7a005c09724ba0df400b875f24660bac0cf814f002e0c1491982eb0ebe17d404b85cb137e067c09182d9059e02a458b82e9043a172402185c106c2180c17884bf06f213741dc8029269e20fc1d4800a802f0df400b8b2106bd005e04b82cf00ba094c08c820b0b92172c02180bb077e00544df8045033e005c014c379029e05ac25f40178086025c2e4820b059e017412980bb0b960efc00a89bf008a4cd413885c106c20bc4005cbf70836053c25f85110a3a002c03580d5034203f401480171e7a3e0c21680db0ca5005e5fb80f712fe005c216842b02ee440a022d335077e106c00a82fd023201740868097059e09c42e083610c060bc424286e7026a05041bc834b061e0e441f181cd008a347c0cd80d5130600a41c58ce683373e8c1ea9166826b0efc5fb8361062e185c1e1814f084a12fc288800b01aa03de03581a101fa03dc09a8f551eca036c39b40f783423cf479d8f3901ca1cda06ac2330db60c9431186630b120f54823400b80163de47a08f591ed2035c3f3400b833627dc00583d52211002e06a803d037a1a6434e92e70c8e03dc2858177215a42d400590b081ef43a4203921c8177025c167805d04a6046410593350b92172c02182f104d212fc1bc814102d602ec07b416b8fbe06a40b589be81ef03e42888f5d059e09c41b089011b8203dc0d089e101fa398409a842503fa06c421682108177017404b8043017615fa09ac0d7255d03f615582b31f6503de07c823303f21b6c06a80dd205102ee167861704a603f41344043812e0d8430182f10c3628842b880430ebe48cc18287610bf617d42f782eb05d23704086812309420de40a081d5007222541be815f12960b642e480a902a604d4480836103c20e5c1d4891f0176302423e86f10df6085c11582331ece3e1c7ab8f7706da068407b82ab0d7d085e53e8a8d15322a1422e84f524ad02ee1b0896311a602ec11c878c83c303e4604853b13c21a8c3b1839d04560a0c501413582a6043430d813482a74d3c1e1413583c20e1c10b813502a62324551822b144d085e09a889883c303e409a87630456070c164404386fa025c02182cf12b505861ec83cd1f3d010e04b804324a2225412b40d981b208bc1198fb881b33e8c11d915a81673e8c1e7916880870df405980430c3e03f41f581e080930aac15982b12301010e04b861f0ae202cc07e92730c3601741bc81410402094c75e837d006e172c2e4933506c2249c1e082f1269e15341fc80430e56012406c833b1425010e2cb803d008608f206cc02917e902ce44a80978166025c1b082f104ea0dd41be82ad01da1d7c919830502be287c02881450c92089c12783a0816702cc6f780d881f32b2c48840b38166085c0b080f90ebe095a0b0c37d06f2257c1ab82dd018a149429384dd0a1d) (ReplayFast.packedGroup 6 0x1bcc18f8aa10a8a0bdca0b4545995a1514658453985ea14e20bfcba7172a2e1c4b984f902fe2c3a2e3c61d0eaa1c645e585bb92e60cf45a945398de61c645e585390bb60d1c17b847713911086277808d006216ec21045bd81ae1ca22d9c2b50b6516ee9f183ae8b53051439e45a7800611f22cec025023e4e542c0873d0f2911f6489837d112a0b1c23e89648b3713bc053818b271a21aa2cbc1a91b791516926875b0cea1d5438c86070a5639c42d183c70a89162e2778ea10316045c9e5458789de04841d98189082e11a474f45859e9e04122c0c11d268515be4218321262115a601b90da8ac711ec2288b6e83a32e445c181d116e9157e38c84b71dda37e45b7455d845e2ba223ec74723be12da1b6c55d0c3611f41b6455d80060db203ad24d0eb601d40e94559804a0e622a8c025128515368f987a889bf49f42d4436d86da137a175c39d05d50ace374885e82132e9c0848b868217042c3af82b28a8f182c56d453b8a6e0c7c64d846d193914de5b7846d16e1141e77687e88217042c30d82b308fb00944ff42b39286042e23e82b30ebe042c29b83210a0d14de5068347126d042e159875f021614dc29d845103a514ee3af896e8a6f0acc3af8895073114ce50a832d868e24fa159c00306590a6614c833d05650cb6196832109bd0cb623e832d0a6324bc19e8a088a3b14ac34d86a50a8e2f2a26fcb2d067a258223ec47d004a122223ec47d096a137c085822706c214661a387ae8a13113c5ba44df88fa042c01280da88fb11f41a38339132a042c113836108fa0d1c22687ae88fb0094283924d0eaa009423e448d8a1238d2085cc51091a042c3af84df0a1f0c8427844df9922127608a860b157618743aa8df91c6912360858def0ebe0e62236c39d08d90d7e79a848d12090a0629592cc82173144001810b05020c84196c34712610a0608582811666224c5984281a56a2cea085cc51004a37bc085834906be0a04196897e89131274648446791d63bb45bc41c795b2071a0edc53303b500fe233803e800b08cc002420d89be083223fc62b091100ee2ff803a87ff11fc4d9406387fe018c41740fb8c6a0a540c5818f01f64f2a284c507021225ba23dc47b16f9141e4b3833d168d13c61a383391265134e1cb801a82cb35942808164893b0d1c19c899e891f32842b1447d8e323bb425b447b975604245c5446d896648e222cc6450a49115e3158da508ca1272223cf7d170d10fe21d8866886f0474332441b94b20c845b34415a3ee0c7c06d440f881e0c8c3e8440f8ff60c843d144079cb612da1fccd291072272a168c60b0c121ee416843f58c364c521f5c14127ad0f8e98b832310850f5e87a923920350f464f28b108797424c17c91568793048499d83b389da4b8a1d0c4ed0dbd0e6648688d5068e23720edc2ed03b50e4e1288907028d0e465c58b81263e2e0a1c5c33915ad0db61a3833912f50d7e259834992d20d1c927432d86920d1c553426184c2054206dc4b526b9026606d8098861f4ec42c4430da7060c7c55d42fd886a0edc35741ab83560342175c4b31d250ba618b814116410b5e236843e8593023c04580bf0d8d0afe25f858123450ace51e8a431482042451d42ab9142047c18282eb06fa0de4436805980b21d3a0aeca9502ba29a214cc941127e24e4084893684e324fc19e8a408453318c1408c5a844300941108ee3219905765398a7f02ba2a6a0f8c27113720cf462b40fd81fa0dcc0f840fd81fa24b2012c02504510a1623683f3109606046e64025a4aa0092141c44f14c102ee1db80ba84eb1ab46ab4229804a23bc114427186860cdc4d34269803a09a2136c3b70ccd09a601883af0841094e9d6925309a908f630d8d1e8417506c5f041fd8766134a0fad29d0b4e162c3b441f183e239820f0c4e318d505960b280d0838b43247af83cb219d06f63a885cc834312ec6ec4193a846487a0afc19302be082a0c9d1ab1f7a0f448d6416da5761cca0afc3d707923efa07fd02307a60f348d540bb8a56151451f8538815717ec557409fa58617a49314025804a502400186e080e312946994025845207d4055876104524fac2f780ab24c6057c42d80ff0b2a3384038896b05d207d40c981fd0f4a19dc04f810d0bea000c1ac8227028a0504a0c81b31c2612840b685b705d20d640128627038a09dc11281a1017607848be915f217e1b5c87840bb8b3a323419e89de804b165405d8387082a111c012416d8da6095c1ce81bc82bf216c11480ff0b2a3384038896b27d60ba40fa80ab032607f43d28677000617bc931810d0bf217ec1ac857525a2094c0af84a1028a0504a0c816d053e09540d982b7176e0eec86c83950b320e5c11e835904bf3f141e791b6847b095c23e86f70cae171490041eb9f860f3c8da41bd8da6095c357855d08f903fe11481f501561d84001822903ea19dc4b5810d27d617bc055926303263bbc07f83a905d60ba42fd8359028a02ec0a2810d04f2089c1df83c3018a10dc0de82770c6a0a7a0dec0ff07520d6431281eb01fe16dc1d48359037a07120f5cfbd20aa31f463b41bd83c206f42ce81cc83c30e7458441c59f8e0f548d84193897a1d8207fc8ed0da6095c357839d1ce21c7c33d847d095e0d0c4d740ab845202ac9f585f50e5a02ac1148a01045225ac08681f50cee000c1ac83a901fe))))) (q (q (q (ReplayFast.packedGroup 6 0x9e402e803b06c2018c065810b0b2a0a84368829b1942186c44a848f0c0e041c30e87550e3205d401d810b0c0e18743a992030c3622542ca82a10da20a6c247885305ea14cc98f811482eb44fc7ca9139179606da083c4f101b5018e06581dd020e0a441d98062820f032c2b4803b0f3a041c73284ed09b621a41d6812988d24aca083c0cb03ba018e303803b112a018c28785c680c7036c558806306420d1c965893a819737bc01d408f8de614e40bf406381b60d1c25689d4809b01441c0403b8076406c207804d00ba018c047810709ce185c25c803f016b17dc96c821b0235023e256860b0c360ffc2a380b521ea0774258810a80c700ec80d81070076186c5b180631cca250a031c61b089a0ffa01dc03b0b260b2c02e85d48077013430b821905de017401d85511aca12c403185810b724af41df86cf0f89018e01d853b0aa100ee026861704320bbc02e861b0aa21054031859509de029c982808f097e00ec794920e811f13bc30b838d02522cfc9b140638c36154420a804d00ba018c25f83a9239a0a3433640638c2e0864177838d031a04842768627256618d437480630c820952031c6010bd61a242b6404d811e05d480d804d00c6164c02e81bd095a0edc8ed84b921ea0e741eb408f80ba018c16585930ba9018e026894300c6406c258810680c701344a1817300ba09e411384b1061a032c2ca80a70e7a045c92687550eb61c6433a806303ba023c0ce85a91d8e1fd45ad419d8b0247343fa843b243d032e02689430962032a0bac41b063e0c8c50c408f8a6a0e74223877326dd018e168880926de2f2c41885cc809b0134017801d005a103c4a1818d1b3a2a04031404d8c3601345b1901b09560b440ba8943014e399404741758c3618743aa87190a0e0ffa0b5c2f517710136168861b009a0fd44a18175059605ac053827b03ba49349068407096e0c7c5688e4e82d701341fa805d0c3612fc1d4816b239905d64a1804d07ea0b4430e875500c605d452289e882eb1d5438c8563063e175a031c54503a101361688943024213b40ba82cb0762105430e87550e32018c0268e03042a134a0bac12105a2105430e87550eb61d4c38c865b0cea018c2968d951c0607741cb858f072e0e6c29a901908b6169417984b708ce2df2031c415249a1d6c33a85f1080e12dc104831f04da336a02ec17500060a7c02e817502ae1d7c0ee8b21024e043492a80630366181c9068953033906ce30d93831a2a0dd46ca871f068619ec17589c4833b0674657832314e105d6031861b02ea018c30d901b0c1606cc87a90a30fd106ce031901b0c16017425c84cf095a06cc455810a8367186c0ee920d0fd1034e936831680bb034c590812724aa043414f805d1b720a1202ec0d316420464093925505ce48cc0f981dd00ba043430180630842185c2dc80030c32181c1f1861d241a1d543ae86f30d0e067452683f91a3506766d6941714ee0c8c65a40d380c60a7c06988952036041e23690f481a7018c14f848d0c36108430b853f112a406c5b184150abe182c30e84f9108e1d543a983e90cb61bec1a582b504fe1fa4296895d10ba16ac1cb8e9f0ee204940a0814507d60c5418882e305da0ddc7e68749072a118c1f7858f094e041c282819d038a06cc96b80d301a1157e0ee861b20362d8c36487e88a7f225430d83ff089a2d8a246cdb9081d108630d80630afd0a7e031861b0b05023e2b7861b20362d8c87a860b11d21872045c08d011e022c85b829e85330a64190848c865f00bc00e8202850b2c2441a87c880c737bc031424da7960a1401c406380c61824732824d05961dd2126c61b00c618242ca8e6508420094186824d0e7a045c2c080a70af2185c10c85b90b0a1ecc90f424d9cca09340538401044e09e425f832f241e37cc1878dbe849b093c126827a80c737bc304802500c614ee258830d249a1d543798719004a14ec77685f8851b113c29d4063804a1054031924d0eaa1bcc38c84150abe0c7c1468e030bf10a361ce839b193505ae1cd853a80c7189401284150432182409084ed031a05ac31386350c82094492687850eaa0a3414a871900c60e5c29f8e0305ea12da320c21900fa189c0c681210d02050c93f83110eb2136c1bb925325662a946a246358bea0d6c970462789da048409d8521062105ae0ee81ef03ee006c1cb816a813713b4090809a8c4b189401280cb85a20c3429d80cb188d1896304861b0af20b2c2c984cf009a090410a861f84ee0a6a026c025082a048416885f1241a4ab40ee839704a24acc02681430eb117c620a924d0be21d4a304cdef0aa112d625a807580ea25d225ac4b512dd17ee16585930c3e17ec2f485df06b60c4409c86090c4a0942304c4e70c1217aa2fdc2cb0bf60d6c12883110c4b050c455461f819e16fa2fdc2ef09ce164c012824d1b5217ac2fd835b062617d42f38609852e20f490f45fb8276051a2f8c5f1096d17e625b8407063e3c0c65745f18df6480c18f841505a2186c727840719b64e4c27c83b706964d3424f45dba62211ec7dd810982122de2114c6070c3a1d4c90187550e320ce417a8229272632122b1c7550e32158c656435f8e461da41af45d7970e158e5228e7083a30b441fa861d0ea6480c3aa86f308f607442b180cb16e24c7c5bc45cd995a4b2c6534545804a0b441fa861d0eaa) (ReplayFast.packedGroup 6 0x13f499881dd0c0200ac06d81030596164c276801b072e00ac12487170e3e480c343810916fe11c49a880f0821323d421f84f308e204cc0fa8110820715e40fd87c10b6e0a5c8f4907123e2101468940db824213b430082190c4e18d414b818e81474b2401d802b01b614145bf80a30206164c165829b02421a049dc862704a20d6c08541038af21f042db91ee81472dfc282812109da180410c86410662028a078c44d1949036e01d812109da009401589f908ca036c07882530236040c08481148207164c1658102821316dc3e083ca81e3174c37485790b260b2c30f40db824218ac276860104321904051c2510c6e0a540c7403b824218040128227005604241b092c90766497419586c507f600ec20089b501460ddc07886790066073c06d85fd08ae13042e98ecb0f8216dc2bc8ab523c60e0c8f440f1824200ec4da81090766028c1bb802b044e0d8419586c504ca49749648173025214145bf80db01e204e402e857922aa1c848484129824213b4300862b16d2161c31b403b804a04a401d83a082530424276812103120ecc07481a707260b4c649812882671134687411b8216095208acb6d066e2d62088cce304ea325a085c14306210426012802b15ea12ec6ec8aeb08a623fa01dc1210566174a015c109005600ec00e802f04021d7c3e54109807600ac01287ca80bb086493f403b8076000c01583990076042402e40fb8a52042a02ec0fb00ba12842b7812124820eca02ed24d0eaa017407d802b0fd60c840888df9155104463f583210c0e4d4c25b405d81f600ac02e810b89da04840c483b30da2102207dc03b01f604263a1837909420d2c2498dfe81f703ec11e803b24ba03ec113924d0ea61bec3aa860702e60d8401581c702122b4c4f483a302160c9455586c5106a13e4132859f0221042e19c82f7106a2b52084c9e5068a09f425b4107856a4b9207dc02b0076314407d84a10242017408383a101b604e422581c7069605541f44107805600ec62880fb0942497402e924d0eba1a1c090822706c20d1419d8325060e1b0c42383e90d9a0ad41a5835508961eec09c851b01b614245d540fb82420f2408d89f90066036a02ed24d0eaa1c6430384ed024206241d986010c56174c1068b6902ce0e5c21b8ab51ce2239c3eb850d0e2a324c22281330f2e017459340db824216042768189026608542428aec8197185c10c8573115902d601286ca80971c6437982fa807700ec025860724aa032c9c180b4819700ac01d802524aa0c8c47840b58c3a1d540158df9042d017630e87550e324ab424884b68097100c01dc1b9005700ac001803a807f18ac16b403b80562c840939255021a0a12015c03b005637bc02e837906ae0df4166803f0096042c6b284b108de0294055c50101f502961d484e900c61b4427f86371e0a3a646e382390b5d012e01d802b06f20d2c27385270942012a01fc03b00560de41ab837d059a37bc149829118a200fc031c4e912464ea42f28164807f143c24e402b8056032c02e803b112a00fc031861b011615bc25f80a50b2a13bc04740a58c3612fc2b783a9239a16bc3368321089e14da047cf291e4e18da045c08b0c0239941d98121013613b4050837d0516076c0dd801b0da21ffc47a83ad09fe0d9c5a7830b1dbd00ae01d80cb00c600fc03a856900ba22542b780db059a023c2c082030b0a00aa047c07500ba186c397872502c501d630083b30242136c050829127e64a043ce846916a90136368864900aa108a01fc0cb007e15bc14c85950076225403a403f80c6032c01d805d112a186c047810b0b2a13ac55e803f016a01340558107014a0e9c21141078c2e0ddc189831504361e02055c617006a26d41d2891f02de050428293bb062a11bc1f783bb0155013627586010c6e17cc0cd804d24dd02d62ca82a105361b4427f86010c2e1e840ec93b926c900fe01f84eb0c2e02d2047c03b112a036c14984b481030e74539406380c6032c02e803b112a186c68f84bf033a023c08a81090c0e1874166817502ba1d6c3a9881b0a56020439e867524061bec09f817f19420fb2047c0630c36347c02e84bf033a454c065803b112a0d8408585950c0e18743aa875b0de619d40d982b7011e05d40838321045609b45cc41b39a3e12fc8a98279057e0a8414d86d119423f948b982a51255067630d8063097e347c065805d0ad23cb406d82ad09a1057623d832102b9042608a82b7019600ec03181090b2a13bc04080a70e7a041455e818b1942045c242846f07e22bb2084c6070ade18743ad86570b8a168c42983210211045601d80cb00c615bc44a837b04f60d2c11485da820f251450e8a7f12aa29ca047c6070ade18743ad86570b8a168c303856f0c3a1d74343808f0ea9036e1be803a80c71804065803b00ba018c1d984ed0da213fc3a2837c80c7018c065803b112a042c3038107056e045406d861d0eb61d4c33a92030df605d4295817f06422e6429784b682ff29fc54783b7272613e42a4834b093e08249a64175909e2a6a06dc0db0642253a08ac607022a18743ad86570b8a168c0ba832108a62a2a0bac453174d045630384a101b62ac42d187fd0a561714179873f0e921c6422d8e71072e1dc2083c03b00c6042c30380cb112a165430d82a105361b4424781070c3a1d4c901811514fe2a3c54e8bbe822b)) (q (ReplayFast.packedGroup 6 0xc30a8b2102822ff43df402f807e02fc00e802f00360cbc0378081012e4914324821f03761cec9e84097803601bc01f832f059226ec36c80bd039d020601f806f00361e8c19f879a80df26ec00d803f065e032405f8031003a00bc324922d075e01bc0409245043e03e404b4081807e26ec36c8e55003615f42a081ed117223440bf88fc80df1e9c3d5817f0f7900fe36c803e809717fc907403f8036012c590875f00de00fc3af800303ba100c92a808103c626341a189d0810332a41a189c680df185492292470282020201fc615248e02d4025875f037e00dc59081230232043430a801b028205143df8081069600fc250800308064954a0c810708a64ccc198881108b60444069847700de2752088c9cd12323472083c453038e32c2069c8fb06d6262a040c2e701a5012e05a8615003626ec0409245248e12840258895020e04441ce812917222e9c78183b70c220f6a094c39d063a333465b892520ee3c0a088ca8b0d0a29e2083c1d314d9012e0ec81b902de020430a9247094202d4922804b020e2d7c19b8b4a820f3c0c37886f30df6040c0888b6680970e7430a92470942164c922831d009632ec295860d124a04a438f8cb50cf61254416867080970e7402587690e1e0c7478186f70cd22494095889109f205d49c983470a3610b408341d9837226ec62341b98102225405a416f816a26ec04092450c2a491c250889503ee006c1ce816f1422059c50c416f873a012c37e833f14b2040c52840819376006c0dc81f5010220ec0ec81e5223502062a08081188e12bc229816f197e0c745cc416f873a1174781817f0cc205d430784f90de21bcc3b7845508921bec08893930936226c15a86431631020600d81f7095e114c0408a5d02de29fa0fbc01b141e0cfc52741f5837215044dd801b03da07d40fd81f6840307944c641fb83f62e440bf84b683f707944c6833918d907de5c1833918c907d65208339142907b692884a1005607b4229836103ea2e64193839d02fe1984361817508921dbc34685b3272507d60f9833918e507ce330876f24d107b622989ee83a72e0c18e8ca8838f23ec65f415d8c1a168c28e87410b8a08d42ae40b582ba185405a9246833b0f6c78140b585ce185405a82e882bb05740ce89bb003627640e981c7136226341a28b5e839f006c0e781d983b207b418e8b91131a2e0a0f6cca903c7263465b41d994da263453c41cf93b2073c0e9c31d06822aac4c68aa8839f114c658898d197d071e572898d15cd07161ce8a4e833b05744dd80bd803602f4505833f13620dc41b1892125f506363ec89fb03c62ab20aec6150bfe006c72a92510942497c00181ff038a0df41bc82c5039e067492285cb1c92071c0c6815d17961c7c33d839d131a3a4c69d418d98ca349c68b8b831a420b942958f310319071e0018505136e4cdc1ce8e97228e4b0c1d4419d8696000c0a98e5d038e0744001819c83a3000c4db41cf86f20d2c162837d24a2000c30a925f0942006c0e89245017a26dc3f582f503c60e740e741d1817a054c72e89b70fd60bd40f188271555073e555816715650716001839881f308ac07c41bb837607b411f8f84837708d411582391f3506e672a801b0af906de19b833916d9063623086d48177079c05d4155873a2dba094c45f0bba3a4c17986f70cd214f2084c39d02cd032e3088e07147e14ba00dc02500361f2c6f7802500361f2c6ce8031003a00ac4a18d65031a311c06583af0fca0e7408440cb913e0cfc40f401b81961b64012802b003637bc099401b8056009406586d90036055409441b385ea0cfc4c68cc082ab055408a41a78a9e1b9209dc57304321ea43b285b50bb204ec18881b1252105fe22e84a52549032e00d80cb02fe49442508e5524f237bc01281c706fa0de4127834b136e0676413845307a105fe015802502fd066e4bb8b59068e269a0bfc133112a00940bf8339031f2eb42298bc082ff32640b5c4531915055617a8339131a31d2099c13315720cec5ac4133868a0ce4571411b873a05aa085c1e708e5032e01580250036042c93c811b15ea0b2c25f8d1f02aa032c37b8513026505d63838bbe82df059491b416b8a562532065c2270a82185c10c857320f60bbc03e807f019616e42da856b01a21b3c09d91672332431c18882a50e1a4eb487c411b873a04a2085c01b02160e740128c4682231c3c3b481628217006c08d802502d6154c08581110a5639c438f87190cf6114c0b7835f246d05be65b833f172105ae012899c82cf12bc30689d682cb1bc437992030e1e058e27c881282bb2e9c6a48b1d03ce263206dce710e2e1c64901873f0b46036a09cd31f267239c208dc0250056046c229813882ab04e40948155262648dc5cd415585ee0cfc5878cc082734a5c5d6413399be0cfc5dd412999660cfc5c6411b99ca0cfc5e041098212154c012810b02221a14229844f19dd04460128453199a0cfc5d3410b821639c438b92030c9e0e44140833f194d042e656833f170d04262a9802512ae26ac25292370dee19a44c68e7102d5040e25780f188ba2c3206dc3650c79006e628801b01b603c400d802503a6114c4b740f1912a156206dc01b004a00ac4dd8f50807712ec968401b807637bc01d8e650035028e09084bb0d01006e01d80a303de07dc0dd888109420484276801b11ea) (q (ReplayFast.packedGroup 6 0x4edc7d783351ede1f1c0a7405180a219cc0d3818f02fe04fc41488251786043417881d5036e0d441a981bb22b6442c85980e7024e2f6c0dc8427085210b48b6819322d106ee0ea8829104a0434178822f221e42ec072812717b606e42138429085a467c8ce819386d2064a0dcc8a70d1e20d43618326836f45841179192834f063c9c593a5031e05fc0ce836b033f442c1198f7e833b45841198fc0831f0d740c7819b8c92007c0288ed30295064e8ba822f2349063e755814e82ff05fc939914f146d05fe454822282eb12940ce41638036300a0b0c4450b7d056635b80e30d71052626092e88277006c23e413182b2098a095c01b187904a62748ba910d21a2a091c01b1b7900be10883d9005d044600d90c2821f006c83f410786422cd2081c01b11b6306a07ec01b186903e61bc80d58036258a059c1610165032650280c90e4e4dfc55c40c9952e1c9c5924035804600dc064821d006a004c00a835904ee000c2b482bc806b18ac0118035006e48d421d8ac681931b4432480c524ea067a063c4bd1bb618a4309857c817b006c1ac40b580364c32055c01b146d029600d813c8143006c2d3814c8137006c0a6409180362292047c34317d5022e0018b4281030cdc5f54075877e4dd420c40658aaa1d42031c0c305c100be1e68fbe803b071452b401b805e0244063801b002601941ad401b80c6006c017802500ca01d4040861700ca00bc03182e7004a180c06480bf003a006c201924505c21924098801d111e1c7407e4081805e0324063806300ca2ff41738025017e006c70583130c2a009403ac7b7111e0c8c48a40658006018e017801b101e0ce4432402f803600bc03192551325018e001802f803600bc36c806500c6048c24c406380360194045802f0db231441bc837d0252018c055848880c7225400d858306f20d5c166848900c6029c14880a4805f00bc032801b00ea048c24c9245017a114c07c4075805e05d4032808b003601d404084bf1a3e22542c1808f239a1f9414181cc8103006c2ff9245058a0de41a580810336026c5c9833918dd026e9c9876905061bcc685929b1a6102062ca80a709de4ea203ac02f02ea019404589bb010201d2017c065003600bc09180bd016a126425489bb021e041c081831d0f6a1ec407d8a92805f05d40b98065011609e400d8361025615fc01784bf1a3e0444893808f09a24734368839f20da3a0c3dd8195032e354c8578d70811f0ea406a8595011d00be032808b02ea04ac2bf8e65076600bc36880370dd20e22017c01b00ca05d404583b30142026c73288950406087c0178a89152a1144533412b9caa22542be4045808a0f3c1ea91c282530de41be835708dd04460958d32821f043c53740718c5613840a44065811601c40b1817f24f2006c0c7819300ca131c2568593059649343aa87530de6480c37d929b022212e426781fd02524b749cc85990b9e06e2032c17f003601c493c818f0326022c0b184ad0c16164c165813b0eca153403281b90b320edc92688470eb613cc33a92890a9612e410485fa831f37bc045416382fe006c0389279034e064c0c7860b095618743ae86870ea6480c9698f132726058c21682b5111a222407287831c41069e0388895011505fe038927900362ed40459279003622549494121836e439c5ac40a389f20482038c08b034e37bc36c817f0146006c0c981bb00e206cc9268659098d05fe0d3808b0db237bc258801b02fd06ee0888d32834f028c00d81a70036022c6f784531331069e6b7844d1a15025e25480968147069c04580a30e7a043400d86d91bde064c25881bb106a04420ddc01b1bde1b640d9d2931769069e00d808b014637bc36c817f9ea21e0c3c74071918a01c2051c08b003605d40d981a71ade3544487890b1766075c051855302fe34c20dcc77d1afd06ce27780a70b2a0b1c1bd858120fa1cf40c581ef022e09320d3c01b08a6066e5d283391905064e3c98d52831f391c6b8417f81f635f20bac01b091105be076943082d71c4c3c483c1071e122a095ca6f06422e12094ccc5063e2e7a091c6b106460c845b241218c1e4a743b6852e822b0f0c8ec4097a7321a0c04b4111a69232aa087cb85063a32aa07dc4af01f5040e5c28baf0cc2025c081410796ca22244468cd5195603ee27c866102061dbc37e86a108aa11245df93930de61c442d88b0f0a36043c71040f99e422eca05ecba52532332a05acb9319720c7453d40978ede1a8438881628117006c458406f889e35ba01fc43b083d00be2bf864907d900ae11791a68037006c92a802f007e00ac0f8403f8006006e017802b0036045400d802b005e00fc045806f09622e341ce8379112a0d2c5e08b9b0c1e069c25b401b811602d404b84cf0056006c01780bc80cb164c26780a70b02064c03240bd83664e2205ac02b005e3d4404bc08b005e006c015803f112a31441be8379059a0d5c0378583012e02d4149829100c5025e0f28096816b3a6474d920b04760ea48a4408b805600bc0458115011600ac01790e68117022c017802b112a04ca040c37d05b222542768121076603ec0c485910102324c959408b805e00ac05a818e80eb01d42c1808a816b00ac01780b50672326205ac339005e00ac0b540978672292a040d20708d101be017802b033500fe0158133005f1854923802f007e) (ReplayFast.packedGroup 6 0x225401580c9003630dc05c802b0182006c11380b51862225406481ff00d6020c27a850522a900ae035801b097a377ca0c80b70055030606084bd1bbe50640158821054e0574161402b844e006c111802a8183089c05a8169044e02d400d8c37010207942298c31017312e4606898d010502de27b84fb182100ae8bb822b00564552035c06b003602dc61380bb183e000c59b81e50976303c4c68c00816f006c035832100062cda044c00d01f501ae00d8bdf064606ec0448c1d00d6376a044c01b17be0c8c0dd80b7248a022418e8b37017217bc6078301021a049c0698c008173006c60f925f18020e740b38c0e816f006c60f8bdf064606ec612815d1842184c6ed8453183901ae2f7801b17be0c7459b88a106862612015c06b22ee0ab4015408980363082043c01b184902161a2838a8107006c0838a288097043c1ce8110801f029c3ee400d8036003c006831f06461fc4012879e801f003c00d85a70019003e00d8828801b03d4006800f0efe0cf4424400f8686003407a877b066e1dfa006c1b301ea235c006800f0faa0cdc3e7400f86760d04424400d83460304042830901060224043904b001a415c3a583bc801b02240428083018200340a7906a801b03040418089010a0c249d6905700962e5c80781ef20d2061424b90630ea2020c044800f001a02dc05c85410ac241043bb8212829f07bc0a741a38096030404281ef010602241848b97201e41a49d690570346110c0f690628347022404181a2810b07bc02580c1010a078c4808083010e37949d6904503e24b0c2c241f1810e020c4808b97201a41341fb87f703db125c0c241e3818224049d680c103de07b2042c04b206207c41ad81e303de030404280830fe507c6025902a83df012c28241ed8106021c828904d0c7241120d1d06b029f18e4834404b8c56012c0f9814f0c56138ca0381a2830b21f41a78854818307d42c9882d030a168444180a703e207b437881ef03ee212443c833908be1fe4060882883ef0cdc226884c83eb029c0d181f083e7212419c87f924aa20a20f8c887029f0cdc0a741ed83da07be43f833710b107b63828085011213220d1c1a308a2226c19b886e834721d419b884c830b06040c285ff034618dc14b83050815078e8158f0a8347168494082770b421f4c04480871c4e3b24360843d1d9903d607a81e3033712f405d40f583da07bc0f888e303de07b40f88089010a23cc0cd88c709961c2435086f5094648dc1e380f4833707b40f781f10346066a0f8c00303e202ec25d88b503e6232a0f8c0bb097607c419c81f483e307c438486f5100a20042308dc5101907d60f887090dea214422f8dc510c507c60428089099647ec45941ef83da240c47288cf0176021404484cd0e121bd425d81631e0623da0f6c1e303da000c3bc41ed8bfe3924001840a83c7000c0cdc19b103906ce00d884483370ce4439410f821e06ca0c9c36d1ea1049602784828217169c58940f78c2228c2065c6ab26ea03da05dc62903da000c05d92511676032c05d925103362cd4229819d076e113c3cc8b3109e64a22065c00301762ecc25b810b0336032c051819d18a22e2a085c0bb00062e6205dc10b032602ec0cd92511832302c61a80cb187d042e0c9810b017618a492385ed10c2163428282a7024a07747f183d5239507761e983d91f9d064e0f68628817702ec085c62903c649444af40bb8216494422980bb18521d0c1a389888177066c1db85a30b82491c302862924a217fc0c9830301761e6490b834b073a13ec4358ac30b1a2afa085c5c1033618a492885ff242e304c0c9834b10d6042c5604125890e0df4092824f0ce5066e0cd88a924a20ce45e8419b800622a40cd8b87259216ea0cdc8a90336000c5ca419b800607740cd8bd50339066e928852502da149c314925109ba0de41be8459049e066a0f1c76706f907760ee810d03c507b62bb81dc83c7098431441dda4a20de44af837d01da066a0ecc01b145900b609e8033005a007c48441d78b2615dc90c41d58256006c2d3809083a70ce40a741cf8b4e2b3a0e6c01b183d041e00d81071835064e0c9863c838f006c5ed41c5886a057a0dfc9eb0006297419b8a4881e713bc0c48ea1117e03ca0d3c5e5034d06ee18e80808277182c85140b5827602d20dcc01b261d06de94092df0405037600d83aa800b037400241a78be618fa0cfc26b2585067600d8b38832714ac3b4876b0e321a943c3418f80364b6a0bfc83b02ef006c5f0831d167105a600d8c4282af4b3c2e2414f80362f32029c39d00a504fe09f84310872475a09fd1d308664782047c14d075610741f08c40811709bc2e8408180362d0c0408991011e006c04540818b3a006c5eb82ab0101046659a8025145103665f2816717b901de09d861b00bf006c3f04051823e063c0bf80512746458402f8fc1027e05dc88b90c1144624c40da8119145a01dc0b487a500c6055c9d94077a1e6359c36b940b22fd017e0c7805101b201dc0c7817f00a24e8c8b082f1222e017c0c9861b13da053c3e38d66832701449d1818f05e205fc8b0911700be41642c486630c460ca202fd335257e450c13c805f12f105de0c780d9a716288a028c17f00a2067c0bf818f00a206740d3811f01b223b40c98fa3047244d499a814f20861f1c0bb90ea832708ac1198bc31f22)))) (q (q (ReplayFast.packedGroup 6 0x180c004804f0afe371c79980ed0c920084011851507823ad478a8543016a04aa027c099009e0914084404f801218c4027824f00ea06f40a6815080eb013c12780090bfe180c78a8f331d6a150c0ea404f829a002404c86330bfe18c409580af00ea0412004c6330bbe17fc3188009009e0914127857301b20efc0a6815d015d053600d81590bfe053409dc2c7039d013e004804d813217fc3018583009e07fc0b2860303fe17fc076816f0da2013409d41698036287a004c0990bc6177c2b3928d02d200246e340af813217fc30080ae801303b43248023001105a604c81098486371a057c3a9047636ca04cc0990c620efc319815d015e089c04c83bf0c6617fc30086310c060ea4084824b048a01941ea8eff003605a42a0857902d6137c04741699d163aa478480e10d21059e2ff8603009e0b5404d8af4815f02641df86330c6202bc0aec167167d02be05781098c020ea408440af813218cc2ff86010c62180c2c1804f03fe02bc59f83a9027704ec0938332827705642ff860115ee2c0457e8aff02762be204cc1590bfe18043018169079e23041ec83a91e2a3c442008583097e170402785c90a2207fc78c8e8f02ba10b4020809882d3089c985824b079e3a3c1228ead0386180c00d804102b217fc300863111820f6407083a902b63c4403c8401097e197432f830f1c0a4ae42f08ded17622c2c51c8eeb1c22208c769812d030238bc2858e4c82cf50ac20c4091876e02420b2c1271b3d05760ae86330c0218c405783cf07aa37b46f58b3f075102be2ff85830b9217fc30183cf07aa0f6405781271d1d02be07586330bfe180431883bf2856106478080ad015e12fc01187031bfd05766fb86d12826371c02ad42b021100fe31986010c62371c1e38f050752056c3fa8055007d0566050827902b103260648e9482b317fc3018132809b18cc318804c82ab17fc56741518bfe16dc3e08f32824f02d4064410987aa3c12082cda31b6e150c6e540f589ce09a2071c01b182903662f193fa801b00340ac40cd801a1b72060c00d01c500160068004817300344cb40b7801a21da059c00d0ca5028e939914e81030df405540719da6051a035c453153d014e06188a103c20c6a015c39b02a9005e00b80b911ae006c01580170a2202e406084bd017629ac597402b80360bc4001802b029a0202015c0170006089c00d8ddb097a03ec30980530056305460384a500a20542015c227002e014c6ed85ef0bd203ec25e8003003600ac1da83b706b2071406692328057005c6ed85ef1142000c00d802b0d662f72015c227002e014c6ed8613003608840154053897a1d84392828926cd00ae00b8ddb0c2617bc25e8003044e006c01583c30e264dd444e830100d6014427d81dc8057005c25e802b046602ca015c01701f612f4001801b1fae12941ac82571f7d005e05c8071003603ec00b8c2f02c64914615860d18520e74608892902e9005e05c80fb021201c400d801717d22f6c5f19245073a036200bc0b9005603ec029810900e2006c00b8c0b186a025c60c401781f6006c9228017186630546038097895205947814017803603ec04b89490c7611345f68bef002e059a04bc62b09c6501c370405380d602e4038801b01f6014c6178163248a006c615860d1852304449480b701e9014e05c80fb00d60424038801b09ee014c5f48c0b095e117c2268bfb186a0e746e284c50dee1bcc1ee86690e1e378c9f48acd020a263a029c06b0172042492280fb0036014c6098bff265a305a029c01b095211840298c3317ca301c0b28dc480a7183c254801b076e4e6404b870117b6014c5f1402b821202e430d802b00e2006c0bb8b410036491459e8b35014612da084c0b90c3600ac038801b000602ec0ce8b410976491459a8b33167a042459d40b9824e0c8405c4071844e01c400180b50056041a0a7c1b9024f02840404071803601c2083c453033903ee240925e81130cdc5e3407188a62f8419b8bcc805702e406080fb010600ac922801b112a01c41a28ac880e3006c1a287cd1582022455f402b81f60304178802b0036114c1a2844d159a01c45fd40fb81820c7400d80fb08a62fa207dc01b063a03049228be517ba028c5f340c185e2089c060817f01f613749b340fb863a006c06082f1044e05fc5ee8ddb0c262f941db806b09f618145f180f5038e13949b340f5894a286a060c2f1005602ec00d84bd01820d1456240c1817612f400d807117e6006c44a844f185d02e6113801b037202e400d822703720d1456780c1059e114c0b440c1844e0df40dc40b99862006c05c8347132102e600d8738810712ec05d402b805602ec1138083005602ec113801b016a02e425484a51862314460640b9844e00ac05d80b50102006c05c8c0d18a200ac05d8227016a01ac00d8c3109ea030428291ea818300ac05d822701e902e6113802b017602d4040801b018100ae03584a1005612ec25e80b903a6067205cc01b017203ec2298c3481f703ec2298c0a81f7114c9968c3e8173006c92280b909ea03ec5998b3d122e2cea07dc01b248a02e407d8c07180a14ac35d82e5178d03ee00d9245017208046198837011102e66098c15166a2ffc0f2839d0a56117c6e9853c8057089c05c802b01eb160c00d8345112a073a060c201186d02e611380b5010100ae11380b50182) (q (ReplayFast.packedGroup 6 0x5c5158011039a002c96284cf007606846078397183a308409c80868023004400d85a7002e006c06e8025145500460f48025002e2a1a005c011002e002c0128a53068624f2008c0030017002c19c896c8017266c1a38b4c8013273c00c80090c621744018800b001200fc010801102860df40118f00807f00c4a08800a806300c4793804b00620084008803e8097006400486310ba100fe01f8f00806300c40258019001217fc3008f331c6e3b8478a82a9085a01a42e180e7078e3c141d484011cf206549e180b2809700c4026402180320082018c04f1d121c5438983bf08821c0c018804b00120df431886330832002c2f385ff0c02180c03f805d013608ec0688eff0a06023a027cde7009e006400486310ba2177c31985e30bce17947958edd0a3e3c9478885c3054e0efc23f404f809e379c793404f876a013600c80090c621744010c00b0bbe17fc2c1824701b100662cc80090c6617fc300860300320df408880210966211c27985228043002c00c8633004205142934021803218cc291800b0032013431981890bfe180c300800906fa044401080ab00fe11140d5404d8c0617fc004837d0036064a010c6010c6203d46b2867d0f21006630085ff097e17fc3008d1f014217fc301804f00422bd4005804d00fa17fc30086030046063c780845307520ebca15805f014e3c4409681251c2e1ad400c83b70255013e004800b009a01fc3188df300aa013c150405580123b7400d80551d2a0a1c0aa40558016013e97e8f26809b005c00580090bfe180431886030da2072c05a82a1276a0322008c00b0c024bba005c00b07b2002c00880090c62120c2e883cd07a636dc0808db28017002c02a8db7009a0f1c6d9404d80160134300815b009e364c0d780a4809f00240088631009e17440b0804c809f002c027801700c1013e2a08601001236ac00886310c06016c51c84830ba20ebc6dd85730aae013c21385691b46367c05b81951b35018630086310752100400580090c0601847968093006e044a030cd8b001236ac00885c10c62367c15086a7054a0a8c6d18eb71b4d002e005805580220024318848300ca1742005c00b07aa18041d480548017002c1ea805480170f3c78886010bfe12fc00880090c62174476b86010c6609a40268e6d00c23c341c38a3900163cb40778ded1c22276c12d817d046e01d2030c04d1cda144400880090c623b5c06f86010802019c2e083dd084e487441186ed0dd60dfc1fd80c107ce3bac26081b1011501360268011001218c42e884830c6617fc300806500c250146df40618c6617fc300940527bd015677d83cf1b65013e00480e101ce36aa026c6330942147c9794011809e013400482510c02015403b8db302b60ea400880e7009a368c02782270c6617fc31886031e5a018401b8385070e024c6db841f15020a3c2148ec11b4e371c6c785790a82006c00c8231032204f448d8d93092e370a03bc055002200242ff8603078e36dc6e385790aaa040a02ac011009e089c026860107aa0f3c02a8eb51d523ab41d4942b0c9604042008de11cfe3ae415485c30d4d01561e783d50022013c11380090bfe180c02a89e30af2150403b88c10aaa03f478440778c66180431886030752056c79680610c9600dc1c38093083e2a04147812d1d8a3844445865502e10156027804d010100460278227009a00242ff86011b563a8c07080110cba4ae41ea83cf1daa3b5c770864b020215e474289c311bd004600483d51daa18041e78ed7070a50ac0058010809f013c02a85ff0b06278a02ac5ff00a9013e2ff804f00ab160c6e3404f8bfe04142c180550121013600485ff0c62180c03b804f0af632840268e990536049a026c0090c62180c0e4804c809f002404c8077009e096204cc01b0392090403b8009106501de00485ff0c06026403b8dc70aae040e6e580fd8b860df402f407780ee09e4081809901fa156c2ab824113b617fc30183cf1e320aa42e1892b06c2017a07ec103013203f47998561282503f611385e30bbe1664084856480ef040c113809901fa01dc2ad85611e66042608489e31d3104262e182a90c020f5478283a9285610043538df680ef03f408180992826155c12089db00ee0f3c78c40778bfe180c03b40fd820602642ff86031b8e155c1208dcb1b3e01de2e180fd00ee2caa082c5ff0b06504a081c1050132156c2b081031e6504160828557282504162f185df0bfe4df2081c5c3015f005c0df409980123b846d5855b079e3b5a048ce99001217fc31886030542049a040c00904a101d60048ed71dd639b418c8dec809f17fc2bc404d853a07fa025c603001217fc040403f8bfe180430180210095008e2ff86010c06012a010c37d001300242ff8021004609149fb4023804202640b48dc6804300240ac85ff0c0600840118751007e3c5400d804d058e042c1db81d4809b17fc3018091020500fe00485ff0b9215e2011c021013205642ff80230496093c2b98d9f003604ec00d80090b320adc2ff86010c06017c0878111020611741ce84a51d22296c5a182f902ae11e2011c0210bc6177c2ff86010c0615ac96c83851e0a059c01182c70095008e00d80991b8e03b40ac85ff039e0b7a010c0990bc6177c010804d25b2371c01186728043002404c85ff0ea215fc78a8dc70da200fa004c0990bfe) (ReplayFast.packedGroup 6 0x48c29081450352062c0108eef019e0f0c00380f9002a10442098045004601dc00082730a860bfa00ac03b017613bc1bc81230a4205140d4818b00423bbc06783c3035a03e4113837d002a1b8c20b8045004a015407083cf228a431487b80410cfd00961ea83c71faa130c7b6402180760df4007819b162e160427780070006054c16e88570152097404e8117010207fc0108e550afa14340ed803900fa00c2010c00f06fa22bc003c03b004213bc04f92c300360de42c080068043225401d80210aee005c00187ea804300ec72a8dc106f20df416c934f0e1600ec72a837906fa225416c925d248a088c00181ff00420fb400585af07520d840a3811d015a165c021402180760de472a925d01761b440a280271b79004e01d800303360674009802124ba01aa010c017007600840058013017612840018a0d1422283c50b92370dee19a401292450e9a2862012c03b0006066c0ce8453037d00860098003001600ac0bd40138076004c001819b020d004e010801b0025008601d800b000612dc05d84a124ba2e2c5cc92a71765004e01d80130b020de4007800309de001c96189a0800f18b401a926f000d004e0098003192100760cd803a8027004c92e80030036005c50340138076000c0cd819d08a600ec001800b017612845cc8b8b08ba0e7423a84b6800f00ec371934f12c6165c03492f1000d004604583d500e5002e041803a800b114c0144003803601ec005802d019e0f0c0028033002204d401d8021001600cc008802d019e0f0c012825f013600140af8141060a15f42c98003012203ec45f812f002e00742d78ba1102e004a010c03b00660044005802d019e0f0c012825f013600140d780fb0006005c9d9804f003b00942be80630b5d004e008803f004a331c028893b215e24e2002c03b01f6026c002815b0279001601d800b26ea009400180330122025407d809b002e004401f80c3019e06440d7801d0752097c03181a505b6501c010840d00a6018400993b722c63f0c8df911900920012031c5910b7e174200ec00b26ea00cc00880250afa097a005c03b012a03ec04d88bf0006005c008803f004a4914019802d019e06bc031801d009e1be41d4800b00a607aa005c0cf0015013e0018017002200fc0129115009e46bc28b8a54803b00ec04d802d035e491404a80fb117e000c01f802500c6033c00b801d0b5e4444029800b8042002c9f081a6805b00b404dc09b007600fc012801701f6000c0088033028e043408f8271004a028447d87c3009502860e381b51271026e01f8025002e004404d803b004a005c07d803f145228b42518a26813728b448e8a28812b0094051407b80060d6201fc011007600cc0018ddb097a006c1ac80170bd203ec01280c7007e0ea42d791ad07b23ef2030c03b060a043407d809480a7009427d84f714f100ce01286d100664e5408f872500a6061a019c02500661c940fc864880a3006c0018359004a082c6638017127d00ce01d80c5018600cc3eb8c3900da4d9a019c03b013603ec012801b00061494019806102c6005c02884a514f1018600d800306b200940304033813601ec06180bf0036052c09e80331211026e06181450602051400d80250da2000c1ac87ad0022331c00d8025002e24c2008c003003600940084099879e434204bc03b0ae20f0a04ac0170006006c01282f11446046451680d3144d019607d803a80c30044466405d89b200ea02dc1b1187100ee032803b0006017201dc03b00ca37bc00b833900b500ee1788060801f003c01d406580ca00940a74091802e02f400d93a303bd01de27d80e2806301dc0184085810a4c7403a800a811f01d4011408b9fd204dc7b94087a2460f3c7c0408589820ff2040c4c115d9002e26a800a80ff135c005407d87e6002a03bc46b001501d6271800a80db137400540698c56002a028c02500a1017e00b805e80bb006c02e4067886a0bf412b8e7d0da50196050812080c30284099405f81420caa02ec0a11685016e0508a4a808f25644e640318916002a009c78b085e04fa007c37d059e004c315800b02e600c4053828b008e016c13181310572003c1038331000e130c1a68f4f07be10942d6836f00da145c15780cc80b7004ca078030808f006c9c68378806318bc3168b5b2502062a009c62f0bea37bc450837d052206dc0c5400f8c564c8c06a80128013133c6f7800f0012005c2d74009899e003c1d480031bde235c274851104f205cc1b080090b06447478380b100461a6434b935f268200c482f80d7012a011c01e91491b223f42018cf070da200c414a8fd12292261c8cd4009801204a436882c080ab3dac2618fca809f46441b99114809b22ac10785268097006c5ee40098012221201fc009077100ee004920e8063002414b4023801218da010c4e10015003e004800f241e4de434a4019800622c2008c0172745002e00880210032002c46b8cc308a633242268c9f033e312c5b04021802e008c010803124ba1134541403180460084226844f1abd008e00888d70015008601080230062002c00d837901e6162c4be81810d2900c6005801b0006166c00d89128047000c5b9833918b9008600180110176002c00d925d112a07fc60f818d004203cc961814504cd00860428b728033004400588d70036006460081cd183a025c60740198036))) (q (ReplayFast.packedGroup 5 0xc025804d008e006c1cb805926ea089c88f80e5001a00d48d98197003a032c7eb816d049609148ec914d22d210ac02082b1017100d6113804b008e006c1cb804d26ea000c02c911f001a251c00ec76723b500368ce8373001a47743f191d90a2e007a006d19d085a19bc00e80350a2e00348ec89632365016602c805680bf0f1c1db805680bb114c0b18c11023630a202cc4a9033a0cfc00f40578072038c60c80db1825000600080fe808b0174012804504590156278853080030004033403b83ae00ea029c00102fd014600093a2809f235c01d404b9bb200ea024c0010da5011e968803a808b0f1401d40438c5200ea01fc613007500f60008ccc8073000402540378002071a01ac001112d00ce0008cd680630004665402d80022d9a015c00116c900a60008cd4804f000466e40258aea00ea011c00117d100860008aee803f00045f0401d8002334200cc4bb0075005600b801b144d004e0008358802300ec0008003018e05fa007c3e50075002e1db857d23b5001e4a180018002001c1ce800f1bde0062003c00f1bde002c0e840018016003c6f7800300020d2400a8013068e00ec008800b000e000405d84a108a6279c02386f70de219a437d80f11ce2274a00ac01300020d84007801d044e1462008d25d001f00ec00b819b03b200ec0048017000e000400980bb0942002c00d8a27146224c407b84f9076e40b47874009802e006c514400780763bbc92280af08a600ec00b8eef0002004c0cd832c800b183430780e28003000400e8007002e001401d837d00120ab40008059002a005c00d837901762a44163824b01f205e41f28117028217b4007938d1be9003e0b9800300ea060c007801101260212007c00b06c20aec27e86ef010e022c1e7809920ce00f40e04009801e001c000800906fa0b1c00b8004801f00ec000837906fa001c05d800f01d203b40a282dd030e009c127808d01a239549a7400f8036001c1bc837d001e1aa2002c005037d003e003800106f20df4007800b075203e400e822702e6007c00d801d00060d841ea80210dfe3cf479f8f490a2e5072010c66b0d26017a00fc01306c2007c7a18f8b1f9e3dec31081990a2e3a0c2de81e700dd007e00f8041007a40e200fc0e100f2198c311805e802b007c1bc811d10d9003e07580ad003e015c00d8070800300ec00784ef06fa0de4001800b0176160401080f90246033c0d485210316051400a8001049608140498022800300ec01080f906f2048c0d484ef0316005405d8521028a033c00d8eef06fa002c0008245044a00dc011c7f50292004200ac4ef00d2023c209807e800300ec05d84ef06f2) (q (ReplayFast.packedGroup 4 0x672000c001094213e40138453076e42641ce8c34801f0004250800f003a13e422983b7143600ca007c03d0d0a00c2004c00d0016000400280070012128400780390022007c27c8013073a00a41db88710d061dbc0249392802713e484c8345076e00ec010401180021284001819d005a00ac27c83b71435003e004800d0016001400382270006003c1ce833f033a046400084a1000613e484c8341076e00ec559400f800625c2006c065011200da005c03f0012009400740098016001c00180010012006400a8053002e0144415400b8016001c0008003028a1b447508053089a008a005c003002e0152003c003009e001a000c01b0002011400b8009001a00bc0058043012e0edc0328015094a004c02891b280170004022802f001a002400883c3001500be00b8a308023000400484a9002100369a780c50002002400b804500a20034017806526ea0054252839d235900be017943101fd008e00b8a24801b005c51740018036011c0258003001a008c29285270e2601940368001269e016a011c035004630bc02083d300b10106032805c804700d42298c19076e12a427c804d00be01041b5802280bf4d3c4b18114809b447c3899124808303fc38988cc801b006c023804b009a003402f80359856009e2298c3a803b009c229803c801b) (ReplayFast.packedGroup 1 0x1b00160034004800118260e7402b4001800e0024006800b000a000c0078001067e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38996 : (runProg 6 (evenMask 217) (s38996,get4 s38996 0) p38996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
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
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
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
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h40 h46 h52 h54 h63 h64 h76 h80 h87 h93 h94 h100 h104 h107 h114 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have good : Claims4 f s38996 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4275,Z6894,(R u1 Z3 1)⟩,⟨(R Z913 u114 114),Z5068,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1924,(R Z5465 u27 27),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6110 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z190 u100 100),Z4440,(R (R Z7080 u52 52) u80 80),(R Z190 u100 100)⟩,⟨(R u30 Z1081 30),(R Z5163 u107 107),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2180,(R Z5564 u93 93),Z2180,Z2180⟩,⟨Z3415,Z6352,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z424 65),Z4666,(R Z7393 u52 52),(R u65 Z424 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5266,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2429,Z5730,Z2429,Z2429⟩,⟨Z3721,Z6614,Z3721,Z3721⟩⟩,⟨⟨Z683,(R Z4956 u27 27),Z7659,Z683⟩,⟨(R u1 Z1666 1),(R Z5373 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2717 u100 100),(R (R Z5858 u114 114) u117 117),(R Z2717 u100 100),(R Z2717 u100 100)⟩,⟨Z4082,(R (R Z6791 u52 52) u80 80),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4314 u27 27) u93 93),Z6929,(R u65 Z22 65)⟩,⟨Z967,(R (R Z5088 u27 27) u93 93),Z967,Z967⟩,⟨Z1975,(R Z5483 u27 27),Z1975,Z1975⟩,⟨(R Z3118 u128 128),(R Z6176 u80 80),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z290,Z4524,(R Z7193 u80 80),Z290⟩,⟨(R Z1128 u94 94),(R Z5193 u27 27),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2242,Z5601,Z2242,Z2242⟩,⟨Z3489,Z6404,Z3489,Z3489⟩⟩,⟨⟨(R u76 Z479 76),Z4703,(R Z7471 u80 80),(R u76 Z479 76)⟩,⟨(R u28 Z1409 28),(R (R Z5299 u114 114) u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2503 u80 80) u128 128),Z5761,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3784,(R Z6668 u52 52),Z3784,Z3784⟩⟩,⟨⟨(R u7 Z722 7),(R Z4974 u93 93),(R Z7721 u52 52),(R u7 Z722 7)⟩,⟨Z1729,(R Z5393 u117 117),Z1729,Z1729⟩,⟨Z2829,Z5976,Z2829,Z2829⟩,⟨Z4139,Z6812,Z4139,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4358 u27 27),Z6965,(R u1 Z38 1)⟩,⟨Z1000,(R Z5108 u93 93),Z1000,Z1000⟩,⟨(R u71 Z2021 71),(R (R Z5504 u27 27) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3318,Z6240,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z319 71),Z4578,Z7261,(R u71 Z319 71)⟩,⟨Z1205,(R (R Z5213 u27 27) u107 107),Z1205,Z1205⟩,⟨Z2295,(R Z5623 u107 107),Z2295,Z2295⟩,⟨Z3550,Z6462,Z3550,Z3550⟩⟩,⟨⟨(R u76 Z576 76),(R Z4915 u114 114),Z7531,(R u76 Z576 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5324 u27 27),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2613,(R (R Z5792 u107 107) u117 117),Z2613,Z2613⟩,⟨Z3828,Z6718,Z3828,Z3828⟩⟩,⟨⟨Z811,(R Z5008 u117 117),Z7799,Z811⟩,⟨(R (R Z1815 u100 100) u107 107),Z5415,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2878,Z6016,Z2878,Z2878⟩,⟨Z4179,Z6852,Z4179,Z4179⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4396 u93 93),Z7015,(R u65 Z71 65)⟩,⟨Z1032,(R Z5139 u107 107),Z1032,Z1032⟩,⟨(R u57 Z2095 57),(R Z5540 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,(R Z6300 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4614 u107 107),(R (R Z7305 u52 52) u80 80),(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1233 u87 87),(R Z5232 u93 93),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u126 Z2382 126),(R Z5647 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3666,(R Z6526 u52 52),Z3666,Z3666⟩⟩,⟨⟨Z623,(R Z4937 u27 27),Z7601,Z623⟩,⟨Z1606,Z5344,Z1606,Z1606⟩,⟨Z2658,Z5821,Z2658,Z2658⟩,⟨Z3868,(R Z6762 u52 52),Z3868,Z3868⟩⟩,⟨⟨Z875,(R Z5044 u114 114),Z7831,Z875⟩,⟨Z1879,(R Z5436 u27 27),Z1879,Z1879⟩,⟨(R u121 Z2950 121),Z6050,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4232 u114 114),(R Z6872 u52 52),(R Z4232 u114 114),(R Z4232 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4286,(R Z6899 u52 52),(R u1 Z10 1)⟩,⟨Z917,(R Z5074 u93 93),Z917,Z917⟩,⟨(R u40 Z1937 40),(R (R Z5469 u27 27) u117 117),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z3020 57),Z6124,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4445 u114 114),(R Z7126 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R Z5172 u114 114),Z1103,Z1103⟩,⟨Z2187,(R Z5569 u93 93),Z2187,Z2187⟩,⟨Z3427,Z6368,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4678 u114 114) u117 117),(R Z7415 u80 80),(R u65 Z431 65)⟩,⟨Z1379,(R Z5277 u107 107),Z1379,Z1379⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z5739 u114 114) u117 117),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3737,Z6626,Z3737,Z3737⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4960 u27 27) u114 114),(R Z7683 u52 52),(R (R Z701 u80 80) u94 94)⟩,⟨(R u65 Z1694 65),(R Z5378 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2738,(R Z5869 u117 117),Z2738,Z2738⟩,⟨Z4103,Z6795,Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4319 u27 27),(R Z6934 u80 80),(R u65 Z26 65)⟩,⟨Z971,(R (R Z5093 u27 27) u107 107),Z971,Z971⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R Z5488 u27 27) u114 114),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6192,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z294,(R Z4539 u117 117),Z7208,Z294⟩,⟨(R u7 Z1139 7),Z5198,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2247 36),Z5610,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3500,Z6418,Z3500,Z3500⟩⟩,⟨⟨Z484,(R Z4716 u117 117),(R (R Z7486 u52 52) u80 80),Z484⟩,⟨(R u28 (R (R Z1418 u12 12) u27 27) 28),(R Z5307 u117 117),(R u28 (R (R Z1418 u12 12) u27 27) 28),(R u28 (R (R Z1418 u12 12) u27 27) 28)⟩,⟨Z2507,(R Z5770 u117 117),Z2507,Z2507⟩,⟨Z3801,(R Z6696 u52 52),Z3801,Z3801⟩⟩,⟨⟨(R u71 Z745 71),Z4981,(R Z7732 u52 52),(R u71 Z745 71)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5399 u117 117),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2837,Z5984,Z2837,Z2837⟩,⟨(R Z4154 u107 107),Z6817,(R Z4154 u107 107),(R Z4154 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4371 u93 93),Z6975,(R u1 Z42 1)⟩,⟨Z1008,(R Z5112 u93 93),Z1008,Z1008⟩,⟨(R u40 (R u36 Z2035 36) 40),(R (R Z5512 u93 93) u107 107),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨Z3322,Z6260,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z326 71),(R Z4590 u107 107),Z7269,(R u71 Z326 71)⟩,⟨Z1220,(R Z5217 u27 27),Z1220,Z1220⟩,⟨(R (R Z2319 u46 46) u61 61),Z5629,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3585,Z6472,Z3585,Z3585⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4922 u27 27),(R Z7544 u52 52),(R (R u76 Z594 76) u80 80)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5330 u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2637 u52 52),(R Z5797 u107 107),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3835,Z6728,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z840 65),Z5016,(R Z7806 u52 52),(R u65 Z840 65)⟩,⟨(R u36 Z1820 36),(R (R (R Z5422 u27 27) u93 93) u107 107),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2911,(R Z6024 u52 52),Z2911,Z2911⟩,⟨Z4191,Z6856,Z4191,Z4191⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4405 u93 93) u117 117),Z7024,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,Z5145,Z1046,Z1046⟩,⟨(R u121 Z2119 121),(R Z5548 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3373,(R Z6316 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z361 71),Z4630,Z7326,(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),Z5239,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2390 126),Z5714,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3677,Z6572,Z3677,Z3677⟩⟩,⟨⟨(R Z646 u93 93),Z4942,Z7614,(R Z646 u93 93)⟩,⟨(R u28 Z1611 28),(R Z5348 u117 117),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2662,(R Z5832 u117 117),Z2662,Z2662⟩,⟨Z3882,Z6766,Z3882,Z3882⟩⟩,⟨⟨Z884,(R Z5051 u117 117),(R Z7842 u52 52),Z884⟩,⟨Z1894,(R Z5440 u27 27),Z1894,Z1894⟩,⟨(R u121 Z2954 121),Z6068,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4242,(R Z6881 u52 52),Z4242,Z4242⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4294,(R Z6915 u52 52),(R u1 Z14 1)⟩,⟨(R Z942 u27 27),(R Z5079 u107 107),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1957,(R (R Z5474 u27 27) u107 107),Z1957,Z1957⟩,⟨(R u57 Z3032 57),Z6142,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4449,(R Z7170 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,Z5176,Z1114,Z1114⟩,⟨Z2198,(R (R Z5577 u93 93) u117 117),Z2198,Z2198⟩,⟨Z3445,Z6376,Z3445,Z3445⟩⟩,⟨⟨(R Z461 u12 12),(R Z4684 u114 114),(R Z7441 u80 80),(R Z461 u12 12)⟩,⟨(R Z1388 u92 92),(R Z5282 u107 107),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2454,(R Z5748 u117 117),Z2454,Z2454⟩,⟨Z3760,Z6638,Z3760,Z3760⟩⟩,⟨⟨Z705,(R Z4964 u27 27),Z7697,Z705⟩,⟨(R u65 Z1701 65),(R Z5383 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2812 126),Z5960,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4116,Z6802,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4334 u27 27) u107 107),(R Z6940 u80 80),(R u65 Z30 65)⟩,⟨Z976,(R Z5097 u27 27),Z976,Z976⟩,⟨(R u7 Z1992 7),(R Z5492 u27 27),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3204 126),Z6208,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4554 u107 107),Z7221,(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R Z5202 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2254,Z5614,Z2254,Z2254⟩,⟨Z3517,Z6428,Z3517,Z3517⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4906 u27 27),Z7494,(R (R Z514 u12 12) u27 27)⟩,⟨(R u30 Z1450 30),(R Z5316 u27 27),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u121 Z2547 121),(R Z5776 u114 114),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3808,Z6708,Z3808,Z3808⟩⟩,⟨⟨(R u71 Z751 71),(R Z4985 u114 114),Z7775,(R u71 Z751 71)⟩,⟨(R Z1763 u114 114),(R (R Z5404 u114 114) u117 117),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u63 Z2843 63),Z5996,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨(R Z4165 u114 114),(R Z6827 u52 52),(R Z4165 u114 114),(R Z4165 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4383 u93 93),Z6981,(R u65 Z63 65)⟩,⟨(R Z1017 u92 92),(R Z5118 u107 107),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u40 Z2044 40),(R Z5516 u93 93),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z3326,Z6272,Z3326,Z3326⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4596 u107 107),(R Z7276 u52 52),(R (R u71 Z333 71) u87 87)⟩,⟨Z1224,(R Z5222 u93 93),Z1224,Z1224⟩,⟨Z2336,Z5635,Z2336,Z2336⟩,⟨Z3610,Z6492,Z3610,Z3610⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),Z4927,(R Z7555 u52 52),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R u63 Z1568 63),(R (R Z5334 u93 93) u114 114),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2643,(R (R Z5804 u107 107) u114 114),Z2643,Z2643⟩,⟨Z3854,Z6741,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z849 65),(R Z5022 u107 107),(R Z7817 u52 52),(R u65 Z849 65)⟩,⟨(R u36 Z1827 36),(R (R Z5426 u27 27) u93 93),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6032,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨(R Z4200 u93 93),(R Z6861 u52 52),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4414 u93 93),(R Z7036 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5153 u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2136,(R (R (R Z5555 u93 93) u107 107) u117 117),Z2136,Z2136⟩,⟨Z3382,(R Z6328 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z387,(R Z4636 u117 117),Z7362,Z387⟩,⟨Z1288,(R Z5243 u117 117),Z1288,Z1288⟩,⟨Z2396,(R (R Z5719 u107 107) u114 114),Z2396,Z2396⟩,⟨Z3707,Z6586,Z3707,Z3707⟩⟩,⟨⟨(R Z651 u93 93),(R Z4946 u114 114),Z7627,(R Z651 u93 93)⟩,⟨(R u30 (R u28 Z1618 28) 30),(R Z5364 u107 107),(R u30 (R u28 Z1618 28) 30),(R u30 (R u28 Z1618 28) 30)⟩,⟨Z2697,(R Z5841 u114 114),Z2697,Z2697⟩,⟨(R Z3918 u93 93),Z6776,(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩,⟨⟨Z892,(R Z5058 u27 27),Z892,Z892⟩,⟨Z1899,(R Z5456 u27 27),Z1899,Z1899⟩,⟨(R u121 Z2958 121),Z6080,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4255 u27 27),Z6885,(R Z4255 u27 27),(R Z4255 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4303,Z6920,(R u1 Z18 1)⟩,⟨Z952,Z5083,Z952,Z952⟩,⟨(R Z1971 u104 104),(R (R Z5478 u27 27) u107 107),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6160,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z270,Z4458,Z7179,Z270⟩,⟨(R Z1123 u94 94),(R Z5183 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2210,(R Z5584 u93 93),Z2210,Z2210⟩,⟨Z3471,(R Z6394 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z469 76),(R Z4695 u117 117),(R Z7458 u80 80),(R u76 Z469 76)⟩,⟨(R Z1392 u92 92),(R Z5288 u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u40 Z2472 40),(R (R Z5755 u107 107) u114 114),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3776,Z6650,Z3776,Z3776⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4970 u93 93) u107 107),Z7708,(R u7 Z714 7)⟩,⟨(R u36 Z1723 36),(R Z5387 u107 107),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2825,Z5968,Z2825,Z2825⟩,⟨Z4124,Z6806,Z4124,Z4124⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4346 u27 27) u114 114),Z6951,(R u65 Z34 65)⟩,⟨(R u28 Z984 28),(R Z5102 u93 93),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1997 7),(R (R Z5499 u27 27) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z3231 63),(R Z6228 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z309 7),Z4564,Z7241,(R u7 Z309 7)⟩,⟨Z1187,Z5206,Z1187,Z1187⟩,⟨(R u76 Z2281 76),(R (R Z5619 u107 107) u114 114),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3545,Z6446,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z522 76),Z4911,(R Z7499 u52 52),(R u76 Z522 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5320 u27 27),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5784 u117 117),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3824,Z6714,Z3824,Z3824⟩⟩,⟨⟨(R Z780 u12 12),Z4989,Z7791,(R Z780 u12 12)⟩,⟨Z1791,Z5409,Z1791,Z1791⟩,⟨(R (R Z2874 u87 87) u117 117),Z6004,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨Z4170,Z6835,Z4170,Z4170⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4391 u93 93),Z7005,(R u65 Z67 65)⟩,⟨(R Z1022 u92 92),Z5122,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u40 Z2054 40),(R Z5532 u93 93),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z3337,(R Z6288 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4605 u107 107) u117 117),(R Z7293 u80 80),(R u7 Z337 7)⟩,⟨Z1228,(R Z5228 u93 93),Z1228,Z1228⟩,⟨Z2346,(R Z5641 u114 114),Z2346,Z2346⟩,⟨Z3647,Z6508,Z3647,Z3647⟩⟩,⟨⟨Z615,Z4932,(R Z7576 u52 52),Z615⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5338 u93 93),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2647,(R Z5817 u114 114),Z2647,Z2647⟩,⟨Z3861,Z6751,Z3861,Z3861⟩⟩,⟨⟨(R u65 Z856 65),(R Z5032 u117 117),Z7827,(R u65 Z856 65)⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z5432 u27 27),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u57 Z2940 57),(R Z6042 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4218 u107 107),Z6866,(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4431,(R Z7066 u52 52),(R Z162 u12 12)⟩,⟨Z1076,(R Z5158 u107 107),Z1076,Z1076⟩,⟨(R Z2160 u58 58),(R (R Z5560 u93 93) u114 114),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3388,(R (R Z6342 u52 52) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z415 65),Z4654,Z7373,(R u65 Z415 65)⟩,⟨(R u28 Z1302 28),(R Z5259 u107 107),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u63 Z2407 63),Z5725,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3713,Z6600,Z3713,Z3713⟩⟩,⟨⟨(R u30 Z655 30),Z4950,(R Z7632 u52 52),(R u30 Z655 30)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z5368,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z5848 u117 117),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z4059,(R Z6780 u80 80),Z4059,Z4059⟩⟩,⟨⟨Z904,(R Z5064 u107 107),Z904,Z904⟩,⟨(R Z1920 u117 117),(R (R Z5460 u27 27) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2962 121),(R Z6096 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4263,Z6889,Z4263,Z4263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4278 u107 107),Z6895,(R u1 Z5 1)⟩,⟨(R Z914 u114 114),(R Z5069 u117 117),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u40 Z1925 40),(R Z5466 u27 27),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6112 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4441,(R Z7093 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5165,Z1082,Z1082⟩,⟨Z2183,(R (R Z5566 u93 93) u114 114),Z2183,Z2183⟩,⟨Z3422,Z6356,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z427 65),Z4667,Z7396,(R u65 Z427 65)⟩,⟨(R Z1339 u94 94),(R Z5268 u107 107),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2431,(R Z5732 u114 114),Z2431,Z2431⟩,⟨Z3722,Z6620,Z3722,Z3722⟩⟩,⟨⟨Z685,(R (R Z4957 u27 27) u107 107),(R Z7665 u52 52),Z685⟩,⟨(R u1 Z1672 1),Z5375,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z5860 u114 114),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨(R Z4086 u107 107),(R Z6792 u80 80),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4316 u27 27) u93 93),Z6931,(R u65 Z23 65)⟩,⟨(R Z968 u87 87),(R Z5089 u27 27),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R Z1976 u104 104),(R (R Z5484 u27 27) u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6180,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z291,Z4528,(R Z7195 u80 80),Z291⟩,⟨(R u7 Z1132 7),(R Z5194 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2243,(R Z5602 u114 114),Z2243,Z2243⟩,⟨Z3493,Z6406,Z3493,Z3493⟩⟩,⟨⟨(R u76 Z480 76),(R Z4711 u117 117),(R (R Z7472 u52 52) u80 80),(R u76 Z480 76)⟩,⟨(R u28 Z1412 28),(R Z5300 u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z5765,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3786,Z6672,Z3786,Z3786⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4975 u93 93) u117 117),(R Z7728 u52 52),(R u7 Z723 7)⟩,⟨Z1732,Z5395,Z1732,Z1732⟩,⟨(R u63 Z2830 63),Z5978,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z4140,Z6814,Z4140,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4362 u27 27),Z6967,(R u1 Z39 1)⟩,⟨Z1002,(R (R Z5109 u93 93) u114 114),Z1002,Z1002⟩,⟨(R u71 Z2022 71),(R Z5506 u27 27),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3319,Z6244,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z320 71),Z4580,Z7262,(R u71 Z320 71)⟩,⟨Z1206,(R Z5214 u27 27),Z1206,Z1206⟩,⟨Z2310,Z5625,Z2310,Z2310⟩,⟨Z3581,Z6464,Z3581,Z3581⟩⟩,⟨⟨(R u76 Z581 76),(R Z4917 u117 117),Z7535,(R u76 Z581 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5325 u27 27),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2632,(R Z5793 u107 107),Z2632,Z2632⟩,⟨Z3829,Z6723,Z3829,Z3829⟩⟩,⟨⟨(R u1 Z814 1),Z5010,Z7800,(R u1 Z814 1)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5418 u27 27) u93 93),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u40 Z2888 40),Z6018,(R u40 Z2888 40),(R u40 Z2888 40)⟩,⟨Z4182,Z6853,Z4182,Z4182⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4399 u93 93) u114 114),Z7016,Z87⟩,⟨Z1038,Z5140,Z1038,Z1038⟩,⟨(R u57 Z2099 57),(R (R Z5542 u93 93) u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3355,(R Z6304 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z342 7),(R Z4615 u107 107),Z7307,(R u7 Z342 7)⟩,⟨Z1235,(R Z5233 u93 93),Z1235,Z1235⟩,⟨(R u126 Z2384 126),(R Z5648 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3670,(R Z6528 u52 52),Z3670,Z3670⟩⟩,⟨⟨Z625,(R Z4938 u93 93),Z7602,Z625⟩,⟨(R u30 (R u28 Z1607 28) 30),Z5345,(R u30 (R u28 Z1607 28) 30),(R u30 (R u28 Z1607 28) 30)⟩,⟨Z2659,(R Z5825 u114 114),Z2659,Z2659⟩,⟨Z3875,Z6763,Z3875,Z3875⟩⟩,⟨⟨Z877,(R Z5045 u114 114),(R Z7832 u52 52),Z877⟩,⟨Z1885,(R (R Z5437 u27 27) u114 114),Z1885,Z1885⟩,⟨(R u121 Z2951 121),Z6052,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4235,Z6878,Z4235,Z4235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4290 u114 114),Z6900,(R u1 Z11 1)⟩,⟨(R Z938 u27 27),Z5075,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5470 u27 27),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),Z6128,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4446 u114 114),Z7145,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z5173,Z1105,Z1105⟩,⟨Z2188,(R Z5570 u93 93),Z2188,Z2188⟩,⟨Z3428,Z6370,Z3428,Z3428⟩⟩,⟨⟨Z436,(R Z4681 u114 114),(R Z7419 u80 80),Z436⟩,⟨Z1381,(R Z5278 u107 107),Z1381,Z1381⟩,⟨(R Z2451 u127 127),(R Z5740 u114 114),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3754,Z6628,Z3754,Z3754⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4961 u27 27),(R Z7685 u52 52),(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1695 65),Z5379,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5954,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4108 u117 117),Z6798,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4320 u27 27),(R Z6937 u80 80),(R u65 Z27 65)⟩,⟨(R u28 Z972 28),(R Z5094 u27 27),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5489 u27 27),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6200,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z295,Z4542,(R Z7213 u52 52),Z295⟩,⟨(R u7 Z1141 7),(R Z5199 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,(R Z5611 u114 114),Z2248,Z2248⟩,⟨Z3501,Z6420,Z3501,Z3501⟩⟩,⟨⟨Z485,Z4722,(R (R Z7488 u52 52) u80 80),Z485⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),Z5310,(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R u57 Z2509 57),Z5771,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3803,Z6698,Z3803,Z3803⟩⟩,⟨⟨(R u71 Z746 71),(R Z4982 u107 107),Z7769,(R u71 Z746 71)⟩,⟨(R Z1760 u100 100),Z5400,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u63 Z2839 63),Z5986,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R Z4156 u107 107),Z6821,(R Z4156 u107 107),(R Z4156 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4377 u93 93),Z6976,(R u1 Z43 1)⟩,⟨Z1009,(R Z5113 u93 93),Z1009,Z1009⟩,⟨(R u40 Z2038 40),(R Z5513 u93 93),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3323,Z6264,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z327 71),(R Z4591 u107 107),(R Z7270 u52 52),(R u71 Z327 71)⟩,⟨Z1221,(R (R Z5218 u27 27) u117 117),Z1221,Z1221⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5632 u114 114),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3586,Z6480,Z3586,Z3586⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z4923 u93 93),Z7545,(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨Z1553,(R (R Z5331 u93 93) u107 107),Z1553,Z1553⟩,⟨(R Z2638 u52 52),(R (R Z5798 u107 107) u117 117),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3837,(R Z6729 u52 52),Z3837,Z3837⟩⟩,⟨⟨(R u65 Z843 65),(R Z5017 u117 117),Z7812,(R u65 Z843 65)⟩,⟨(R u36 Z1822 36),(R (R Z5423 u27 27) u93 93),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2917,Z6026,Z2917,Z2917⟩,⟨Z4192,Z6857,Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4407 u93 93) u117 117),Z7026,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1047,Z5146,Z1047,Z1047⟩,⟨(R u121 Z2126 121),(R (R Z5551 u93 93) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3375,(R Z6320 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z363 71),Z4631,Z7328,(R u71 Z363 71)⟩,⟨(R u121 Z1271 121),Z5240,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2391 126),Z5715,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3689,Z6574,Z3689,Z3689⟩⟩,⟨⟨Z647,(R Z4943 u107 107),(R Z7616 u52 52),Z647⟩,⟨(R u28 Z1612 28),Z5349,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2663,Z5835,Z2663,Z2663⟩,⟨Z3883,Z6771,Z3883,Z3883⟩⟩,⟨⟨Z885,(R Z5052 u117 117),(R Z7849 u52 52),Z885⟩,⟨Z1895,(R Z5441 u27 27),Z1895,Z1895⟩,⟨(R u121 Z2955 121),Z6070,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4246,Z6882,Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4295,(R Z6917 u80 80),(R u1 Z15 1)⟩,⟨(R Z943 u27 27),Z5080,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1960,(R (R (R Z5475 u27 27) u107 107) u114 114),Z1960,Z1960⟩,⟨(R u121 Z3046 121),Z6144,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z267,Z4450,(R Z7172 u52 52),Z267⟩,⟨Z1115,(R Z5178 u114 114),Z1115,Z1115⟩,⟨Z2200,(R Z5578 u93 93),Z2200,Z2200⟩,⟨Z3446,Z6380,Z3446,Z3446⟩⟩,⟨⟨(R Z462 u12 12),(R Z4686 u114 114),(R (R Z7442 u52 52) u80 80),(R Z462 u12 12)⟩,⟨(R Z1389 u92 92),(R Z5283 u107 107),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u40 Z2459 40),Z5750,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3762,Z6644,Z3762,Z3762⟩⟩,⟨⟨(R u7 Z707 7),(R Z4966 u93 93),Z7701,(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R (R Z5384 u107 107) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2813 126),Z5962,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4121,Z6803,Z4121,Z4121⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4340 u27 27),(R (R Z6944 u52 52) u80 80),(R u65 Z31 65)⟩,⟨(R u28 Z978 28),(R (R Z5098 u27 27) u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1993 7),(R (R Z5494 u27 27) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3205 126),Z6212,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4555 u107 107),Z7223,(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),Z5203,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2256 36),Z5615,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3519,Z6440,Z3519,Z3519⟩⟩,⟨⟨(R Z515 u12 12),(R Z4907 u93 93),Z7495,(R Z515 u12 12)⟩,⟨(R u30 Z1455 30),(R Z5317 u27 27),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u121 Z2548 121),(R Z5777 u114 114),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3818,(R Z6710 u52 52),Z3818,Z3818⟩⟩,⟨⟨(R Z754 u80 80),Z4986,Z7778,(R Z754 u80 80)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5405 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2848,Z5998,Z2848,Z2848⟩,⟨(R Z4166 u114 114),Z6828,(R Z4166 u114 114),(R Z4166 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4386 u93 93) u107 107),(R Z6990 u52 52),(R u65 Z64 65)⟩,⟨(R Z1018 u92 92),Z5119,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u40 (R u36 Z2047 36) 40),(R (R Z5517 u93 93) u117 117),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨Z3328,Z6278,Z3328,Z3328⟩⟩,⟨⟨Z334,(R (R Z4598 u107 107) u114 114),(R Z7281 u52 52),Z334⟩,⟨Z1225,(R Z5225 u93 93),Z1225,Z1225⟩,⟨Z2342,Z5636,Z2342,Z2342⟩,⟨Z3613,Z6500,Z3613,Z3613⟩⟩,⟨⟨Z599,Z4929,(R Z7562 u52 52),Z599⟩,⟨(R u63 Z1569 63),(R Z5335 u93 93),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2644,(R (R Z5805 u107 107) u114 114),Z2644,Z2644⟩,⟨Z3858,Z6748,Z3858,Z3858⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5023 u107 107) u114 114),Z7820,(R u65 Z851 65)⟩,⟨(R u40 (R u36 Z1829 36) 40),(R (R (R Z5427 u27 27) u93 93) u117 117),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R (R Z2929 u104 104) u128 128),Z6036,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩,⟨Z4201,Z6862,Z4201,Z4201⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4415 u93 93),(R Z7051 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5154,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2145,(R (R Z5556 u93 93) u107 107),Z2145,Z2145⟩,⟨Z3384,(R Z6334 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z389 1),Z4643,Z7366,(R u1 Z389 1)⟩,⟨(R u28 Z1290 28),Z5244,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2401,(R (R Z5721 u107 107) u117 117),Z2401,Z2401⟩,⟨Z3708,Z6588,Z3708,Z3708⟩⟩,⟨⟨Z652,Z4947,(R Z7628 u52 52),Z652⟩,⟨(R u28 Z1623 28),Z5365,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2699,(R Z5843 u117 117),Z2699,Z2699⟩,⟨Z3947,(R Z6777 u52 52),Z3947,Z3947⟩⟩,⟨⟨Z895,(R Z5059 u93 93),Z895,Z895⟩,⟨Z1902,(R Z5457 u27 27),Z1902,Z1902⟩,⟨(R u121 Z2959 121),Z6086,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4259 u93 93),(R Z6886 u80 80),(R Z4259 u93 93),(R Z4259 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4306,Z6923,(R u65 Z19 65)⟩,⟨Z958,(R Z5084 u117 117),Z958,Z958⟩,⟨(R Z1972 u104 104),(R (R Z5479 u27 27) u107 107),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3071,Z6168,Z3071,Z3071⟩⟩,⟨⟨Z287,Z4459,Z7185,Z287⟩,⟨(R Z1124 u94 94),Z5184,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2212,Z5598,Z2212,Z2212⟩,⟨Z3472,(R Z6396 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z470 76),Z4698,(R Z7461 u80 80),(R u76 Z470 76)⟩,⟨Z1393,(R Z5292 u114 114),Z1393,Z1393⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5757 u107 107) u117 117),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3778,Z6652,Z3778,Z3778⟩⟩,⟨⟨(R u7 Z716 7),(R Z4971 u93 93),(R Z7710 u52 52),(R u7 Z716 7)⟩,⟨(R u36 Z1724 36),(R Z5388 u107 107),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2826,(R Z5970 u80 80),Z2826,Z2826⟩,⟨Z4128,Z6807,Z4128,Z4128⟩⟩⟩,⟨⟨⟨Z35,(R Z4350 u27 27),Z6952,Z35⟩,⟨(R u28 Z987 28),(R Z5104 u93 93),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2016 71),(R Z5500 u27 27),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6232,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4566 u114 114),Z7244,(R u7 Z314 7)⟩,⟨Z1195,(R (R Z5208 u27 27) u93 93),Z1195,Z1195⟩,⟨(R u76 Z2284 76),(R Z5620 u107 107),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3546,Z6448,Z3546,Z3546⟩⟩,⟨⟨(R u76 Z525 76),(R Z4912 u107 107),Z7500,(R u76 Z525 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5321 u27 27) u114 114),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2583 u52 52) u54 54),(R Z5789 u107 107),(R (R Z2583 u52 52) u54 54),(R (R Z2583 u52 52) u54 54)⟩,⟨Z3825,Z6715,Z3825,Z3825⟩⟩,⟨⟨(R Z781 u12 12),Z5004,(R Z7792 u52 52),(R Z781 u12 12)⟩,⟨Z1803,Z5410,Z1803,Z1803⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6006,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨Z4172,(R Z6837 u52 52),Z4172,Z4172⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4392 u93 93),Z7010,(R u65 Z68 65)⟩,⟨Z1023,(R Z5123 u117 117),Z1023,Z1023⟩,⟨Z2083,(R (R Z5533 u93 93) u107 107),Z2083,Z2083⟩,⟨Z3341,Z6292,Z3341,Z3341⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4606 u107 107) u117 117),(R Z7294 u80 80),(R u40 (R u7 Z338 7) 40)⟩,⟨(R Z1229 u87 87),(R (R Z5229 u93 93) u114 114),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2347,(R Z5643 u117 117),Z2347,Z2347⟩,⟨Z3656,Z6512,Z3656,Z3656⟩⟩,⟨⟨Z618,(R Z4933 u117 117),Z7584,Z618⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5341,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2649,Z5818,Z2649,Z2649⟩,⟨Z3862,Z6756,Z3862,Z3862⟩⟩,⟨⟨Z859,Z5034,(R Z7828 u52 52),Z859⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z5433 u27 27),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u57 Z2945 57),(R Z6044 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4221,(R Z6867 u52 52),Z4221,Z4221⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4434 u107 107),(R Z7068 u80 80),(R u76 Z178 76)⟩,⟨Z1077,(R (R Z5159 u107 107) u114 114),Z1077,Z1077⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5561 u93 93),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3390,(R (R Z6344 u52 52) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z418 65),Z4655,Z7374,(R u65 Z418 65)⟩,⟨(R u30 Z1305 30),Z5260,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u63 Z2413 63),(R Z5726 u114 114),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3716,Z6602,Z3716,Z3716⟩⟩,⟨⟨Z657,(R (R Z4952 u27 27) u93 93),(R Z7641 u52 52),Z657⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5369 u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2714 u114 114),Z5850,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨(R Z4067 u93 93),(R Z6785 u80 80),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨Z907,Z5065,Z907,Z907⟩,⟨(R Z1921 u117 117),(R Z5461 u27 27),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2963 121),Z6098,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4264,Z6890,Z4264,Z4264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4279 u107 107),Z6897,(R u1 Z6 1)⟩,⟨(R Z915 u114 114),Z5071,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u40 Z1928 40),(R (R Z5467 u27 27) u114 114),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3018,Z6116,Z3018,Z3018⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4442,Z7115,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1087 30),(R Z5168 u117 117),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2185,(R Z5567 u93 93),Z2185,Z2185⟩,⟨Z3424,Z6358,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z428 65),(R Z4674 u114 114),(R Z7397 u52 52),(R u65 Z428 65)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5270,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5734 u117 117),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3733,(R Z6622 u52 52),Z3733,Z3733⟩⟩,⟨⟨Z687,(R Z4958 u27 27),(R Z7671 u52 52),Z687⟩,⟨(R u65 Z1689 65),(R Z5376 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2731,(R Z5864 u117 117),Z2731,Z2731⟩,⟨Z4092,Z6793,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4317 u27 27),(R Z6932 u80 80),(R u65 Z24 65)⟩,⟨(R Z969 u87 87),(R Z5091 u27 27),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1977,(R Z5485 u27 27),Z1977,Z1977⟩,⟨(R (R Z3120 u92 92) u128 128),Z6184,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z292,(R Z4531 u114 114),(R (R Z7200 u52 52) u80 80),Z292⟩,⟨(R u7 Z1135 7),Z5195,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2244 36),Z5606,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3495,Z6408,Z3495,Z3495⟩⟩,⟨⟨(R u76 Z481 76),(R Z4713 u117 117),(R Z7483 u80 80),(R u76 Z481 76)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R Z5301 u114 114),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z5768 u114 114),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3787,Z6690,Z3787,Z3787⟩⟩,⟨⟨(R u7 Z725 7),(R Z4976 u93 93),Z7729,(R u7 Z725 7)⟩,⟨Z1743,(R Z5397 u114 114),Z1743,Z1743⟩,⟨(R u63 Z2833 63),Z5980,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z4150,Z6815,Z4150,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4363 u27 27),Z6973,(R u1 Z40 1)⟩,⟨Z1003,(R Z5110 u93 93),Z1003,Z1003⟩,⟨(R u71 Z2023 71),(R Z5510 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3320,Z6248,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z322 71),Z4582,Z7265,(R u71 Z322 71)⟩,⟨Z1207,(R Z5215 u27 27),Z1207,Z1207⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5626 u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3582,Z6466,Z3582,Z3582⟩⟩,⟨⟨(R u76 Z587 76),Z4918,Z7539,(R u76 Z587 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5327 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2634 u52 52),(R Z5794 u107 107),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3830,Z6724,Z3830,Z3830⟩⟩,⟨⟨(R u1 Z817 1),(R Z5012 u107 107),(R Z7801 u52 52),(R u1 Z817 1)⟩,⟨(R Z1817 u107 107),(R (R Z5420 u27 27) u93 93),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6020,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z4189,(R Z6854 u52 52),Z4189,Z4189⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4400 u93 93) u114 114),Z7018,Z88⟩,⟨Z1041,Z5141,Z1041,Z1041⟩,⟨(R u121 Z2115 121),(R Z5544 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3357,(R Z6306 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4623,Z7320,(R u40 (R u7 Z343 7) 40)⟩,⟨(R u57 Z1242 57),Z5237,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2386 126),Z5650,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3671,Z6530,Z3671,Z3671⟩⟩,⟨⟨Z629,Z4939,Z7605,Z629⟩,⟨(R u30 Z1608 30),(R Z5346 u114 114),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2660,(R Z5828 u117 117),Z2660,Z2660⟩,⟨Z3880,(R Z6764 u80 80),Z3880,Z3880⟩⟩,⟨⟨Z879,(R Z5047 u117 117),(R Z7838 u52 52),Z879⟩,⟨Z1888,(R Z5438 u27 27),Z1888,Z1888⟩,⟨(R u121 Z2952 121),Z6056,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4239 u117 117),(R Z6879 u52 52),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4291 u114 114),Z6905,(R u1 Z12 1)⟩,⟨Z940,Z5077,Z940,Z940⟩,⟨Z1955,(R Z5471 u27 27),Z1955,Z1955⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6136,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4447 u114 114),(R Z7150 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1106,(R Z5174 u117 117),Z1106,Z1106⟩,⟨Z2194,(R (R (R Z5573 u93 93) u114 114) u117 117),Z2194,Z2194⟩,⟨Z3441,Z6372,Z3441,Z3441⟩⟩,⟨⟨Z440,(R Z4682 u114 114),(R Z7422 u80 80),Z440⟩,⟨Z1384,(R (R Z5279 u107 107) u114 114),Z1384,Z1384⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5741 u114 114),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3756,Z6630,Z3756,Z3756⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4962 u27 27) u117 117),Z7686,(R Z703 u94 94)⟩,⟨(R u65 Z1698 65),Z5380,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5956,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z4110,Z6799,Z4110,Z4110⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4328 u27 27),(R Z6938 u80 80),(R u65 Z28 65)⟩,⟨Z973,(R Z5095 u27 27),Z973,Z973⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5490 u27 27) u117 117),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u126 Z3197 126),Z6204,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z296,Z4546,Z7215,Z296⟩,⟨(R u7 Z1143 7),Z5200,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u36 Z2250 36),Z5612,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3503,Z6422,Z3503,Z3503⟩⟩,⟨⟨Z491,Z4904,Z7489,Z491⟩,⟨(R u28 (R Z1420 u12 12) 28),(R (R Z5313 u27 27) u93 93),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u57 Z2512 57),Z5772,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3805,Z6700,Z3805,Z3805⟩⟩,⟨⟨(R u71 Z748 71),Z4983,Z7772,(R u71 Z748 71)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5401,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u63 Z2840 63),Z5988,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z4160,Z6822,Z4160,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4379 u93 93),Z6979,(R u1 Z44 1)⟩,⟨Z1012,Z5116,Z1012,Z1012⟩,⟨(R u40 (R u36 Z2041 36) 40),(R Z5514 u93 93),(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨Z3324,Z6266,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z329 71),(R Z4594 u107 107),Z7274,(R u71 Z329 71)⟩,⟨Z1222,(R Z5219 u27 27),Z1222,Z1222⟩,⟨(R Z2321 u61 61),Z5633,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3606,Z6484,Z3606,Z3606⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4924,Z7548,(R (R u76 Z596 76) u92 92)⟩,⟨Z1555,(R Z5332 u93 93),Z1555,Z1555⟩,⟨Z2640,(R Z5799 u107 107),Z2640,Z2640⟩,⟨Z3839,Z6730,Z3839,Z3839⟩⟩,⟨⟨(R u65 Z845 65),Z5018,(R Z7813 u52 52),(R u65 Z845 65)⟩,⟨(R u40 (R u36 Z1823 36) 40),(R (R Z5424 u27 27) u93 93),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R (R Z2925 u104 104) u128 128),Z6028,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩,⟨(R Z4193 u27 27),Z6859,(R Z4193 u27 27),(R Z4193 u27 27)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4408 u93 93) u117 117),(R Z7032 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,Z5150,Z1049,Z1049⟩,⟨(R u121 Z2128 121),(R (R Z5552 u93 93) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3376,(R Z6322 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z366 71),Z4632,Z7340,(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),(R Z5241 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2393 126),(R Z5717 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3690,Z6576,Z3690,Z3690⟩⟩,⟨⟨(R Z649 u93 93),Z4944,Z7619,(R Z649 u93 93)⟩,⟨Z1614,Z5350,Z1614,Z1614⟩,⟨Z2664,(R (R Z5839 u114 114) u117 117),Z2664,Z2664⟩,⟨Z3884,Z6772,Z3884,Z3884⟩⟩,⟨⟨Z888,Z5054,(R Z7851 u52 52),Z888⟩,⟨Z1897,(R Z5454 u27 27),Z1897,Z1897⟩,⟨(R u121 Z2956 121),Z6074,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4253 u27 27),(R Z6883 u52 52),(R Z4253 u27 27),(R Z4253 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4299 u117 117),Z6918,(R u1 Z16 1)⟩,⟨Z945,Z5081,Z945,Z945⟩,⟨Z1968,(R (R Z5476 u27 27) u107 107),Z1968,Z1968⟩,⟨(R u121 Z3048 121),Z6148,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z268,(R Z4453 u117 117),(R Z7173 u80 80),Z268⟩,⟨Z1118,(R Z5180 u114 114),Z1118,Z1118⟩,⟨Z2202,(R (R Z5581 u93 93) u117 117),Z2202,Z2202⟩,⟨Z3469,Z6386,Z3469,Z3469⟩⟩,⟨⟨(R Z464 u12 12),(R Z4688 u114 114),(R Z7453 u80 80),(R Z464 u12 12)⟩,⟨(R Z1390 u92 92),Z5285,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2461,(R Z5753 u107 107),Z2461,Z2461⟩,⟨Z3763,(R Z6646 u52 52),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z710 7),(R Z4968 u93 93),Z7702,(R u7 Z710 7)⟩,⟨Z1706,(R Z5385 u107 107),Z1706,Z1706⟩,⟨(R u126 Z2818 126),Z5964,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4122,(R Z6804 u52 52),Z4122,Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4342 u27 27),Z6946,(R u65 Z32 65)⟩,⟨(R u28 Z981 28),(R Z5099 u27 27),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1995 7),(R (R Z5496 u27 27) u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3207 126),Z6224,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4559,Z7226,(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),(R Z5204 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2259 36),(R Z5617 u107 107),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3521,(R Z6442 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4908,Z7497,(R (R Z518 u12 12) u27 27)⟩,⟨Z1461,(R (R Z5318 u27 27) u107 107),Z1461,Z1461⟩,⟨Z2570,(R Z5779 u117 117),Z2570,Z2570⟩,⟨Z3820,(R Z6712 u52 52),Z3820,Z3820⟩⟩,⟨⟨Z774,(R Z4987 u117 117),Z7779,Z774⟩,⟨Z1765,(R Z5406 u114 114),Z1765,Z1765⟩,⟨Z2857,Z6000,Z2857,Z2857⟩,⟨(R Z4167 u114 114),Z6831,(R Z4167 u114 114),(R Z4167 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4387 u93 93) u107 107),Z7001,(R u65 Z65 65)⟩,⟨(R Z1020 u92 92),Z5120,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u40 (R u36 Z2048 36) 40),(R Z5518 u93 93),(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨Z3333,Z6280,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z335 7),(R Z4602 u107 107),(R Z7290 u52 52),(R u7 Z335 7)⟩,⟨Z1226,(R (R Z5226 u93 93) u107 107),Z1226,Z1226⟩,⟨Z2344,(R Z5638 u114 114),Z2344,Z2344⟩,⟨Z3644,Z6502,Z3644,Z3644⟩⟩,⟨⟨Z606,Z4930,(R Z7564 u52 52),Z606⟩,⟨(R Z1574 u27 27),(R (R Z5336 u93 93) u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2645,(R (R Z5811 u107 107) u117 117),Z2645,Z2645⟩,⟨Z3859,(R Z6749 u80 80),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z853 65),(R Z5026 u107 107),(R Z7821 u52 52),(R u65 Z853 65)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R (R Z5428 u27 27) u93 93),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R (R Z2930 u104 104) u128 128),Z6038,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩,⟨Z4203,Z6863,Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4427,Z7054,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5155,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5557 u93 93) u107 107),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3385,(R Z6338 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z392 1),(R Z4650 u114 114),Z7367,(R u1 Z392 1)⟩,⟨(R u30 (R u28 Z1299 28) 30),Z5245,(R u30 (R u28 Z1299 28) 30),(R u30 (R u28 Z1299 28) 30)⟩,⟨Z2402,(R Z5722 u107 107),Z2402,Z2402⟩,⟨Z3710,Z6592,Z3710,Z3710⟩⟩,⟨⟨Z653,(R Z4948 u117 117),Z7629,Z653⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z5366,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2701,Z5845,Z2701,Z2701⟩,⟨Z4050,Z6778,Z4050,Z4050⟩⟩,⟨⟨Z901,Z5060,Z901,Z901⟩,⟨Z1908,(R (R Z5458 u27 27) u114 114),Z1908,Z1908⟩,⟨(R u121 Z2960 121),Z6092,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4260 u93 93),Z6887,(R Z4260 u93 93),(R Z4260 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4307,Z6924,(R u65 Z20 65)⟩,⟨(R Z964 u87 87),Z5085,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z1973 u104 104),(R Z5481 u27 27),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6172,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z288,Z4462,(R Z7186 u52 52),Z288⟩,⟨(R Z1126 u94 94),(R Z5187 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2213,(R Z5599 u107 107),Z2213,Z2213⟩,⟨Z3475,Z6398,Z3475,Z3475⟩⟩,⟨⟨(R u76 Z477 76),Z4699,(R (R Z7466 u52 52) u80 80),(R u76 Z477 76)⟩,⟨(R u28 Z1405 28),Z5293,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2481,(R Z5758 u107 107),Z2481,Z2481⟩,⟨Z3780,Z6658,Z3780,Z3780⟩⟩,⟨⟨(R u7 Z719 7),(R Z4972 u93 93),Z7714,(R u7 Z719 7)⟩,⟨(R u36 Z1726 36),Z5390,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u63 Z2827 63),(R Z5972 u80 80),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨(R Z4130 u27 27),Z6810,(R Z4130 u27 27),(R Z4130 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4354 u27 27) u117 117),(R Z6957 u52 52),(R u1 Z36 1)⟩,⟨Z997,(R Z5105 u93 93),Z997,Z997⟩,⟨(R u71 Z2018 71),(R Z5501 u27 27),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6234 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4570,(R Z7246 u52 52),(R u7 Z317 7)⟩,⟨Z1197,(R Z5209 u27 27),Z1197,Z1197⟩,⟨(R u76 Z2287 76),(R (R Z5621 u107 107) u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3547,Z6452,Z3547,Z3547⟩⟩,⟨⟨(R Z545 u107 107),Z4913,(R Z7510 u52 52),(R Z545 u107 107)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5322 u27 27),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5790 u107 107) u114 114),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3826,(R Z6716 u80 80),Z3826,Z3826⟩⟩,⟨⟨(R Z783 u12 12),Z5005,(R Z7794 u52 52),(R Z783 u12 12)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5412 u117 117),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6008,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨(R Z4176 u117 117),Z6848,(R Z4176 u117 117),(R Z4176 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4393 u93 93),Z7012,(R u65 Z69 65)⟩,⟨Z1025,Z5124,Z1025,Z1025⟩,⟨(R u57 Z2086 57),(R Z5534 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3351,(R Z6294 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4607 u107 107) u117 117),(R Z7298 u80 80),(R u7 Z339 7)⟩,⟨(R Z1231 u87 87),(R Z5230 u93 93),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u126 Z2377 126),Z5644,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3661,Z6518,Z3661,Z3661⟩⟩,⟨⟨Z620,Z4934,(R Z7586 u52 52),Z620⟩,⟨(R (R Z1604 u87 87) u127 127),Z5342,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2655,(R Z5819 u117 117),Z2655,Z2655⟩,⟨Z3863,Z6757,Z3863,Z3863⟩⟩,⟨⟨Z864,(R Z5038 u117 117),Z7829,Z864⟩,⟨Z1871,(R (R Z5434 u27 27) u107 107),Z1871,Z1871⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6046,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4224,Z6868,Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4435 u107 107),(R Z7073 u80 80),(R u76 Z181 76)⟩,⟨(R u30 Z1078 30),(R (R Z5161 u107 107) u117 117),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5562 u93 93) u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3412,(R Z6348 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z421 65),(R Z4660 u117 117),(R Z7375 u52 52),(R u65 Z421 65)⟩,⟨Z1322,(R Z5262 u114 114),Z1322,Z1322⟩,⟨(R u63 Z2418 63),(R Z5728 u117 117),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3718,Z6604,Z3718,Z3718⟩⟩,⟨⟨Z663,(R Z4953 u27 27),Z7652,Z663⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z5370,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z5854 u114 114),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨(R Z4068 u93 93),(R Z6786 u80 80),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨Z911,Z5066,Z911,Z911⟩,⟨(R Z1922 u117 117),(R Z5462 u27 27),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2964 121),Z6100,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4271,Z6892,Z4271,Z4271⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4280 u107 107),Z6898,(R u1 Z7 1)⟩,⟨(R Z916 u114 114),(R Z5073 u27 27),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1931,(R Z5468 u27 27),Z1931,Z1931⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6120,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4443,(R Z7116 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,Z5170,Z1088,Z1088⟩,⟨Z2186,(R (R Z5568 u93 93) u117 117),Z2186,Z2186⟩,⟨Z3425,Z6360,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z430 65),(R Z4675 u114 114),(R (R Z7409 u52 52) u80 80),(R u65 Z430 65)⟩,⟨Z1378,(R Z5271 u114 114),Z1378,Z1378⟩,⟨(R Z2449 u107 107),Z5736,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3735,(R Z6624 u52 52),Z3735,Z3735⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4959 u27 27),Z7672,(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1692 65),Z5377,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,Z5866,Z2735,Z2735⟩,⟨Z4094,Z6794,Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4318 u27 27),(R Z6933 u80 80),(R u65 Z25 65)⟩,⟨Z970,(R Z5092 u27 27),Z970,Z970⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5486 u27 27),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R Z3121 u92 92),Z6188,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z293,Z4535,Z7207,Z293⟩,⟨(R u7 Z1137 7),Z5197,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2245,(R Z5608 u107 107),Z2245,Z2245⟩,⟨Z3498,Z6416,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z482 76),(R Z4715 u117 117),(R (R Z7484 u52 52) u80 80),(R u76 Z482 76)⟩,⟨(R u28 (R (R Z1417 u12 12) u27 27) 28),(R Z5303 u117 117),(R u28 (R (R Z1417 u12 12) u27 27) 28),(R u28 (R (R Z1417 u12 12) u27 27) 28)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z5769,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3789,(R Z6694 u52 52),Z3789,Z3789⟩⟩,⟨⟨(R u71 Z742 71),(R Z4977 u93 93),(R Z7730 u52 52),(R u71 Z742 71)⟩,⟨Z1756,Z5398,Z1756,Z1756⟩,⟨(R u63 Z2836 63),Z5982,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4152,(R Z6816 u52 52),Z4152,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4369 u93 93),Z6974,(R u1 Z41 1)⟩,⟨Z1006,(R (R Z5111 u93 93) u117 117),Z1006,Z1006⟩,⟨(R Z2024 u104 104),(R Z5511 u93 93),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3321,Z6252,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z324 71),Z4583,Z7268,(R u71 Z324 71)⟩,⟨Z1219,(R (R Z5216 u27 27) u114 114),Z1219,Z1219⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5628 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3583,Z6468,Z3583,Z3583⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z4921,Z7543,(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5329 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2635 u52 52),(R (R Z5796 u107 107) u114 114),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3833,Z6725,Z3833,Z3833⟩⟩,⟨⟨(R u1 Z823 1),Z5014,Z7804,(R u1 Z823 1)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R (R Z5421 u27 27) u93 93),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨Z2908,(R Z6022 u52 52),Z2908,Z2908⟩,⟨Z4190,Z6855,Z4190,Z4190⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4403 u93 93),(R Z7020 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R Z5142 u114 114),Z1044,Z1044⟩,⟨(R u121 Z2117 121),(R (R Z5545 u93 93) u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3372,(R Z6308 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4624,Z7324,(R u40 (R u7 Z344 7) 40)⟩,⟨(R u121 Z1265 121),(R Z5238 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2388 126),(R Z5713 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3674,Z6532,Z3674,Z3674⟩⟩,⟨⟨Z632,Z4941,Z7608,Z632⟩,⟨(R u30 Z1609 30),Z5347,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2661,Z5829,Z2661,Z2661⟩,⟨Z3881,Z6765,Z3881,Z3881⟩⟩,⟨⟨Z882,Z5048,(R Z7840 u52 52),Z882⟩,⟨Z1893,(R (R Z5439 u27 27) u117 117),Z1893,Z1893⟩,⟨(R u121 Z2953 121),Z6060,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4240 u117 117),Z6880,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4292 u114 114),Z6911,(R u1 Z13 1)⟩,⟨(R Z941 u27 27),Z5078,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1956,(R (R Z5473 u27 27) u107 107),Z1956,Z1956⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6138,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4448 u114 114),Z7160,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,Z5175,Z1108,Z1108⟩,⟨Z2196,(R (R Z5574 u93 93) u114 114),Z2196,Z2196⟩,⟨Z3443,Z6374,Z3443,Z3443⟩⟩,⟨⟨Z459,(R Z4683 u114 114),(R Z7440 u80 80),Z459⟩,⟨Z1386,(R (R Z5281 u107 107) u117 117),Z1386,Z1386⟩,⟨(R (R Z2453 u107 107) u127 127),Z5745,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3759,Z6632,Z3759,Z3759⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4963 u27 27),(R Z7687 u52 52),(R (R Z704 u80 80) u94 94)⟩,⟨(R u65 Z1700 65),(R Z5382 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5958,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4114,Z6800,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4330 u27 27),(R Z6939 u80 80),(R u65 Z29 65)⟩,⟨(R u28 Z975 28),(R (R Z5096 u27 27) u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1990 7),(R Z5491 u27 27),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3198 126),Z6206,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z297,Z4548,Z7220,Z297⟩,⟨(R u7 Z1145 7),Z5201,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2253 36),(R Z5613 u117 117),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3505,Z6424,Z3505,Z3505⟩⟩,⟨⟨Z493,Z4905,Z7490,Z493⟩,⟨(R u30 Z1449 30),(R Z5314 u27 27),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u57 Z2518 57),(R (R Z5775 u114 114) u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3806,(R Z6704 u52 52),Z3806,Z3806⟩⟩,⟨⟨(R u71 Z749 71),Z4984,Z7773,(R u71 Z749 71)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5403 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u63 Z2842 63),Z5994,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z4162,Z6825,Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4382 u93 93),(R Z6980 u52 52),(R u65 Z62 65)⟩,⟨Z1015,Z5117,Z1015,Z1015⟩,⟨(R u40 (R u36 Z2042 36) 40),(R (R Z5515 u93 93) u114 114),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨Z3325,Z6268,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z331 71),(R Z4595 u107 107),Z7275,(R u71 Z331 71)⟩,⟨Z1223,(R Z5220 u27 27),Z1223,Z1223⟩,⟨Z2334,(R Z5634 u117 117),Z2334,Z2334⟩,⟨Z3609,(R Z6488 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z4926,Z7551,(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R u63 Z1557 63),(R Z5333 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2642,(R Z5800 u107 107),Z2642,Z2642⟩,⟨Z3840,Z6740,Z3840,Z3840⟩⟩,⟨⟨(R u65 Z847 65),Z5019,(R Z7815 u52 52),(R u65 Z847 65)⟩,⟨(R u40 (R u36 Z1825 36) 40),(R (R (R Z5425 u27 27) u93 93) u114 114),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R Z2926 u128 128),Z6030,(R Z2926 u128 128),(R Z2926 u128 128)⟩,⟨(R Z4199 u93 93),Z6860,(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4411 u93 93),(R Z7034 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1071 u87 87) u93 93) u117 117),(R Z5151 u114 114),(R (R (R Z1071 u87 87) u93 93) u117 117),(R (R (R Z1071 u87 87) u93 93) u117 117)⟩,⟨(R Z2131 u107 107),(R (R (R Z5553 u93 93) u107 107) u114 114),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3380,(R Z6324 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4633 u117 117),(R Z7341 u52 52),(R (R Z386 u80 80) u104 104)⟩,⟨(R u121 Z1277 121),Z5242,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2394 126),(R Z5718 u107 107),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3696,Z6580,Z3696,Z3696⟩⟩,⟨⟨(R Z650 u93 93),Z4945,(R Z7621 u52 52),(R Z650 u93 93)⟩,⟨(R u30 (R u28 Z1617 28) 30),Z5363,(R u30 (R u28 Z1617 28) 30),(R u30 (R u28 Z1617 28) 30)⟩,⟨Z2665,(R Z5840 u114 114),Z2665,Z2665⟩,⟨Z3885,Z6775,Z3885,Z3885⟩⟩,⟨⟨Z891,Z5057,(R Z7852 u52 52),Z891⟩,⟨Z1898,(R (R Z5455 u27 27) u107 107),Z1898,Z1898⟩,⟨(R u121 Z2957 121),Z6076,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4254 u27 27),Z6884,(R Z4254 u27 27),(R Z4254 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4302,Z6919,(R u1 Z17 1)⟩,⟨Z947,(R Z5082 u114 114),Z947,Z947⟩,⟨Z1969,(R (R (R Z5477 u27 27) u107 107) u117 117),Z1969,Z1969⟩,⟨(R u121 Z3059 121),Z6154,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z269,Z4457,Z7175,Z269⟩,⟨Z1121,(R Z5181 u114 114),Z1121,Z1121⟩,⟨Z2207,(R (R Z5582 u93 93) u117 117),Z2207,Z2207⟩,⟨Z3470,Z6392,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z467 76),(R Z4694 u117 117),(R Z7457 u80 80),(R u76 Z467 76)⟩,⟨(R Z1391 u92 92),(R Z5286 u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u40 Z2463 40),(R Z5754 u107 107),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3775,(R Z6648 u52 52),Z3775,Z3775⟩⟩,⟨⟨(R u7 Z713 7),(R Z4969 u93 93),Z7705,(R u7 Z713 7)⟩,⟨Z1712,(R (R Z5386 u107 107) u117 117),Z1712,Z1712⟩,⟨(R (R Z2821 u114 114) u117 117),Z5966,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,⟨Z4123,Z6805,Z4123,Z4123⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4345 u27 27) u114 114),Z6947,(R u65 Z33 65)⟩,⟨Z982,(R Z5100 u27 27),Z982,Z982⟩,⟨(R u7 Z1996 7),(R (R Z5497 u27 27) u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6226 u52 52),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),Z4562,Z7231,(R u7 Z308 7)⟩,⟨Z1182,Z5205,Z1182,Z1182⟩,⟨Z2280,(R Z5618 u107 107),Z2280,Z2280⟩,⟨Z3522,(R Z6444 u52 52),Z3522,Z3522⟩⟩,⟨⟨(R Z519 u27 27),Z4910,Z7498,(R Z519 u27 27)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5319 u27 27),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5783 u117 117),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3823,Z6713,Z3823,Z3823⟩⟩,⟨⟨(R Z779 u12 12),Z4988,(R Z7780 u52 52),(R Z779 u12 12)⟩,⟨(R u36 Z1773 36),(R Z5408 u117 117),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6002,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨(R Z4168 u114 114),Z6832,(R Z4168 u114 114),(R Z4168 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4389 u93 93),Z7003,(R u65 Z66 65)⟩,⟨(R Z1021 u92 92),(R Z5121 u114 114),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u40 (R u36 Z2049 36) 40),(R Z5519 u93 93),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨Z3335,Z6284,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z336 7),(R Z4603 u107 107),(R Z7292 u52 52),(R u7 Z336 7)⟩,⟨Z1227,(R Z5227 u93 93),Z1227,Z1227⟩,⟨Z2345,(R Z5640 u114 114),Z2345,Z2345⟩,⟨Z3645,Z6506,Z3645,Z3645⟩⟩,⟨⟨Z609,(R Z4931 u114 114),(R Z7566 u52 52),Z609⟩,⟨Z1585,(R Z5337 u93 93),Z1585,Z1585⟩,⟨Z2646,(R (R Z5812 u107 107) u117 117),Z2646,Z2646⟩,⟨Z3860,Z6750,Z3860,Z3860⟩⟩,⟨⟨(R u65 Z854 65),Z5031,Z7822,(R u65 Z854 65)⟩,⟨(R u36 Z1833 36),(R (R Z5429 u27 27) u93 93),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u57 Z2939 57),Z6040,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4214,Z6865,Z4214,Z4214⟩⟩⟩,⟨⟨⟨Z141,Z4430,Z7059,Z141⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5157 u107 107),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5559 u93 93),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3386,(R Z6340 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z398 1),(R Z4651 u114 114),Z7370,(R u1 Z398 1)⟩,⟨(R u30 (R u28 Z1300 28) 30),Z5258,(R u30 (R u28 Z1300 28) 30),(R u30 (R u28 Z1300 28) 30)⟩,⟨(R u63 Z2404 63),(R Z5723 u107 107),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3712,(R Z6596 u52 52),Z3712,Z3712⟩⟩,⟨⟨Z654,Z4949,(R Z7630 u52 52),Z654⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5367 u114 114),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2710,(R Z5847 u117 117),Z2710,Z2710⟩,⟨Z4056,(R Z6779 u80 80),Z4056,Z4056⟩⟩,⟨⟨Z902,Z5063,Z902,Z902⟩,⟨Z1919,(R Z5459 u27 27),Z1919,Z1919⟩,⟨(R u121 Z2961 121),(R Z6094 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4262,Z6888,Z4262,Z4262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4308,Z6926,(R u65 Z21 65)⟩,⟨(R Z966 u87 87),Z5086,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z1974 u104 104),(R (R Z5482 u27 27) u114 114),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3105,(R Z6174 u80 80),Z3105,Z3105⟩⟩,⟨⟨Z289,Z4464,(R Z7189 u80 80),Z289⟩,⟨(R Z1127 u94 94),(R Z5188 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2214,Z5600,Z2214,Z2214⟩,⟨Z3488,Z6400,Z3488,Z3488⟩⟩,⟨⟨(R u76 Z478 76),Z4702,(R Z7470 u80 80),(R u76 Z478 76)⟩,⟨(R u28 Z1407 28),(R Z5298 u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z5759 u107 107),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3782,Z6664,Z3782,Z3782⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4973 u93 93) u114 114),Z7719,(R u7 Z720 7)⟩,⟨(R u36 Z1727 36),(R Z5391 u114 114),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2828,Z5974,Z2828,Z2828⟩,⟨(R Z4131 u27 27),Z6811,(R Z4131 u27 27),(R Z4131 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4356 u27 27) u117 117),Z6963,(R u1 Z37 1)⟩,⟨Z999,(R Z5107 u93 93),Z999,Z999⟩,⟨(R u71 Z2019 71),(R (R Z5503 u27 27) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6236 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4571,Z7257,(R u71 Z318 71)⟩,⟨Z1203,(R Z5212 u27 27),Z1203,Z1203⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5622 u107 107),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3548,Z6460,Z3548,Z3548⟩⟩,⟨⟨(R u76 Z574 76),Z4914,(R Z7520 u52 52),(R u76 Z574 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5323 u27 27) u117 117),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5791 u107 107),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3827,Z6717,Z3827,Z3827⟩⟩,⟨⟨(R Z784 u12 12),Z5007,Z7795,(R Z784 u12 12)⟩,⟨(R Z1814 u100 100),(R Z5413 u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6014,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z4178,Z6849,Z4178,Z4178⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4394 u93 93),(R Z7014 u52 52),(R u65 Z70 65)⟩,⟨Z1027,Z5138,Z1027,Z1027⟩,⟨(R u57 Z2089 57),(R (R Z5538 u93 93) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,(R Z6296 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z340 7),(R Z4610 u107 107),(R Z7299 u80 80),(R u7 Z340 7)⟩,⟨(R Z1232 u87 87),(R (R Z5231 u93 93) u117 117),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u126 Z2380 126),Z5645,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3663,Z6524,Z3663,Z3663⟩⟩,⟨⟨Z621,Z4935,Z7597,Z621⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5343 u107 107),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2656,Z5820,Z2656,Z2656⟩,⟨Z3866,Z6761,Z3866,Z3866⟩⟩,⟨⟨Z873,(R (R Z5043 u114 114) u117 117),(R Z7830 u52 52),Z873⟩,⟨Z1876,(R Z5435 u27 27),Z1876,Z1876⟩,⟨(R u121 Z2949 121),Z6048,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4231 u114 114),Z6870,(R Z4231 u114 114),(R Z4231 u114 114)⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4439,(R Z7076 u80 80),(R u76 Z184 76)⟩,⟨Z1079,(R Z5162 u107 107),Z1079,Z1079⟩,⟨Z2177,(R Z5563 u93 93),Z2177,Z2177⟩,⟨Z3413,Z6350,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z422 65),Z4662,Z7385,(R u65 Z422 65)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5264 u117 117),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2423,Z5729,Z2423,Z2423⟩,⟨Z3719,Z6606,Z3719,Z3719⟩⟩,⟨⟨(R u30 Z664 30),(R Z4955 u27 27),Z7656,(R u30 Z664 30)⟩,⟨Z1659,Z5371,Z1659,Z1659⟩,⟨(R (R Z2716 u100 100) u114 114),(R Z5855 u114 114),(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z4071,(R Z6789 u80 80),Z4071,Z4071⟩⟩,⟨⟨(R Z912 u114 114),(R Z5067 u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z1923 u117 117),(R (R Z5464 u27 27) u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6108,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4274,Z6893,Z4274,Z4274⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38996 ok38996)
