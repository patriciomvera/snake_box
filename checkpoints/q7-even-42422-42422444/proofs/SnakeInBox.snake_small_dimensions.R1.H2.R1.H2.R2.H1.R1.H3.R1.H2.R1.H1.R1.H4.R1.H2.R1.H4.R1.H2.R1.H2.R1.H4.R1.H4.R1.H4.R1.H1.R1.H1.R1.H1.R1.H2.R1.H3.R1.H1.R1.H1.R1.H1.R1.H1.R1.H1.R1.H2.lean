import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s37845 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 909817290588504100) (lf 57349)) (node (lf 6778429477) (lf 105565599039546) (lf 6778429477) (lf 6778429477)) (node (lf 110514207752328) (lf 1035953265466703926) (lf 110514207752328) (lf 110514207752328)) (node (lf 7315497005) (lf 137999044706330) (lf 7315497005) (lf 7315497005))) (node (node (lf 614411) (lf 94561490010123) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 16644030584) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728659) (lf 1008911878103760960) (lf 1728659) (lf 1728659)) (node (lf 2040055) (lf 1130500274902138922) (lf 2040055) (lf 2040055))) (node (node (lf 46732801122309) (lf 116556688949259) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437512780695877238806) (lf 8634103141776224976940) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956382669815962) (lf 8486511196778003169364) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260685) (lf 134705073340504) (lf 3260685) (lf 3260685))) (node (node (lf 119859250946194) (lf 954873082366558232) (lf 119859250946194) (lf 119859250946194)) (node (lf 141300197630113) (lf 119855223881780) (lf 141300197630113) (lf 141300197630113)) (node (lf 59930162520133) (lf 1103463281961631756) (lf 59930162520133) (lf 59930162520133)) (node (lf 3440961) (lf 855785093665898508) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204359) (lf 3219847) (lf 8781505954281794551846) (lf 1204359)) (node (lf 95668720124038) (lf 126456722931776) (lf 95668720124038) (lf 95668720124038)) (node (lf 128656552321218) (lf 9150449853951027707962) (lf 128656552321218) (lf 128656552321218)) (node (lf 2097390) (lf 1130512368859136032) (lf 2097390) (lf 2097390))) (node (node (lf 385035) (lf 119852807651339) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 981879282806997036) (lf 3154468903) (lf 3154468903)) (node (lf 121510330671253) (lf 1035944475950366804) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056427) (lf 1130525564072607792) (lf 2056427) (lf 2056427))) (node (node (lf 10256632915856606773254) (lf 13423018008) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103916399648923) (lf 128649974431796) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690034767) (lf 9150593986731289870426) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227927) (lf 7453178234893030866952) (lf 3227927) (lf 3227927))) (node (node (lf 14966595743) (lf 8412724187497681911832) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 109963645501494) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 1103492968776024076) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 828753600833699860) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630683653) (lf 837753102634795032) (lf 1071961177267748926) (lf 4630683653)) (node (lf 58827831877675) (lf 125358016593996) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793849485) (lf 8486484160886587736122) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023669) (lf 1103486373316771876) (lf 2023669) (lf 2023669))) (node (node (lf 5435957261) (lf 136348502523958) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 918844286689706028) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135254024700054) (lf 128656283254890) (lf 135254024700054) (lf 135254024700054)) (node (lf 1153058959936684220) (lf 138004682702958) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 48930482233353) (lf 8264916047727113371672) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356244535) (lf 954868679756480564) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690051161) (lf 1117015861346893920) (lf 53332690051161) (lf 53332690051161)) (node (lf 3260711) (lf 101164197216264) (lf 3260711) (lf 3260711))) (node (node (lf 10625756967207516176400) (lf 119858310889516) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 117111747289283) (lf 1053947873035026486) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720617126) (lf 134700107169812) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3227993) (lf 101165136740374) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1122439) (lf 13690830859) (lf 999906875724660804) (lf 1122439)) (node (lf 1053944579064422562) (lf 136354072559706) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7449862223) (lf 109964048711744) (lf 7449862223) (lf 7449862223)) (node (lf 2007157) (lf 1130496976098770982) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 123158725189728) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 8265096202707324796972) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825608357357961290) (lf 8486529206778466173004) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293443) (lf 1130514570432561222) (lf 3293443) (lf 3293443))) (node (node (lf 828750302635262088) (lf 954846689523843096) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105565935485086) (lf 1008918473160097844) (lf 105565935485086) (lf 105565935485086)) (node (lf 140752589652128) (lf 1103472077786349576) (lf 140752589652128) (lf 140752589652128)) (node (lf 3473717) (lf 7453151215494289850380) (lf 3473717) (lf 3473717))) (node (node (lf 2886000675) (lf 15435874356) (lf 2886000675) (lf 2886000675)) (node (lf 8412670170696942895236) (lf 1053954470104891446) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 109412288176133265261412394) (lf 137998776270870) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3514795) (lf 882793493800976416) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155655) (lf 3359091) (lf 828759099599880230) (lf 155655)) (node (lf 125905692565637) (lf 119859250413626) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829040083011) (lf 1117019159478976566) (lf 58829040083011) (lf 58829040083011)) (node (lf 61030076833871) (lf 1103472079396962336) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81000834017446539126980612) (lf 954857684640038923) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 918828887084269612) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972369477) (lf 1035933475868033088) (lf 48933972369477) (lf 48933972369477)) (node (lf 1693419988264583272) (lf 1130512369530224682) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 117108257235091) (lf 1053965467167572064) (lf 117108257235091) (lf 117108257235091)) (node (lf 16644513944) (lf 1035922480751755308) (lf 16644513944) (lf 16644513944)) (node (lf 6241869901) (lf 8486529211176512684116) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 138003608305758) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 1117002668952191000) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595480224) (lf 1117015860944044084) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57731139018789) (lf 1130488178260787212) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195205) (lf 101164465717260) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 3441021) (lf 101166478983210) (lf 1597587)) (node (lf 1035923583015338118) (lf 13691846732) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 1026930678686318650) (lf 1679437) (lf 1679437)) (node (lf 2097328) (lf 134700912541728) (lf 2097328) (lf 2097328))) (node (node (lf 81605370723245044590002182) (lf 126452897726516) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 94566456148012) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 119860190232666) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958573) (lf 134702926594110) (lf 958573) (lf 958573))) (node (node (lf 10671546515) (lf 123155503644696) (lf 10671546515) (lf 10671546515)) (node (lf 105015911211163) (lf 109963645501492) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701855) (lf 1026940570264436826) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162395) (lf 6493992579054663139336) (lf 3162395) (lf 3162395))) (node (node (lf 12819095703) (lf 8486529178191163850776) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 1008908577555300406) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 1103503963892465676) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211601) (lf 101165002588180) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074084997) (lf 83571944439832) (lf 1071965575314260038) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 13691240524) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120960038027404) (lf 1008908579568877626) (lf 120960038027404) (lf 120960038027404)) (node (lf 2007219) (lf 1130512369127571492) (lf 2007219) (lf 2007219))) (node (node (lf 3288604689) (lf 981886982408585274) (lf 3288604689) (lf 3288604689)) (node (lf 4362477615) (lf 1035937877001551916) (lf 4362477615) (lf 4362477615)) (node (lf 53332287332377) (lf 8412670172889455689804) (lf 53332287332377) (lf 53332287332377)) (node (lf 14093884496544902529086) (lf 134702925742142) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88520954929289) (lf 837753097467363352) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638576148527) (lf 1035933474257109044) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332689952801) (lf 9150639028225121796196) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 74773770731528) (lf 3244331) (lf 3244331))) (node (node (lf 106113677861009) (lf 128654404042796) (lf 106113677861009) (lf 106113677861009)) (node (lf 125907840344261) (lf 116561655005238) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121032807) (lf 1130491477466808342) (lf 8121032807) (lf 8121032807)) (node (lf 3391835) (lf 828753601236353050) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 14630469643) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 128657893703776) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513262256791076880) (lf 8043735284817523802176) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 958517) (lf 138001058676774) (lf 958517) (lf 958517))) (node (node (lf 10134659219) (lf 128656283328618) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 9150539918246993887276) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350219) (lf 8634112166567665778764) (lf 122610379350219) (lf 122610379350219)) (node (lf 3449251) (lf 1130534361642156102) (lf 3449251) (lf 3449251))) (node (node (lf 10404224882845061103626) (lf 7084387477402337886232) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 175926223028272) (lf 112158642372660) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181492323) (lf 1130500272620437512) (lf 7181492323) (lf 7181492323)) (node (lf 3408183) (lf 666609717644263436) (lf 3408183) (lf 3408183))) (node (node (lf 15235063971) (lf 12482723894) (lf 15235063971) (lf 15235063971)) (node (lf 1468216364241534982) (lf 1008922871206674486) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 131407411962027) (lf 1130534358420930582) (lf 131407411962027) (lf 131407411962027)) (node (lf 3457381) (lf 828753601907441700) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 882806693175001126) (lf 286739)) (node (lf 125355399856260) (lf 136351925076026) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 900825491073138746) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291503) (lf 1130496975696117792) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112709673787525) (lf 9060139060) (lf 112709673787525) (lf 112709673787525)) (node (lf 846773498580123788) (lf 1026915279751774252) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 51133264076821) (lf 981896882375311436) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153058410315284664) (lf 1130525563669954602) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 116558434312338) (lf 125352782102539) (lf 116558434312338) (lf 116558434312338)) (node (lf 34638576115739) (lf 102258474139700) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305051) (lf 8634112170965712289876) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 6051162634893771505672) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 8412634115505134338072) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 1117018059967332404) (lf 4765294659) (lf 4765294659)) (node (lf 107598678058756990325784612) (lf 1103473177566429196) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162439) (lf 828750302298767380) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 3359103) (lf 101166881767472) (lf 872488965)) (node (lf 3288653833) (lf 15302459492) (lf 3288653833) (lf 3288653833)) (node (lf 44535388872717) (lf 8265060181606887161914) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 1130534359092019232) (lf 974899) (lf 974899))) (node (node (lf 1302663) (lf 13422878774) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 8633913990591875072044) (lf 12819243183) (lf 12819243183)) (node (lf 14161600663) (lf 1117015866312949856) (lf 14161600663) (lf 14161600663)) (node (lf 2056413) (lf 138002266783818) (lf 2056413) (lf 2056413))) (node (node (lf 13745439023113) (lf 136349643374616) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150619963546) (lf 1008908577555300404) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12913288357932668928030) (lf 8486529217773582450784) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3293467) (lf 6494001586253917896712) (lf 3293467) (lf 3293467))) (node (node (lf 1318945) (lf 1116976278928293912) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 102263037575222) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 1103469879568367636) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342673) (lf 909808493958610964) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221601413) (lf 442375) (lf 130854232637520) (lf 13221601413)) (node (lf 129204227498147) (lf 126458065109076) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 1035930177333149754) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 137999715794980) (lf 2023603) (lf 2023603))) (node (node (lf 10805715085) (lf 1053944576446644282) (lf 10805715085) (lf 10805715085)) (node (lf 11879702701) (lf 8043699245025388494892) (lf 11879702701) (lf 11879702701)) (node (lf 1549304248486494232) (lf 954875279644983372) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 17249018049) (lf 1130525565012131902) (lf 17249018049) (lf 17249018049))) (node (node (lf 101715631349909) (lf 981868287690702872) (lf 101715631349909) (lf 101715631349909)) (node (lf 96114251527134608856825886) (lf 116561655005236) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12986944728738600517712) (lf 138001460928574) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375405) (lf 6051198665889813790732) (lf 3375405) (lf 3375405))) (node (node (lf 864779649745617040) (lf 12482723892) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 125907571875973) (lf 126457259802678) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030211084363) (lf 1130496975025029142) (lf 61030211084363) (lf 61030211084363)) (node (lf 3162463) (lf 738678305724858400) (lf 3162463) (lf 3162463)))) (node (node (node (lf 684626317392527492) (lf 15301640203) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068262641749675245580) (lf 128658162139236) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5704933443) (lf 8634031095177303195712) (lf 5704933443) (lf 5704933443)) (node (lf 2023543) (lf 134701315129382) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 1026932874287022156) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461703188) (lf 9150566939844758159404) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245066955) (lf 1117004866230616140) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 1130525565817438282) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897410068490) (lf 8264979098121896673304) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389105) (lf 1035944469373550644) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 1130512367248523272) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 828747003226963980) (lf 3391803) (lf 3391803))) (node (node (lf 12013887651) (lf 14227767350) (lf 12013887651) (lf 12013887651)) (node (lf 13490512067) (lf 116556688949302) (lf 13490512067) (lf 13490512067)) (node (lf 1126030764498763946) (lf 1130494776270176282) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3457383) (lf 828759099465662500) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 101166210547750) (lf 1106053)) (node (lf 3691307043) (lf 116561118134336) (lf 3691307043) (lf 3691307043)) (node (lf 129206375243971) (lf 8265006138411358617658) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040943791) (lf 138001058627616) (lf 16040943791) (lf 16040943791))) (node (node (lf 112159850864772) (lf 112159246352436) (lf 112159850864772) (lf 112159850864772)) (node (lf 3288719403) (lf 837764092583657516) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400632852) (lf 1053954476413370444) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1040507) (lf 1130512369932877872) (lf 1040507) (lf 1040507))) (node (node (lf 1237015) (lf 10200973336) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909018) (lf 119852807667764) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305037) (lf 1053958869493825620) (lf 15101305037) (lf 15101305037)) (node (lf 3277077) (lf 666607517547266056) (lf 3277077) (lf 3277077))) (node (node (lf 6375858207) (lf 8486457120597125791768) (lf 6375858207) (lf 6375858207)) (node (lf 5570617411) (lf 1117021358502264884) (lf 5570617411) (lf 5570617411)) (node (lf 134155788370116) (lf 134702523580428) (lf 134155788370116) (lf 134155788370116)) (node (lf 3293511) (lf 6125057704176870785044) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 3473791) (lf 104465953325118) (lf 1409392645)) (node (lf 7046832165) (lf 1638526) (lf 7046832165) (lf 7046832165)) (node (lf 100344827939109294114947140) (lf 918836587021303866) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811091) (lf 1130496975964553252) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 119852807667723) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 8412580083304722071596) (lf 16040452267) (lf 16040452267)) (node (lf 16577519767) (lf 1117018065336205412) (lf 16577519767) (lf 16577519767)) (node (lf 2105533) (lf 138003608961118) (lf 2105533) (lf 2105533))) (node (node (lf 48929945346057) (lf 6862963498122637312024) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685107373) (lf 1116994970222805044) (lf 12685107373) (lf 12685107373)) (node (lf 15101321375) (lf 8634112177562782056544) (lf 15101321375) (lf 15101321375)) (node (lf 3244321) (lf 828759097586614280) (lf 3244321) (lf 3244321))) (node (node (lf 10625612834976808763408) (lf 105564659515436) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 11953940565911115702276) (lf 981890277923356726) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1108016365720846534) (lf 134702523645972) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490133) (lf 828753600967917590) (lf 3490133) (lf 3490133)))) (node (node (node (lf 73735) (lf 12482723851) (lf 7453367415764194721854) (lf 73735)) (node (lf 837765199746654370) (lf 123159932829786) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6375989323) (lf 954873085050912832) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 134701181108260) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 1008911876090232839) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 8633995055385167888428) (lf 11879686289) (lf 11879686289)) (node (lf 51133398278219) (lf 8412724216084984234060) (lf 51133398278219) (lf 51133398278219)) (node (lf 3187075) (lf 134703328395332) (lf 3187075) (lf 3187075))) (node (node (lf 720660063086346376) (lf 1116976278525083672) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 864796144299262110) (lf 136352864600116) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123709958095008) (lf 1130485978969063432) (lf 123709958095008) (lf 123709958095008)) (node (lf 3309873) (lf 828743704692031500) (lf 3309873) (lf 3309873))) (node (node (lf 1008911880453030032) (lf 14227767348) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 125908377182341) (lf 954875276826345526) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076801067) (lf 1130507970141470742) (lf 61030076801067) (lf 61030076801067)) (node (lf 3318163) (lf 909828290536620064) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900803498022609030) (lf 16644104312) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318390292645) (lf 136354877866086) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 981890280339488832) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 1130525563401519142) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 1026937272333533268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 8634085127377715462188) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675210) (lf 8634058127770183745620) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326217) (lf 138003608223824) (lf 3326217) (lf 3326217))) (node (node (lf 120409073868947) (lf 7527136356769936703512) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115557171377) (lf 1008926169741606964) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772442819) (lf 137997836812296) (lf 15772442819) (lf 15772442819)) (node (lf 3277119) (lf 738667310608580620) (lf 3277119) (lf 3277119))) (node (node (lf 3557072931) (lf 15435874358) (lf 3557072931) (lf 3557072931)) (node (lf 110514274869385) (lf 1026943867054456886) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742797) (lf 1130507970409906202) (lf 7315742797) (lf 7315742797)) (node (lf 3457387) (lf 101166076330020) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 90117) (lf 3309935) (lf 90165859713060) (lf 90117)) (node (lf 55528894341157) (lf 13423296570) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490503816) (lf 1053967664244621366) (lf 13490503816) (lf 13490503816)) (node (lf 13429720636300764741676) (lf 1130525562596212762) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1155085) (lf 94561624227851) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 94561624293420) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569923) (lf 8486529200181396406336) (lf 14698569923) (lf 14698569923)) (node (lf 2023655) (lf 138001058709546) (lf 2023655) (lf 2023655))) (node (node (lf 10182981044251920580612) (lf 1026940568519524363) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12886417560) (lf 9150611975841031946284) (lf 12886417560) (lf 12886417560)) (node (lf 1810525) (lf 8634085149367948017748) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 16442523736) (lf 3293453) (lf 3293453))) (node (node (lf 981886983952621714) (lf 1008916277895102488) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 7121298999747529801888) (lf 1026943867054456884) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 59930162520101) (lf 1130484879725854732) (lf 59930162520101) (lf 59930162520101)) (node (lf 3522881) (lf 882806691430170636) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335431) (lf 3375485) (lf 91266445148198) (lf 1335431)) (node (lf 1035923583015338118) (lf 128655746220096) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128657491853515) (lf 954873084648259642) (lf 128657491853515) (lf 128657491853515)) (node (lf 17181819056) (lf 1130514567882424352) (lf 17181819056) (lf 17181819056))) (node (node (lf 385055) (lf 123154362794036) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 1026915279751790636) (lf 4228243499) (lf 4228243499)) (node (lf 1098999269653364932) (lf 1053958874459881556) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056411) (lf 134701986414640) (lf 2056411) (lf 2056411))) (node (node (lf 87421443301523) (lf 112160387203096) (lf 87421443301523) (lf 87421443301523)) (node (lf 103916399583387) (lf 136347495350324) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701915) (lf 1008926171754922074) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277079) (lf 828750301493461000) (lf 3277079) (lf 3277079))) (node (node (lf 10671579287) (lf 8486511163792654336024) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 918836583665713206) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616163) (lf 1130514566540247052) (lf 61029942616163) (lf 61029942616163)) (node (lf 3457357) (lf 828759098391920660) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630814725) (lf 864774695634010119) (lf 909834889216999492) (lf 4630814725)) (node (lf 58827831894059) (lf 126457528238156) (lf 58827831894059) (lf 58827831894059)) (node (lf 121509793800333) (lf 8634058113476532584506) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056437) (lf 1130507971080994852) (lf 2056437) (lf 2056437))) (node (node (lf 2214731785) (lf 8456159243) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 954873083708735532) (lf 1450033) (lf 1450033)) (node (lf 135254830006422) (lf 136352864649336) (lf 135254830006422) (lf 135254830006422)) (node (lf 69826975227999) (lf 1130511271360757822) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 88520954929301) (lf 8412490000317058220056) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823350956091) (lf 981890277923356724) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690051105) (lf 8634112179761805312100) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309863) (lf 101164197281800) (lf 3309863) (lf 3309863))) (node (node (lf 106113677910169) (lf 123156845821996) (lf 106113677910169) (lf 106113677910169)) (node (lf 125907840311491) (lf 1116998268757737526) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 1103503964429336596) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277145) (lf 101165136805910) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1237127) (lf 14228185172) (lf 999906875724726340) (lf 1237127)) (node (lf 1417261) (lf 14630764634) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502292496) (lf 8486421113790339317824) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 991349) (lf 1130500274633703462) (lf 991349) (lf 991349))) (node (node (lf 5570207763) (lf 123158724870155) (lf 5570207763) (lf 5570207763)) (node (lf 3959857203) (lf 8412670155297269645356) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357961242) (lf 8634103159368411021388) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3318163) (lf 138001997496390) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 1008889885857595416) (lf 1269787) (lf 1269787)) (node (lf 105015844126878) (lf 1026932871938015284) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859683) (lf 1130493675550572552) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 666609716033650700) (lf 3506485) (lf 3506485))) (node (node (lf 11208532131) (lf 15704342580) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 1117004865827602486) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 109412288167125515646877738) (lf 1130525562327777302) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375461) (lf 8191237162221244547104) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 155659) (lf 3391859) (lf 792724799788285990) (lf 155659)) (node (lf 94569074278532) (lf 123157785346106) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979623499) (lf 126452293746742) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324303) (lf 1130493677161185312) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9887797121270329483274) (lf 981879282806915083) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 103915460010125) (lf 954857684640104492) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972369429) (lf 9150639008433912496192) (lf 48933972369429) (lf 48933972369429)) (node (lf 1693419988264583256) (lf 1130514568553513002) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 117108257235077) (lf 1035953267681312868) (lf 117108257235077) (lf 117108257235077)) (node (lf 136352328261784) (lf 9150638997438796218412) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510321749) (lf 8634103163766457532500) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 1130534363252768862) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 109961364357144) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933327044768) (lf 123153758814260) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 59930162274341) (lf 1103469879031496716) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227973) (lf 909804097522712588) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597603) (lf 3473789) (lf 999900283755282474) (lf 1597603)) (node (lf 3288653861) (lf 14228717652) (lf 3288653861) (lf 3288653861)) (node (lf 44535388921925) (lf 1035937877941076026) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007735) (lf 1103503965234642976) (lf 1007735) (lf 1007735))) (node (node (lf 1187975) (lf 136348502523956) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 7084387488397454164012) (lf 7449600047) (lf 7449600047)) (node (lf 1098999269653250196) (lf 1026943873765376096) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 893021) (lf 138001461477438) (lf 893021) (lf 893021))) (node (node (lf 711652314142883974) (lf 125354526933016) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 102816351084699) (lf 918836583665713204) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451407) (lf 9150639022727563657306) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195163) (lf 828752500516749320) (lf 3195163) (lf 3195163))) (node (node (lf 14966579351) (lf 9150620972045170425880) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 1035930175722176566) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 1130525561656688652) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 999900282278887444) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221568645) (lf 11543085067) (lf 111063023091786) (lf 13221568645)) (node (lf 102816082665643) (lf 119860995244116) (lf 102816082665643) (lf 102816082665643)) (node (lf 990904631520952460) (lf 8486529196882861523002) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056439) (lf 1103492970386636836) (lf 2056439) (lf 2056439))) (node (node (lf 5436088337) (lf 981886979388424203) (lf 5436088337) (lf 5436088337)) (node (lf 4362477613) (lf 1053952275511066668) (lf 4362477613) (lf 4362477613)) (node (lf 66526426865689) (lf 8486457149184428113996) (lf 66526426865689) (lf 66526426865689)) (node (lf 14093884496544902398014) (lf 138001460625470) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101715631349911) (lf 109961363750936) (lf 101715631349911) (lf 101715631349911)) (node (lf 69823216705591) (lf 1116998268757737524) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332555800657) (lf 1053967665586847844) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260715) (lf 5534689831825006821388) (lf 3260715) (lf 3260715))) (node (node (lf 123705863905425) (lf 136350985551916) (lf 123705863905425) (lf 123705863905425)) (node (lf 112713432342661) (lf 119860189937718) (lf 112713432342661) (lf 112713432342661)) (node (lf 8121032805) (lf 1103472078725873686) (lf 8121032805) (lf 8121032805)) (node (lf 3440987) (lf 7453250302382673575962) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9739988966106397196292) (lf 15033171975) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 136354475212896) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513262256791060496) (lf 8265096213702441074752) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 2040053) (lf 1130507971215212582) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 136352864723064) (lf 10403094675) (lf 10403094675)) (node (lf 102266595197074) (lf 954857687458938924) (lf 102266595197074) (lf 102266595197074)) (node (lf 122610379350171) (lf 1035940072937799756) (lf 122610379350171) (lf 122610379350171)) (node (lf 3514795) (lf 134703731048522) (lf 3514795) (lf 3514795))) (node (node (lf 10404368998033136959498) (lf 900822190256504856) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 175926223028256) (lf 981901273039798324) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504023779) (lf 134702523547656) (lf 15504023779) (lf 15504023779)) (node (lf 3424567) (lf 8781316788803793485836) (lf 3424567) (lf 3424567))) (node (node (lf 11476983971) (lf 12885426230) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106338197510) (lf 1026937269984591926) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407411765419) (lf 1130491477735243802) (lf 131407411765419) (lf 131407411765419)) (node (lf 3506533) (lf 747687704002871332) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548883) (lf 3408249) (lf 891813892429758502) (lf 548883)) (node (lf 1026915284114751620) (lf 12483280954) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 7527136375461634375738) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503516619794991923246) (lf 1130500274231050272) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112711552868493) (lf 3624304651) (lf 112711552868493) (lf 112711552868493)) (node (lf 846771849111306380) (lf 1053936877918650412) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972254741) (lf 1008918480139583564) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437688) (lf 138000118644778) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 954846693886673028) (lf 126452897923174) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576050203) (lf 105557411676212) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853205) (lf 9150621005030519259220) (lf 14832853205) (lf 14832853205)) (node (lf 3178773) (lf 828739306377019400) (lf 3178773) (lf 3178773))) (node (node (lf 6375596059) (lf 9150503878454858579992) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 125352782102580) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076771388835266596) (lf 1130494775330652172) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211591) (lf 720657309608706068) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 96764003287088) (lf 1409359877)) (node (lf 7046832167) (lf 15436677222) (lf 7046832167) (lf 7046832167)) (node (lf 59928820162573) (lf 8412634134196832010298) (lf 59928820162573) (lf 59928820162573)) (node (lf 1007715) (lf 1103473179177041956) (lf 1007715) (lf 1007715))) (node (node (lf 1433735) (lf 112159246352438) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 9150422824656682041388) (lf 16040468655) (lf 16040468655)) (node (lf 16577716423) (lf 123158725116000) (lf 16577716423) (lf 16577716423)) (node (lf 2056381) (lf 16443179088) (lf 2056381) (lf 2056381))) (node (node (lf 48929945346069) (lf 10201579544) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224218816401005428890) (lf 1026922976333217844) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12913288357382577569822) (lf 8634103170363527299168) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326235) (lf 828753600028393480) (lf 3326235) (lf 3326235))) (node (node (lf 53330676293663) (lf 11543150636) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042086981) (lf 109964048203830) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 1103472078591655956) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277139) (lf 999880487445594132) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11074183301) (lf 1105974) (lf 12348883032) (lf 11074183301)) (node (lf 129205167038635) (lf 128657088397396) (lf 129205167038635) (lf 129205167038635)) (node (lf 6376005711) (lf 9150639005135377612858) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 134701180977188) (lf 2056419) (lf 2056419))) (node (node (lf 11879456909) (lf 1116994970222804999) (lf 11879456909) (lf 11879456909)) (node (lf 12953460911) (lf 8265060173910305767468) (lf 12953460911) (lf 12953460911)) (node (lf 1549304248956297240) (lf 8265123241897275113548) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 2105569) (lf 134702925938750) (lf 2105569) (lf 2105569))) (node (node (lf 101715094446217) (lf 1008889885857579032) (lf 101715094446217) (lf 101715094446217)) (node (lf 96114251522628260181950494) (lf 119860189937716) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12986944728738600517664) (lf 138002266234954) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391789) (lf 6124985642184786214924) (lf 3391789) (lf 3391789))) (node (node (lf 1008894837821472912) (lf 12885426228) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377247941) (lf 128656283090998) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030211084331) (lf 1130500273559961622) (lf 61030211084331) (lf 61030211084331)) (node (lf 3211615) (lf 738678306798600224) (lf 3211615) (lf 3211615)))) (node (node (node (lf 7379382255801213173892) (lf 15435874315) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068532859376786292772) (lf 136354743648356) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12470404363979179180050) (lf 9150539929242110165056) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 8523817079) (lf 137999850012710) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 1026932871938015243) (lf 12013723795) (lf 12013723795)) (node (lf 11363716796102272647188) (lf 981879285223211052) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245066907) (lf 8265123246295321624660) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 138002266128458) (lf 3211529) (lf 3211529))) (node (node (lf 102815008776339) (lf 8633913979596758794264) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691389089) (lf 1053958868151468084) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772475619) (lf 1130514566271811592) (lf 15772475619) (lf 15772475619)) (node (lf 3440955) (lf 7305604284502109274124) (lf 3440955) (lf 3440955))) (node (node (lf 15235113123) (lf 14630469686) (lf 15235113123) (lf 15235113123)) (node (lf 15503794375) (lf 1008926169741606966) (lf 15503794375) (lf 15503794375)) (node (lf 1126030764498567338) (lf 1130496975293464602) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3359083) (lf 792723700276658212) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 999900283486847014) (lf 1204357)) (node (lf 3691372583) (lf 119859653066816) (lf 3691372583) (lf 3691372583)) (node (lf 129207314784459) (lf 8412580091001303466042) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911023) (lf 1103486373048336416) (lf 16040911023) (lf 16040911023))) (node (node (lf 918828891648401540) (lf 112155286732811) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288719399) (lf 864785690750533676) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726246480931749908) (lf 112163608838220) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007723) (lf 1130514568956166192) (lf 1007723) (lf 1007723))) (node (node (lf 84022336846697872777953286) (lf 10200989720) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751532957843482) (lf 123151745204276) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832804045) (lf 1117009264277127252) (lf 14832804045) (lf 14832804045)) (node (lf 3326229) (lf 828744803935240200) (lf 3326229) (lf 3326229))) (node (node (lf 10805829787) (lf 8634031073187070640152) (lf 10805829787) (lf 10805829787)) (node (lf 6644392003) (lf 128651317035060) (lf 6644392003) (lf 6644392003)) (node (lf 134155788370084) (lf 1130507969470382092) (lf 134155788370084) (lf 134155788370084)) (node (lf 3342663) (lf 828752501322055700) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 3506559) (lf 104465953390654) (lf 2483134469)) (node (lf 7046733833) (lf 116561923440716) (lf 7046733833) (lf 7046733833)) (node (lf 100344827939107644646129676) (lf 8265096210403906191418) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811059) (lf 1130500274499485732) (lf 811059) (lf 811059))) (node (node (lf 1140957193) (lf 125353386082358) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 8633941012189639344172) (lf 12819226791) (lf 12819226791)) (node (lf 135254830104774) (lf 125357748371556) (lf 135254830104774) (lf 135254830104774)) (node (lf 2007261) (lf 16443179112) (lf 2007261) (lf 2007261))) (node (node (lf 18143619751945) (lf 900814493674995736) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559213) (lf 102263037575220) (lf 12953559213) (lf 12953559213)) (node (lf 14967070879) (lf 9150621011627589025888) (lf 14967070879) (lf 14967070879)) (node (lf 3277089) (lf 792708307113869320) (lf 3277089) (lf 3277089))) (node (node (lf 10625756950164884619280) (lf 13423181868) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 112713432342723) (lf 1008911876090232886) (lf 112713432342723) (lf 112713432342723)) (node (lf 1108016365720846502) (lf 138001058529300) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539285) (lf 828755799991205910) (lf 3539285) (lf 3539285)))) (node (node (node (lf 188423) (lf 12886007872) (lf 891817185730150462) (lf 188423)) (node (lf 1053937981860438178) (lf 125358956118106) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 7449731147) (lf 1008916280579457088) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 137999715991588) (lf 1859763) (lf 1859763))) (node (node (lf 792721505079361672) (lf 112163608911948) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12953460881) (lf 9150503889449974857772) (lf 12953460881) (lf 12953460881)) (node (lf 51133398278171) (lf 8634085144969901506636) (lf 51133398278171) (lf 51133398278171)) (node (lf 3195139) (lf 138001863278660) (lf 3195139) (lf 3195139))) (node (node (lf 828750302635278484) (lf 83571339853848) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 105565935583406) (lf 13422805044) (lf 105565935583406) (lf 105565935583406)) (node (lf 1153045214564941984) (lf 1130488177992351752) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375413) (lf 7010429357724455305228) (lf 3375413) (lf 3375413))) (node (node (lf 1335331) (lf 14630469684) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167502018) (lf 1008918473160097846) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030076604459) (lf 1130512368188047382) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342687) (lf 101165807894560) (lf 3342687) (lf 3342687)))) (node (node (node (lf 106507) (lf 16643981323) (lf 106507) (lf 106507)) (node (lf 103915728511147) (lf 15436071014) (lf 103915728511147) (lf 103915728511147)) (node (lf 14295916691) (lf 8412724209487914467392) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 134701315325990) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220629) (lf 1026937269984591883) (lf 1220629) (lf 1220629)) (node (lf 65425170161703) (lf 9150593961442522431532) (lf 65425170161703) (lf 65425170161703)) (node (lf 9224371956933029675162) (lf 9150566961834990714964) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178765) (lf 16442523728) (lf 3178765) (lf 3178765))) (node (node (lf 102265185853586) (lf 8265006119719660945432) (lf 102265185853586) (lf 102265185853586)) (node (lf 106115557105825) (lf 1035947767908483124) (lf 106115557105825) (lf 106115557105825)) (node (lf 15772442787) (lf 1130525561388253192) (lf 15772442787) (lf 15772442787)) (node (lf 3350935) (lf 738667311682322444) (lf 3350935) (lf 3350935))) (node (node (lf 55528894275619) (lf 15704342582) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490503876) (lf 1035951066443415606) (lf 13490503876) (lf 13490503876)) (node (lf 7315742765) (lf 1130511268944838682) (lf 7315742765) (lf 7315742765)) (node (lf 3539307) (lf 999900283352629284) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 90166933520420) (lf 155653)) (node (lf 55528894275589) (lf 112162668904506) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490487432) (lf 1117018059967332406) (lf 13490487432) (lf 13490487432)) (node (lf 1957999) (lf 137999044902938) (lf 1957999) (lf 1957999))) (node (node (lf 9887652990688889487364) (lf 837764092583575559) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915728511141) (lf 864785690750517292) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569875) (lf 8634103152771341254720) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 1130507971483648042) (lf 2039929) (lf 2039929))) (node (node (lf 10182981059645284720658) (lf 119855828156506) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 16644571321) (lf 1026915281496997932) (lf 16644571321) (lf 16644571321)) (node (lf 6510321755) (lf 9150593983432754987092) (lf 6510321755) (lf 6510321755)) (node (lf 3326221) (lf 138004682096728) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 1035937875659374616) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545776) (lf 1035951066443415604) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 59930430971973) (lf 1130485979237498892) (lf 59930430971973) (lf 59930430971973)) (node (lf 3547567) (lf 909828289194442764) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3391869) (lf 828759099868315690) (lf 1597575)) (node (lf 126455045701766) (lf 136352327729216) (lf 126455045701766) (lf 126455045701766)) (node (lf 1053962173263995074) (lf 981894682412531770) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1949872) (lf 134700912476192) (lf 1949872) (lf 1949872))) (node (node (lf 647199) (lf 125353386082356) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 1053936877918666796) (lf 7449468971) (lf 7449468971)) (node (lf 1098999269653364884) (lf 1117009269243183188) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056379) (lf 138000521297968) (lf 2056379) (lf 2056379))) (node (node (lf 10268893331) (lf 116558433779736) (lf 10268893331) (lf 10268893331)) (node (lf 105015911276715) (lf 8456159284) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034719) (lf 8634103167064992415834) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293463) (lf 720650713075810312) (lf 3293463) (lf 3293463))) (node (node (lf 12819095707) (lf 9150593950447406153752) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 954865381221548086) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 134699570298892) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490125) (lf 855785094202769428) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9463472261) (lf 954846692946640920) (lf 107764488208452) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 128656551526476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120960038027460) (lf 9150566947541339553850) (lf 120960038027460) (lf 120960038027460)) (node (lf 2007267) (lf 1103489671851704356) (lf 2007267) (lf 2007267))) (node (node (lf 3288473609) (lf 918836583665713163) (lf 3288473609) (lf 3288473609)) (node (lf 3288719405) (lf 1008916279237279788) (lf 3288719405) (lf 3288719405)) (node (lf 1108007568218308758) (lf 8043735291414593568844) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 69826438225983) (lf 1130512370872401982) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84122774184073) (lf 9150359763266782461976) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356211759) (lf 1008911876090232884) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690018385) (lf 9150621013826612281444) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162411) (lf 999900281473581064) (lf 3162411) (lf 3162411))) (node (node (lf 123705863954585) (lf 125355869110316) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377182403) (lf 105561572507702) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755045) (lf 1130488178931875862) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342681) (lf 6125057707475405668378) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1368199) (lf 14227767307) (lf 108858631192646) (lf 1368199)) (node (lf 26941055131685) (lf 125359358771296) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513254010252525584) (lf 8633995066380284166208) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 958565) (lf 134702523793446) (lf 958565) (lf 958565))) (node (node (lf 1812127763) (lf 125357748445284) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 8486457131592242069548) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357895706) (lf 9150611993433217990732) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3350935) (lf 1130525565549002822) (lf 3350935) (lf 3350935))) (node (node (lf 50031738740763) (lf 1116976278525100056) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581121) (lf 1053954470104891444) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 1130494775062216712) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 666609716570521612) (lf 3522869) (lf 3522869))) (node (node (lf 11476967587) (lf 16643981364) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 112158642372662) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 109412288176132714901618730) (lf 134700241584150) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3391845) (lf 999887084515360800) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286731) (lf 3424627) (lf 792724800862027814) (lf 286731)) (node (lf 125355869642914) (lf 125356808634426) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979639883) (lf 128651317035062) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324271) (lf 1103473178908606496) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9887797121270128132100) (lf 1026915282100977708) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 846773498580123812) (lf 981879282806980652) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 51132995625029) (lf 1053947874377547840) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693419988130267224) (lf 138000118448170) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 83572884127876) (lf 1117018060974129252) (lf 83572884127876) (lf 83572884127876)) (node (lf 136352328261784) (lf 1053936879261270060) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510321741) (lf 9150611997831264501844) (lf 6510321741) (lf 6510321741)) (node (lf 3260687) (lf 138004682096744) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 7822338305145354944536) (lf 6375612447) (lf 6375612447)) (node (lf 9445602263833815416992) (lf 1035953265466703924) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 107598678076773038304280644) (lf 1130491476795719692) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260741) (lf 828744804740546580) (lf 3260741) (lf 3260741)))) (node (node (node (lf 873787397950718084) (lf 3506557) (lf 909820590197129258) (lf 873787397950718084)) (node (lf 2617548809) (lf 14631370842) (lf 2617548809) (lf 2617548809)) (node (lf 44535388921869) (lf 109963646058554) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 134700912672800) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 8456142859) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 7527109346167288709164) (lf 11879702699) (lf 11879702699)) (node (lf 14967005383) (lf 1035951073020133472) (lf 14967005383) (lf 14967005383)) (node (lf 1711434936395595868) (lf 134703329247300) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1253401) (lf 126454038577176) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029098) (lf 954865381221548084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12913153249393756454942) (lf 1053962168028708954) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244315) (lf 738665111585325064) (lf 3244315) (lf 3244315))) (node (node (lf 14966841503) (lf 1035911485635477528) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 1053944574500094006) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798918) (lf 134699570495500) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260753) (lf 101165002719252) (lf 3260753) (lf 3260753)))) (node (node (node (lf 10000375941) (lf 1105972) (lf 111063023157322) (lf 10000375941)) (node (lf 129204361732267) (lf 123159530176596) (lf 129204361732267) (lf 129204361732267)) (node (lf 120960037978252) (lf 9150611983537613340730) (lf 120960037978252) (lf 120960037978252)) (node (lf 2023651) (lf 1130514568150859812) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 1026922976333217799) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 1117002670294368300) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769369) (lf 8634031101774372962380) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105593) (lf 138001460691006) (lf 2105593) (lf 2105593))) (node (node (lf 101715094462601) (lf 918817891967991832) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823216705583) (lf 105561572507700) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332555800609) (lf 1117018060370149476) (lf 53332555800609) (lf 53332555800609)) (node (lf 3309867) (lf 5682263784414951669772) (lf 3309867) (lf 3309867))) (node (node (lf 123708011454617) (lf 11543756844) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377215173) (lf 123158724870198) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925227) (lf 1130493676490096662) (lf 1925227) (lf 1925227)) (node (lf 3473755) (lf 7453277323980437848090) (lf 3473755) (lf 3473755)))) (node (node (node (lf 110511187370117) (lf 15033491552) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416805) (lf 15033417824) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728595) (lf 8412670166292385923136) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 1130512369261789222) (lf 2007269) (lf 2007269))) (node (node (lf 12013707411) (lf 13422878846) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 8265123224305089069100) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439179) (lf 9150639015030982262860) (lf 121510733439179) (lf 121510733439179)) (node (lf 3547567) (lf 138002265931850) (lf 3547567) (lf 3547567))) (node (node (lf 10404369013426501148682) (lf 7527109335172172431384) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 175926222913568) (lf 1008922871206674484) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772459235) (lf 138001058430984) (lf 15772459235) (lf 15772459235)) (node (lf 3522871) (lf 6125012663782550487052) (lf 3522871) (lf 3522871))) (node (node (lf 12013854883) (lf 1638454) (lf 12013854883) (lf 12013854883)) (node (lf 1468229558850871302) (lf 1035944469373550646) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 129207851638955) (lf 1103472078994309146) (lf 129207851638955) (lf 129207851638955)) (node (lf 3539301) (lf 747687705076613156) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548899) (lf 3424633) (lf 909828290939273254) (lf 548899)) (node (lf 125355869642884) (lf 13423345728) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291233317385788735498) (lf 7822284280641524072506) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503584176538181550126) (lf 134702523744288) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 112711552835717) (lf 102258474123275) (lf 112711552835717) (lf 112711552835717)) (node (lf 846773498580074636) (lf 1116987273641361452) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51132995510293) (lf 1026932878649098316) (lf 51132995510293) (lf 51132995510293)) (node (lf 140754200461496) (lf 1130534359763107882) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 116558232961156) (lf 136348502573176) (lf 116558232961156) (lf 116558232961156)) (node (lf 32439015923739) (lf 13422215220) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853197) (lf 1035944470984310868) (lf 14832853197) (lf 14832853197)) (node (lf 3195157) (lf 6051198663690790535176) (lf 3195157) (lf 3195157))) (node (node (lf 4228112407) (lf 918817895323631640) (lf 4228112407) (lf 4228112407)) (node (lf 5570601027) (lf 1117019159478976564) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076773038304034852) (lf 1103475376589717516) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3227975) (lf 720657310145576980) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 891817192172601406) (lf 2483101701)) (node (lf 7046750217) (lf 15705112682) (lf 7046750217) (lf 7046750217)) (node (lf 51132458639373) (lf 8633995063081749282874) (lf 51132458639373) (lf 51132458639373)) (node (lf 1007699) (lf 1130494776941264932) (lf 1007699) (lf 1007699))) (node (node (lf 1433759) (lf 112155286749195) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 837764097147093036) (lf 11745452199) (lf 11745452199)) (node (lf 14966907031) (lf 1035953272043389028) (lf 14966907031) (lf 14966907031)) (node (lf 2105589) (lf 16845832272) (lf 2105589) (lf 2105589))) (node (node (lf 18143619768329) (lf 774702702281457688) (lf 18143619768329) (lf 18143619768329)) (node (lf 9224227823600260169882) (lf 1035930175722176564) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321435) (lf 9150612004428334268512) (lf 15101321435) (lf 15101321435)) (node (lf 3178785) (lf 747672310840082440) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293657) (lf 11543167020) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953868503918561476612) (lf 918839882200645686) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 135805726941351) (lf 1103473178103300116) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391829) (lf 828750302432985110) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221666949) (lf 442379) (lf 130854232637528) (lf 13221666949)) (node (lf 102816082649251) (lf 136353669906516) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449747535) (lf 1053944575842664506) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 1103503965503078436) (lf 2056403) (lf 2056403))) (node (node (lf 10805715081) (lf 109964048203783) (lf 10805715081) (lf 10805715081)) (node (lf 106114751766673) (lf 8412634126500250615852) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794139) (lf 8412697194487219961932) (lf 1794139) (lf 1794139)) (node (lf 2105537) (lf 138001460822078) (lf 2105537) (lf 2105537))) (node (node (lf 101715631349897) (lf 1026904284635496472) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115691405487) (lf 123158724870196) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025212065) (lf 1130480481410842632) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522861) (lf 6272559594774731063308) (lf 3522861) (lf 3522861))) (node (node (lf 1008911880453079192) (lf 1638452) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 117111747289221) (lf 136352864600118) (lf 117111747289221) (lf 117111747289221)) (node (lf 59930565173291) (lf 134702523662358) (lf 59930565173291) (lf 59930565173291)) (node (lf 3244383) (lf 828753601639006240) (lf 3244383) (lf 3244383)))) (node (node (node (lf 900799099506311300) (lf 15704580202) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068532857727317475340) (lf 15301853284) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1745107) (lf 954868682575216704) (lf 1745107) (lf 1745107)) (node (lf 8121147495) (lf 134701315194918) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 1035940073541779532) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461588500) (lf 8412724198492798189612) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245001371) (lf 8412697198885266473044) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 1130534361910591562) (lf 3227913) (lf 3227913))) (node (node (lf 120407194820755) (lf 837753102030815256) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691323553) (lf 1117009263874179124) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007363) (lf 137997836746760) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 8781343810401557757964) (lf 3473723) (lf 3473723))) (node (node (lf 8338730055520019054755) (lf 15033172022) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503777987) (lf 1053962166686400566) (lf 15503777987) (lf 15503777987)) (node (lf 1126029114627145898) (lf 1130500273828397082) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3391851) (lf 792723701350400036) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 101166210678822) (lf 1335429)) (node (lf 6912663591) (lf 123158187999296) (lf 6912663591) (lf 6912663591)) (node (lf 129207314768067) (lf 8486367067296275890234) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407344877742) (lf 1130507970812559392) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 112161729937549) (lf 116557292929076) (lf 112161729937549) (lf 112161729937549)) (node (lf 4228259887) (lf 109962705944620) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400518164) (lf 1008922878186094676) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1007707) (lf 138000521101360) (lf 1007707) (lf 1007707))) (node (node (lf 10256524826167014998022) (lf 102264782405656) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104749883086422042) (lf 125351036895284) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1008927827197329612) (lf 8412724223781565628506) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3162391) (lf 675614716802023432) (lf 3162391) (lf 3162391))) (node (node (lf 10805829783) (lf 954846692342661144) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 136347898544180) (lf 13356277955) (lf 13356277955)) (node (lf 1099004218327990436) (lf 1103489670241091596) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162443) (lf 738671708655091732) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 3539327) (lf 999903583229689918) (lf 4630618117)) (node (lf 7046832137) (lf 119860458373196) (lf 7046832137) (lf 7046832137)) (node (lf 121509793849541) (lf 954865384040333370) (lf 121509793849541) (lf 121509793849541)) (node (lf 679987) (lf 134702523777060) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 125351036895243) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 9150449846254446313516) (lf 16040452263) (lf 16040452263)) (node (lf 122059885166742) (lf 1053968770064531558) (lf 122059885166742) (lf 122059885166742)) (node (lf 2007229) (lf 12349038696) (lf 2007229) (lf 2007229))) (node (node (lf 48930482233365) (lf 7527046284777389129752) (lf 48930482233365) (lf 48930482233365)) (node (lf 105565801365676) (lf 109964048203828) (lf 105565801365676) (lf 105565801365676)) (node (lf 123160269373598) (lf 1035951068054077536) (lf 123160269373598) (lf 123160269373598)) (node (lf 3326241) (lf 792708308187611144) (lf 3326241) (lf 3326241))) (node (node (lf 10625756967207516225552) (lf 112161729380396) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 117111478853827) (lf 1026926274868150326) (lf 117111478853827) (lf 117111478853827)) (node (lf 1071983720075411622) (lf 1103486372243030036) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3178841) (lf 855785094336987158) (lf 3178841) (lf 3178841)))) (node (node (node (lf 319495) (lf 12885426187) (lf 909831584239665214) (lf 319495)) (node (lf 1053944579064430763) (lf 126458467762266) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 6375989319) (lf 1053952276853243968) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 1103512761596231716) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 116561655423060) (lf 1204243) (lf 1204243)) (node (lf 864788446912544912) (lf 918828890439909420) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909905947) (lf 9150593979034708475980) (lf 52232909905947) (lf 52232909905947)) (node (lf 3252619) (lf 1130525565414785092) (lf 3252619) (lf 3252619))) (node (node (lf 828746454143238280) (lf 837753097467379736) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105565935583390) (lf 954875276826345524) (lf 105565935583390) (lf 105565935583390)) (node (lf 1153045214564941984) (lf 1103469878763061256) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391797) (lf 7231790286609372577804) (lf 3391797) (lf 3391797))) (node (node (lf 2885984291) (lf 15033172020) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 1026932871938015286) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 109412288176133265261609034) (lf 1130514567211335702) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3440993) (lf 101165808025632) (lf 3440993) (lf 3440993)))) (node (node (node (lf 221195) (lf 1106046) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 136355146301546) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794259) (lf 8486511185782886891584) (lf 1794259) (lf 1794259)) (node (lf 7986798647) (lf 137999850209318) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801122323) (lf 1053958870097805396) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512784544503578662) (lf 1008900882987483180) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956933029609626) (lf 981901275455766612) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195149) (lf 16845176912) (lf 3195149) (lf 3195149))) (node (node (lf 119857371898002) (lf 9150449835259330035736) (lf 119857371898002) (lf 119857371898002)) (node (lf 106115288670369) (lf 1053962166686400564) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876069) (lf 134699302060040) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 828753600296828940) (lf 3375425) (lf 3375425))) (node (node (lf 3557138469) (lf 16643981366) (lf 3557138469) (lf 3557138469)) (node (lf 110514207752328) (lf 1117015860944044086) (lf 110514207752328) (lf 110514207752328)) (node (lf 7315693645) (lf 1130512368456482842) (lf 7315693645) (lf 7315693645)) (node (lf 3178861) (lf 101166076461092) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 828755801064947750) (lf 548869)) (node (lf 125905692565667) (lf 116560715481146) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 125352782102582) (lf 1663051) (lf 1663051)) (node (lf 69826438324327) (lf 1130534358689366042) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9887797105876965343236) (lf 109962706608172) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318390243469) (lf 109962705928236) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 9150611986836148224064) (lf 1744981) (lf 1744981)) (node (lf 13872496543863466164312) (lf 1130511270018580522) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 83418980840614172431630340) (lf 1026943869403299936) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 136352328261784) (lf 8634112148975479734316) (lf 136352328261784) (lf 136352328261784)) (node (lf 6241869909) (lf 1008922873220038740) (lf 6241869909) (lf 6241869909)) (node (lf 3162383) (lf 134705073422430) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 1053952274168889368) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595545760) (lf 1053965465221333044) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 59930430971941) (lf 1103466580496564236) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178821) (lf 101164465651724) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335443) (lf 3416479) (lf 855785095679164458) (lf 1335443)) (node (lf 126455515504774) (lf 12885934144) (lf 126455515504774) (lf 126455515504774)) (node (lf 128657491845314) (lf 1008916280176803898) (lf 128657491845314) (lf 128657491845314)) (node (lf 17181819056) (lf 137999447359520) (lf 17181819056) (lf 17181819056))) (node (node (lf 647215) (lf 125351036878859) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 1116987273641377836) (lf 4228243495) (lf 4228243495)) (node (lf 1098995421161226388) (lf 116561655349332) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1007725) (lf 1130534360165761072) (lf 1007725) (lf 1007725))) (node (node (lf 10671562903) (lf 119856968712216) (lf 10671562903) (lf 10671562903)) (node (lf 105015911276699) (lf 864793387331960884) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701903) (lf 9150612001129799385178) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326231) (lf 6125057697579801018376) (lf 3326231) (lf 3326231))) (node (node (lf 14966579355) (lf 1008889887871205400) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 981886979388424246) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 137998105182220) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178833) (lf 101165002522644) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000343173) (lf 1008889885857349639) (lf 108864000032838) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 136353133035596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713499443340) (lf 981886981804605498) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007251) (lf 1103490771363348516) (lf 2007251) (lf 2007251))) (node (node (lf 5435957257) (lf 954865381221548043) (lf 5435957257) (lf 5435957257)) (node (lf 35737416622125) (lf 1026930677746794540) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526963769429) (lf 8265096220299510841420) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902529118) (lf 1130514569895690302) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101715094462613) (lf 774702707247513624) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823350956087) (lf 1026926274868150324) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690018337) (lf 1035953267077333092) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195179) (lf 101164197412872) (lf 3195179) (lf 3195179))) (node (node (lf 123708011454623) (lf 126455380754476) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111747322053) (lf 112163608428598) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274597) (lf 1103469879702585366) (lf 7047274597) (lf 7047274597)) (node (lf 3359067) (lf 738675008263716890) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1630343) (lf 14630469639) (lf 111057654448202) (lf 1630343)) (node (lf 26941055131661) (lf 126458870415456) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502292496) (lf 9150503900445091135552) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 958549) (lf 101166210834470) (lf 958549) (lf 958549))) (node (node (lf 5570256915) (lf 126457260073062) (lf 5570256915) (lf 5570256915)) (node (lf 12550824099) (lf 8634031084182186917932) (lf 12550824099) (lf 12550824099)) (node (lf 104576584816600607743361050) (lf 1026932873683042380) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3416479) (lf 138001997692998) (lf 3416479) (lf 3416479))) (node (node (lf 50031738707987) (lf 83571339870232) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356162593) (lf 1117004865827602484) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 1130496974085505032) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 8191020978444014092300) (lf 3359031) (lf 3359031))) (node (node (lf 12013838499) (lf 1032244) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 981901273039798326) (lf 1630279) (lf 1630279)) (node (lf 131407411962059) (lf 137998776467478) (lf 131407411962059) (lf 131407411962059)) (node (lf 3424613) (lf 6494001601647080685604) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 855785095410728998) (lf 548875)) (node (lf 1026915284114751620) (lf 128655343566906) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979607107) (lf 136347898544182) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438291535) (lf 1130494776672829472) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95117487743109) (lf 1026915279751708683) (lf 95117487743109) (lf 95117487743109)) (node (lf 792728653582860428) (lf 1008900880973856812) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 46734814781461) (lf 1116998269160849472) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754200477940) (lf 138000118513706) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 954846693886673028) (lf 125353386295396) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1531963) (lf 1116987274044571692) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 1026937271729553492) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 5460866824533992112136) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 8265060162915189489688) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 1053967664244621364) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 1103472078054785036) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342661) (lf 675621313871790100) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1089541) (lf 3539325) (lf 855785096081817648) (lf 1089541)) (node (lf 7046750245) (lf 15034024032) (lf 7046750245) (lf 7046750245)) (node (lf 42336231399437) (lf 8043699252721969889338) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 137999447556128) (lf 974931) (lf 974931))) (node (node (lf 1433745) (lf 102258474139659) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 8412553061706957799468) (lf 11879702695) (lf 11879702695)) (node (lf 14967005335) (lf 1053965471529648224) (lf 14967005335) (lf 14967005335)) (node (lf 2105595) (lf 138001998348358) (lf 2105595) (lf 2105595))) (node (node (lf 18143619768341) (lf 128653061865496) (lf 18143619768341) (lf 18143619768341)) (node (lf 9224227824150620029082) (lf 981886979388424244) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424664121374) (lf 1117012562812010586) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277083) (lf 738665112659066888) (lf 3277083) (lf 3277083))) (node (node (lf 8191210140627843104918) (lf 9150638986443679940632) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8338874188302428700867) (lf 1116994970222805046) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 137998105378828) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293521) (lf 1071957876316946452) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11074117765) (lf 425995) (lf 122058139484240) (lf 11074117765)) (node (lf 102815948431523) (lf 125358553464916) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 8634112156672061128762) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 134701180911652) (lf 2023635) (lf 2023635))) (node (node (lf 9731940489) (lf 1026922976333217803) (lf 9731940489) (lf 9731940489)) (node (lf 106114751783085) (lf 7822338316140471222316) (lf 106114751783085) (lf 106114751783085)) (node (lf 1549291054346960920) (lf 9150539935839179931724) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 17249018081) (lf 1103503967247908926) (lf 17249018081) (lf 17249018081))) (node (node (lf 88520954912905) (lf 954846689523826712) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216672815) (lf 112163608428596) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332287299617) (lf 1117021358905032810) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326251) (lf 5903624713299868942348) (lf 3326251) (lf 3326251))) (node (node (lf 123708011454609) (lf 442420) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111478853765) (lf 125357748158518) (lf 117111478853765) (lf 117111478853765)) (node (lf 61030211084387) (lf 1130494776001740822) (lf 61030211084387) (lf 61030211084387)) (node (lf 3490139) (lf 855785094605422618) (lf 3490139) (lf 3490139)))) (node (node (node (lf 110511187435657) (lf 15301927012) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403915789) (lf 126459138850916) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107603027) (lf 8486457142587358347328) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 1130514568285077542) (lf 2007253) (lf 2007253))) (node (node (lf 14161191059) (lf 13422805003) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461703204) (lf 8412697176895033917484) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 121510733373595) (lf 1053954471447314508) (lf 121510733373595) (lf 121510733373595)) (node (lf 3383707) (lf 138002265997386) (lf 3383707) (lf 3383707))) (node (node (lf 10404369013426299748362) (lf 7822257240352062128152) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 106115691421857) (lf 1026937269984591924) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369789635) (lf 1130507969201946632) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 6272586616372495335436) (lf 3359035) (lf 3359035))) (node (node (lf 15235080355) (lf 13690830902) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 1117009263874179126) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1126030764498763978) (lf 1130493676758532122) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3424615) (lf 828755800930730020) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 101166210482214) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 112163071557696) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 8043645209526441345082) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040943847) (lf 101165808181280) (lf 16040943847) (lf 16040943847))) (node (node (lf 94567664820356) (lf 13422878772) (lf 94567664820356) (lf 94567664820356)) (node (lf 1433647) (lf 94566456131628) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 1035940077903855692) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056315) (lf 1130507971886301232) (lf 2056315) (lf 2056315))) (node (node (lf 116558434312324) (lf 94568200896536) (lf 116558434312324) (lf 116558434312324)) (node (lf 11585104751532957909034) (lf 116553870131252) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305045) (lf 9150639019429028773972) (lf 15101305045) (lf 15101305045)) (node (lf 3227925) (lf 828743704423596040) (lf 3227925) (lf 3227925))) (node (node (lf 6375596055) (lf 8412670144302153367576) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 126452293746740) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 1130496974353940492) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260743) (lf 8191075026037589147668) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 909831590682116158) (lf 4630585349)) (node (lf 3288637449) (lf 16644636792) (lf 3288637449) (lf 3288637449)) (node (lf 59928551661581) (lf 9150503897146556252218) (lf 59928551661581) (lf 59928551661581)) (node (lf 1007667) (lf 1103475378200330276) (lf 1007667) (lf 1007667))) (node (node (lf 95668115996806) (lf 116553870131211) (lf 95668115996806) (lf 95668115996806)) (node (lf 12819226795) (lf 8265006130714777223212) (lf 12819226795) (lf 12819226795)) (node (lf 16577716375) (lf 1053967670552903780) (lf 16577716375) (lf 16577716375)) (node (lf 2105565) (lf 16443179096) (lf 2105565) (lf 2105565))) (node (node (lf 48930482233367) (lf 774702702415675416) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953559227) (lf 1053944574500094004) (lf 12953559227) (lf 12953559227)) (node (lf 123710025195679) (lf 1026943868799320160) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211553) (lf 747672311913824264) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293649) (lf 102266124582956) (lf 53330676293649) (lf 53330676293649)) (node (lf 11953940561512599404548) (lf 954868679756480566) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407143297191) (lf 1130494775867523092) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424597) (lf 720658409657204758) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221798021) (lf 12482723847) (lf 130854232637544) (lf 13221798021)) (node (lf 129205167022243) (lf 14228111444) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 1116994970625966138) (lf 5302214727) (lf 5302214727)) (node (lf 2056371) (lf 1130525563267301412) (lf 2056371) (lf 2056371))) (node (node (lf 11879456905) (lf 109964048785472) (lf 11879456905) (lf 11879456905)) (node (lf 12953460909) (lf 8486421102795223040044) (lf 12953460909) (lf 12953460909)) (node (lf 52233044189211) (lf 9150566957436944203852) (lf 52233044189211) (lf 52233044189211)) (node (lf 17248821441) (lf 1130534361105285182) (lf 17248821441) (lf 17248821441))) (node (node (lf 6789122479188201341064) (lf 1035911484024455192) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115691405471) (lf 126457259802676) (lf 106115691405471) (lf 106115691405471)) (node (lf 140752589668572) (lf 1103463281693196296) (lf 140752589668572) (lf 140752589668572)) (node (lf 3244337) (lf 6493920523659648335884) (lf 3244337) (lf 3244337))) (node (node (lf 1008911880453079184) (lf 13690830900) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840311429) (lf 13422805046) (lf 125907840311429) (lf 125907840311429)) (node (lf 59930564976683) (lf 138001058545686) (lf 59930564976683) (lf 59930564976683)) (node (lf 3277151) (lf 855785095008075808) (lf 3277151) (lf 3277151)))) (node (node (node (lf 900803497552822404) (lf 15704342539) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11068532859376786243596) (lf 128658296356966) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698586323) (lf 9150566950839874437184) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 137999850078246) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 1117004866834595916) (lf 14161240211) (lf 14161240211)) (node (lf 34638307680295) (lf 8486511174787770613804) (lf 34638307680295) (lf 34638307680295)) (node (lf 120410684874907) (lf 8486484175180238897236) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 16845045840) (lf 3260681) (lf 3260681))) (node (node (lf 120409073901723) (lf 900825488791437336) (lf 120409073901723) (lf 120409073901723)) (node (lf 141300197744801) (lf 116556688949300) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504007331) (lf 134699301928968) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 6125057699778824273932) (lf 3522875) (lf 3522875))) (node (node (lf 1351717) (lf 15301640246) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 119855223881782) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315742821) (lf 138001058578458) (lf 7315742821) (lf 7315742821)) (node (lf 3441003) (lf 855785095276511268) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1071957877524906022) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 125357211287616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119860459299010) (lf 8633941019886220738618) (lf 119860459299010) (lf 119860459299010)) (node (lf 17248936113) (lf 1103489671583268896) (lf 17248936113) (lf 17248936113))) (node (node (lf 112161729912964) (lf 116553870114827) (lf 112161729912964) (lf 112161729912964)) (node (lf 7449485359) (lf 918828887084285996) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 1026937276695609428) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007675) (lf 138000521166896) (lf 1007675) (lf 1007675))) (node (node (lf 10256632915856673923078) (lf 105563317338136) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105016045559963) (lf 126450682740788) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826911) (lf 8634085152666482901082) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 6051225685288554807304) (lf 3211543) (lf 3211543))) (node (node (lf 12819112095) (lf 9150566928849641881624) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 864793387331960886) (lf 13624713411) (lf 13624713411)) (node (lf 134155788124324) (lf 1130512367516958732) (lf 134155788124324) (lf 134155788124324)) (node (lf 3195211) (lf 738671709728833556) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483200005) (lf 83571943850008) (lf 104465953521726) (lf 2483200005)) (node (lf 1400875) (lf 123158993305676) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 8265123232001670463546) (lf 112713566560397) (lf 112713566560397)) (node (lf 111830139851395718072385586) (lf 138001058660388) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288473613) (lf 126452897726518) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 864785694911365164) (lf 16040583343) (lf 16040583343)) (node (lf 135254830104726) (lf 1117019164847833190) (lf 135254830104726) (lf 135254830104726)) (node (lf 1810621) (lf 16845832296) (lf 1810621) (lf 1810621))) (node (node (lf 48929945329673) (lf 7822194189957278826520) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564735) (lf 918839882200645684) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1053965466563592288) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 855785093397463048) (lf 3227943) (lf 3227943))) (node (node (lf 87046201075363972919787536) (lf 116559775957036) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907571876035) (lf 1035933474257109046) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108012517094375590) (lf 1130507970007253012) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3211609) (lf 909828289865531414) (lf 3211609) (lf 3211609)))) (node (node (node (lf 581639) (lf 1638535) (lf 104459510874174) (lf 581639)) (node (lf 1053944578930204834) (lf 128657491050586) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7449731143) (lf 1117002671636545600) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 1130534359360454692) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1543675923) (lf 123158724870151) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 8043735273822407524396) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 1008918475173527628) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 134703328591940) (lf 3260675) (lf 3260675))) (node (node (lf 828750302635278472) (lf 864774695634255896) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 864796144299262110) (lf 981896874993221684) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 140752589668512) (lf 1130491476527284232) (lf 140752589668512) (lf 140752589668512)) (node (lf 3424565) (lf 7305577262904345001996) (lf 3424565) (lf 3424565))) (node (node (lf 6644080675) (lf 15301640244) (lf 6644080675) (lf 6644080675)) (node (lf 8412634141899923931268) (lf 1035940071326974006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 109412288176133265261609002) (lf 134700241387542) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3490145) (lf 882793493264105504) (lf 3490145) (lf 3490145)))) (node (node (node (lf 352267) (lf 1032203) (lf 352267) (lf 352267)) (node (lf 103915460059301) (lf 15704506474) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728707) (lf 9150593972437638709312) (lf 1728707) (lf 1728707)) (node (lf 16712130791) (lf 1130534359494672422) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801155093) (lf 1117009264881107028) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544503578646) (lf 8486529189186280128556) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224362949183415074970) (lf 8412724220483030745172) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244301) (lf 138004682096720) (lf 3244301) (lf 3244301))) (node (node (lf 119859250970779) (lf 864774699795087384) (lf 119859250970779) (lf 119859250970779)) (node (lf 141300197695665) (lf 1117012562409111604) (lf 141300197695665) (lf 141300197695665)) (node (lf 59930430972003) (lf 1130534357481406472) (lf 59930430972003) (lf 59930430972003)) (node (lf 3408193) (lf 828755799320117260) (lf 3408193) (lf 3408193))) (node (node (lf 6778363941) (lf 1032246) (lf 6778363941) (lf 6778363941)) (node (lf 110514207752328) (lf 123153758814262) (lf 110514207752328) (lf 110514207752328)) (node (lf 7315693613) (lf 1130514567479771162) (lf 7315693613) (lf 7315693613)) (node (lf 3211631) (lf 891802893152731172) (lf 3211631) (lf 3211631)))))))
set_option maxRecDepth 524288 in
private def p37845 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb8c18c876f10661d6c17781f70402166c60151f18ce61a228f7c2bf20f51f2641387c8a3d747bc8f5869723e21da28f5c2e50cf61a5c17f811923d6443c41a91f1904e1dc48e951ef85ca1a845cd86690d2e0c643b788330eb6190c32986a117360bbc0fb82010b36352a8f6c6770d120bf41198368a3d7147c8f4c64b23cf195425f51e58586478e3028622902b205c40a50978e1e02a23dac8270f69323633482e305e130362138ec697830d9435086a51782478c84b4bc18d422f041a0834b19192f063508c0d06862f028f1c3471759478617182eea3bf3b1c22d8ed6a3b71a8435291daa3bb06941b151db84be097401380b522391b9e37386aca3b3066c8a051d78b8a420a89fc1a3227d475635186a501d606028e9c2e506960c628e8c0d1227520c64198831222d473e33182e306321dbc41988110d1147366f985db1bfd472e06a814900e142368468d5aa367117422c91b2a3931a940d48362a38f033c8bd51c583c6082a8d8c6692361470e16191c18d5e18a28d8c2e32361458612380a922c21d1a3a2c81f0e8946fe0678070a37b1a8c3508e8b21a23a228ddc80f0e7d46e639c86f5901e1bd28dbc05b023946d635186a108b6117c8d9ce6f21a239b236ec05b0db946c61779105063146be419876ea35b1a8c35090d11dc546ae06480c51abd46a633482ef222a1a22861c0472185469e352819f06c5469673785ab1dc11bf641086fca23f1a8c3508df11bfe16ac8688dfca10b18fc356908510111b2e88f86caa347198c88f91168ddf1bbc4189108a3433b8c25a8ef8a33f20843a3519d830e02a4043919b8e0e207c37d5199938e27841018a6e8dcb1e6c05486e50e21465e38580a8a32b02a41f5870b2327203c3ca51918b56463e1cb83eea31b16ac1f5518b8d461a8422d845f1d36434474c5189a1a23b928c3c04700e11d663ac80a8a30b203c39047598e42203c38546dd81521c2c36e872102411b8e054870f059a1b8c3ac51838bb637728c0c07d00fe37ca8bfc04f041545f640f871ca2f7011404b515780b6455a89ec0a9227a1bc28bcc065044145de400872ea2eb16841f751738d4a0dc41ad46d98db21c7408e517180c201c28b7c8210e5545b635986a50d420a4414a82b722d145ae14a916983ca09828b3c81f0f214596228805f032602a438586dd0f2a0fa28b1c72b22c32084384515f833e1a94158837506bd457639a81baa2a7039402d9152a2b744f439a5159815a0b728abc0e522ab02a48a9c70b22a31b74390811ca29f013c04b514d81d204aa8a5c72310021d028a4c7370e2b208438a42158d4a1a8410a5147a1a213128a2c04500e1450e41a87f5904e1fd289fc6a50d4644fa10ac2b704b90836106801d0429450635286a302fd44fe0788182a27b207c383513b809a025a89cc6a30d42117422c91379dd2434477a51358d4a02c40598362a2671a94898c0ad225f02bc1b1512d80ca0aec895c1e3044101de0308076a253194c321804900961672893c01f224b00ac10551238cf24486364911f90621bbc411c8230d59447635286a3030541ee357862086bb19cc83d435b86ba02d41ad511b857e18723b6c66f078e146c25146ed8dda1db2882d1050edd446633786908dd707b40f7865e8d1712643dc868b0dd6206a88bc673221143f687e876ea22b204c3aec8270eb91ba640a86e90f020da2889c2c306d11a3e33586cd0d1d4446859802ca21f19ec365510d86d60bfc885c77d0ecf20cc3b351098d321b2a3afc75f06d61ba43c0510790624416419875aa2070bc485ac6ad216a1d7a880c6630d152036406863e8f6f205c3db47c790661f1a87fc7c721fb20cc40850fb81b20b7287cc66b0d1d43de374876b05fd43d631f87cb102e2032879c8170ebd43c61c490ef85b60b4c05b50ed856e0962875c2b504b543a628d83d30889439e28a841b0889439640a88170fb9438e3368598a1c319ec1a382fca1bf006c01483dca1bb079c0f290c8a1b70cbc86481e521b30adc12d427f83ca09fc12c50d780c2035c03850d581da0432869c3a5083d43461d28426a19f050c866c0e902191a563678694a1970434013821086671a9419c8332a1931a9419950c7815a14f2349c6810d25431619d86c087ef019c34183f6a187018406a814f00e543060038005000211441f490bf823a42f63cb90bb90021c8a85cc6650b2a42de35687e7216b205c41450b383ce07a432f44bd8d0612f4858c06707ed42be340868ea15b188431490ab856602da854c5190891429e3268659097d42962278466a14703540ce814903a5428606a806102aa01c23e8c81f0fa1427e0a180e9021d427628c844c83b302ac05881d683ab076405681d4a13719ac34a5099816a075a84bc6a10d4a315284ac06101ae01d2849c46321231e44847c81f0f4d130e261864f097942366b984df1af541ae3568369104a209c3bf46e790521ba43af88250dce204c835508b8cee133434544af895e056a844c5090d3a102c2fc84e1210f1ab43e390859066208a841c6630d12163c840c8130fcb209c3f2507f8caa191c83ec5190d8141ee34486c920f3204483bc833106141d607b817ca0e7196432785bf0b720af411050718cc619dc345506f88f211ec016506d8cc641ae345863105dd41a634f82e506820c5a114c1eb056a08a2343c6630d0d) (ReplayFast.packedGroup 6 0x1a945dc8c790696305a71ac6091c1e068473c80b50232469c73584091be21a8c32586a10d4a19541898e350e3a305a71ac0b50c12383c8d38e6b0546068473c8dbf1c6a398c1be8e689c6b10246f8807d030a02b402c80c50dc6098c13382651b26453c71a471d89be451c73746098c121c748e091731cd11c7638e8231046a3a9271fc0e502391c760d691731d721c741168e3e8e3b10246fb807d026a030c0c2805904be3a0c8a982a10152114c22c845d235a3ac2304c71d2256182409a82352356102470251ab81ca483238ec71d225739ac8958d93081237c409a8185016a016435086a523160c4c7308261246e079473182371c6944ae2048df100fa182409a80c3030a02d402c86a10d4a06e48c5873b062620047308701225609728c5c0e500fa454238ec2f90232462a304c1190d4a0d94304835b0e3a0be48c5c6d9006200d46cd8e432402493236cc4091bf2039409a80c3030a016403586d90de11c761b286a50c120d6c7358341068e1c728a8c1691d4f4544396471d8d4a284a304c365026a030c204818500b218246f8807d24421c74391881f10021bec3868ea70152462c73ece35047639f28c5c4091be201f41b280c3015a02d41648e6324020b746c9912b84c63b9e01880849d4f02d435186530c961a848da8dbf1cfe39e430e81ad1cd62fdc5e0840d1cde43442df4609881247f40c28231026a030c02c807d24421c8c400870d0e8218241168ea68c1318247734f0d8b421872773c22d046a494a3a5ce9504be397a304c059026a0614910872310021d2c3a0870d00fa030c05680b50d42078415080a9043e168416e861d04c6091c12292410c120c4c0d68ed69d4f061405a86a11c76078415080a9043e462c2d0861d1d4d372605a86a108ae116c7728f0b0db716dc30e44098db6069c2048e791e1a395c11d8f089b6f176c77846db881202d435186a10d4a1b6c6db921b1cc136de2048db71b7e37240cd8e0f026a069473591d9030a016403f82a301521c1c40f86f100d536de01991d51b6d36fe35186a123651b6e05a86a30d421a946df845908c2117489c861d0b6e1b6c7704dbf9b923b9c3cb88010e4636fc8959211248e46aa924c2ab1d29491e7738795101e1c2c0cd818500b201fc15180a9248b030c0638e26a2573b9c3ca880f0e16066c0d2818500b23c349238e431c1601fc15180c301513b9e05a80b11dce491489580590d461a8472690d1084e39241c783e8a48f48447868e38a48b3b9c05a80b10d461a84110802b084e08ec7794ee7a422058c3b78ee70bb63c3471c91ab84763a4a786c0b5016244aa773c0b501620164110822703c616848c78ee71cbe08ec7864ee78b6e392411d8ee69b9344fc0d38de3248a06946ec84091b9e48446e882a303363724061818500b201fc0548707103e1e9c6f08e138a9211a236dc42700520602204c1630ede066c0d381a5227e061405a80590d461a947098dc91bb2378c06182a7248a46ac92392490152361438387090062207c41086fb0db608b46e6825f1ba2078420451aba27e384c1188dd29c27066c03492512496030c8d58e12a497494492581630ede066c0d38185016a0164118822d1c2638ec920880124a949662309138a4a302d40cd822d046a494492581630ede069c0c2805924a64904400819b24aa38ba5fbc6a30d4a2fdc1a18ba6a4af388c8688e20a4ab1c8c0c28059026a047a929ce5b04be3a4a928c0c31c5d492e0d2924b05f2493e11a8ed4a2b702a48ad81bea497069489f924b249b08c4921524ba27e49246c28031034e378c92281a51bb20a9c0cd8dc90186061402c80b5248e02a438488210db61c1c40f86fb02c61dbc35186a5043210260c0913f0d461a8401480dd084e005c6ee8409010d492689f822d24023732923c07f00f6374491b8d84a48b1a8c350845908ba37748688ddaa437486c1304dbf834a066c70e8135030a01648ea8dbf01be0472921ce9705f2374a920c2a103c201fc350870d0e8202a410f85a10c12187489c8f0aa47f1a9415891dca47b461439651699782307a3a6c7d90e9938ee35086a51c7645a4740523b8566187212fc1e504bd1e2e407878aa4730794148479b8ef61e6a91bc6a10d4a09f412e519ba33602a291ac1e5041548ce38480a8a4630c4c8b1c0a922c605a2847c0a908d2423c383522f856618828ecc0c323b2383a916d1ff06d9097e35086a504f2097a915c31302d148a6352922794ea287c1a18a0ca44b016405d808500d6488e37a86fea443039408d521f8626091290ec0652391486e0138180a43301fc12251f18cc647c290bc6a30d4a0abc16e80ad02fd4856165836ca4270d0c1b452118d421a948fc520f906a1dc64138770a41b016406181890372046c905d1850e714826400874aa40f1e541f552058f621dec38247038e9a1f64381520381a60a1c16e520181a60a1c8a751ff902a1e028fec2351c0947ee11c8e04a3f307ac15a8260a3ef278c8fac92f01fe294a8f9c2af044147ae3448d518d5a204c41388248edf47ac3b78d5106961a8453f51ef8c96195425d51eb8d4227ea8c3c0ad0162461a345c66308de132c283868aa3930abc89550e5a1ca154a3b7c76f1aa31a843528a0e8edf1dbc8f7864b0d4a19548e48363164306b425f476f8d4247ac5908d510d4247ac32186530d2e)) (q (ReplayFast.packedGroup 6 0x202a89bc6db1dca114c771511f8d461a8489b50bf86920bdc05a86db1dca38847098ee2a11f1a8c3508ec51da2434426f8ec69dcf46f426f8e909db7176c7634ea581ca374234bc6971cc7016409a811c9c7f0d9416e4c2985ee484420487238ede473470344158bb6105236cc40905ee48446f9818500b206ac6e881352442462c1a081b88b330a8c9244349a0f60f9c8e082f72422102403486b10c861a8c32986a10d4a0d2422e845708a23be47468e011dfa3bb40d68423084e3b2c1cf831307fe166476d844d185216249008e5086931a8405a861d0b420bdc20492112302061402c86a30db20d247498efd054602a472f870b08ca203c214879508460fac1cb8ef286931b6435080b50c3a168420482f7242246040c280591cbe38fc73183ed2302061435186a10d4a1e543cb880f10021c2c39180a9054638446f98e8d033a11946e8842901ca108c0908e8b069e0d2426f8c469cc701640c282f7242210248c080b50d4218742d086d91d4a06847318e909d4b38fc02c818505ee48442049181016a1a8430e85a10db23844731c2a301521c443cd8e7c9c7f01640c282f7242210248c080b50d4218742d086d91cc639f43ca8797101e2004385872301520a8c6f98e910356374409a8e3e9cfb01641f64e6380b2061417b92110812460405a86a10c3a168436c8e5f238202c4709823b2392394272fc6a30d421eac3d8880f0ef61e5438883eb01520e3c1cb82a31c6b109c7454dd7a30237cc70082a3181b152484746d9a382102436c8df922e637da36cd1c10d4202d430e85a1030a016436c8c0d1c3a3b2c0ce8dd901ca0fb43c88797103e20043d3872308d2047429f812d1d560df40ea4c0da38245cc0cf8e188db31a8405a861d0b42061402c8c0d0a3e06b434b813501ca1b6485f83ea8db3001c36c4c0da382303476891731d71303635080b50c3a16840c28059181a06a46eb80e51c69303635186a11d96152423487ab101e1e541f5838f072e30326ebc1b1238210240d791731bad38ee37a87aa9c6b016409a811d217a0fb236dc6a10db5103e1518313002600540b8840f0491383e09a918a844300ac1104da387ce192c32a819d03421312372c6e507d91c9622d86a30d421c942308da29b7f03940b44da388be068463c480ba1a23bc234bced103563762304c70701510bde304819d05ee383c06184091be201f434b818500b238d473c8dbf01521c1c40f87a71c2639ca17bc2f71c6a44aa17bc80b05ee18240ce8e35081208c411682351c5e381475286a1016a187435886a30ca6192c35786a50b7e396c2ae8efd21a2097c2a48ef31d26137c6a9c313187d202e30481a9249d1a5e30481a90d2e0a9c92746978c1206a473582a3053a3984731825f1cf90bde30481a905ee14ce29982a9055639aa299ce7f054e3b5a17bc80b0c1206a471a80b50d421a9417b8e7f1dae3c2c2998e9504c207941168e5e8a671024703807d030a016489c80a90e12208439586a30d420c4c0b4816d0026137c77a90d11dd2459477f42f7901618240d48e3508121a8c35082f71cf23b4470185331d220c4c34b845b08be31e68c48ef08d2f14cc74881e10812380c03e818500b21a8c35080a90e121c2c410880f0e8e1e5412485db1de243442138ee5071e4632299c0b50d421a9413082fb83ca08b472b42f7901618240ce81a9030a016435986a30d5e1184299838905ee1a5c03e80a90e16203c3ca82fb1aa6383c7358e6f1cc61b1463c4d53816a08c41168e3a98f30d9c26f8c788d2f10242ec42f78a66102417b85d99be208c46fa453388c2202c204818500b21a8c35085330ede37c42ec91811be6473405485db21a2109c385911f1bfa0e3c40792068bb3102412f822d1bdd14ce230880b030a016403e80a90e16203c3ca82f705f61c3440087d70e0e207c37d8609035202d435086a50bb21b1429984df1d16097491b82631dce368a2ecc07d016a1a843528e8504ba48dc1318ee71b3514ce0c2853286a71b1426f853285f702d402c86a30d421a94203842700560e3c1308e61231a46f217bc4611016061402c807d01521c3440087790e1220843cf872b0c1206a435186530c961a8417b90d10b861a8c350860903520674230818500b201f4054870910421cac3cf870d10021de417b8427071e4344385880f0f2a0bec707918d1c410bee71a8609033a1abc358855d0d421a8c0d48461030a016403e80a90e122084395879f0e1a20043bc82f7084610a4383881f0f4e1a9417d86c5062631446248549235a16ac73942fb9d96152423142f780fa11840c282f71d8e137c2ed914e85ef1a8c34b86a10d4a1b141898c4706a6315426f84dd09ae17642e98e6f1aa60bec17b9084a2a7176c621480b8c12067492246098c12202a8a7c415228f004c0b54e358c1206ac405cdcf046a379a392c6a30d42116c22f9256842b0b5c10a471d904e202c31f46e38e861f6439281208c131b8c304871d1c6a44ae11a8f089c6b068411a8e2e982f0d0c4ff471d8a3e04648f446e38c12046420480b50d46192c35086551be2383c8d381a11cd639e4371871d17ef1a8c3528bf706820d1c62346e38c12383c0d08e791b7e02d48d38e6b081237c403e818500b21a8c35086a51c6a3984130825d0056098c2138e6f09be2ee416b8e63018a0a743714bb98d46) (q (ReplayFast.packedGroup 6 0x203c390833f1d3212d4118805924863a7c6e98139023d3a661188e9885ef0aac0c882f700fa0164054870b101e1e5485f5183848a059c35086a5055a0984011908f8d621a8c357908f0a7944d6155807d03220164054870b101e1e547458e6123063a2425a9134a30701648c8512b848a44ac77a9183089e3bfa8c1ce95242239fc19f8533032201f402c80a90e16203c3ca91651dd212d476b8de8a2cb0e5c8b1c05907d11d2e74a92111cfe08b43a5512b82ce1a8c29e853f226e484415e86db1d12454c8958791103e1e9c2348e8ca2a744e4770914f889e3b8a89cc45708a23bb289bc1672122470289aced71ba144ae02c8349217f0e5c1f450918d4614f435886530c961abc35082b30c3a16fc033908f8ac23b6e06c80b69daf039417c86dc989f170c2d58c4e9d6b0ab491b4eaf84923a9e00881689d4b3b2c750d1731d6939e606180c5018e3b2c74e915f1c4d10261b88eae85f700c40444245a0f61a8c350824505f6434421184271dca10a41c78ef90812114406386a10c3a168423290911c7d0bee12282fb08130acc15e8ea1046239e217dc2451df2059c35282fb1d223a940c884089d4b091477881670d4a3a042044e9b889e01648c74e818d4218742d0844f018e01f402c82a301521c243858821101e1cac3a38795081e38fc77286db225639e271fc05907d50bee35082450d4a484417d4dbf8d4a0d8a122c245057a0acc14b84df0d461a8417b8423085236fc707ce7304623a726dfc19300fa0164063845306a302a4383881f0f4e119217bce9b046239ba122c1670d621a8c35786a105ee091426f81670d4a3b1c1af91c1226a43ba122c1670d621a8c35786a1048a0bde2118427004a383a122c351054636fc26f819305ee01f402c82451dda0394063845322c50d4626f86a30d420d241a88e35804a109a6dfc06302ce1ac435186af0d420d441518dbf0846109c707c0b7073e30a42264dbf89be064c03e80590d423bb4063845301521c2c40787950c3a16846db8ee10db639bc11a8ef29b6f114c73e435189be0d246d1835123790bde17b8db7057e36fc7684db782ce1a946df840986c63b4217bc2f700fa1a8c3508e0f084e0e3c6db8297057e3b2c204908e9b6f1a8470786a308461ac4213839f089a00946db4e0f85ee137c0b386a51d8e372615f836285ef137c35186a10d4a0c4c17b8023004a02cc1308e349b7f1a8435283131d22484415c82fb84c20bec73c4db782ce1abc05b8c2981a618a217bc4df0d421a941898c291dce484415c826103ca0bdc6d1c6a50d420ae4130802b0d46109a17bc2f71cdd30a6189835090170ae4388c5bf0c390d4626f81670d621a8c35086a50692108c213802b071e0e7c22683510e223a343bcc2b904c11c4603e8409818e45921a8c6a10d4a0a5c14e80b704c2034c74043498d421a9474592110572098473781e505ef08b472641678812059c0638e0102ce031c17b80b50d461a843528349033e06841a891ad0e221b643bc880b1da23bc4785831322a5202e3bc871102ce031c1a891ad0692067c35186a10d4a202c6218c4718521b1476d4c2985ee02d40b380c706a21b6477f480b8692067c0b380c70ef20c4c765477985ee059c06392111d191c461a88167018e46b4776834909be059c06381a11df11b6636d8ee286a3368c1a4d24502cf0bdc20480b50d461a841a481671bfa434436d8c2882cf0d2420482f7242246040c280b500b2059c1a8819d033e06842cc880b01521c24410872b02d61de4752435182ce0d2420482f7242246040c280b500b21a8c35086a506a206b40d585990e2236dc86886d90ef21cac41087090152383c8ef8313188e310c6e4860b1c611de60b5816d01ca0c4c6ec46d9816a0bdc1a481ad0b3210249089181030a01643bc86d901511c966ec8ddd081e1052388c0b505ee0d4436d8db686a30d4483d46978e1a20043eb8e851c223a4474a86c50a5e1524746435185ee0d244058409242246040c280b500b242fc1a887b103521dec2cc82218e2202a20b3c34908120bdc9089181030a02d405880590d461a840b3819d033e068484785991dce202c18980a90e122084395822121a236fc122cde309be3772110c6a30d423b9426f8ee10442109a0b3c34905ee061405a86a30d4209140d681ab0b32059c34b8db721a21b6c8ef83131c1e37243924e0f9bd2116c6ee4dc980b2383a6dbc1ab035a0d2420482f7242246040c280591c42376c6db80e5026a3a9a34bd2111d121b6c3bc45998b320a8c1528ec50db63b5a2ccd2111d0a3a2436d859882cf09140d581ad0692102417b92112302061405a80590d461a84054870910421cac3a38db721a21b6c36c816702d200440728249230637a20b3c2450db21c2c4078721035a147c0c2816706261a5c70e46d98e16203c3908707103e1cd40d682f724223a1436c8e109b6f376c7448ec501ca48aa392c7251c611de68de845b1d290916122907b06a3470417b8409035e45cc1a480b50db63aba122c2f70692202c9088ee7081246040c280590d461a840d4908f06260a8c05487070e12207c41087a70e561d1c85f816900220914124826306a23b9478590d11b6d0d4620482f7242246040c2805901521c3440087790692470405680b509be447c3628e3f06a1202e05a86a30d4244dc92c8ee51b92) (ReplayFast.packedGroup 6 0x36fa0b6c313054602a438488210e5605b2299c19103263b42121c6b10d5e06c42a4855d04850d3670e82a31c21090e35186a10d4a30fc6918d1f04860d3474242458e16203c3ca870910421cac74d8e3f048a3b1a204c1670d4a1024297c2b106c5103e0b382b10d4a0d7c1b8915f1c3110262048e771ce51026297840908a211542278eaf223d1026207852f00fa059c02c86a30a7a3abc29f85331dae307c20447258f261c86410879e881f14bc0b3840f08a211542279091223d103e0c8852f023a01f40b380590d621a8c35786a10a7a424429980a90e121c2c410880f0e561d1c3cf87950e4210242078f051b9e019c86884b51d3e1c942b0913501b2105615680b6881f1a8c0b3909100fa064402c80a90e16203c3ca84090e1220843cf87470e561c1c40f87a70a7a14fc3508e6d1dd2118c214840f08463b82207c11d00fa103c21684151b3e3ad4744440980b21022297c07d0d461a846a9874b0a5e3b447358ec50326019c868907b02ce0acc77b8e85054236ba3a5c6a30d42114c2278c788a5f354c08e81671c5e14cc482807d0322016405486a10d46434438488210f3e1cac383881f0de2064408e807d00b21a9473c852f0626311c0b8800500d604b43a584151ddd1d2e0b38c4f1c623b02297c6a10d464344033870d10021f5c38488210f3e064408e807d02ce1d2c6d586c50a5e151472d8e8e9c63036471849058d461a947728ee90d8a311c48283131d12396e1568ef69c5f04740b386a30d421a9438882b30c3a019c8688ef71c5e398418983f3184938be0c8807d054e36be02c80a90e0e207c3d38465046a08b47798f091d7e396c2168e131b5e38bc1be92029def1a84352825d1deb0b6405b4eef8d8a3bc26d5cef11d22104475a842d1b553b8e02880989cf31c24410872b0322047403e91469c630df40e8440f832201f42078e89045a097c7244d5380fa01641f384510e2214cc7188ed10326354a718c3e70e2214cc228807d00b206446a9c0a90e16203c3ca8408989f1abc358855d023a1a8c3528f0b1c621d2c2a48d5288130f9c1f483ed071e0e5c70791a51de90d262168cd2848b064408e807d00260e5c0b883130691047608e8e79023a313c122907b02ce1abc35282bd0db63b141af84090c510916122907a9daf3b1425a8dd91d9a03940c7813922a9091689b82449d5f059c8484c4f989e4702752c0a90e0e1c2c40f880f0de21e54035800707d137a615e8de8989f04746278ea49d331a940c383631c39313e62782af02ce1a8c122853d0a7e016483d8de988a21a8430e85a11bd139fe8af8eca9c1f1a8c35084269bd3307c1f64c4f87ce30ae388907a983f1e4440f82f78f4e11a208ec24502ce047405c80c50176031c74e897306260bdc5e091ad0a3e1a843528ee31dda3abc739806705f2374c5d685db1dfd0bde08e80bb018e369c0628e9d12e60c4c05c816700d21a8c329864b0d421a941f38bc10e220bdc77f85c3084639cc21f85ab07fa30aa5e0c065055e02da17bc3e70e223bb477f85db05ed25ce6d38eb51d191c46329864b0d421c4217bc3e70ca6192c35086a5189e39ca08ec24502ce1a8c08e853d05ee25cc5e088d123812f0635186a1048a109c8688167004a39b45e08dd31d312f0635086a321a2101c88f84551dc525ce17b86a3048a059c08e853d0d5e117c2288eff12e6234431449738d461a84213802502ce374c70742f78d4609140b3811d0a7a14fc3508427071e108c21482f70546064403e805901521c1c385881f101e1e9c3ca916308c646b2468c6a30d42109c1cf802508460abc05b80d32139047617b83130322091403e8059023a44e44688ee1096a377477780e50272454236dc2bd0db5234612282f7023a44e4189845b089e10344688eff057a1b62468c6a10d4a234435181670a7a25cc6e98de91cfe0be45d64973867e147c35986af0d421a945e08c1f071207344b98eaf02723bda6e9c2b3211d368e8dc81be823b0bdc1518191048a01f402c80a90e121c2c410880f0e561d1c3908da31dae374c77084b51bba039408e81391ddd3b5e6d182f7054601f40c8805901521c2c40787210e0e207c3d382451e0a42fc6e78ed71d3e3b8425a8ddca17f1a8c0b3853d0a7e3bf48e04f0580b237a4072811d02723c1277ec2af08d21b6276bc6a3048a059c29e853f05ee0a8c03e819100b202a4385880f0e421c2441087470e0e207c3d383130a3e373c0f0824908163a7c8528eafa34237826f4cee9096a37a274fc19100fa3b5a73bc2351df9368e17b82a300fa064402c80a90e16203c3ca870910420c4c1f4872b00fa368a6e9c3130546064403e85db1d5d368e00981688e230acc38842f78322091403e82f7080e374c73b8da31d3e447c22a91ac9d3f117c2288efe9cef101c8de84511d19374e35186a1084e0e3c01590d1067e01643528dd32422368c1308533055a02a4385880f0f2a458c74c8e6c9ba71a8c0b3853d0a7e1a84213838f084610a420391bd22c61e4440f87a708c63a3217bd12b05ee115422d8eec85ef44ac1558191048a01f402c80a90e16203c3ca872105ee484474591651d1212d46e880e5023a04e474742f7a256091489a918305ee09140c882ab00fa0164054870b101e1c846e98dcf80b239b425a8dcf01ca047409c8e769ba70aac02c80a90e16)))) (q (q (ReplayFast.packedGroup 6 0x25cc778874b18190d2612186a1016a187461580ad016204743528349069a097c12e826105ae00742cc84090e863592204c2f91bce08bc6e6434d8692090c615807d015a02c408e86b1069a10246128c4106261c3c6b2804506a70d4c04c470f834202d4350861d015a02c408e870f05f23564022874387e601d2387c1e100ba02d4350861d0b42061435886a30d4a2e8c5d68ba7043e1114206874300a21f6438780a9081e0fe484a4c4183423a347088e611ba2113c0658e9e984b1ac43528449184a0c4c5d18c4105f239cc6278d9298831a946f08c4f1b0930967468e611b2e374421682f913dd102632591e70693090c35080b5185602b405886430ca61a940ce81ab0692097c75a825d04c2166c16b801d184a01d41fc840909be48a47848e570b123b72612c07d023a35946aa8d7b1aea357c2078d6300ba0a9c22c842d18490d2612181ab033a30ac1f3834918f20c4c62080ad0162049c8a24c798d5e1ac42ae86a30d4a3a347088ee71d2215245f98d23069630fa1a4c1ab0d62067435080b50c3a0f9c05680b108920d241898c41024e0fcc03c4c4f885a2812620c6af0d62157408e86a30d4a42346bd8d751abe152461f4ba38d461a843528bad174e102c5d143498d5e1ac42ae86a31d1a38446cb8ee71d2215241a44c25807646722ccc6a513fe27a41a189ea8487090c35286a1055a09840118ef68a67466c0444243848641ec2998df9032a16646128dc48a6706440c785331bb2309625a87108dc71b8c10f4243848641ea5fbc9e9068e28021a9c44507f201d2121c11d0566090c5dc8d5a84870acc1a98c250e22019c84782b317ee047435186a51aca35646b7908d04853096159811d1ace2ee60308bf686a741ec03182b31db60acc031811d06a62fdc6ad435385660d4c031811d0e2212d45dc8bf71af52ee625a82b300c604745dc8bf721192ee635786b1096a15741598063023a2ee41898d6f17ef035c05b4bb98566018c08e86a30d4a30fc05b80d71af215146ba49739dda032c71146979d96032c70e440f823a357c0658d7486a7018c1a69181023a359c7458e6100ba25cc74a845b0d2e05241a98bb901510d4e7458e9508b6398402e870b0e1a203c40087950fae0d4c2078e9086a73a2c74a845b06a637ca5dccbb91d191a5e74589731d2a116c730805d1be60d348c08e110d2e2fda60fc14500e11a5e74a845b1cc20174385880f0f2a1a5c207c4b51d120e5c20783ee8d2f3a5422d8e9109be1a5a5fbc0a901963a321a9c3531d092ee60608d97008a46fa4b9c2b3023a359c06b88d180c602da1a6c34d05460a84735434d97723a120b3c4df1d7104761a68c1f023a25cc0b3471990021c620b3c34d02ce1a9446882b706c523461a681670d4a234208ecbf70239307e0b386a505760d8a468cdc911a12fde1a681670d4a14ba2ecc4570db63b1208ec11d02ce383c014911d0bb10d361a691c092e7059c8a048d1823a1c8a3cfc07f0db90d361a6907a881f3a542d58e60869b04740b3879f023a059c468834d081e04740b380650db62f048778dfd05b2485a207c40f02ce1c4403390ef08110d364b983e708a21c441a6811d0b324844032897302ce01645e090ef01b20b6490b8e031bae37aa5dcc2a71cc1103e08e8167081e1e7e8a08df8881f04740b388d1023a059c207879f0db645046fe479f8d421a8c4b9871121a2019c20782b30f3e0a8c03f811d02ce01646e985990e9602a4383881f0f4e2ee46d78e6e977325cc08e876f08161192207c6a1056625cc30e85a10f3e0a8c03f811d00b21a8c1f384510e220d342cc80a9081e1c1c385881f101e1e9c3ca8db708ca3bc4214842292e704740b380c711a34504700479f823a059c3cf9211228237ca464d1670de11e7e3cf82b3023a059c35186a10e22019c1f390d11dee46f47468e610102113c153908f0b3236ba3cfc0bb018e25ca207c11d0ede102c2074599832a06646f1913f1c05103e040805906a105b6745825f1c9904760b680c5018e3a7408e816d0186103a1b6c7850f060db208ec167023a05b406280bb018e166435186530c961a843528e9d1d963bfc4b98313048a310c62385db0c0e3bb462090d10f3e170a2ccc16d018e02ec06280b9023a059c35186a51d3a3b2c4b982b30626232405b440997ee2ee2121c31305f22e9a0b6d1c102ce1024157816d04861664121845708ba1e7e3518ef91dda234429e42438d46114422a844f0e96447c29e86db11a23b820b6c409055e059c121816d032239fc74c45998db241ea122c6a30d4a0c4c3628c4682db090c75082430812484408e805900fa3b2c0b68e8c84871024157806502ce090c0c88edb1d31090e3cf8409055e01f402c82430b3202a4383881f0f4e091483d86db217e3b92122c07d00b2102415782430b3202a4383881f0f4e41ec20482af00ca059c36d8efd0a923b6c7104243848641ec1f38409055e48441a682451da10d360b380590d4614f429f8de8848b047403486a30d421a947488e81062630947784243a0f61024157921100ca047403e816700b209141218edb1c39090e28f82431819091620482af0d4218742d0921100ca059c76d83e7023a01f402c80690d461a843528c1f069a38440548313048a30966128423084e0eec1ff4c1f9cbe384a482d20b037d1e7e2048167055e) (q (ReplayFast.packedGroup 6 0x1a0488c46958cd61a52388c05321a9166e336859a8be31a842f8422580ca0892111c0650445089e0328226865f1a9419744a58cde129227dc6a309f517d635085f489fb1a8c27e44ff8d4613fa27cc6a309f104ae031812a80e70184039407980c201e22cfc66d0b3d1676336859c895719bc25544a78cde129a251c66f094512a633784a88be71a842f945ef8d4217ba03ac06100e91a463358690866b1a9419a43318d4a0cc2196c6a506591406351850082cf101c0b3470f8cfe1a3a386c049212908a60328228823b04746b9470b823a35a2384c11d1ac91bee0ce806302864532372c07d01c205a236dc57900591b6636985568d2f0cec1464655809a0432321c53d08fa13fa1c5d2090e5d0e0e1c586b90705085680a82f91f7d059e038923f00e21a941ad82150c861dbc03882b122e61a8c3508a5f00e21a941b181ad02cd190e03891731bee01c432191730d4a0d6c3518e8305ae282412089c08c8701c415886a506c606b48b981668897012486b440f808e307a1f5c6fb0693207c394424580520f8a054c11d1ad901c6054807082db080484140a9a27e192c32a9141034e12fa038c16d242209146ff87230db637f402f8457072e0d240548df51bf237dc08e8d5b01aa48446f982a3230201940aa824300e237bc00d802f008a012c132834d1b1237ec6e280bf085e065429940a9a42246046fc8deb03161b6c6fe805f1be60a8c6fa80c901521c2c4078795057a01941f581e322ea088a1f5cdf523f637ba1a4c2451bfe05b490887230db637f41cb8457057a37e46f982a3023a356c8c0806501ae38041a48deb0c86011403881551bed0d2602f86a10316032c05483eb0e1509161228eab048a05b4207844b1d2e04746b780d524223a1476380650d661ac40aa824300e2390c1468045009609946cd83491d85112e08e8d6f01aa484403286b3243a1b94149804500e20554755434d80ca06740954245848a47021a4c44b085e26f2122c40f02da484403286b301b20d3434b8245243a1b94149804500e2055476086d906923ac236cc16d00ca103c1a69211048a1acc90e86e50526011406c86d88dcb0364157806505ba1c243724245855e4844032811d1afe09140d0908e8d2f103c06c816d2422019408e8d670e1a011434b470d82da103c908921d01b20abc359870d02da4844207837d1d051b9606c80650db301c40e18bc0869b103c06c816d00ca047436c8d730c8601141a680708db305b436d840f00ca1b643728643008a472c32586550981190e35884490c851c3614982dc8c8701943218709803a47ca383c19d016d190e3298643243a166c36d80d900ca1ac432a807500e2053c8f984a507f600ac1f146e586261b6c39f811d1ae21b941cb86db023a35c402f82a301b20abc90891810d421c1c16e920304c6358c0ee921f0e920fae40787951e1a0faa383c11d06fa35b2372c11d1aea036435886a30d4a3554224842d185e42340d08bc08db305b42079211023a1ac46b38e8d0db201240229129009638e42248d971d0e10b4749858914811b6608e92111ace0364032869780e2055474145d9824e1302207d1c1081e41ea2ccc3f30981103e0b682af0d421b6c30e85a1081e3b1c70e85d91d961a5c762805f072e0fac3c8881f0f4e11a42a78ecc881f05b415786a10c3a168436d9211230206442078e8b1dda25cc77082a300be1144372440f832205b415786a10b3218742d086db2422460420780d70e7e1c1c16e82630e1a0a8c38787090db2389c71080c1072e36341f592030f26382c41081dd0e8e487a36cc2a304c61b6c39f82af0d4218742d080cb017a1b64388839703ba487c3a7879b07d51c2613187088e2339441438da68e1f1b6c02d805f1bb606ac5e0470986260a8c39f819101521c24410872b0e8e3a9c90f470d8e7e4844708870d1d191c1e0b686db0e7e48448c086a1055e18742d08191081e190c329836505ae48742cd870f06261c4438387430e96389c0608d8c8e97032c05e8da68e87035c8bd473f88ae453a383c2a3032202a4383870b1c42203c1cb92068e231a9402f88cd110a07fc72447078546035c0c8806501521c1c40f873523e60074038812d03711c3e36d92111c223a348a9870d9d12032c02f839707d61e4440f87a708d2153c747440f823a359c2078d751ae20a8c227805f072e4652371c0a90e1a20043eb852c8b3341ec0b686db23dd116e33d908488130ae430e435380c2012403a43498d421a941898348848b04746b3908d048a35ea12ec6b30d421a948b5825c869b0554758425f8e1a02a20b6c16d2381090e02490a082db1a843528243016a06140b68df91bfe37c4040805d054e0d343918e0704be3ad412e845b1bde3624131803b06a614cc0608e0086a710b4700434d9be238141a6825f045e37ba1a6cdff1c02113c05a86a10c3a16847028711010237c408e8d5b030a0d4c060834d1b110d4e6f981e1054e017408e8d5b015208bc3858df71bde203c02490d70e7e053410f82f91b8905b683d816d048602d4350861d1daa39ac08e8d6f185608bc721804907e642521a6c045015a02c435883528693176c8b4416da0f630ac03e8243030a02d4350861d0b420d247378ef300ba0a9c1a68ddd081208bc0b6440985f20394153805d03c21b8a1a6ceed07ce06140ce81ab1c46) (ReplayFast.packedGroup 6 0x432e193835aa17f037c0728f4ca15f1dfc1b5483380b64552396c18f10661cb40b450a183ba09a490c509d85aa0cec84ac0930521099614c81dd04ca091a848c45f0b4a0fba847c1890eb2047a846c33f047e0cb204dc0d3013541ee8798780a0eb0d2c7dfd07120f24422786c09905213c2e0e685170ac13c262b2858e9e0b172c3434eff8da21b0277ec5170d813be628b84a2822f03ac0bd4111822e006c0884ef78762125a77ac4770ed93bce15b83609de311dc251427f857209fa1f2c3a521610f6e1ed801f07c93bbe36686c09ddb0e7c1ee4ee985c21d941774ee78f721d2a772c51308ee129272fc5f71cbd3b863da87e50b1a18e424b4edd8a1e0ecc21d4edb88ee12a276bc3430635178641187c50bc13b561e68ed188ea129a766c4c722013b2e06c8557034242b2763c6d30ac13b16170834705fd3b0e3a187db0bc53b0623a84a48ea31f143a84ebf87a6167275cc41b1c053ad612983329d63147c27d4eaf8ada17ba753c33f065d3a8628a841b09f13a7e1e690e29d3b0b7c1784e9b8ae200b274cc6b90c41139629184e49d2f1ee440d91009d2b19cc8804e9387921132748c81322013a3e36a86c09d1b0ec42c64e8b8ae215bc0164e8988ee13e2743c47d09f53a161688ef49d070ce43604e3f8a0e38fa740d1ff06d539fe3ed87429cf319142f84e7784a617c2739c6ad0c564402737c82305c646bc18e4e6d9aa21a1a735c2530659398e171831c9cc3079412d4e5f810201fc7214e5b902a1fda72bcd512201394672487ca9c9b0c743b98e49902a4402721c5670bc538fe23784e69c730adc19491dc9c63034405b4e2f8036082a713c51509fd388e2118427073e4272710c6fd0f25387633682109c3315cc2f74e13919201aa708c0450131382e0d180f102f5381e27990748abf169430945598abe1adc2ac42138cbe42cc016856f042538160ca82f90235380e23e85110a6a13e2700c161025537fe0758dfd833605ea6fdc0c1007a10c404446db8af61b6a2d9c5b10b66197a6fcc0d903a137de03f82a324610e0628c8444842b085481b437b87020dec3604df588ea128a6f9c6d5070d37c622986089bdf42d41794deb81a644ea6f4c063035202da6f3c37105b90de61bc86c09bc7488c0434de180d6377637c8ddb8f6211a26ecc1ab0255375e88583689ba7035c6aa4dd18ada438a6aac0471aa9373e0a6844a9b9b0acc16e4dc582860742383c0630e0d36fe28d86c09b6f0d5c05b4daf835a2eb26d5c1bb0e761b7a6d3c4750ed9367e2a7846287230e441f44d9b80ae0f726cbc5a121611cde37e87369b2715b42fa4d8d8e2e1bfa6c4c2e3062d36162cb865e9aff10c40434d7b8a3612926bcc6f11aeb45f46124d7385de1d743bf83689ae3153c0dd4d6fa16608426b6d1b71ad342ec36f428b85161b026b3c39d07b9359600383e89ac71ae43144d5fa41646da6adc60922b9356624981029aab054c8b84d53a36e48f40b54c798e321b7a381c7030109313e859821298830e748584c2f809245c2615c0e9025530960c780e5236d307e2b29082975b0afc05b4ba3857e0d7a4b9c7a708c5233685b8592910b0e741f04833a30a46da1d1c6ad0f060daa1d0c3a30742197a417c1930c1120b615f836090571d9c3ad482981aa209e0a78825808e45c23a0c741217604820a3c1470219208607281208a6701ec29946cb8d321b2a40fc677239d12f625e84be902f031c231480f88a6384a406c2a71d3d202634c91a2900f01ec912435d8d320d72349c66b0d25201602990ca90071a9486d48018312398a3fec4511c7d0bee03d82fa8ff31a7c8d847f38d3e474a3f8c05304151fbe34c910e80d7016403545e58d3617922f0c69b0bc1178e34d85e28bbf1a6c2ef45dd8d361772272c69d09c9138634e84e08b2319942c845938cca164a0b4c07d02d1022603d8088811b01ec046424780fe091a0b5c07d02d505c603e8170810b01ec04244138102104a1f4c05f07d10fbe02f83ee87db017c1f6421f80ba087a090c05b0241047e02d811e8237016c08d441181021042043c07b010d022e03d808a85e719a417942f18cd20bc217ac66905e91276333849c8937199c24d44998cce1262177c66905dd092603f82488d13198c34446c78d321b1a18bc69f062d139e34e84e689c71a74271431d8d3e0c7218dc69f06350c6634f83188d1b198c34644978cce125a364c6990d9105be03e816e8b2b19942ca458d8cca16322c7c6650b1d1fa633590ae881f018c207434d82960d323f3c81710191f8640b87ee8ed7205c3b547c1902e1f9a3a3c8270e8d1e8641387a08ea7209c3a9479d901e1f0238bc80f0e2d182640f86088f0b207c3ce47838f0a1e0a3bbc7850eed1d963c287648eab1e143aa47df8fc21f7a3e7c7e10f9d1ee63f087b88f4b1f843d247db900e1fe23ecc8070fe11e8e40387a28faf201c3f4463f906618fa3e2c8330fe51dee3bd88048f871dec3ed47b38ef61f123d8c77b0f611e3e3bd878e8f2b1f644014473900211ca3c8c8010fad1e2640087c28e77200439d476f90421e22356c82f0d591d2e41686ac8e8f2094356474390561ab2370c8290d5918fe404863e8c071ff430144738f6611ca00bc6e1002d1b7e36f80168dcb061c372473f819e01148b8472f80ca47ca395c66923c11ca603091ca8e47))) (q (ReplayFast.packedGroup 6 0x4cf600f8420a67715a42f1533989f61974864533780fa01fc7315335815e096c0158420a6670ae405b53318ca20cb2997c20304e94cb60f19178a65714d42ab53298b8e07fc2ff8f08a64f0abc11341078926041a992c02700360842752cea50006003c709532381d2006c01483e125220f7a1bec37d03ad4c860f18224a63f003c1f4531d9cb6440298dc56d0b354c660d6853ca4970784925531780a60452989c50726254c561d99136a627143c51e53118a2e1292987c0d90ab14c3686482791005060e07b8182975b01840678baca617153c2344e11819e3842984c04701d205140875307937a27141d989bea60b0794107530388ee13ea980c1a7022d4bfe32f83a125fb15dc01652fb8daa189a208c3930856104297cc5eb22bd43ae0f590eaa5ef45cc32f85ed04c137160ce80d11b894bd60218589076d4bce27a853ca5e315e420c85eea5df4bbc4d9820113894bbe0fe81ff13bd4bb600f810ca5d71a0c2dc52e983520d82973c25305194b967d18f1708963e6a971c27d25c3014404b52dfa3260fa2862c1d3218a074296ec5fd0b1948c633a856524621a2296dc5650b8a1a2440987e50e3a1a9c2c652d98a0e11bc24b52d78d8e41e488052d581f64702969c4f502f94b4632084c4a58f062496352cf841616726afcd5f03754b3628a817c9abf062406f8d5e86e30dc41b052cb80c6019c26180b125933b9429e52c7819220ca962c1892587037c8db52c1831a06ea95fc197236d4af677283dca57714542244e1d80ce00640118e1d1c8d4ae601c80bd010d363601c80bd1b194ade32c84a8a56b146c25552b380ce019434185be86ff1a0c262426b84d602221bcc37f06f14ac63e1852ca55f090483452ad80ce018c32c864d09894aae3b282f4a553194426252a78a3e447a952c6892547445417852a1a27e47c294fc4751df1059e09b8189037d04760b3811ca3a7474c646529d8a3637d287cc63105e11b3e34086cf21f14a6e3cb91932176465c00591b6a533159c2fb858ea52f15ac2cd4f3d8cb219342604f379e7a3cda747c33b1d1d4a562b2858ca5271b5491545c18eba0bd22dec5c10c9a16f2948c51b1d814a3e33686c09f1f04d47c7528d8ce61b1a945c41b0bdd423e17c82a7211d4a261a19116a50f0e5c2085157831e455a942c81325071d74177528184021caa6c6c0871b1a040a93fc42907c547862ff91e0a4fb14143654e219c42021a6b9c2e11ae549ee033806309813cee115822d1e7549e68e582eea4e702c4033806324e614f2347c6810d1d49de340927580ce018c23a84c0a4e711f426052719e8604dc78d526f825e3c6a936d26d026a04ec7c6526d9f2204c47da47418e82087a935c3470fde49a61b492678f0620f279ec22b1e791f7687987dc9e5308cc7945265846208b47f852638ad616fa930c0230421497e277841ea35b1af48d6525da2e200748bc525b8dee1e5c1f4800700d549662f585ed0b7144360c781912219495e19c832ea4ab01140678072a4a702bc30e5251887e13ce1cf841e830713cc0c1524f8dd645e20b8c4df02e120860c78820a12f016c0cb9096a49b034404b524b8542087a924c05508060f7a923c18f01ca04bc6a95245819e01d23a7c2470e9e1dec3095243836a3a0434645e78bce49061d68420a47f1d0c3ed85dca47b1f143ad523793be24ac07f8a4ea463204c3f2858ca4571a9419b86c0a45319d434350c58dae4312912c04700ed488e2b3858ca36318bc31891b0a443067c86a521f8ce61a1a247c639091e164a13fc56d1b2609fc2f7521b8ad6438a776c59b21c6015c77652178ada09342f852118a0a148c270520d8fc61f142ee520b877e0f44016424580360912904c5ff03fe0b2c13b5207868e0daa8fec051013d46fe33491bea3f7401c80a85db203d47ce2b591ef87e616fa8f4c0310a65479e07d82f2a2f70b941a5917a9eff09ac7bf51e183fe16528efc7b9092d477630286c8a3b3185c31151d585e2474e3b2881d2201473e2e59082a39b163c8e5c7d70ec1472617082f08b331a0c2cc51c18a2e3b028dfd0b50e5546f6409875d0e5546d61b18070a3671b443f451b189320bc43ddc7650f7546b670e82928eeb1f6c3ba51ab8e861f5c2c651a78fb6177a73fce7f0bbd46968ca8688a3471a7c3a3517b8d3e45ea8d0c46f0a4642228cec677233943de87b8836a3071d948c1519d85fe44048cac6ed1039464623e84fea31f00c4035922305f5463633b82e5068244328c5c7e7106d0e3619d82d707193b9e7738496a3131f943a386330b1d460e40e8688a3030abc8b251238d3217ec3039122a2f717ec1208823235e0c5a8bac6b50d5e45ce0f881f30cbd45a632f81f3219145960f18222a2c703641be82dca2bf108421385151d0d457604084590c11418e11e901c9fc704e408f4fe19fc215142a78fe29fc3418c2a48fe0a2ab0694194817aa2a719e4364515181b2453e0cf80b6a29b03648a3c1a1016d451615682792283079412c43158d3e0c5438e4c2f81aa30ba89fc831102142068408688a27311fc25983a90cbd447e031911ea26f159c2c95135885a10ac7ae512b9aa241c2709ce1307d144a67b281391e951a461818690a23f019c261511d806210b4043511980a6044a887c5b70445436e1588358a1af0ac416e4d598082356286ac2b7016d) (q (ReplayFast.packedGroup 6 0x20e43644e2b9d0241c270dc3d71bbf08242ce431b87920ffa046c31b011936f67d28faf0d8a3eaa59bc81523e10c6e369831a921302ac0498fde903f1f9c3fb431b8a2a0c6c40f486f8cc6199c5ba481f9bbe15740cd817b004e0084130841526bd19860cd80b68bc70b5c97d431b89ee145420b86a3067205e412786c11c9a4d2401680930aba113406c8908811b058c11f8661011a178c35c881f06361b545058a6d143a398c1a187710ff21dfc0fb836905860a5218dc407047e21bc36a8b45170e2cc411f86cd17162e241a1867306361ddc41e86c90c0e2e142b5916a90df2cdc334886f14d1207e28a8417103e36f474988e09b7b093c0bc8515005a0f5c226481f849e05e435c8515082e08fc203881f2041242602b8294920f1d1c40991f0914719a4437cfe114c9207e48488a31d9e241a2f1c08d0cc214543519061103e377c8aa85150d46101c6de823f166e11341d88e2b1b8247e46ef8e0b047e10a41318e1b0c5214cc13d86c1060a056c8b8886f23ea48dc2fb85670bc61fdc3e08201226d36f6351851509ee1a04737486f9b0236d402e8dbc811b1984437808c9d871a6c76151e98d321d1c409921e9cb7396c9145175898e28da6c2c4c719712276340865e90df13dc28a84170d46101c226886f1c5622746c2823f26ba3c0244ec86f1c56145422684f7082e1a8c44e8d859b0a19348b5d16b0c4a45142cd516b8d72187c15c916a9d93204c3434d858d721ad48ba826101660ab4016829501ea361244ece2b1b82377c70584070daa14cc7648667047e1b3444e8fe1060a056c91b8874913b0c140ad889c9d93101c11f8dc38cce278c46ecfe113bd22768fa88759f4e3e442a48faa90df14542268417047e05e4127886f113a2374764486f849e05e428a844d082e21bc1e483d710be00b2437c515089a1ae420b8dc30cce093c0bc8515089a105c11f8407079600b44378fe110e91eee24e87bb05e923761eb88dd00593c065b78b7311fb19947f0489d880e0f241e5802d113a23f447c8ecf8cd23f82764c6b91b870f8400c80571b864d22046d0611bbe38ac0464e6f8cd61b048b9827b26be098270dc2d70676386a715c01d0036098405a817a9bbf02bc0568261004e05ea046c5150d46023440fc66d103e1b026e0c0eb02290236330851520c21a8c214808d103f09ec31445338336075a046c1630d8219ac299808d0c520b5c5038a4f14ae295450c89f10b960d0c40f408da2aa382c1318e1b055a0984011802703d602dc08a819b1cde370401c80ff01fa023437f91851e02377a70dc2951c1b07941084ddf9ce23b247028dde8a671b0413185331b8f0ab43144533a2aa382c1308023004e07ac05b8115030a066c6e08e6f007214cc4f389d1139e0d2c76485491d9d14ce7128e2b1c36371c70680c108a6016c1538532a0c3198427b8515082e1a8c19c8179049e1b047269021a6923f7e016844d00ae370e16c82949b83370c6e085491b6139be6d28da90a92362a726c64120c136f66e18dc11b7a36d46ab84530182066415391e88cc313dc0b18515082e1a8c11f8407050210fc14180950126455472686610d6a21b49a48e6f0b3a196c326856b25ee0ae415a8a69141629b453389f50c0e0d2c10e90209cdf2cdc3348e6e966f2e0c59b9357170d1986351823f080e1b04330866d10da4d247ef81630cda198411f8e6f94d2299450585f71cdd4d7e15c86269fbf2e0c59b8fdf170d4d261258177016d39361408e4d2692167c11f840726b24d763348a5326b71a6c7ef8a4e9e033c042a2854f1c55455615b9155034a008405b535996de2dcc59b93578cca3f7a9a4c23f080e05e4127802d11fa22743348fe111f24ab42ce4fe18d363f7e2fb93489c9b0a042cf827d1fc23f7c7265355893218f41784e4d822a39343144e6f8d3e39ba9a4c5671d85393635a866709ee058c351823f080e1b54366934902f602c40cd802d1f2645cc3388e4d26aa4d5a726d3570bee283453982e31c994d5e5118a7d14fe283c1a1910121fa0c6a9a4c667049605dc05b81d71f2621bc9ab88750d3621f49a48878a6af17dc43a53558d36208c8d787c50bc618ec2b3831d14194d4e53f93518d324d263398e56a0c3018c03384c49aa335443464fe184fa13dc35193491fbf009c0bc82611f2f0ae43124f939f2615142a78fe109263e5a7c9cf9320c2151c7ef534f8ce619dc592534984fa4d243124b378d3e1a6c59b4f019c521524780534984fa0ae431486b50c3a21349a445e18d3617829a6c1a309894d2e1828eb696b3131c5ac4fb38d321a6c5cd4f9389263ecc2a38f9292b3131c2648958a69300b43419172a487133492150758cf641d2700c1ab1c0137de0c88df6903f1a7c40f41078082041a9a3c0c7261548c62e29230a4b7031c92d455f88be157a1bec0d906f94c562fb931484d700ec135525d855e49720b8c19302e135fe0608d7ea2a30ac48a8472d81ca1cb2272c50509c94d163698628901f032c40748078062201a1aec66306b910462278410a5e7069c97952d3834e4b4a971c0d325c54b2e8e092ca871b1b541c651378bee44da887c2bd221d4d0e1a387eea68306b441642fb81760bea8dac6a50d4202cc05880250d46109c8da508b8cc6422a0c1c1a70305491602292449c0f069c703533f8846108423b839f0951) (ReplayFast.packedGroup 6 0x17f49a98a7c9a0711f4145824b047e00949a684071a0612ec26186510c821a04974925709de3a0c3698b8f1a92131c6994d03948229c4334869b0bf23b0c3a586390f72125c1d883fb14612e6e3348e56973317e46814b8f948229942fc8ecc851700949a683390d4a0a2c77784ed1fbd0a2e012934d05162e1e36985111d06191c2f0c64109750a2e2038025047e0a2c78086671f664d342f08b87171e2e6c5b284c70ce617f472b45e18bc24aa47f086050ac615a49758b8c8bc32e642f0534d874a1082954cec3173317e447e8b6285172e4447e8b9881670fec0258402804b009405990d106724aa49a6802501660a2c416836105a218929a6c025067202cc868832d06621974174844102f94aa621383ab088311040d281a925524322220c32d066219449a6428b86721a9436a82d7051a0a44220828b084e1924014926186660cb40d2817c8167009405985150672105c99c817902ee447c74293a1040e0a32059c0250a2a0ce499c817724c24ea405993ab06c20cb29d5c3390a2a4ce4033806309ee4aa29d4c0250a2a0ce499c817702f2105c84ace85212a4e8414681e7065a0afc31253a78d36159c2fb93a5a16e163a942c2e125094e8e15f8626a7433a14016939f812a0a42930c51506721a9474782d7213a191c324828d052213ec196809502ee0d5493080b6a47f1a6c2b385f7247d42567429095016d4e7699b88589edb01f403d8873045216ac7b6539b8ad64e66341865e9d071a9474153978df6130a13dc27b0c4d17062e09100a72b146c9c9c3d309454e4604a844ca71f128c1cf802d01d612929c6c01f084d39263b986731c914e2e19d881ea71303ac08653878cc619945c853859bfe156a9c1cfe114e54e061a08e2aa6ff1db442f537d868e38aa9bdc179049e146c9a4802d01260f542265379834a0d7a9bbc029003e044a9bac0fb05e14dce339868aa45b48b488053719a624d6634184bb0cb24baa345c0ff0d15390e2fb8e428bcb0c3471e408d8cf60d1c3644025811a00942f29358a6df1a0c25d536b8d06170a9afc69b0ad219d438e90f8a20b44146c445e58cd208fc203936526d63f84527936526d6101c11f86691fc2296c9af91f921a211bc53a8a0d05c617942de8a6e8bcb1a6c2b486790bc94dae9b2935f23f2434411f936b14e229f453f8a0f26de17142de8a76a6df178c511936d868647c487e8d88a6d71b349af8620a6d31ee43f55367991a44548f8535f85724d7a9acc025011a4d649b2c42726c70eb41cf90e2a6c307cc0f2859aa6b308fc2038dc326b14d7e130802b084d4d7633984c71ca339445be4b37966e20da657c4c7195d4d6e092802ca6af196432684baa6ab472497bd1070d914b461e4921aa3eb068c078817ca2d7131c72b513fa202204c3ae87b526a943fe942868c920f1a6448350f990261a22766c69b0cd23f843a38ec314e6204c3168ecca1eb1d1c370881321e643e43445021939e131c8384ffba10e2df27efc68109753efe33f85b89f571d6c1774fa381fe24ca681c5691d8517062e0881296fb11bc90848dd805a0ba444ec4810cbd202e24080f8804b02347d78427075a0e7c44e88dd058609f416c82791c4616745be86b70d76202c68180249f271b24782c6050c41340e11f8407060a3e4c3348f051a053e4e5118a7f14d24bdc1008a5f0a463fea012c4270052007c08a839f004a08fc203886f1f4648847c94fa3884e0eac86890209e0b3f8497b8a649017109c1d583ad0d4a434440583250cbe19fc20486209017093c12592570ca245e4405862096fb109c1cf827d089923760468427073e0eb4871824f011a109c00f8211080e02348688faf084e00941d5839f0052007c08a889d06723c1414a84410496024c05b8b7d11b9340e3348d0305c23f845de4f9393c63f7c4ed89e513ce273c4ec8f9308de41c487f92109a0719a4451916b0d3619a450d8a25144e287c23786730ace43d49084b7d86721a9436990610d8248847d548dd86720a5404988dd24420674954925691bb093c125823f227e06bc19f9179060a23743348b7d26b6346468b8cf91a064b446854b7d8cd22df47f08a6514ea3e4c262867114b629cc4fb85231f7d2df65be8fa31f4208ac7cd4b7d82b647d246ec86f047e23745be8b87171e2e645cd92d18a46172c950513f8352408692b865109753c163668628913b02342138029073e0eb41d58faf0d4a101c0b1832b02fa066c810827d04f2388c2ce889d1e0a167422686bb0cbe44fc3388669047e4b447f08a6505864bde52d8a750a4649ac4fb52d1944a287c2fb816d8ace172c0b6513f94a619c453e8a710b9644fa782c029003e04541cf83ad0756101c22686bb0cbe19c44ed89d913ba27944ef8e3f1f2643fc782489d884e0eb41d5866b113945ae6388fe118d940860468427073e0eb4127833920420a54871916aa43f1adc314516ba2aa109a777c66b1ddd455600f8210a0430234213802902fa068c19583ad07560ce435290d108824082830c6d30ab9408681086b50cbe4184312513f94be29f471f90ff0d1141863418408a0434b443604fdf9fc22e0a7d7c6d505ae18a27d5c64924ad3bfe01180b304c1207e3358efe811b14540468e868bcb207c2f24ecfa27e44022f2c5690c0e1792749c1e50b3939be1e5844c9cc71d941784e4d8fb6))))) (q (q (q (ReplayFast.packedGroup 6 0x1f5c31f848d226d125610185f70d36199c24a53cb8bee1a6c33386cd14d6142c35687652793370c4fe53ad8cce272c9d689c2a78f199c4f289dd275b1b349e152858d36199c4ef8a6514ea21c44e2850b0bf61ab441187830eca1bb483b89f705c219ec1a392071f67023417f82f106d206d45c3c60d0c16037c963448984d214541458fb309121b645c38a70a0434a148384b8794d229fc4e4850b098e1a642ff93ac892b1d0c3eb875089133ecc134851505161b645c385670d36199c24a84c714da270c4fa867304060b846e187610eb61f5c31f8489226d12562fb869b275a142c53689c30ce6080c88088130fca1d7489b849505e92e1e34d866714ca29d44e2850b170d3ece4f18fb304d214544ef86d90bee4e0c33386e1102a40844ee47518ace17dc89b83b1089a188431480830c0a0b0c2ee875104ed4f0e28585e0a707142c4ee533d81a61892983c2b925f548362fb86e121e620543db82f505e218f4318849b0b121a228b5c66b252542e60bb90ef0c4d342e34183f309752e1e339881f8bf645aa3fbc60524190db633a8d0a84d30a2c5c3828b04d21fdc52b89d9137e294c28186ab0d4a293c2b3820306da0cdc40f89f114aa19ec8e7436d851609a43fb8a4f147614345268a530a061aac2038a190ace1b4c9a2862120c20b0c30281b106da17723fbc50f13ae2e1c2878a45269a101c3fb8a47084234e61d58fde8fef143c520856727861b4c3558d390fee371e78285dc84d30a2c1348a5713b226fc6e38b87149d371e2038a530bf61a6433486e10f82159c101923f0b1e18142e5933914a9344617090e0891f0b0c3124269a69a0a2c99e8269148a29fc4e4848f170e29c2247c6990c02080c1d9848f14fa2e3e33386e10f82164c2b2870f14ed123e34c90b90b8a2e3a134c28b170e09a222dc6d50c4110d62638b9a84d30a2c21a933d269a101c68893ab0d364cf4333934d0d4a101c98387430fb64e0c19b845b04d229d45398d030cd6207c53784ed09de19fc86483310cb60d5492785be88b7199c34d93ab0dc21f045208a491b8e27bc2b38203091e0b8422d53838d36199c9d587430fb61d1c41a934d080e4e0c1348a75143e29cc6818a6f084219fc1d685b913ee181404653838d364eac3a187db269a101c5238a41149248fc68184210c0a290c1d68fbea60f199c20389c513961b342f04d119a224c1a9a4c2031b870b841774d118d36199c9d587430fb6370c1348a751a0634445374dc38cce1a6c9d586e10f821ab43b28a410406370c9d68493226d4c1e9d589c5260e48c468889c6a67b26cc5c389e31f66101c4eb89df04d30ecc2fc86670e961b847f087a50f8210ec1349314a5574aac35653398d9a1882967c5bd243a1892836c1f7252d3ba619b881e9b8f199c34d8d330e861f6c3568765080e371c6818dc319ca1c3c6704dc78d3634cc35687651b8d3b3633385e09b8f339c6e1c20305e934ce2fb8d32921300ac00f89089a0715a430385dc8ff717ec2fc8a888bc33c1491f44358516101c11f8b870bc2340c4ec8a530d5626fc51d8a4f0406390c3fb87fb0f821d5489b843504e9340e14585e11a06143c5238a45080e08fc1458b870bc2143c5208e430fee143c4eb8d39902a43cc28789bd040641b424882f48bc30a2c5c385e114a608fc20388fd149d2c0677486ac95b32c042ff85fd15b12c06580860119c534ce2fd85f915a917861458b87047e101c68185e10cce4e0c53e45e185162e1c11f934d1a6617844e48a4514e218041d99231171f344453b45e1880e08fc3338fe11a064eac5c78ecd0a221782699c4071b85340e36684210056228e6e3825a8bc308fc9a686a5080e3a1c27b83230bc212ec32086830d821b4c66d8d331a722be42ff8d028bc3228c36985e10d812e1e99e8421005624261d6839f259d0a2e5c384170516140c761833912124ce40bb934910c642529a4c5030a160ce436c886d212924265c384170516140c7618339049e24249e3886326914f1e145850b170e140c19c8ec3082e093c48486d910da4d269a48e86a78b4f0c51d850d14994f0e287850b147d4f068f28368a77f013c04c4b87a69a0a2c5c385031476143436c8a4c970f143c2858b87147d4ef67428628a7774ee49dbcfaf06c14e8617093a0a7671fac3f687650f724ecc179533185860a32914c4c713e946c6263913e88831714914428b867200941458faf27724edc9a68339088144fe8d8913e8883110425d836126614ee605782d108420a4400f8098a76f197427b8332a76b181c04653b38c7a126a9d8c5f90bee33629d7c5f90bee33929d6c6670d5a1d2c3a38e570eca1ee4409862f0ce61a3483684970b1229d29d5c5f90bee290288ad1150d0d4ea690590e30b3e0eb4104802ca74307dc177428b85164dbe012936e86db0db43fd536fa6c610829a9c67322d54aa61cf84209e031b4c2888e829d8712140bc84fa85173ebc1454d178daa18a2688c47d26dd342e2e286889a070ecc9184b998bfa48c2145c23f004a4d34203828b08fa340c5cc88fd199a34642fe8d0b1fbe345a685c6690d321d1c40986730d12171425d86831a212e663348cc91a162e649b78d089a0711f4145824b047e00949a684071a0623f476184bb09861944320868125d2495c2778e830da629f42638a689d873f7c47e8669148a) (ReplayFast.packedGroup 6 0x17dc34d86750b8a1a2440987f50e8e340c2828d06903f05a44ec47ff8bee340c2e28e5a8877340c8a1843a8fd717fc3a347cda3be1faa3dbd0b724451b0e8bc85c2842f1edc91d416984261ffc0b482130f9a1b0c10b923a8d87084c0b484070d8629fc34c87cd0cce29a452f89c914e22df42ff90868fff42e4361c21302d2297c28386c28f9f15c474947cd8a0e142c68f416982d2084c36690d10c4209dc30e84270cfe00ac1d691790b7d1f1e28180248f6f19b43698e830a32108a398c6d30c4105a60b486d304261cb685084228dcf141c53146c38426085e012842282d3084c0b48217247518561e483fa8a4b19d433b8c0a893319d45cd4217842e05a221dc6070cf21b1a10bc213042e46849b74217842638d42858025042d09b62378488842f10940158029075a4ea477641698d36199c1098407087609b40b48525042e12642fb856714c2141c237861516fa138491f882317fa1b0c170863e8c2b17dc34d90868933349c283920c842f0cdc33390d1080e085c30a850709321b9c4e1468b85c21c74748461594b2101c26385670bee19cc36a910110261fd46e345e187663b8210bc6730d36199c18785e10a0e11bc345935d15ea17ec37088230ed61f1c3e28e3f1a061cb4698868317f20b8484283010ac6085c2df45e18ce61a6c3338d1d15de142c40f4525a55a1b542038ecd13bd126623785670ce61a6c3338b7d0a461f2c3e687cf0fce1f6c41d82df1c86423488b444183fe420a0b4c6d50cce101c92e89e70e6205a42f08d4c82d349742038a7514da0c3c26385f708de1a6c333923f11fa1b8441182a5102a1edc3e384410932138471f80fd0a42149430a816922de1ffa398cd2f1a522bcc373c2030b964e9a136c43b0d36199c10990d1080e1b9c13687310a0e2bb455b8abd23ae31fa55bc5070d36199c3398c7b0bee4d7455b820322d61b843e091370926395a63dd35d18f52bb6283869b0cce2bb490685f710461f1c5be8a6a95db11bc283869b0cce19cc9ae8aed0bee159c8b586e1092a421424987c11a452bb634d866715ea17ec3a38823106a1f1468193710c0a02345fc47318e621aac2858d2115da347433982030ace473a398ca610d36199c33987310bee159c8b586e1092a122c3e087e70926348e17691368e632bbc68e85fb098e1252136d2ad0e6209b434d86671a463fec5c44d23a6ba2772398d2ad04da1a6c3338b7926a62dfa373c40713ce1b9c540846f24ba1a6c333830f14ea17dc91f88fd22d61b8441182a501fa20543e384e11c7e11840c981690e621e541b686148dcf497434d86671a4634bc6948af3098e17dc10186e69ca3141c2858a588877084c94293ad0876084c72880252343141c52c4e518a16009221dc26321a20c3c203842519a60e7c72893af234234d421d8cdca3434ebc131869b0cce46847fd843b19ad46863338d2723423392728ccd304c60c3c72893b127860fec21d8c92a7870fec6554e518ce6131c72893c30bee12529e1ccd50bf212529d6c21308460094956c5070a162de2669c5070a1e142c66952858426108c012925d8a0e142c69150b9a172108a91dc909084d42e628c90b920c148be2638bf8a173109c85c8e22a41b1a6c3338d351606349c8ebc5fb1ff545ae34d86672419444e2fd8ab8a173007c92650a18a32155a7f0c6510cb616e2548c6050c491e8e06b925c8e070b8497782ee88770ecc287869b0cce48fc3a18fe10c1a1f5c3d19315087610e410290a101821c0a3a8c50b13e90c6e2b2867523ad0a2e170867d0c7d09b62fb85fb152109a62638b84842709a428a8ec3051609b418d821314550c6e13682690a2a0a2c352840713b20c6c3668eef137e294c52785fb04061d4218dc26d14a60a2c13689d9137e17ec52b8a4f14aa080c2b3867321061714528831b14553a6e2cf859b07ae3a6a3fbc33f22251d462b387510fee3a627d9c605091d3b9e8e582f4892b1a643398b9a863711f4685426d84d2145436c826c84ef48bc314426d851609a413b85151d8619b49498667082e1a94203826d143a288c51389b910b6142c34d85fb0e861f6c681847d06362882136c277092a09b25c7d23b0c51125635282690a2a3bbc761866d082e11f43408e870642197c2b892ad005a0f5c2cf804f089909b624a828b04d209dc28a8ec3042628e413687558a1628ba136c75504da1d862638a2e8eab1a64333840714fa272c2fd86ad0e861d943ed8d0314f24a5c0fb93c884db19cc880881d0f06204c3ae869917361d542fd89fb068e370c13683688eab19cc880881d0f0620443b3907710261d744e4884b138626d417083471f664df224ac277051609a428a8ec313aa084e28a86a504250c6e2b592970d06438c85983d70059084e1e4844d21c6471c32d831b00ce19b41e4844d21c6167c32c864d009e084a13bc2690a2a1b6413b44898cce3b9a13bc48904d2145414584950eaa09dc28a87550cce101c3b0866b0d9a4a4c9e18a1c8ec3199c2038879144a29ac36a92930a16191c91f84fb0c0a42e23aaca1f22d629ca24ac48904d21454145849514e209de33389e314d229fc4e48a7d0a161a6410185ff0d9a2e3c35683b10eaa18a422682c3010609da24ac48904d20a2c9428515080e4f1c9d68203279612542858a6d13ea159c34d866705c219ec6e187610eb6)) (q (ReplayFast.packedGroup 6 0x3f7e33b867517d932c62648cb09a0f341c266899c9f7f0b8433b82fc9e030b2c1b44b5996aa2d645a84ef19d9a0cb2292c6730a4935463318d5096cb18045b24ee7865e3b3617382e900593a9e33491029ce720747394e9d87a64aa2749c66d0d4a0b9c2b8865e99df33bc2fc85fb15b933be586860119dd3a4674885f90bf62b6a748cb0b0c0233b2736d2690d91396e0fe82ee9a5b1a6434e8d2c9c6b07f46e14dc78cee2e6a136c69d04d932f6352802d05ce4bfa212c39f084932de8f88c73a106204c31d92828a8318c493c40258a82009421148e98a36128a012c16d004a11d43b68a348a9703ec7604541804a150423b8e350a82009423b876d0e1e371a2a0c0250a96150233fd1cb1e11152e0b6802508ee144c27d876d11d2105c76186a50a9619fc1ea843f005a0b9c63983b111d211dc3378abd14fa32dc65e8acb0bfe48c269cca710bfe2722639c17706723a149bd82908cff34bc012416d82da009433f90d118e634e4212467f804a11dc0b6867f1c6b4d347ef467f804a05b423b851309f619bc36686a50d820c843b68ec31a5e0f5423b866f24ee38d433f92fe9c6b11dc6e3c3e51fbd34be2898ef09a433484284850519b93486690850d19ad34a618483869a47148c9a14d1f8406084a68eca6b0a0a298267dd0c921b20cba67bc9dd0a0a276a1d6c6510759321e331912b180d31fe337851b252531ee3318e5682db05b4211816d004a31ce28d8af71be931b650d850514392c063318e6c8db3145c36c4af7873e109a579c65b0659297e872910082db0094289816d0f9f19bc94947c18a2611dc2518ee5073e01541ef461581f647222a5c4770a264e4a0b6c02508ee144c2a5939302d9152e01285418a2611dc95484a28a5307dc2cd416d804a11dc289816d0a52279453989cb0406128c77283b101f6297a294c16d0f821f3c01284770a262bcc3b68af70c2a204c2948b010a9615342a084cd1dca3f94827815112412c0688086731471185630a820313752bde23b876d146114a636c816d0f821f3c01284770a2613ec3558af309460ec477280fb14be080c91883d50cde1a942948af7271e15dc17393988c2b144c23b861495e7144c36c883b0a2611dc2518ee5076203ec9778a5f9dce44da30ac7e50eba44dc30a82f48f9f009423b851314be1f3a55ec68325fd1f3e36c85c48f8305b43e78025156e11dc289876d0cc61a6c37087c11462128c1d892ef226d2ade2fb85fb138923862fb91128f9f00940b688e10cc634cc34d86e10f8220549a6851308ee101c3e7923f06da181425183b1226e4d648cc48e1804a11dc4708a5f8eda2752470c025109a11dc28984fb084200ac00f938e8c2b0ec407d84a882db05b4012851308ee13ec7618417067205dc23b937f26f64252294c76d11c105b601285130cde3c0423b869b0c2a19a40b693af11fa14a464386e121e61f04100913707622f0c25482e123cd23f6523850d14d514a69d7866906721a6c20386e110461d1c879876b20ee1dfc52f8a8113fa29cc43d93430a520b841a3867b21c2159c47e8527210a0bc417f836b0542038c09781b71065297e334869b1a8234d45fe88fd04260d1c11f81f7266241aa0b6c16d0c29207e10082ee82db00943378f01103e1aac361867302da20ee532850d1481207e33480250a260ce423b84fb02ee1a6c20387cf0bee23f4370823f21e64eec772832d01f63a723e7c6690d364eac4fb86e105c243cc17887cb81f63b92374c6e923911cb62868a168dd303ec25246c394da14345244615804a144c4f3938708ee13ec3378f010b8a05dc4ef934d0672101c91f88fd0c0a181c11f93b927760cb4328865b05ce1b0c4f045c593ba14344eb44e58a2611dc02b805309510eb629187cb106e13940b4d11702c63a9a012c169004a294a109c6691601009610986152476185401286cd042638d4868872d0dd209dc213802b075a1712374d3390c3a109c01486e88e5b207c30a802502d2084c868842700560eb4396867f1f7e16fc30d91788e5b42e421d8669080e4ce4302872c8f8f0b2c835472da47e343c6368d0917d62b8c1a391228c2b185401286cd0cd61f1c74146158426108a22dc7cf04b5009601282131f5e38d4868845b084e00ac01483ad0c2a1ba619b80b506aa0ae40be83308c2b18742e2c6d50c520b6c39785c50ca216fa2e2c337016e096c1ab832c88772bcc52542178dd21a22012c2130b8a085c10981690b8a1cb4203883b0c2a33ec68d8d051a2614142918025087617ec574483b8ad6438c1e184268c2b20ec0b4821321a2101c52f8ab70a0a185464e4ab78d5619cc6798cf70876340c2a0931c94bf084c012923a907705a410990d1156e0f24653472da6c610922e2c2130b8a1b4c39645c582d2207c109840714be17dc2b385c518d231d46398c6b0a4610ec6378abd0c0a20ea55ec5dd22864a3241dc21321a24d622e2c5f70cd21a6c41d8a4b080e43442e28abd15e714145264aed868e35ca55ec669247e18149ac4ab787f6329a3ffc5f72102488a2e2c5f70cd21ffc2e28d151a02148c2828809068e2fb23ffc5f719e633f467b87ff0c0e10ec2a0923e94bf084c0b4881f084633d46878d0d18da33fc291850514be19cc33486cb068e2faa52fc5fb004a2b8a41dccfb1a3634142918505104641dc9a18bee8b8b) (q (ReplayFast.packedGroup 6 0x447c29e8d2f0762225c6d383cd11322e6445240ab90da50f4055911f0a3e1a043388863107e2114424850b098e3b3c880834b10820cdc694486390c6018c0308021003204540ac4863a23e06c428f867110c6142c2638a5e815721b4a1e80b10156018c0308021003204b4266811303a63c62a1ec68110f150ee28984f8a8730b941a082fca86f45ac0fb823f051939ae19c8e6aa86b39dc1298af2a58b0f3490d525b88a2496a934c12f258917762fb85dca2d717dc8b54e518a3649a221dce510875488e2fb9222975b06b45d652e786724b9a135c0bf04d549be288926e988f1a646234c558d3231529c3c669270d47b633191eca5b7199496d508f80ba423a886c18722193c2e36b8f0aa537016c94d5433806e01aa709c13524b642ec4008013000a384aa18c07d22ad50be02491108fd719943f551898cca4622167c2d5059e02daa16c5090dc150ae02a83dc9d033a04344542985664532895d12b27d12e3e5c78620995f32bc6514f439f523d0c0988fc2a84f148c3f75425809601daa11c64f0ca203e2a10c56f078a438a136c50704d9507e8b786f2a83b147c2ad541b8c0e2dc24aec34312b950660d6835ea82f15c4103859aa7d747e49f585baa6c34d8413053eb8c2e186c1304c8fa7d6323aa0ac5710b35504e09280f8a04740147a4822d20455046149829505a2098297bc34325ee1caa663c4cd198d4f7630c93fb0c4d49be29a8e86a4db49b4791926f1e2d2af623a8abca47b09049ee923d0bbd503e17193fea7cf07f49f34c558d3e1a6c62a4c478d3a1a7c623540d878a11e42544c358c0217ec61a540b8c2e17c2a04c6312211409630085fb18c9362611f8d88913b1a0c44e4fef86864f9a7bfd0251efe3fbaa03d2530c49501629e92f3280706b41975401868e0d0c54c53ff86860c628e1d2d916851c2e8e1870aa7fb054c18653fb855a0acc2f853f98ada4a5c30b91450be14fde9298622a7a715b42cd93d3195b015c8714ca19942131c2e48caca2b302d48ac4d7f807a35fa881c65b03ce440a8f4c1a31f2b03c40954e2f804e38ba7c7c39f0059309e61384c718453c7633191e89e333c747ca8f8f1e314fd68db800b0c113ede16b82949e4b131c4b74f1d9e4a3c7409d8fb69e4b04bc0988f24a6b70564031935aa7e70adc13053f19c1e01c29f7c3ab083d1d7e3af82ee981344243f78c0889bb1dc438e84dd063121be334886ea7db19ec76253eb98ae0d0460753e986860daa9f3cf0120f61caa9f2c56d1d5e17d40f293daa7770394963482b9b8620ac7624bd597922f342638bd497874eec5e153e396b640845eb53e1973a1eec68d526586862e8279ccf391e5649947f453df83fa09c61658270a7bb07f4395504f835a130a362c6c5209d4f6e2fa861904b14f6656284c715854f4e2b685f5246a166a72bc6630a4a395a9afc66326bd3ce69e98f38a7af187431253d5857a088a64ed3d51302133464e53d58996131c4c150e58ce6439296bc67325ad2f0e610834b1785414681c854f1fad26264c48ca48d8b41443629038a7a708dc1158f32a7a30c1482953cf9e8e40c4118901ca7971b249e586c6a79b147c59b53c999864f2465353cb811a0d0c5d48523174d06be09381ae98bf131c5d24c5b98be31642638c5aa793131c6594c098cf230229dcc08d27721b229e3c343062d25d61a089749e7340249328f38a7870bac1d04ea580be3a9260ac05502252ede60a834b176d4eee1a393b986862eba9d6c76b106d4ea607680ef0cbd4e9e9b89009046a3ce29c9c47f075d4416395834322094e3e17182e117514dfe8de91f0a3334664046537b843a438269dc21d1a7535ce1a08d72a6e308cc11e8f32962308745884b37966e4a326dbc3551b6d388e71190a892772b0c265893aa6df0bb424d53698d0616ea9aec4c11bb212ea9acc403016645c265bc203196d4d4e5b4850917014d4605780ad06c117762b385dca63b0ac41b04d198d321a6c68c5315868e0da297fc3b1246144de89b92d8a5fb499c36452ad8e421ea2942c6d5071149e617084a501f63a9a2a0c5410b1d49de341865f0aea4bf2934c3c7088949762378169902620443e4907702d2138a220c5670bee1102694c6d51022206c83b87df222e154c19f81b11a513b3e3398ecea47f0cfc1d144418b96110291dc3f307f548363a9877ea3cf17fc2fb8b0a8d1719dc3455137a6d244da8efc203239d475e1748cfaa39f080454b51a7a4661c8420851a1a68646668838dc29c9b39348b5c5670bbd45a6352916919f51ede34d87b69a4b1a7434d8d24a2871d0c2b391a6a25741ec17845af843a16ba699c067016d10e62a2843895b334cc56c509b8606426a892c69b0cce42dc98a51238a7a12fa889c2bd249d440e87180570415439688090790d91436623f83f1075d42e63319350a12b18f472d508da416438a843c057224a0f72779d0c91de60cba842c50d0a162d727fdc6990d36353a7f2c68323dd39ce9758d2d857a45e2669c3f3080533361708ea6998b0fcc9754b6599a63312573c6771d2e4b62549ca930c0217e45734a93999a17ec56747fb8ff62d945494cf3803a00ac1ee4cc599e614342828cc499e7331c2848cf299b71a6c6964cb19ce61d9417786370c62395a57ccaf90bf217ec5694af999b6180457c4ca18b9232824c4ccb11311) (ReplayFast.packedGroup 6 0x19bc499898b0ce60bb4a2f8cb70ffe26144b5893b130e094ca054933a8d21ca4499848b09260bb446889a29267124424594690e52192435e94670a3e14d4499892728be47c40b4891ca8d71aec76354698cda19bc91b54678d761ad42ab48c9919221e2a29c5ff28a50bb62b286750d124b6c40982ed0fca1642a32c4512127424c43c5463887e0f8a5cac66d0cd62e545394e21818221e42168e20a58706549615461818e50ca740c6bb0d6a071429c855a9b0b009427c47b78bee1eda655c6771d01327e6558d85193d4ace35a8277135602da93dc6410c8e06840ce84be9a03340426689989d9719ac3378a549347131c26589a29a27295407f89e4972b19b43378a4f098e29924d5c6410c8e49ea47cc6bb0d6a23e247fd4290c4123e69a28ecb1d8d1ca647c87290b8e172c68488ff13562346320864507e616e432384bb098206ac35a861b28ca23424d5c66b135603fc5ca48ff8b8e172c684866b14f219149598cd300de1914320864707e613042dc812711fd34263358a36994b186c31148ff8c3602da394c66d0cd629cc47c866d098e1724265872911fe28c403388f90996172433686b50cd619bc1f98ced1352518429c90ac91ff1aec33686b50cd619bc47f83f30aae33b247fc66d14611ca63368a310c8e190425d84c10356018c35d866d0d6a100c05987290ac2268403790ac91f319b432286410d6a19ac337864711fe343447c85c91a12327ca31946691ff191432086b50cd619bc32385c70b96344c47f8ca507e6519e26085b9097606ac30d80b728cb18a406b8402a8c719b43378c9f07e63422a30c6bb0d6a072c2b0545f84024dfa2d7c67d0b5d517657493270c45516e1a0906906d24cc611f9330a8b31a7c83543ab875613c421354579c4e515698084f8a8a7080c2a054519dc23b22a27c04d013d50f6a1e8ec0a89b08042a0540381aa074a806c34b0cee17240dc919523e13fd60d394029fdb11f49f74f378a2a13e20dcc21d03713cbe7f68f371e5d3fb67f68231045a3fd27f6cfed046e40320dec5490379512e14c825e996f19cc2ff8cb6a89319bc35185130d81511e291928ca88b1afc1485443a7e20e7c038414788ea3b040a384a295cf131c57354418ce61ffaa1fd1c10a2e50f602a84a2a86f0d2c17283169c3315cca0540ef81d603bc27d4c898c2e386260ed0350b52403a5dfcc89183a0d2c5df52678316032c11050318cfa0874a1c4ff19fe23ff4818822b20393fc67f88239045e40227f8cff104663fa2903d267240d507e0fe81ff17212a0e5418b1d03fa2a8a541c20103fe2a0a39bc0bd25721cdc0e05271806a01aa7e1d271028204d47e153c380620212981c5170dae4b2e0d88560828f03a402a8146a54f45cc12c52a389ea13ca942c4d502f9490614e915aa38b1bdc3c484cea36b00c4035518b880e13e2866c01b2199450e1728318a20f069c0bd50f780fe01f47b750cd80520f7a482c02b00524f0a08dc189120a046a85bc12f1eb13c663c787049d1f012487182109ae3299c49681b5144135a60658d709a8b27d410e8a669a5307ac15a91789a3f011c8664113808e044a676cd311a12131c6a24c73944e29b40da8932983f244c27f92a90b39154623084550aa10c0602d805d0601243e180890f00b635a257dc41b1c4d2ba615e82268a832ba4316854095d331cc3444ae18cea307a345c6690d15297e2278464928b1a3c56d85c90b962b5c56a8ac112830fcc341856b24364a5c1e891c50b7d24562ba83f50b7d1b1e33a86070d8d244e32c924109fd243e17e8301032a46da486d18b2211242e32e8651097d23d647a8941098e24fa47bcae915f613244a248f5899a132c57047d38a5a05ac8b787d28b7715cc2dd48398fb220e2478c6050bc523b624084c08fb7159c3eb87db286e163a475c33b05ae4a12473c0571f1d2396332914291b7018c77380f1005920ae33d882a918316ac2d39046917f19ec87b87ee91773524459c5fd19d922c63758224915700cc07080c302d6507c03548a988564bd2452c19725852266228839090f3115c1cb83e886ef03840c3816a86df0ddc1b786c08243065c090486d89260ed2429c56d0be12126424877e908b144c98140b1831602c20ecc6f700d502ae2b98e7680331a0405581d910da214c43c84cd098e008400c8899021a4b2c422489980c6018444bc30502bd22368838c8c90fb4d0c93393e890b70c1481d4853a87a4a9c055885b0ce24404408907710a64d0c43e4887880e17ba431c5eb084121263b8883f85c60c620dcc2e505f902c606181b9237201aa055c681015620fc455868111820b8443689150d3202c44758da7223e4b2c47b853d01f6143469783cd121a17f4753483f81561a0c327886d016220fc4248913117e239c34c8da7223e23d429e850d1a5e144c1e6890b0bfa49e2424c64f0d0602ac41f886311d202ac341883f10c6212445888ed10da236c28688870d3219343008d1f21c62392431c84911da1a64458886d0c82193c43188db0a1a223493c84a12595223646d8601110f3ebc4434863876246d41e9851b11ca48c42ff8e8f110d212643680b11b4e447c965853d01f634bc1d883cd10920b8443188f125460db2431c5130c82193c8da850d1732243c34c92790c023a3c446484991662e6445d4841a16e4b7241fc0b11152)))) (q (q (ReplayFast.packedGroup 6 0x37846fd82871c9e49ec03586f50df21eac18992fd1c950c4e16b828724f601ac37883491c9e09f471b811b0cde0b443cd87b1101e39549cc83ef08520254235811525a614fc6d98ded0dca4c641898e4087df0fbc72c539989aa13d49cc8dec87df107c869842300560e3c7238e19044611441f785a91c6549ee335927aa733061c33788ab1b664d2e02681149bf7098c16b82d11bc200dc1d8811b0d7619bc2268dfb1b4a363c13c8e75235a01ac37c87b1101e36a497e8da1083e135427a8d87030e22ac98b8d80a5fb10ac52f4dfb82360b5c13180370cd647bc7278dfb0dfe1bd4035927b825a17928f7c8071ceb19bc096813b2232355a6f0c0370cd6382471292031b1637ec37f86f500d6372e096830d1c29046e33582d7060a046c16880270cda4c9471e9179045a39926dac66b2695355e335830d1b7123e60638de08247018c6dc411b85b2006ca0d807505ae4e6401086450c820b4408d80b723de1ad431081230c82191c2db84c082370b5c18882d1004e088c16b82d900364e64096866d264a037401086410c921af43238d571c9e38cc05b88f91ca6049c93d84bf035a372c7048ff51c82032c2a782f902362ea45ff4d5785ae0b4416c801b2732355ca0d4d779cea018c6da4d57804e088c01086410c8e02dc09384bf25fa35541178e6482a305446bb80631aad506e16b940b8cd60c146b553cf824603e2960c73b25814e668b892b6a6d719ac035812d0476179297ec0210c921ad432390ad0356069c07c52dba40a119295bc66b061a35aa8d6c02b003e46b22ddc6170b754996419929b1e8f004c1f44f2b9e563ff480e822d1e8d3cae9328235045e3caa932cfe904763cca914d3271a523862199c333034a0cb2903c1c50ab13e8e4968a5101fe27824afd3a7279d13ae0d384eb02fd25764ae895e9e633e8c4f34f2fa20608325d4c343068e2ea2716c0f502f534167978f311c5a34128dcc34724c930f65f88c3d068231d2798cf2f047208ec1178f30a353180413a51a58bfa2b02895c0d7220f012c03a50fd9dda0f6a878c43d09d213ca7f3c47527313ca6331906a9e4f41c487e90689e0f49bc0e94effa40e4d0a76fc3cd1be93b4e1a191209d973f5c09a8fbc9d4704c47d24e7785c644aa731c6b90fd138b611a823d04763f9a6f2d19310f1377e21683509a0b3ca47934c2f8d7e1ae41e4844d0b3e2e56900862897230424092815c96eb146c1e992b71d7d18c691187ff0fda18c47314b7385260a5477f8414965b282c2858a0695c300a42418e27220e13e24d5c33904fa0ac486481a5016d267652a850b14d5266e35589998b9651324c3c50b149d261650485051415260619c896f049e3bc24b7c02d02f23b9a4b5c50d1415256e014825305d2364c1998179083d25661ec8dde92af094c19c92e710930a4c394c0d30131138e2b882071d7d0dce1a192fd27d1052e1a1884927d1018e3948ebb09c6018c0a5927b06f905a62fe85408297018c0b48155029604b4394866b1afa37947518033018a01ac378917d25863b4c1b9830492a312d41fe4949840229d249dc6772306370a271c06302d2073439483118cd60c1475d42ed887e3b8a0a5c06302d2052c3948eba80c751ac03142cf972207fc54a41c1970607fc547406380c60bb433589dd098e2792058c20103fa2bd2031c1c102d20c44176872900c651ac1008b9480c703ec0ac812705c219ac0b083050202018c08c812d059e131c9418769016219ec54040b186ca19b435e86b501610b3e17080fb02b204640b082cf0cee469417f833f09c50b3e170866b02321aec35a8a6b0ab6138c28f893b150102c617f833f071202c4167820c83830bb40b483110e520702271c6b50d7a19ac1828389024e018c87740b19ac238240588e40838319ac0e0853f09c524ce31d82ee838303ec0b0866b060a0d94080812d1c5a35f4061806b23720702271d22913f90bb633789f10e52138c49986450c82192435e866b0cde191c1768b75097619dc28f8689102241dc4a48b77222e0d2c59b8b2d0c0a0cbc19692f31a5217bc9b5941b16e52526337866b16ea0cfc9508b7685db0bb4765493f9c9e153c70442ed85c205a407d831102b219ac0b083050e52046433b8689102620443ae876705fe0cfc6e188eb03fa19b433782ec9267138c0b480fb06220564031811902c21ca435e86b50cd619bc4998127060a24fc6828b6d17d219dc17091a505fe0cfc878493f9c5a151c783493b867e22fa499c16901f60c44468c4b502b1138e29f831102d204b43948e2d1afa00cc06191c500d50c460b487290d76190435a86470622124c75d8edf029a158427183f90981138e3359175145d0c463948e2d02d204b43948ebb029a379493487270f66133c2a78efa85db080457141698e5205a409e8e2d0e5226ac35e83110e7e30bc06a82ed24f6074427182cf0529138e33692ee86231ca40b4813f1af90bb66178e5882d305a4335893082d31ca433686490d7a19ac33782ed129e25644aa89530926122c248894b12b6519c339851f0a6a2544468895723e24a8496d881302d21f244a4831109c50bb6394946905da19bc1008933133223444c049338c8a192435e866f0cea0db457091a9102217dc2ff82e320ee266c49f896f1cee094c302832d133a0cfc8a942ed8916124ca3487290c8a) (q (ReplayFast.packedGroup 6 0x45cc1304e0985f23d6a6fdc0c9018a376e7a781551e1d36a60c281a9034a3d2c85f91b69b4b02b405a8da51e9636a48bc801d029b05348b84da5815a02d48bc801d03c6369409691711bc23c3a6d2cd291eaa01fc05a9179044e016c0568da902aa3d3c6fd85b71b4a3dac7b28f631eb60a9422a80cb0a9e376c9334dfb816a36a40aa8f4f1a523d5403f82270b4206147af8f63019611441f692650f2e0a8c85d8f5b236e069485f4da99ed236a47874ded8352413a6f0cde11ea11e6e393879b07d9379e0a08f649b5336a405a91789b4b16dc6d28f691e1e36a60f1823b1ea136960f182bb003a05548b88ded1ebe3da46f4815b1b52379c6d24ded8aee0f9c9754dd58bca1ec439347a3a43a3d423bdc0d90e0d1d06227839308250e4622887ab23260e420aac0111ed23d640aa82431ea208e43d18f5680233d4c6ea877b1ea100360ca805b05f2002c8cb86dd2376004410f400b801600343a04821852e0abc1588f531eb6078417c821f229620826f0c23b1ed10b367b1845108a60b347af4c0d88a630326eac22f1ed1373e3d587a7230a4fd26d9c18b053a18226d8c07f0546465a6d6c5a91ed136a60f581e311ee3a641494da59ea2368611c8f569b3b035c7ab8d9984723da26cac19f1bf1364606684689abb117c1f6474f854a1d3a3ccc3f9220d1dee1218f588eaf08cc7b4422184423da22afcd5d0f550b3625a8f6684430a7c066845100be08f411982391e1e3d647a98f51048644b47a78f5b03160b34848838f001e0e5c11083511ec21dec214855f0b9a1082166c7571b2208e47a8823d1e1e3d641218f4f04663d4c8968f5b0316033414f82cd04c6114402f879923261e548cb855f00fe17348758f549b2308f411982391e1e3d647a98f51048644b47a783671eb51d5e2d284510eae35768c983ec9aaf11447b14c519ed208bc7a88dcf1eb105360a68f5898173c0483d8e5a82271a6c0894989993a2622494c9251252131c4984943928626463008990977f17fc2fe8adc927b17f449e4bab88ea12fa55fc4cb099a33fa555c23d046e401254dcbbf18a20d04605497f977e0d1c1a18baa92eb25d454d8aab06962afa4bad40115520d0455a46eb895a12cc375496792ba25d44bf495d92ba259a6aacfdb1e4604e47da4c8f9786323a684cbc318bf34241a18ba9068e317a684cbb7098e30665dd834b1831310e5878afd098e2baa47bc5b715d10cce23e84be86270ce4199415188a623e2091c8f511ed046e093815c81ff245c4df80ff1365044e34e869f1885018e0318fb1085e3d8a031c43108563d82011c2d700460c4c03192b71aba05440118d6b00c7044c189866b05ae046c18681551b62018c714411b9d6e048c089c313023619bc16c8d550226053c70a48078a76434a1ffd18524d10c4e08d82d7100e0ffc337811306250ffe1ff880705b2342420781231d6d34260d883ff100e046c337815b008e0452403c2d70046502a189c66b061a0c4a2f2c4512615008e01183ff85ae0ffa189cd5700c63ada011c31300450ffe335830487df062408f431384763aea011c3ff018e0c4c1f78279235a008c16882d70bca342409688071b223674a1986f90f62119422984511b5238748a64d918bca0c4c1f7866d00ae08440f18d91046a36b2403c66d0cde10a44038d8b80ae0f8a403c4291b3a10ac6d08dad084238648c082351b2117961ff831307de09e48d6802302360b6416882d704c636546c584310bca04b440345e58cd617926c5c0c70cd619bc8c7812d061a44646c54d95818e19b4335866f00ae0f8c214918f025a0c3460a8d8b9aae04c43838dd487ff0c4c1f78279235a19b433782d704c6362c1ff805707c610a46d28d8f8176463a1ffc3131b4a0b5c6c5826301760ffc8c74d8b8cd604b41868eb287ff0c4c1ff8da49a1319ac1868d9887ff10a418983ef04f246b41ff84211dd610bc76c45e5861a3ab21ffc2791c32460473882351df50fbe1898d8f05ae0fbc0968263100d0fbe33585e486270ffc03383ef06260a1c13e8e3700fe008c02c811b0cde0b4416b934b1b6600cc684801d012a01447228d8b2852443c72c8e311caa38cc9b5818508a60a8489e4d8b9c6e19142f88e5d269a115472583931b0d342614382d9013239641ff806707de0c4c143802302361ad416b8d8b0c42114ca148e5487ff0fbc189828700d2046c16c82d71c8e39646ca83ff0cda34246e5c5cb14613656228828700a23b8c6c5c66f0852119408a87ab1b661bd4019936a9b0f10ac97e85db0f521c8420943ef850e393a189c287018e393a011c2d105ae008c06180bb1c12480c6c540238626046c336866f05a20b5c13180231c9e3b64712920304f2015c73a8da5235a49fc8c740238626046c16b826307de37840118e1f23de3672011c279235a1aec336866b0cde0b5c131805707c610a422480231b16372c8c740238cda015c10881e303b6008c3378279235a0f8c214811b05ae098c73a9317231e36546c88d81054200cc03586f10df21d143d8824708ca37b42e680a51b0e109c26a88aa9bdb203c6d481a71d0937866c7927b100d1b9602a811487df0c4c336866f050e391402883ef073e518a1f7c313050e391402882d71c1249ec08d866f1c960fbc0358033022a36ca1f7c44f0df21ec49a38e5286270b4416b8263006e) (ReplayFast.packedGroup 6 0x3c9324171826e05c20ecc1551e9e153c7b24171831232420a6c12d025504866c18d810dd60892050c03519263d3c11b80d91ead018e2b6859c801b06348ae400b80c63d7c6ab800d0552018c7af814d1e9600440508f571ec6002c7a78e1306b1002e006800b1ece0084050914d1ead028605080f78eae3d4a006c0a11ea6018c7af814d1e9605c415480f71ed616ac0068f5b0562088207bc0a11ea605347a5817101ba0afc15c8f5b1eaa065417c879e8143391c2d0814d1e96016c14d82af1eae37ec0b882b51eaa01fc15d8f5b032a465c8c9806307da3d7a005c00b1ea60534031851f01423d3407b802706fe0892005c14d1e96002c17c81211eb5002e0318f5f03b23dac2d5814d1e96065c0b880dd0552002c36e41218eae3d5c0318f5f03b23dac2d5812100220dc47ac4121829a3d2c06e82ad05623d547ad82f91c9e04820ecc7571eae05347a5819702e2037400882b30552076441986dd05aa04b417c8f4f1eb60dd46fc41d981423d34014802700fe02047aa81d91ec10b563ab8f57055205347a5819702e2037441986dd216e0be46ea8f5a847b17ac3bc41d98bd609840bc8426814302847ad823d1eae07640108011029a058c014801b06c63b3440540a1847a02847ab423d847a3dac0a68f4b00fa018c7af81710042004415982a9016e2ee406c8f0f1e9e3d8c09a845122ad02866fd80a11ea605347a5880d00c60b520eccdfb047a3dac0508f53029a3d2c0318f5f057e3d6c17c8d5703b108f60318f5f047a08861108f56847b08f40318f5f01423d4c2d5814d1e960ab44108f54847b0aa40508f53047a1d5c7ab423d829a3d2c0508f53047a3d6417c8da51eb508f6031823d1ebd02860508e4684bf0d949a0423d88be07660a68f4b00fa063c06e81710db902860a6806302c6028415e829a8143508c7f085b90cb203e2031c0a11ea6018c45440a180c63c3c013872f0479018e03183f301420534014825f07ee120425f40a1829a02847a540639ec605347a5802100c607640c481951e9e3d6c8a88e411ead07660318f0f074e07647258e1e80c700a47b290b1029a3d2c0b880dd02aa0fe40508f4f1eba06242a78807236e3dac3938e050f621f0c7ab8d9900c507660a68f4b02e2037472a91b703b220ca72ac14d225108f611e8f569c97009c22a8e4a9c9f452c92541d9a176000c0ec4e4ba21e3daa723c02704490536723814d1eae0abc7a98c51115105367208e47015e006c0a6422184423d8a723c29b1c8b3d4c7b485e9802208cc11a8f5706b32ee478742d59aae3d7a154c3a71ec505c60b882970537009c8bc4171852e008401380111ea60a6c1508f571eaa05c4742825a82e33d4c1508f55054e3d6c16a83290052008400d8ecd05523dac0138d831b0217a40b88f670902237425b80f882e33d4c1508f5505523dac2f58f61054e3d6c16a83291e9a0c3c14d8f57004245447a78f63014e028c06e854909be05c4958873285ab3d4c14d8f5700220a5c1538f5b004202dc1508f55004e43b416a83589bbb3c3c2a28e411eae3da41d38ddd24e23d4411a91811ea5377622983a71bb93906787823d847a3da20a8c54502a130360c68c0c9c6f0e9c0354e2988aa0aac8cb4e258f56203a6ccc54f074e36647b38453031a387623184291bb6434a6ccc54f074e3da46c8846b08aa10a47b590d31b3213c47a88d831b0212cc859910f1c1308cc7a94063874e3d8403190a49c0b00441598bb89bb713542964dd5857e369600883709927030c0a0806a99234a6c1f4425f9ed2097c1d28f61073a3d741c78f63088e018c2278f63074e05547a78f650a9e324c23187ab0f164bd47a8870d2689097e0aa8f4f216212d47b28f4b04be3d4c2db8f6b07de3d8c403c455100d0fbe0088297053e0fba403c18900b60e9c2a78dcf08d10fbe5dc8f5684bf3da411782331ea21c347ab40a182aa32447a740119eca36947a98f630022114c7b381ad1eb606ac7a581a11e9e069c85f83ef1ebe113c7b083a70a9e04dc70287270f6211ac214880680233d8c0c280111e9e02847ad81a9034a06b47a590bf1ece32448db87270f62203a050cf63074e097c05080111e9e36947a9805d030a0a9c6ed8dd51e95376e6d28f531ec60e9c153800c992304dc7b240a19ec60e9c6d28f5300fa02847a681a3034a3d2c0068f5a802336947a980111153387478743a7818e032c6ed425f8b420fbc7af8f631b4a3d4c05a8e251e1e05547a783a707f23da47ae8f650b4e153c7b58e0907de3d7c7b18da51ea601740c288a91922097c30487910f4e118c21490d309aa14ec2968f6699230fbc7af83a51b4a3d4c15382a11eb63d540d281ad25f122a67b18da51ea601740c280b51ec2018c1c984630f561ea43d3878b0e421824454841305420a6c7a885cd1eaa3d5c0f2827904b50e9e0aa8f4f07de3d7c7b18da51ea602b485883e5003e0e741d38f61088e01cc0409135025a049c7a5908f1eb606940d68f4d0a023d9c26f8c909c4b369470fcf531c3b08d47b44e0980fe02047aa8f610bd618721f7cf6307de3d2c0d18f4d00fa06146d28f5300ba06747a780cb03523d6c1538dd5835630347b34da98f5611a21f7cf651ec611446d28f5307de3d3c008819b033e3c3c7a68f5b018e20321f7cf630196375409b8da51ea60fbc6d48e089c2b))) (q (ReplayFast.packedGroup 6 0x4cc4524e898a263a227e1c07b21ed3f0623a943e89bb1a7c26e4abd8cde2af27dbc061285d302688b8c089c9b17dc72646918d9a1a42658c66919613ec62fe91249f1b17fc9974f7f86763eda7b5c5190ac105b62e6816c9cdf02447374f69866e3b9a7b3c20d04220794a224f6581a23b8a7b1c475287605f27b0c0d101313d7e02991109ebb02f40dd4f5b821a044402a8d2e9eb3099c9e14f5789ea109a7aac2b90bd639827a9c6d321410aee15d82269ea314341d984c728a137e69f491ff1bf119f633e81b89e9f0cac9cf8ecc9e9b1b5416d86289e970b5c6d68fb69e87042c1e784a69e37093c8644f19877a128a2f0c50f0bc13c3e1f9868308ea12ea483c663120d3bf60e6855a9df715942d74eeb8806052426147a38cde1e8a76cd1ff27d13b2e1e9921a828f051c2604c4f89ca313a2afc33b0daa157a762cecb1e7d3ade34184c09d6717dc2ff8aba9d6319ac3408fed0cbd3ab62b9857704c139f61e490e291ff23fc3144e7580fe4582738c477238214d4701839f097a1bec2ac4e5da0a240ea72ace2f262d393e26080e926b904d67ea8fb9026a3cca725c35b1fad391e88582fc9c8b19dc720c66323d538de1a58ab29c5308042c74e1f8d3e0b9438e4e1388fa3a82395c7b50cd24dbc38e44958cd21a643a38809092a1dfc2a3836a8ddf19cc171872b1b621d7c3ad85470ddd1f5e22884648e8700f41da8f19010d163e33487430d5a1f5c3b2858e9c1317fc10187e50eba163e499858e9c0b158c31691dd0be1379e10d865915f5150e1a190b91d2a3b3c40e85431bcd37ee17186990d7e129407d8e770a9a3a9a6fcc4cd1d2937c61a186731bc24424767883d0a9a379e3c193e89bab22fc41a883d0eba1dc43c18dd51919378628f85431d0e058c0a54ddd8cf60d1c17086690d321d1c35686cb1d4e1da43bf87770a463b146ead3e9248e4ffa609cda7182536c68de8e94886b142c21a4dad841a48e41084da58db617d26d0c7e9060936762288e129b3306240dd4d838c3e1b02455c13b1155360623b841b28ae12a26abc3c90b3d06060bd8181034e13e26aac08304ce3dfa680c027005633cc74d83e09923113428a8427088d314636b922a983f434c1fe4bc186820d2c6304b01827a35a48a48d588c671b84319858c8eeb0ce4129895b24c1177e2ef8775062d2ba6204911b0659268e19d9448931b51548c8496981d6066c0be496781a22576026809891cb1b4c37548e38c0217f457748a98bea49441494833898e2c02410c57b0435203602480769017094c19c8292900f1b4c83e47a38da63bf23cfc5f711c91d5e334906a8e2f322470c90d324b11bae35086c08157185c05546dd8c3202da2dcc633210515d62ba83f50b7117a601492ec8bb7268c68041319f823e9c0988f408b6f3d0c2db8f8d027e3c6a2dbc13902663c5a2d5c98d131e131c4c945a5a7aa17c22afc2d7070914c67e18d54891f11d49ca43ef8c9a3a7a1f6c71702050ea698d8c1e874f42d471a438b84ae482c6e8437fa86e1fcc123838b02d50dc6120943686b33ac4767434d868e3c0217cd3a1252d0b562258628859b094c2fa42b5805a0aa62bd82570437106c2fa41d98d6e11120ccc453033218220b8c2bf229d0556075817c824303240b8406592ba259c1a3834b12d100d60658df08023111c86885150899002e0058011015e3d8c7228d571ebe114c22a8f671ed616dc090400b801601947a981551e1e44b46f0400b82aa3c3c70f81d91eae3d6c0aa8f0f243a3d4401a801100163d2c06c8f4f026a3d8c0ca80b900b234a47aa8db10dea38da0ecc1551c8102860579178801700440aa8f0f001603647a78de7014103de2a485308143002c0508f53264e1a0c07b40a18022002c06c8f4f03b23d7c25a8f67031a3d8c2298f650a9e0554787930f014202e402c82a9056a0fcc5e688e304350ad65fd88730437086c30442a99ec607647af8f65096a3d9c0aa85a11bb9076605091671ec611446d683ec81ef02848b38011001602bc0aa8f0f1b06360499385a1249e12c47af82cd1cf902867b2801102aa3c3c00580651ea61bc405087a280cb0554454400b9eae03dc008815500163d641a680da8023076407b8011057a123c0ec401180ca004405b41d99eae07647b442218bb61d3a10fcd29243a0a4a0ecc1551e1e08d411d87a31ea50556008806102aa3dac0ec82a903b205547b58061002203dc15e80b683b3088406b8f571ec6087c7af84510b4207642af8d9084433da41108f53056a02bc2f442b5844205547b58061002203dc154d0ab1ead0a6e0259170844305545748f6a843f3da40aa8f6b1c0a3d5c10f82391ea1087e1108f6902aa3dac7028f57043e02bc8b28e0884433da40aa8f6b1c0a3d5c2db8e08843f018400880b702aa3dac7028f571ed20af470441559ed2018400581550b42169c2d28f531ebe08a47aa8f63074e115410f8f510092078c016838f073a0e947ae8d871ec1087e6ce8f6902aa169c7a98011178236820aac1551ec505c614f919682ab3d940b88f5f074e117c0aa8f4f0abe17920b8cf6900c2002c0b88f57046608e47a98f510092078c016839d07523a3a0b8c3ef02aa3d3c030801101ae10545dc8bc11eaa0ac47a9807f03c231447ad805d1e96062c17c8f63043e0e9c8dd8e28801f11440c4813702e2) (q (ReplayFast.packedGroup 6 0x27745058a1d2512483ca07485790ae3b9430148578a16215c77289d890af37c47728b2c900b0ce43ee9301100a29b42858ee514ad201619c8a130676289c40289e6907f16247d348058d3e01dc3fc8663104646bc0b18289107d1fe67318a8106721f74980851f02c6398c19d80771dca1a64437899d0e8e208c41a91af142228941a1940927fd1f7619c8e0b06651c8e4f2872313cd1f066f08ddc8eb30d048a1472393a2150c4e9460d8cce4e0c3a3460b8c060d0c59646039432142c50e45538996331a25ecc6f0c0e31c21acce49281d0a261a08c1684f714d42ae41ef9db23a5203bc07705120ce419d826306b607bc13d8359140228142be86bf09aa1ae4570932b0d1e30bc4e882e1140e154c6e182f103ee12f494b8a0f0c06284c50590b108361e141a3917520b6401482e45538eca0c1c40e8c57279241c225ec2e1142621645058a1110ae0d1c8ba919d21ca3b3c9be819724d2182c30681b70eb10d6613d81ef06720cec35f835b00ee0a2435c8359144e0d2c50b932b0d1e30bc1828c5b20750d6613d81ef06720cec35f835b00ee0a2426a834106b212f428f85350a522924617868f2792216a294c34105ca37549a144bd9d0e058c70587f9214e14a21acc27b068207bc14484bd06b22d8429a90be86b30a2435f855303de1a3c13d807708fa1ae49958c2f0f822e245ac83588aa72e2c1538b68897b279c13d81ef0512275c29f868f00ee11f435f8c2f0f822d6427d851f268620dc40a907113c909ee19c89e913fe0cec4f58339051201dc0f7827b13de0d0c29f86bf15c2154c61784bc8aa7147c3478c2f13fa2f54767427b8d7e1ae499589f483df0ce439187dd03de09ec4fb85f708fa154c4f1889121423a822a9c47d13f627a420d8ea115f60d0c644851f02c6503c7318777107a3022153c5351ea507be3ee8723054e154c2fb88050a3e4d0c41a88370eba1dac0f789de900b1afc19c8e870f8228322a9c47d06721afc4f18307141e1f042a984fa854f1f74391827b0d7e0ce423e841b1d422bec1538c890a3e1f049a18e63106a20dc3ae88150ed607bc59a836d16711f76391827b06760ce423e89eb143e28042fb87c115f6288a3e0c67b02c61ae41a587f30eee20f47c947238e4617dc53a472384f63ac423e8ea114fd09ee1448a4906760a2450b8289148227bc14489d7068e0c1c6e1858704f6154e28f9343106e1dac0f7427b851211f435f83391d0e13e470584bf214e130c340934d04f618141ae8a46860f0d1c33d86b90eb61d7483b877f27821b22153c47d09f213fc28f816313ee4d0c41a87710fe628320f7c2e11b8649ac0a3c22b21c101de23e86bf06721ae41538da700ee3b040a3898d0e1e0f9203bc33b060a0ce419d835b00ee0a9c6d3847d0d7e0c1c20d81ef025a1c8c2518ee51eb650942a993231d891c8e91385f713c61f7453f9051141d07be15386bf06760ce414480770d720c1c20d835b1b4e11f413181ef1d82128c847843f0e46489c2fb87c08fbb2f0c6a747c198ba46e46604723a07640e47c087231fae053c6c78f3e8e47153c53285f714d107be19d833906b60194948880503de3fda2a9c1d51bfe49ba0f7cda7244a3cfc3598237045a40bc80793270e5e07b40f78fe6860f11f4a2b9290854f11f419c86bf060e3b944c680fb0d72423c6fa83bd0fd201dc144833b0aa643b41448339148e281414489d7148210846468765103a0db43ad907705120cec2bd82510be20a9c30285870e46386467547238ce61b2497b834b1769154e77280fb1eb603bc28f8a470aa62da459f87231655154e35585530f821f74646875b20ee4a2450b47dd92da133461847c18d56154c33991d31409154e4ca8cdf18e630e426685530fba3232183c07706721afc3e083068e472d846fc894c860f11f44c68181219a12a20a3c681028e1c8a153c2e326ce4a9433b8be480ef1afc19c86b91a5e0f1403b941721d90a8e15382a3200d01de35c86bf06723b7c69783d307b21fa4144833b1dca423c7ad81d501d20c1c49180770a6143b6760908f20c6006600c9274897b11f47438e0b09790a2614484291d6242fe23e83390d7e1ae474384f91c16130c85f934c911b223494450bfa16a4c6a85bc3431d9d42d61428628a15749bc29a8dfd0ab9428629d90a09f4f4a2453a428985123ac629d85351062428244bce850d72189a418c01924e50a26418842908fa1afc19c86b31d0e13e470590a712163ac444b83391c16447c850819b1ac617f419d8289060a056c91b8fa70866002a850c6b9277909ee35c827b0be1225e19c86bf1d0e382c853847d12160cec27c86b31d62370408880471bfe225a418c6bf06723b94214847d131a1f0425190a10a3e20c2850c6bf06760ce435c8e8701de382c6ff8f5b09860fe46d0815ea11f49bc29a9384906317f419c833b1dca03ec8478a0d143e277c1a18c8d0d1e1d6c4188a72a11f17f453a4e158ca2192432b865d1c2941f632d86510cae19748b993eaa0f70d2c9aa4181830213fa831c109021600b27aec1871eb917862fe85e09bf306d46fc48ab830e22aa007c0cb001d179606585e49fcf19bc7f34ae1882e2b82828c5cb28bd413e1189062a00b115c943474188561d024d1c6d5134515d634185749fdb02ec8da469785ae1a5a68fc1451a3d24563418914914b) (ReplayFast.packedGroup 6 0xc1c0a58746860f0d0417281658ed21dfc40991ec82971d743b88e1f1b8641a42b185830baa07dc11f8a6514d21f742ce40a780420ce4131853f0a8610d43678c4702ca1f9c1728341060e03ec8e0886f029619dc18a857f107e1d743b88dc320d2450c0ee80e1221a0dcc29487d31496029c248848b09261cac1bf85d50e8d0dce1a0883f0ee2450c070875d1b8641a40ee803f0cee0b942d1871327d23bfc3c184d709ba0dcc35647138d7e1ae40d8813d0ab6040c28f8713117e45f493445a3868220fc3ae8dc30ee241a40ee86770d7e1ae4248846f09261cac3a383730362156c28f926b04724a821b9c5d50cee0d041b98cab1dfe11842d1874e87371afc35c839a8aff1ae435f8c4701f64704437814b062a19dc1a082e514c6295c248846f092615840d88cab06d61d7c1d1877f03ee1cac2c385630b3629d218ac6bf0d7220c44f38677068220fc3b89069228608fc4ec89db092211bc4ea8747062a158c2bf85d513be278c87187dd9b260efc1e4841e829703ec8e086b90d7e311c4f28a8100ee04b4437834105ca19ec3ee93e902960dcc77f877f0efa1e0c3b8907714c241a426b84dd047e1ab42e78e0514f91f761a082e50a7e06c42ad851f24d622fc06481891abd0c1e0b284350fce0d0417283390a861b3c18389e505e21d6c3ae90770ece46bc3bf906922864cdc540867b1cee4ee49a193ed24261184152813727750c1e0b284350fce1ae435f86cf1012279c2b081b1060e1f7241fc6bf0d721dfc41a836b06324a22418c677068232ac34481b11022156c83b851f2512279a404c34105ca0bc43ad87650eba1d9c40e877f23d91f9e0b283390d721afc21a8a130737155c28f92cb1dfd0c1e28f855682cb10d419c80210a861b3c4f48c4713fe0c1c28f89cf02ca22344fe4165939e14fc07d91c105c621bc1a189f310aa21444fe89f10ce64a24265849108de03f40808835106e20f43f3875d0ee21f243c182ef09c24fa4909839b02c910de21b8d8e86bf0d7c15893a2900b0dac8ff91f08d871b0c87147dd868639dc1b5877d20ee445c4f247cb9e62295a396c24d0be51c46014801f022910d6396833906761f2c21a82e1173d10d619d8339004210d43e591c101f61cb43ee8c471d4e1c4460d85fd182630423e5c33b004210d48e080fb0e5a1f7417187ca8e4708fc70c47118e461acc35f833b086a1b3c94f91c11dbe505c2cd83c511ae418c1428711101a0c347f3822512bd1f2e0108339188e0cec35f8ea70f96287c3fccedf14291f2e2fe87ca8fbb286c28487cb9012285a391c4350c9a49d439147c1a1623cf2396c33b13a51c8e8e08fc10d7e1ae439190cf0ac11c8e32684750d7212fc29c93bc886b10d418346c39d1608242cf460ba82e423221ac0210676182c51386cf0869182e35c85390d7e15840e5860a8c1b1254950460b8d72182c03090ac8c170cec35c90ad00ce100c46b454d85a2189a2a1c33906761b3c35c86bf0ac206c42ab851f0a8628042a68bb1175e19cc96b91e52459153677f8a128a8706c42a1854d068238ac43e8a808a9b150c4ff90b713f9150e4f58a2720ea289224acbf705130a24513834b13d50c660d8941c82cb032418c831702ca07746d544359436286451289d326e6247a183c6bf0d72155a03bcd131261008635c86bf26560cec19c8e6300ee11f435f80210d0610d424a854d0d320c1c305860d0a8627a493c896b1009150e6fd85428c1b128c1d889e113aa48c476f89de8c170c1c2a6833b00ee10d44e989eb0d3211f435f872d24f10c1e2a6833b067210d430583071439182e2a6833b067201dc7318021092a1a0c5c28b31201a2c6a183d38f13ea3b9418393748a9b1afc19c847d00ee10d44f38a1313fe1a7c93c86c31b4e28e224aca8114d61afc4f28a2509aa1f2c50887c113f910d601086830ce2398c19d833900ee153421a86bf0c1a1f7424a860b0e451f764ce8a25142237744fe44958d32125428584c71cad12565038a191be21252391c6991786342472b460d93ca1c8c26389d88a9b0ce450580210672398c03b86710d0610d45358a67201a27d221aca6d150210d424cc69f142510d64f3843514ad0086731833b067201dc23e86bf004213ec28f860d0a9a2a0443789e714da284c5138a570d3e142c26384350e8e46fc6a884990c5e20d40fb8a7b09124a5c41f454d867601dc73186bf0c1a2a0476080fb144e0ce453689e7142627fc34f8c8d05120b8c33b8ea70eba47542a690ae8c1b0084731833b0c1a1f7451247cb8f9628423eec6bf08fa0ce473184fb0a3e284426a87cb93ca14a44fe460d8d321afc23e802109f6147c19d80770d72198c30687cb0c061d1c41a8f0525191f2e306833b067228043e587dd0c1a0cec4e982e30ff21cb639688099b4e28523fcc69900ee3a9a3eec60d06762872306c7dd0d321afc23e802109f6147c19c807713a24a241a18835101218342e289d91b4e27523eec6bf06721f743fc850d0a1637c45038805940a369c50147f98fba1afc23e802109f6147c3fc928905c642dc41a875d05e203ec2488ee514991fe619c8a0a8fbb198c34c86bf08fa008427d853b0a3e01dc3a38835251a20c442d4021867201dc0b187dd0a3e14ec980817b00421fe433188050d32215c3a38835251a216e302889690af0cec19c86bf10ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaf615e81e3111a4c8244bd063094d22468fc829089071214241802c911b0124108856b1d1d0af644682bd265922360f1932107f20124108859725d521f622a846890d715840d0855690cf4c5c372859c90b7110c7714857809e084206dc1cb01b5214634c869f18ad21362bd82510be120fe7518f3e905f0ce41298290892b01f4417400d889e032c0068972864f06941938e2c851312541448a1289c3159410084e0906315e42bd9062901319bc6df47f9866e0cb23f3d07120f202323eec5c70b9629e23e9c4c71589028605080748f6f07fc8e7477d80960f8a1b7c16324de0dba392ca550a1e291a1b7c7250efa03540cf81d7056e0afc0a486a306de17c42f984e909da193425f477d81aa067c03080b68e4b058c06a819f1e0d0dbe15f82b71cf20dba264cd1b0992350238fc35b1d9a3bca389c1a9033a37cc8ac46efa17a3092361c07f0532465a33fd0050e4a21e22e7c6d30a3218a422480d30b21168e3619417241513ae12988528307060c98084eb0949164622492e1088915fe2bf8ce50c022c0a2bfc5ff0bfa2b6a2a1d1e7160617ec6a4452b8bfe17f44a2452984024a042e3867e8a4f17a499f45218d7242d494b44e18b8e1642248c2c31ac510e6844840b087111b633c8a8086db0ec42cf43598cf2148c88443159c8e0daa082c3411bae40c2053c6650f6d008601080a70032398c53040a78d72029c00c81050fd229aa082c6b9003204143f489e4820b1ae419d8339003204147318305142227f41a0835b150240fc29191a1047249aa082c7e91449006618a835905c61a7c08280210d7e11b400c880906da27b476f8da7092214142868a3c8923369c75389ef0bfa27da1b6c105062a11b400c8021014e10ec8d88359101227c200cc46d062a04140538021067631b424891b1142a286418a810506b2029c010833b18da0b8c34f8ea70d7e37d476083bd1b4e00642708c8d0eca2074171869f1d4e0cec50f908b0bfa0db4831897886db17f42fb836d18ca318c1288e1889c32ef42fe8bb48923029c010833b18da11b418a81050d7e1fe48d88a1888db029c19d8a1d062a04141ac80a7101227d221ac6170c410dfe33190f486b3029c19c8a0b00420ce40538985062a04141ac837f098e281a1bfc339227e281a1acc47500420ce40538985062a1afc504869d1406369c76f8a05141a17f493c89e886a746e46164315814e008467b833b0cc60ce435f86b313a627444ee869f062a1334263891913aa276476081091bea369c76f89d713be17f43a387691b4e275c1d884751e8621345cc89e10b322af44e7811905be19dc1a082fe862b0ce44e8833b13a61a144e783050cee0d048388811103a1d9c3c1943906d208cc82941b781aa0d4a082c1b7020a273a0dbc105067606dc4f541df8cea172434441b781f6029c35f81b71d82077c0f7ca6d098e295a0efc0fb0d7e3b0418a80210686077c26386ef03de148c52541ef86864a24950883d0f0608e490941df814e04144fa41b7862a0b8c34f8663014e008413181b706fe21ac53683430ce607bc85b8e9521ca14ac6d88359030e204c40e84d70ee21d1c26e8783062e077c2e792130532032473a437f8042029c18a81b7020a0dfc4ff41b785c6219c4348a5914c60d0c0f790b71d2a149c1ac81b3036e204c40e80e102d61dc43c19177062e512c909440d8b9228ca1bfc523216d0dce3e1873d03750c5619c89e9020b029c19c8105062a0dcc2638a0a86e70c5408280210672029c4c28a0b14122744573869d08de40846e383b10b161a2c0fb8a0d0ac6167218ac6bf0672041407d8ec1140d052e2b485ae82430f240314105814e0cec08280fb0d7e04847608a1d098e2862090c0a700420cec0828c6d0d3e19dc0908a1b13a611bc8108dc70d1644040fb85830ac6204c50f87b51dee1672090c6bf0676041407d8ec114310416172867704c60d040a5812120e238ac8ce88131022207409780df031249a43b887c90ece1e0c38f918520d2450c17e8369233e1c5439c807f248e0a840f080c9258e091c0dd840d0a0a1384237822b20420412090c12106820b9434f867701f61a1433180a700420cec35f82631d8210ec183875d0ee21d1c8349143062a32ac1b5918d0f021df408c8133184a1dac38f82fd233e0a840f082470baa18fc236848b0b9208bc6e18b590b322dc218ac2e50cee0d04183875d0d0a04f4494831505fe1bb43b5881d0f021a241b482391b86279a18ac1b101f604640b2c30502b5052e1a082e502ca008405380fb0d7e0c54760843b06820b9434f86770cc6098c3b8874720d2450c070910d02960dac8c68781026630943b5871f05fa467c8b782a103c2091c2ea84dd02d5052e01080a701f61afc18a8ec10876198c34f87470cee151c52689dd0916052c517431586820b948388e2b233a204c40e812f031a037c93487710f064614834914306d21ce403f8299248e03249638521037504861a082e5062a07bc85b8e95233a43940c68813103a016c93484610ee21e0c8c29069262a01fc090431586820b9418a9289106e20f440a876b0f0647b218ac021014e03ec35f8ec108760c541b98a4d0a3e0d046ee86ef0a46151c0fb8cab231a161c08c8cf5214e166a1b9cb6d0a462daa18ac0fb0d7e3b0405384c70916277401080a708761a7c33b8663145e) (ReplayFast.packedGroup 6 0xa321c2c6d5070a0e1c0e18c6ca0bb034c4ae42238452088a812c093089135c69c189d8957717246b84945a04a25142fc8abaa0b739f41e4856f192141461e990e2a097120c27c504598c61572681cd030a3e462a821d0d107f5088e11182af0519325e2e48a7a91cb144429b455d9bae4c4229bc5370ab914862e48c9686bf1b4c33686290a320d7c5c7931b050a23921afc6d30c520b5c336921b252e14841e1880706be4fc2802d1271d4e0f727cbcdf50a26401425f45a58452169212dc25b055a3e5a819c5c91a79408e2cf941519e93e0e1e68f82a00b06b48914fe19dc6034ca034cb184464f5490b449da202204c3da849d196217044f185f916b9244e1e8859b263619646d58b8f1fc21adc4899122996342e46588b769fc302d48ac93d69f83172468a4e979d2e125a7d5c3f90142498a549caf9098e2a4a7d3c0972402501a7c9c6d5171d3e3e4dd86011451290e4e3860114853e1e8718d9b0b353e169df82909f07508487186590ae2225a707c65b1c1d3da61e190e29ebf04447d485c91f45383e881859a836f05740db815a8f8315bc3e0435f8d4a1abc3588e0f06be18a4224828722b13d6e2878a4293433b947518d2e932f268426389969bfb3b94422851301de382c6fe815e990714443604c4b8cc63cd47a585c9190651646254d318b9229ba4d4c5cb135213346984ced8b9233b27a8c5c91905351e2e58d469e9f073476349a98b9226a27a5c6850fb933fe2878cfe9a8f17246a34f498b92338279ac5cb107534c62e48d309e6317242ed47e38b961f8a4c6c4770a26263275bc3f308ea334c68f8eb69e0f0fcc9ac4f0586763d2a77fc66f0cbe1ac4252470b823a1c2a77bc3cf080a011c2534ef180420a4a773c6b50c513b6e28d8ed9094a128c1e08dd69db3146c23c8c631bae0f542554857851a215c1484ecf98e61892766c02322b13b265708a4a9d8b2b643a34c39987228c2758c6d3261e18a2753c6d31ea623fc7314c4f88ee313a751c3bd1bad3a6e2838a5a989f19bc3518c4e9d2714342858cc89d1f0f3c6fa4d4b8d321a6c6a54e2b867250d2555c08d23ca4c5223fc47f1b5d043e075810e94573d248118aab0e5e40ca3aac755145528b67158a2c9d1735046ca46cb9a363f9a18cc3a306321b2a2ddd2290b753a160cf912f03a539e629182e10cee198ca138c1b254220d42c392829cef147c56d4a03947228c4501905113a9305e2378c168e2f1a0c38b47618ec228aa731c6d31ed51f6e2fb87da9c9b09047264c11869641dc8d787ef0a3e30448a14c1b8a4649f2608c16310892f0669493689767306c515435386a62ecc1a98bc118210d4e1a9834123722f5a293c5270841392614890b310ad32d61d880fb1da11f8e2e48cb48f8b1f8c3e2916a9c8f11d46d74e3198c61292716c0ef1eb538ae2848a289c2b28bc2868a289c0b3cfc6c78f809bf702bc84c4df99bf237ec216842b1f0537ee82184311f0937e67c3904b085e41126f9c99b1c5113868e584e09be311f46c2498798e618a2030c061130d12a603084a89bc30184999466180c21982241c0610905225e030889690630184418499580c226526eec0611ebd375e03090628b4701842d14dd580c23da238fc0610e3d182e030860a91ff018447f4dbf80c23d3a6d2c0611b490e2e030838a9b6f01848a34d0180c234026d7c06124ed1b7603086dc91cf0184473417180c205c24d5c06113552606030898092df01844b74dab80c23a2a46ec06111b936560308ef09af30184a144d4f80c23e3a6a0c0611b6d346e0308ecc9a2701847734cbd80c232f2686c0611d3533d6030920a998f0184910441580c2105265fc061229932e603090d4991b01848a84c7380c23a12638c0611c6131be0308dae98db01848774c6580c242b205bc061016d00b6030802c98c701848374c5d80c241ca62bc5ff234930e62fe85f719312106244862f18f51f3628783b3108218b431787cd25b930c62f08ec8985f08042b282e105163eaa2c2c58b0b0a43fa616c591271a025a2b0c5190ac2388c068924d271a164260dc5071459305e70f858125b10c8e030856d083617d412b832309060f5c6e8432380c2106c2b685f504ae2bec60990e706460f5c1e1896e856b0f5415a4c1380c22bec0bc8ea108360ca46d285f31b5e024495d4af384a62bcc16643df8d3228e204fc09f23fa013c03142b580c20f7c57d81790569302636d865e922705e448946db80c21b6a5fbc5150d8123a61e088e897870ca40bf4bbd86ea36525dac2e101f64a925d8cf231e8a15247a04b9f8a2223925c4c5131db52cfe35b8626965711441f44ae789aa107a570c69d2859217e6bc8fec908317f47a840678bfa1594420406190be019c030840295b7145c2ab4ac5a51619647504abd846e3cd2519c5171d8d285632f832b254d281e65f85c7197116fe32d86510cae19742df91131fc1280615b8e14932b19b43528e9311b9261e33793a9093e3d7a4c2c57103c6166a0dcc341037246540ef4979808e01d20e0c98714c902c605881c092db1ad43104381870238422adc6d70ab5253615e9291252e0f7a15ed29707c1028602481e3057a0282278c4f127dd22462f788908f371e6c8db400d8a92003246bc339065922fe33286671a190226227842d08c64814044488d8a2e12aa254d06f0951)) (q (ReplayFast.packedGroup 6 0x4444bb835b1f4a172c91b44af839e006408b86851f5e0c1448a83f30b7a1764093848118ba130c00e81a1022a12ba2decc73016e186c2de4ca387e6176432e8ca28b7b4bac2de85771a52215a651c1271fea130a55dc1d515763f6a64bc5fb19d12fa64b184cb17d1321e67a90e298fb172452146cb9d2633fc66c41cf839e1b2c5d0c6d3171d26b668a84cb13591fc636986d911fe28ca365c6cb039e045c48a8e9f079a3b542b887f10b3d24562e485cb14dd244e23a889707e20fea470c69b1a32131c69f47e79a2a131c69e46cb8d96321c3f381cf022e3cc46578ced278a23842e48cdb0d3207dc48a48e18b3e166c811864d024a244a365c1cf192e073c4708c87039e045c67686cb1e962e847a84915948624541344bdf82f233ea134c26916e1290e5fd84c717d925160bc91d691c34f1485c85c91485208e4f785f913f51f9e3428c8718aa073c29281170cc61f9c6578cdb1a1233b49e28a930e8e208c41a86c90b9231f426384bc8fcf321c0e7811711c233b49e28ca3039e42e44a287e70b9215745ef4ceda0b62afc6ab48e1990e31540e785251a8e1b2c4704abf809e3e9a4cbcabf132d336e81984c71f8132be2e5868519d9328e2929101102631543318cef0e8d326623e8e8709f2382c9a684c2990f073c7c94c8595ba143457e4c7b8d060fcc23a8e4f1d812d868428b6d0a1e2d8262cd0b9190d2fc65ff84c717e1238663d8ba111c1208e331882320ee1a1433990b91a123ca47d986c88bb31a0c1f985d8984f28642878a168ea31d444f846cb8c061f9c3a886ca9847293c2878a408a6f071c29b4ba18fce2e8485c47e7a0e220743c187e71f664c52601c341187a131c6244ba197422a8c2fb8aa4974317ec2ff8c0291c33acc4708c84960f014c0164a6d8cc619cc89089778b96489a4a0cab71a7124566e187650cc6408454986ac91230cdc745483f93de14344fa41cf822e25040e7477f93e2143c4f743a18d0647ca0e7c3a1107e140c08b85cb13ee22444ef883b1c6a3b1c3ae81b10efe485450f8f4f039e3c1a448c80d1d4e07021d0c3a1107e17ec2ff8a7087430e8441fc5cb138920361e38e511dea410a1d0c80d0cc6172c3aa86e121e638d44ef40b3816616fc91d83a107c520362e589f68eab172c6a546cb8b962faa2aec6010bf22c1a206c53515b50d5e09287c0822f045c206426d9a820e22109c3b104d906de2fc8b4e822f1d541098dcb0ad63b2ca0b89592842318c01681b71c2a28b42ae835702ea29b408b9310836f1d546e58213284206dc2b589590d9506de6e5856b0b3607dc1098ecb122a1d546e5868517420c141a9835b1d56084c2b58959282e5084016859b03ee318c8718ecb0cde1a0c00c8fe700c203cc21081b71f7a2244406883f0c0a25dc4c5919912951b2e35286ca97433ebc3aa4b2981a20a4248ac3df17a62c545e38ba10bf246fa3aac2131b963b2c94b81f724360f64a10875513da24545608e1516511d563aa8dca959726347724ac198462b042fc8aca984717ec3008c98965315ac1ef866310461ab48d787651b86278c5438b5b06e21a0c23a899516510e8e411907726860d1c2a383a297930ce46ca829105a20d82448c68326d248749278891015e4efa5d9c66f1c8d2b0e6eb8ec094db05e41ab4915a4360f64a1092970ad61a0c23a91c100c226541ad9442908305cc9e747558426486c1ec92970cde11d468b870d1d3a440c717870b1b5d149e52d850914810d5e28b84770a4e13fa199c6730d9109b63b088408427372c94b81f706ae084c62c8ca717922d4461182e10eaa2bb2109cdcb04260d5c94b81f7066609b43428bd518b64f245ac82e115da370c3aac23309131d6c3b390e08667372c109929703ee486c1d8826d0eaa4f8c3398e951d2e204c31e875d05de2752136d417252e486c02b86d306be122448a421384da0d5c6e5929703ee1a0c1ef8c59194e2f246518ac316a2468441585fb0426147c08c833317651d8631a849684db372c94b921b00ae09b480287609007408454345d78a1629b2136c26d0d4a372c94b921b00ae15ac3368e551c5e48d4881912704163e1c0f185d720de1f4e23e8dae8baf0d5c6e58685060a4a5c90d8057076219b43418daf24c611f42588cdb084e10ec0db8fa92052413442085d723ed09b613686d31b960d5c1ad929703ee1a1418283530fa640ea136cdcb06ae0d4c342833d06b6315494b81f72436015c1d8856b0cda198c893820b060a3e1c0f18eab100e4da494787550fa6181428a8a3504da41ca1abcdcb252e07dc33686630daa3ebc1ab8ca71792328c561880318472f246e18b50900717ec1ef875b0eca46bc35683710a0648ac61147d387be1a145ac87d3195e1d544018c2686af372c94b921b00ae15ac1ab8dcb252e15ac8938f871b8e131c7538a2e9b8f372c94b921b00ae082c0f183df0daa07dc1d8856b0cc64da483186050eaa371c81089e3150e17ec4204915922a0f72401c5fb237d0d5e3369293066e38bc91a9103224e200c3fc8f8706ae4b326e3c9fb0ea241ca652c48302ea389a546c3630711122690e8ca522f109b613685fb204226ca136c66320ea12246e3826d151941d66e3826d165d41ce4da85fb13d226d4244c241091218e473f506f8786109c2e750639c5e449c7c385cf0a3242ac2134f859f0a) (q (ReplayFast.packedGroup 6 0x1fd434d86630ace397c3ff81fb0e3a038c1ca8c791ab1253e4a784c712a5252e33b868910261f942a584751296128c1e683b1244625522a5c6770d12204c3ae854a98fb133476f8b550a97152c8e44bf7899a19dc34488130eba1f9423a8ec1094603ec1d891c924462e0a5cdc24f1b29244e1008dc28dbf17dc4fb468b9c6a2732115c6771b86085c1158fbe8bbb1a1418584db8022414a021d1c913bd005e33b868710261f9494c92230fea17dc40887670ee21d7434d8b9b2692010c00b44d9840207fc542448d922629c2239c5fb1065010e2fb907110221a6c33b82e1091a2e6a00bc0431cbe159c34d867705c247240fd868b06020e5407180170dbe1d3423984d909b617747218759054a486251ec5fb0bf22a7a503c5f9137912be2578a3c8a6f144429b47c18ad61f023e6c4c70f9921f63518bf68fc71f8c50340cd819a21f20dcc6750371317e05d8f588b7318ac2dc40f788a603da536c0cb14d906f606581bc98bb030c6ce4c4b979234325e1c1a517852bce19c8af297d314e49034bc98ade3da245fc663117d28061928a0097431a6c73f46338cca18ca5b7c44f1b0d237635288dc921b1a644864321864236fa419c50b10652c5e02d8dce8f3f1a6c3cf45b98d4e16e2566c2c31aa92aee00e8d00953714546c040c9819236ca01ac18d006903de0c680f6851719a41454a6d88a2367a0dec18d0379294634f91be93534f64566498d8a1e3ec24bfcf6d1f8525de50f892b036a29924b0c6d31d05244e0088a451862294a420c4211319123633185670ffe123431f47d38d461f4a416c50514b520364f8850713e51e6e1f9868308ea393c76847798a2e31ea3aac6b905190a1e0d6852e81370a1c04d472f8eca38d230dcbe9098e13344b045bd9636131c58b44fd94a2142c53344af8a0a28fa1a8cf5b14a108e64ec850f13ad0886529850f1489073e36b840c822f0fcca0b856b1ce60e82036c16101d2057a00cc3391de5004600881171b4e004408b8019079a3e0c0f6806d08961012036c6290d6e3b7a00cc1cf1f5e006427e875500da08e41618ba1044108e66a38faf268a189479a860514d901b600c81cf1f5e1a141828011022e1a9419c87a304720b4416c84751dee02641a8806d042209e401582e706262f22036c09908ea0ce4149824f00da13fc489836103ae0ef425088db02b50d464d48aba847300640e780110672045c31486b70b7a0a547f08df4844313f44bb8c4a83db0f342cf406d88ea0ce47a180990526093c4898ea30f3501760d2882c8033073c7d78685060a004408b92c5095e25dc1ad90391d560064036861b03da187c142920304f24874639880928923e04813900f030a108c03d80c100ba0a8481b844f1bbd07b66b1902f044208cc807406da0723ebc31292cf20820b4416c920304f2487422a80b71f02409c807818500f60304152805d046a0d4479f8429086210b41fc934d20b100660e7801903da186c0e78faf095e0d6c0088117258a25dc34283051fee3aac337823905b2187c404806d01320a4c83e8ead1fcd01b600e806d0e5e504439f8f2a847308e481741ed839e3ebc257835b0022045c96289770d0a0c147fb880d039e3ebc257835b0d0a0c140088117258a25dc0f687788f37318c25383bd1a362104016406d879e01b420244af839e1e6c19c84af022d1e6e0e78011022e4b143cd880d0b7b4c9431486b706723ebc74785bd1b5a00ac12793bf26a236523cdc1cf067218a435b8011022e0a341278e8f18c613fc63d4779845e403a2decc6309fe043401683bd095113fe2528f191bad13f62e58f490bf217246a144af895e31ca110cd2922f2078c14641ed8c4a073c63982d10b423ebc1318d2922f207b401581db062610844bb835b207240dc820902708aa0882257c3f319463172059cb83098e2dba008c1cf022e004405780ad05b2261c7d78d630c4a1adc1b080b31cde024c14a8291089a11240f287790776260421340b3802202bc0e78117015a261c16c86250c3a1abc77384af0d060fcc05944afa82e45e41d0421582ee085427e865d1fe908560bb84fe82e70ce4014801b1b2a344c1258173016d00460e78019022e12bc2d1801b0b7a2e8400882148d8b0ba4240812902e603e210ac685061200642d1801b0b7a3cc47af4011822e073c25785a3024a00647d7801b0b7a1a1400882e9042a075c77980eb02c908561748125016a05cc7fa861d214e1894986859a8023045c0e78019095e168c00d85bd1f5e1a141829417044a0d6c0088c73042a403c22fc233205d08562e4849c8023045c0e780191f5e0d6c3428305095e168c092812d282e006c2de822501ba02d40c2861d0d8a336c62f90411f7a403c2d38011206a117c3cd40118d0a045c0e780191f5e0c1425794170b46006c2de822506b602d430e86c519b6317c80780290022026421082150342245672e8d448d8b0d6c80c903b20aa169c24ec97f153508560e780b526c2006414981f7022e00449e2835b0d0a0c142d18125025a505c112852504c6429c87183b107f2046c07d849d18fa336c10a86c518be3e042168e048023355c1e48625240600422ded41707424b44694872f1e1912be0e78117095e24547d7801907e616f46748c5d98ba16fe32485be98bb1a0c7fa8313049e317426281a923d20cba674c6850612) (ReplayFast.packedGroup 6 0xd043ac9381030e039a080c1b70086052c0088017003205cc09681b300420a2465581b11cc619dc344881d0f06204c3b889dd0202282a0d9c6770d3620cc263868910221d9c409875d051232ac0d980e704562742073c7710cee0b943ac85d505fe039c2378d5282032fec49d4019802e010c0a581b7072a00642b0801108e217ec08089b288e3123c34d86771c8a20cc2388d708033123c0088018872b010c00b86a50cda19dc0a580110d12204483b8021100e0e542388b8b011a181c5c2868324364a5c2b583c307ae081c46e4471927607dc6ab8a2e872b00440db80430296005c1ca817283f3009423e8f36820319dc34488130eba24ec8e480fd020207e433b868910221d9c409875d173107e60fb92970cee1a2417088110ece04b443f8a7b26be11c40fc821d121d0e5634282f9898e4f420b9c48f003304b400c403fa48a3cca00cc6770d1220743c188110ece41dc409875d10ca276452b91c9068e4c54402808d170e4fb200bc14b008606dc00c85610cee004434d812d05f2005c55b8e408033010c33b814b00221a2440e8783102241dc00c803f1cc61b4c0d88aab06d60d045094019836e010c01f851912c2398c36982a71ea6192474080230396189c9a0801902e605f201fc011036e010c0a586770d1220443b388130eba00fc2fb89df173229d201fc12d05f20e5400bcd71038200fc00b42f98cee1a24409875d08ea146c25287ff2539052e021801102960be42478a19097a158636982a70ac112f63428c5b0c061a6c4dc85fb1aa10be60a58043036e004417c85191cc60a9c0e58c2d1c450be649289548297010c75386851296010c247869b0cee00443018575144e1a24720881310221d743da87c920ee0be42e8814b0b424b4490d84bd18b60ec48e145d18c0e174425e8b4516fa2d0a17ccc6918d60be4a23414b90321f642e9814b1691174e40c87d910261d740a584bc8aeb252c02180110cee123c301869b0d12390440988110eba1dc483b8a270aea174c14486c88ba7174c3039437097a2c9a2bac51508fa15d450b928c8aeb181430384bd16921a0c90d856b0aea0f5c4ca44bd9b8607dc94b8a2085f32d0463a82f90979285e28f816d09f1252e02181b70022252c73186d31ea6071428f8c730c4e181459b8a269297252c00889558c061a6c33b8e410bee287a4a5c0110086249628d8475124a1292021ca49036e255434d86770022198c3698a3b142e1a24408881520ee010c4a58a93262608e451f906d12752a4e008869b18fa39124a5c67700221a24408907710261d748e08adb01f6147c8e493430ff64d4c72240438cee004434488130d36198c76280431295249607d8924947f28fc66893b5199515a62b486070b5d292633b8a1700221a2440e8783102241dc4aa86d3147628a45498bf715562922549c6770d1220443b388130eba20543318a3f19a22e645ae4a3f8bf23b22514ca29253d252e0968011184608e401f894a945310945144a3b8a22380c29a80251931285e51d8011184e1a6c33b8a171c8128ee4aa91c101f600444924a298a2e19bc01087a312c20d6c03849558d36004426d8a2912aa2a4c9e28e4492ab11d433b80110d12204c3ae86630dd23b147228955158224ec0fb81ec9453136c34d801114524f1472285f91476131c51f4a298d36004433b868910261d7423a86e91c8a17e40db8ca314523b5408485a299471a6c00886770d12204c3ae84750dd24eac7224c7d8bf6281a374c5030dd2171226dc685060a136a3ffc0fb076247243ff89de97ef1a6c5fb4a178bf2285a63dc50d1c8131e6369856097f707dca2d45d58cee198c79385d51c3d2fde2fc850f1c892f5e2868a5897330d1c1154a2d818e01aa50cce7d1aae15c48bf905a92ab00443fd8e4492a7275c28489da9297004400b867700221a2440e8783102241dc3698aab14e9177619c85dd1bad24be2718ed9272924b619c85dc924b19dc34488130eba47244e9491b87a62e222eec2e7049e43241898154836f06dc2ee892e8ef3470430a89e28bbb06dc2ee84cb14a6177426681b714d228d494f83b10a2e369c3bc8edf148a29dc5cc8a70836f06dc48d81b70bba132c4f885dd099a06dc0088925125a145c76f89ec925b123c34d8bcd107e2f6c1e685f90f36390433a8bfa924b177426681b70022249494f83b1125a2f3ca208bd6925b4a7c1d887790a4a1ffc4fb49258d362fe45e689250bee140c0538e41076219d43cd8bfa8c631ffc3188673164924a648380a7180d24965fc8bcd0bee31ec6fa92ff17f5248e28f8f52872b19dc180c69b1c8106de2ee8011036e0e5449189190cee1a24409875d05c224ec8e481f7007e48dc492929709164d7c496403f8cee1a24409875d239224ec408876705c20c0401f4923923219dc00882e125aa4a921cac1b70d0a177400889290d36252c281851b1c8a17e449141b78bba00440db83950996276426586770d1220443b382e1254a04cc9f68a56872b132c50c41b7872a19dc34d80110a2e1a24409875d12a64a7c8e08edf091e39c407d8a2d239206dc72249538cee0044344881300871d743f2929f23820ec407d922300850e562ee84cd099629342ee84cd0cee1a6c008868910261d741ca8c7d0a06146c72285f9147d0e56266869b17ee140c28d93b11c8900fe01f86891026)))) (q (q (ReplayFast.packedGroup 6 0x3b3a230c77912ba02bc130425584aa2242220c6d30c61088665384cb1315073e2fe85ff153d06de10c91f110261dc43f286730d32118472081b704420dfc3bf81cf107d088634c86731c82140c8f888130ee21f941a587f3286e4034950816309ae08fc28f8e872626088422091e1076237d41a88e1919f106de0db896b136e11f429a86d7081a4ca4685835088c32b642fe85ff155a2a7ca1b900d047e386456b4219a3e22044339869908c2390456c8a4904322a8c3008bdc84330d2c10c44618a4e28346118c1113ed08668f888110ece204c3b8835d2542118433985cd201a0b94a1b82fd047e086470c874f0c023382524cc330c022aba522d31b0021290e30b8730947b403454f4a059a2a28f4687496b92d6281251fc6a1181128f69948aea9477131c5714a35986e102c6224a299052100a3cfc6050f3d267e4cf840b1325288e7088f6102b128866728d2708163522139c273241a3c023e2c7c525310c4e189817c9433319c645840b18ed026e027809a92e31334792490f921e354245dd3af1175243e4878e409237132c4b8450994c2142452340678766019a115c91b0455285e5688c3115bd283e6d58c8684ff106c13f4a0b9ba20042416c82d14c9208e129882294130afc27d48cd8cca2332053cb0b014e2c0a4dec957009a202a4c8c5631d1921de5df887689f74de4a0c84fa92ab00b420e8da4929718b4317492f8ac61752494c5d714ad1b9e3738a56924b1d644599068921f19d433b8a4286830d045d48c1891c7185c2b98cc491c317f42ff8ad2916708fc0b18de6836b28940da8a6a90ff4ebc459487799ce18045824849a5b220ce4718cd49047432440281549037147c3028ac4865f47a477981a9065d0d861968361100b0cb40d290c88fff146c375411b8236075a327c60114810f961f290b100561ffa25cc15f09720ff21d7c64f0c9a0eba1a0cc4919020d045ff47ff8af217523efc6990d3a33f23a5c74b0bfa17fc56747a598ae32543008ac68ef32124146474b95c61804664448d891a2952374cc3d176e0d0c1a38ba48dbf140c37546398bfe2642319c6dd095118c63518c828c5f19949d245d5a7b617ba2e9c69911c1174629c81c70ab1106620c85f48b53132c4d344c9899226c22bac5250d110fd61fa85be855f0abc92745518ade42c223fc89d08fe00b2282c1a10a79138e0ad925489b7185c5e08e18897b1094038916d22664efa09cd01902723ee2254c6db0be108c62548f3b1e5a08c47f944a9a0162af47f540bd817a456a253c0af016a074a24dc0330062002a0dfc0c3037d123e9818fdc891b141c5304471a092407c2d49056887314342848a588457146ca06842721d108864de8509138106de50285091411045e74d8a4e802f045c00b89fa822f045c0db8017044210e43bf4221822e005c008822b0ac228f4110422b8456045c1af8011002e208c11041b7802e08ac08b85170d36004424791c1253e3b7c07d8e7106fe06dc5148a3c872b241c592437f93de14244f9422b802e27dc0088017022e08ac1bf839508730a9c40643958022005c08b822b0efe0dfe8e0929f01f60ec4318422b8022005c36f8221920e27fa08bc221022e005c3a889f50a0a27cc77a89ec8443005c4fa8221002e136c26389f08443045c2478117002e004411585f71b4e2f3a08bc017107e005c08b8471072a17e400b8011120e2fc208bc011002e088434d8117147a39046a8862f036e03ec7728ed51da20ec421c8bc6836f0dfc4e74117802206dc00b822108e2045c2468ed5178d1236772869b0bf239043178ed51da20ec421cc9f50d36198c2fc874b0f4a10e45e541178d3603ec08481170bf2168c5e341179c820dfc33a8b1f022e2c52238c011002e1a6c4118d508443005c41f8220872b2f642638bda85f348bc5f54221802e088434d801105f235444fb8e290b790be600b8221002208ae483869b164a24a423a837f076203ec25342218bee17e45ee404394a6142c5344017802e010c4f1867700221a24409875d1c6a27220d9d453139105ce3448101902620543f2863281fb1ed460b40438202005c00889e302e619b402180fd0a3206cc4b08a0e836719dc34488110ece204c3ae8341045503f600b81b70202278c0b9892f14a629a4263850b05c2004433b8043254a03f443b8689103a1e0c40d87df10221d9c83b812d14fe023498a93ed26fa0a7c2a892c682e7005c538867700221a24409875d1226278a080c017008604040b9867700221a244f1893b03ee0b844088767252e29dc9bd8a7e82e719dc008868910261d744f18a4523921f9440a8221002212345388a53092617f43194101820219dc008868910261d7400b87788203005c00881010d0a29a417c8a528203005c080801113c624ec0fb86770d12204c3ae91c901f628d41e6814b8b3a19642534101802e04040a580170022278c33b868910261d744898ce2829717f453841018cee004434488130eba278c8e480fb0202123453484c714a5040633b80110d12204c3ae87e5102a11d47728ed10dd20ec472286331a49039e31c849a8087005c511401996ea0f4c27182090951005e0a58011008606dc0968017091e0064080856102e626fc4e186770d1220443b388130d36131c41980e7136d05ce33b868910261dc434d85fb255e2cb472240e78ee2) (q (ReplayFast.packedGroup 6 0x2c12255d45316ed10363449453269d0f8e1d98ca686a30d4403c91f110261d7408589c5039e0404483410ba3e2204c34c810b02021faa085cc230c9e241a080c99b047102ce03c80b30216351c3f8869900f2198c2e585c910762bfc67086010dc243cc0804387891e2b62085c52500f20e1c43b810b0f6e0c6c5cb94531611042e5c98c0702162c121c3d1f110261d741c383e3039e10321f1c3e300f208621f1c0b300f20f8c3e7448f8daa1baa206c907133217121f1d1f110261d7434c86630a060f8c0e7874687c747c4409875d120e271430083db96c638d45ee438780f20e1c2928a75139a43e43f28e09265227821c4c1cf120d0e1e059835186a247c4409875d039e1b5c4838999081a254a1a8c07923e2204c3ae89f70e06277a080c5cb0b922bfc5c68e35180102ce03c810101650be6365899b16c1073e2ff81cf0bfa0d42059d3c50166351c6578e952172204c3ae838681674f1429282f90e6e420405989070fce1edc78442f9a78a149434388130eba0e1c78e82f8870f1f7c52085ff039e0d464898a8885f31f945028a750bc21edc7848cea84db14ec26141018d0a040418486d70c6a18a40e386d710d6156435f81ad0dae0e1c0e38c6c848b396473d822d1af9036e03780da820301e4122810105f20d440e685590a7231b40e685590a723d3c35f86d704d90d4634287e30f4a123a17ccc231336254a136c26d0712372497d426d839a156429c86d718da09b403780db07fa513c468426d866e31b413642458dae1dfa0dbc6d71df9040608083b100f209140db8b6505f2351c65783e285f314941ed90810e6e265c94a85da836f09140db8011268a1cc416d85d10db906de34283090762149403c81b705f212ac31c890724620d4231cc0790a4a1a1418481b705f20ec44d692950fda1d944f391df1b8627fa255cc230a550be63a584cb128618e449e42458762149403c82450cfe12aa059c2f90d12204c3ae80b31c6a28ec57a47378e961a242638813016223843ae82f91b862e0a33fcbe90c6b31b49a2452b920e29d2122c101076201e41228b6507b6351c1f1ce9510261ed429585cb07c514ae3a5852b10910f6e5b285250d0e204c3f2875d0f6a0f6c1f192951dc22fb45b8934915c90f8e31a8c5887b71a1c40987b50e964b6441985ff142d0916096824506ca14fc0e686e523fa13cc9778f7920063e747e89001085a1cda0dbd1fd00f2091460a83b10d0e204c3f28fa91ff23e2491b8fa301fe09bc94a410180f21b543bf83b107c61fec36a877f0a4a4f1433f93c50d0e0f6c1d88101036e21da1f1c6d500f20ec4292877f278a1fec1f18ad90022040434347fb8a4a12ae657908109550f8e03c86d50efe4f141f1867f9a8e1a6472b87df0a563d22255d3c509561d2c3ef84c711c23362255c4ab098e241c50244ab816216544838d3687c71b5419b8f030dbe1494343807909aa0ec425587fb07c610741ce90670cfe41923fdc01d009628aa255c7df0203204c33184ab120e040468747df8bfa18044e2477f8a224caa384cd4f2095022606080888c6f18144434461809a1182318c475112d17e62b684f30be912ae3da8630881704540b0436d95963b94697839f10810c767b288ea860307f49bf42ff85ca0c72118cc3f25b230ea109c4c70955052e2fc890e80f301e40a589f11492084c118929700f2052c7ef8a45021626fa118ca49042601e40a58b5d04724a5c7ef8a451516180498d830113c5052e524814b04273dfc7a68ee30b3d052e10984c7263601e40a5877f14922914118890705fe07ba118c2ff15f1084e94b9415044a292410982d71efe38441184213842601e40a5877f252e29141b6840b10261a1c33a89f888171d743da8497212a26d2109c9cf02974a5ca0a82251492084c0a5931b08161fea2e9c60113ad084e94b9415044a29240a5931b042512660568a8c8427291433b868910261d7471a821308170b5c7bf8e111a09084e50389c882974c6c03c840b278a052c52286770d0e204c3da82130b3d052e9e285d30295102e98d840a891f241c51c440b94920bfe94b86d504ee1874398414b948a3912054c6771c82241c24c407983da02a4524833b00f22914342866308164a5c7bf86970daa0b5c4d192451a523ce4184814b07120cfc17f8637178e2f445e9848f03bd18de33686370dd50bfe33b82e10d1220443b382ff02322ed40ac414b9eca259c0a5440b939e2924054833b148a1a1433b868910261fd45a792971efe1a5c36a82d713462d5c922823f1a523ce45a9821d06121c24947863713c617e4205933a8c6f15b4031825112b20f147b284a126b5123e2fc87de815301e45229297091e3e3c054448f969e2a1c5ab8601091d12ae33b91151c6902a605484ab0c5619d433b883f14a512ae34488130eba38d472d883f0c6e3902247c6750b8a0f7c720410ba30638d2054c3df1c2a391454e407983da29ac054851701ae01e4883810b00e902a65358a491e1619b428b8a450d0a0c24054837b091d042e08584aa94d7345c5244a69a69e3902529ce4517a11f7e40a8ae110261a6c5eb87468c6b18d424b87de94934c6c00b48a98672094c45449b792ae0144405498b8d0623720e2c1c503961b724b5c1fd12751d8688380d502b51d3e1bf91c912a518c63b087468b53131c2d444d795d2) (ReplayFast.packedGroup 6 0x5c2be8181056a05a42c642b5802e11dc6d38ea1094e147c2bc92a112ea089e15a90e683031a643f285ff196e1fac67b84770302439c57d84a707aa05e436d417382d20e1c0e780170202089c2c090e7076227342ff84ab0bae05ca113c169070e073c080857d07b6089c2c6c9b51372270c4e089b3068e39e2113c0170a2a106c64484490b22471c05780d30d0a0c1410682271e710f6e34c85ff196e157a1c3c6730cee0e1c9a741cf839e178436987310c0a39dc59b41cf82d2005c08083db039e1606373868910262734a2987eb0d3a2e020e7c1010e6218144918b3682d3172c2c081cf02d227fc2b386770bee15f44a490828abf35c453441cf82d229fc2c6866f0abe040428d81ce8b1b157c2c0858d13f6080449d458d82020b5c2c68253105e106484e809511211636080821306761b542c68c4702d210ec4ff86771c8a05a40f7c689102607bc3328a1314ae27fc07e8a628b1b145420d887d0c8e191427c8e272516069c81286dc8303146c23b841b153606041d88027125e16322afc55f0b0305a44f3455f82d2514c4e64387a8a62aa20d9c33b0dae41fc77c4169a3e205a40d9833b10320b5c1c3416982d227ec4f191f110261d7448945418f0a25ca0d9c16923e2204c3f2857d25de4a640d989e28a6f14dc63692fa88c3511c31b9210860f106c1668af30cb2304a17cc2531cd642746a0416982161b540b481010d4247c440986990cca118419d88090a820be421d874685f3040436a8461067615040b491f110261d74183891305ae1b544f991f1102241dc17c89f4860f040436a833b0a821a8440482d723e2204483b88190fb2157c2e2830705f216045b64307860e09a22c0d1f110261ed416b86d5102241dc40c87d905f24b645c2858111e216ba2e2c57d16f6159480685af165e18141298595909a215a2afcb1b05f22c622a0c87d0c8e1914253446182d247c44098699020219942be84610e8e157c97785408abf47c440987e519ee35c423b84a718fe264454d41698426290c0b443db8836173a0b4c4610afa0f6c9778cb702d1129e9458ea10c0a4f32230c57d0bfe0f6e4da89b325de24ea18dc55f071a0b5c0cf8e85094e31c441741018b960c6c08080b303ee24ec4f7431b8202275a183c5e30c0a19fa0b4c31b13c104062e58101016607dc0b4410193ce172c05981f70bfa47c440987e50b2a0ec43ae85412312040436585c4816701e4059830714810e2641e808c860f18ac34f830708c202cc03c883b0cc629944fb8a75074642e2183c46107121a3434f80b300f211d453289f70c9e1bac170802107b6422c506892b060e29d45188771278e3d0c11f87788dd720743c188130ee227dc327802107b6516c506469f8fe20e22346c0790166277a1c4c3890c5702c400b43898c560e2403c80b31846299452784c7217229d2315c38900f202cc611862a8c5b4db499892128c5718ac295438988c202cc03c83890fbe00843168a6513ee293c2639071102620743b8878328b628340558d308c5b008453289f7149e131c3468813103a1dc43c1945b141a4b9c161931514e90e261c480b300f218ae2e48a4314dd0e26059807913ee193c33b80210d12204c40e87710f06516c50692e70712008c5cf43898712255c32d801f0759118605880790166287a1cac46128210e264058e6b081a4b9a11cce6b0fee4b9a080c5fd0472241c1c48172816702cc2e589ef0cee1a24409875d1226275a059c3950bfa02cc4cc85cb0162005c0808953139e279c8f8834710222074608878313a23c041ed89b2872b17f42e5899901621a1418283951d7a3912059c0b10166266c4e940b38bfa266431586770162005c2fe85cb016202cc0b98e4103fe0ecc34f8a8516820f6c593462b8bfa02c44cc8b1282e7198c0b9862d0c5646aa365c88d1a5e03ec3a746879c223b8c1fe464f8c9e2712136c12704d919fe2e38efa895f15f443f4439887212ba31cc01b194918d6369877e8bb719bc3ff45378dae14da20cc579083111e623c88e886331a6418c45d1868e300a1d1c6990745141e283925c8b8711d47cb45b9a3b628522c7c67b20f514360658c0c89b70e4c5b743578ad60d5a24cc669185d103606989aa880f144c7168ee487b7094c4ab89b7137a006c00f8b89075a196c1898eb4875b107c16640b19f5e02c21c4c3b316ed0e1e2f186050fb50d46057849885f3478ca234219867e1814715421385ae4d120e7c33b091d02ce2dc894b1c8102c605980b10022042e2b984da816301e405983510216084c05888770f6e10342dc8c850b1e2a5a058c07901660d4408580b1042647c44098cb70d3217143f540b180f202cc1a8810b042647c4409875d039e1a640588df3151102c603c80b306a2042c10991f110261d740e786730d3231ec0588541151d084e2e891f110261d7410983db15a9084e8f888130eba19cc34c82130c0231ec0588b831b862fe2109caf50a1a08645518af523e2205434c8e45066e19bc56c83870ae6322430b8e190a26101c8698d2915de0eb42e1410b86a201e408585d105f212ac1c48cdf17ca084c5b4438987661f348f08b8b17fe1cbc3f642f995fa2b743e68aea821701e41a882f923e2204c3ae8389021627121a8c3510bb617864e6840d881a38244f3440d902610322edc35100f217465c98c0712d6))) (q (ReplayFast.packedGroup 6 0x7dc00584ef09ee16ac979936309ca05d476189811b563a7c25280fb13aa38541ef858c82eb0194272800b09de1a8c33681af1d32179c74f870d039e0de41bd8c6d1c1605d4190815f02190c860ab926d1241073e142833c835f01948a2800b09de1a8c9b1866d1b06214c2104065a6c64c6c210400b80ca166c032800b0d721afc1d48e8680cb4d8c2b6842080174d8c274861f08420ea421a806518da002c0d7918108961a3c18481319e7e403c11a903e801713a40328c6d0c3e5124351866d1b064d8c210843509da16ac36f83a90c0a438c02b83b10015048e19084c880173ebc689820b21661a3c00540ff8f76295a005c6711caa026c0fb81af08960c2438985af001603fc09181311f46073c118cdb1204227a20e7c1cf201a186a098c5c11e623eb2091c5b7126103fe07f8b3906962c8a07fc2310ba642e2005c30901fe163c091800b026216f485c85c108662a222dece37154d06be0e181ae8b5f1f2c4f38185064217020c2c4c927c10196274861f26c6108421a918128923bb42e683a921c6015c689914500ca098c3058c73025206140f0c3f90985061614481851b423ef479f903d204e403c81c805b018e114c0f0406589d2187c9b194490566438c02b8d1305ba43ec8ac80d71c5e1b9403285a9825636840b040658dca0564181926d00ca246448e891727ce247a274d363084215b46e885f100ae344c8a243a989ea13c427483a90d46188494782851eaa14ec2d443359a360cd22d4c2850b510d6628884f506b241822d5c6d30c42179c871863509e516a6636833d1e5e0cd22cad1450c45163e4a38937126a163c49c458d8cd20bd43b28f8f0d59162e475833b0aa5161606893be8ab737449a644d989b22d1c0fe8ab889d70b6433042a1802219cc72042219986088415043d98ada39f21e2c475078a0f644ca44e189c24a0218dc3390ada13ac1298e1b0832365468d82bf030107be33492aa8163156c30d855b046202c40fb86771b861d9440e81ef00221a220f7c55b03ee370c3b286850152265c64e86631ba20f240f793c506421a64356860111ea0c2418d40b18152265c64e8d570161156e29a85110ab5160e25984ad2165160622e92ad0821118640988110f9241dc23040bf817e1b0a22ec44f0856205a1f1d17d22ce11747a392be8597269c4b1834712f50a4e1268292854332ec6608ca7054244dc6544273859609ca150ccbb07c6326a0f0c1e1054239d22bec33b06ea154a2bcd417005a0824625455f8ae2081c2ce455396523e122a5cef5134211dc00e90b3094d151e7178daa8a17106c9e94507879a3be227fc56d2515078e0f185a48917122c4e144cd8cca143c03344cb8aca2332255c6990c5d129e8b98778888b146c222448b8a1626fa0b8c171095110363b0815c87b74c9498b4389816a18721c3cc6309fd0d6606c8660864316a468342698432377211cd2f10be2095c0164231929e132c2668b6c843300ac8aa41ef8d0a154c2d541cf92e2246c61d4173841a02c2054c5cb015105a6492928b0eee18141c440fd8672094c973880b0832025468d840d1b2902a60b98169002e04042be81cf070e02a4337851b01fa07bc05585250d12204483b8231067e086411c821705864b9c0fb893b13e627fc1ac89f8847305cc0e78387015215f4080816901fa07bc10c80170cde146c118833f0156149434488130eba08e44898bc484734a842918a1a843304040b480170cde146c118833f0156149434488130eba086410b82c325ce07dc49d89f48463094c20c83390d4238ac73583311b060c8210cc913177507be2be816902e6073c1c380fd015207bc080851b0a9627fa0f7c169002e040433991f1102241dc0f782192796181442682892542490c2918edb124d08668f8881120ee05a41448a1b284e27aa0f7d1f110261d749c7881e81fb4d3c3448811103a41dc07e934f0d12204483b89dd07b6279a054c38702d2073c0b98017020202a412980ab083214943448811103a41dc3c181ef043227fc49d8a2703ee202c11c80951a3508660b485250d12204483b8339043208c4408907704d2292c69189f084d3204483b88130f921d740b4801704d2148c23785070cb61182134c91313e508c621d89070d321a24409843b13ea29645338a4d12761594237858b0e55086600b8a1b143a148ca238219254107be0b4857d01fb279c3c1801704a60ce44e980fd139e348c4ed40fd9636023498a860505861652054c1cf070e10ec0b980fd046227fc33b81ef015108c60108c4702d20d6c21d91f1120e20743c1826904620a24950836b0916151c82f448ba3e220743c192a10a920daa118d1f1103a1e0c409875d0ce619949c78231254a0bbc0fb85830c5a1c742458c3a84d305a450d8a1d0a46183207ec9e702d20e1c0e7934f0d12274c40e878310221d9c83b8017094e238c07e85bd0ba209a49a1836b0a8e40c459840fda69e05a43448813102241dc623855f07b619945bc8b6d163603f459844a78afa280a1edc289139e509c4ed4231a3e220743c188130f6a1d749c782ef0b0a07dc3168230870f05a400b810102e6106c28a847d23223a840d38449012602dc36e872c856b023440d93428517159414541cf82d2040400b81730d420084403802326890606129836082e71784080817302d20e1c0e786891026) (q (ReplayFast.packedGroup 6 0x8f43fe85a115d109fe06990090532401c14f901f019e0ea2077d01b06f209fc80a83a501de3df406780d320120a7c14c901f200e218c1d4c0931eaa3ce2077d01b202e114c07787050f620cea077d01b06f209fc80a83a507523ccc06b80d520123f5414f8299203e401c43185eb0852434413592b90a2a3fa47d080ef03ca2c1a1d4c27f202a0fd480480d907510fd61d2829f0532407c803886308520b1417d43a984fe4054051901708a602e41d486f10df21f443d88e1c87530fd47ea427fa02e114c1d487ab0f521bd439086fd04fe402406980d901ae3df47ea8f3307eb00c41eecc93203109fe80b8e651cd20a7414f8299201e407c80383dd1efa10b41358fe903ca10cc8088057209e3ccc06a83f504fe3f52219c41109aa137c5e18fc887eb0e741fc802d21620fdc2d893a887bb0b0c067895e8753405c05c8463085a3df40698d9120110de680b901b08a60c847be80cf01a20cec7998fd5202e02e41a68371828240621a6c0590f561e9c37a8035000601aa19dd017017211a2190d0172036114c05c807b06763ee402d819706410cee057833b1faa03543bd82f385e63cca0cccf3300620164804807b202e114c05c80af085a0224231826304ce1e9c79c9007092a06648a08fc90652403a19dd01b031a01ec80b845301720cec190c6090dc61e9c26a8463085210b4190433b83620164799833b00de40642ac8847027a347c7d0433b8ab2237a190d0d320290c066c7826b04c6099c7f482fd9eaa401a17ccfc901ba4b4a179d04f201109fe95c8fa082773f547998135027630ac7d041c1930a34b20b1c7a7268d04160fe8fee808704140e080a9133a010c3029338808704140e080a9133a24a43a8843b0d46140c0b1804304fe180c9c5848b05e63ba459642f38cf60d2c726427f92521d44046827f0916008408281c101520bcc4ce4163820a0704054899d1252140c21d87510d464f140b18b2d060e122c7748603011a09fe41e878312520d343a841638cf60d2c36488350ee250dc45987f2820b1d44494867b08761a8c9e285030cda041413f899d27161b44245922b165a0d2c17c86c9106a1dc4a1b87f306e208fc0b18de700850be608293c50cda140c13f899d0da248ac596843b0d4635c49c5848b12521d4430284ff00860dc43b990f31c6909fe082866d12521d44281827f06964a4c596427f820a4f14336892908761a8c28192930daa4a3c17c860506ba291413f801085f30414281843b0d461b54947833b09164f146b8866d25262cb449484ff00220c020b4c1f7148904164948751278a10ec3018105133a005c2b6816906462cb2082c9290ea2180c1a38d7105c20bcc605848b06722cb4248810485e7140c21d86a31ddd04163a88d73020a07dc94b84fc85bb140c3558d030d8d09763298e1b1792166c87183c9172a1acc16e8075225602bc12e829085bb1a8c35084270e150ae61258290854305e44aa42738cf60d2c60d40e785e64ecc3b185930f72039a117c34304e5088691b80a900ed071e15c82dd1ea608bc05981c705f2088490d855121c5088636985571d6209dc1ef8f53016607dc34285110a062b6c61c80b7240e0a8411042f99ba2185c10c90b085731b4c75882770572156216ec5591ea61b4c11780b3038e2b6c02b83dd073a09dc75882b98e0e130a117c1c70d9e28da0e5cc730529071e2ac81c7240e1b4c2ab8f530d7e072c1178c73016e0ae42a9422f839607346e69344838f4d140e386d31ea62b6c17c82fd07f6044405982c3261e0b5c202806922e2007488787e900ee0c349728fad045e3e820e3c559268a0acc98782dd038e02da17ed3451ea61b4c2ac8adb02220be405982b3261e4d641fc87e900ee02dc0e3830d1f363eb411d8f1685f31b4c2ab85110d7e2b6c7a98559268a4c3c17c805709e60bf42258403073a362c3f482b30cc2112c5de8d13228a364c05b81c711ee0c340988017191d0bf69038559268a4c3c1598d331dd50be69a286d305661564202844b039a481c4c390fa859f00cc47c42cb89ea107a119c233283e2c0a124c0a9046708041674231a57642a486341cf87ea11fa0c2c56d04a6018c454821b136d05ee33d82fd275a1fba0bac5fb247902c61a585de81370cdc12982d70d2e20bc42b93250432013c17390dd1b4a0be492f406593fa087453c400ba6c6107c9b1800b0c4a179c210859b0c2e078c9b1800b0c4a218c6b185e70b36438c02b8d951a2e0a240058d170c521b34182902f201e08cc81f400ba6c60194005856b243a108430b9368801701940fb800b09de13dc2d586a30cda05d404d8faf0daa4a4c1bc837b1e5e39543108e0b0bce438c32f815b0762112c347926d0ce24f142d78931016208c448c416d8412081c016409b82ea019400584ef0b564bcc35193630cda4f1404d820913020a1416c82791b82382c7778d830a66214c9a68305002e28dc0fb83fb0762056c03b8dbd0309026e032800b01364564717817a813705d403291810136002c27785ab25e60c3c7618177262e00940b6856d1ba24fec05b8bb91dda015c6a790fb01720e2c25481db0c3e16a40e781590605073e0ad926d04922ec442381ce849349b40d786f10e8a45f409882a30596092443a9029205622947dd41cf9e463cfc7a28f131e820a8c03d850c835f126c035417580ca) (ReplayFast.packedGroup 6 0x16406990090006406c00a8fd5031a405c2a48453001a196c328865d017202bc73281f104b216e41928fc9201e01f41b392408003000c80d80151faa063480b854908a602e403d800508c61ea43d387ad0dfa1cec0de81bb010e04b4000803b006200d47f48f3308964024163808a800b405c2189011000a405c214842d09e64052044c13f2031005606a80d912bd001626a90170006406c04480a51faa036406a80051efa000c80d80bd01460c840cc9013002a405205ec0b9202e000c80d84530a5a1e443d68468814b405c001901b08a6003405c80ad0a9206340528fb90a5a1f0c39e81bb026e4062002d0170006406c229800d017202b40688fd50a920014052c0f3031a04ac296812d06e5001680b8003203603447ea8549019e02e47dc81351b321ce437a80bc8007003480b80032022029406d8f3328c21bc437c916722fa1e143d88899202612d480c8fb9000a30948078fc9258603d47d080f11faa05064b484d509ea104480a40f18a9e1174969901481b702940019011202e02e406780d501b63df47ea9013096a40647dc854f0312357c7d08047029a1bfc8c2879d184a133c7e484871b81029605280d51faa036c80984b5203204dc7dc40db800640440678f7d007a405c21888990f261bf40ed40a5825a003405280f31bb102960019011202e3ccc0529013015a02bc09a8c711efa10c407840a5896a04e2001d017000611442279013202a12d47dc80a502823ccc09c80da8283403c1ce800d01ae035402583f90706346c1a940db815e036c7ea8cbf12bd036e79980bd0de245f44008c2505f102f67998fed1efa034c4af40a5a02e000c2289013096a3ee480c8455203e02e406d8f33027202f40028fd5230a153c39c825f02cd000e80c800301b63ccc0528141027204fc7ea86fb1f41036e00686510cba012c06d84c1073a346c89840db819e3df406b900900960034328865d202e399473480f3096a4d74809806f028a3e8401c8e21202a0e7c6a78fb703e22b3414789ba814b000c00690171e6602f47ea854f014a3ee407984b51c02404c02a925b0f12133c2438114814b405c05e8fd5000a1c9c3d89346800b02f47ea8189001a405c05c8801184a00147e490cb06ca029205ec00d015a02bc6388f7d1fda1bc48be80bd1f7230941938fc8817b00340798dd903924d42001c0af00063f5406a8cbf05e5000e80781b102c63ccc06b83832032058c79980d720120d9c14e818b00063df480b80ad0a9e02f4096813d026e3e846158fb8817b01ec05e88d911aa036c42141638316000c7be807b001a405c05c8059006240642a78141014a324c37886f722fa182439d82a3068a3d747f18fc91f720cac7054003a02e02e406780d301a23ccc8048fd506ce062c80c80a500060322052c54f0282368c649400d801a3df406980a4819301640648162817f113c80a400d801a02bc05f8fd5197e029680480a5209e3cca05fc0a51e6600c480c800d202e153c64981410de61bdc37e873b1eba3f241339011032610a421680be84cf029479990190062324c37986fd029b35fc80b40e5a02a13542278541082102960678f7d202e0534808843101ca404c80c80d51faa153c00680b91afe1c04382873b0f62118c0528d69026e099625a8fb8829b039480980d7001a3994734839d07f242c425685b30c4903960678f7d01aa3f5480c800d202e39940a6901100960994214842d202a0e7c27892a909e60b2c26a8fc9030e099c0b580dd01ca28fc25b8fb884cf1ccc3d885e484cb405c22880d51faa406453687ab0f52464c37e8d6503b7033c7be81938172021a0a6c0d51faa033c7be901708620e4453640f1a02e02e41c887d681df3f2405fd2a3202900360069017203602262a29018801b405c80d80ef202600347be826b1faa035406c8f33201200c400a901503320b14044401581aa3ccc06c9009029a405c22980b9002a118c3d48f390dfa0bec131826705f9005606c900901aa3ccc03d805f202e114c05c80ad085210c41419011200e0e7c14c84210b9a00543a4919f0e9a1bd491990971fda064c7dc812d1f2a3f2200ac2670532017c123826503b600547f488e725be02fc0c981971f9203c47dc426b80f6017c80b850d029a405c229827f1e66035c8048299200e0cec3d587a923261bf41358879202909ae80b80b9015e17ac141826b1fd23984131808a850710a42188863073e404213fc18d202e114c05c827f0f561f542318429085a10c480a90111bb613ca13fc0310dea0f720a6d01f029a402406c8fd500be405c13f880f0f561e9c14187d10c2203da141d1931ab909fe7ea807b0a1a405a0a6c07b00be405c22980b9015a0a7c066850d0f561e9c7ea86f50c12125406a81971f923ccc7dc8fed01e20532006c0ef2026017c80d901701a603448048fd504fe4054040800d203e0a7c286400da02a0e5c0688fd501a640240678f3300be405c80d8605001a0a0c808400d806e117421587ab0f5200349b882370f161c8414c83b70f8a1d02141d015072e03447ea818d01a6402402f901708a602e4141900725be1b0a141c05101a6033c0578f39050239849e9930484ff405c22980b908d203447ea805f202e114c3d587a7232609fc98f803484ff034c80480cf1e66405c14f8299203e401c2f5827f08424cd4015838f0506))))) (q (q (q (ReplayFast.packedGroup 6 0x43c5168f32821f20a4003c0e52022406480b8085000600047ea800707f2103c8098fb908a2062406487a70bc903268b3917d07d2004c8db4007a02e3f5407b901b01ca404480c8f33000e03bc7be40078196000c000913b12ba10a421f90150102113c23187ab0f521bd43908c9324e2001c7f4841324020a048fd900918de032480740ef8196000c0188fed0de61bdc37e873b010e44747ae842901dd03de80b84532032151428f80e520220154042800f01ee3f5484f8fb90256043c0f08f328257065c001917d0fa230942968fc909aa25a2087c0c708a6151417b40f78a3e03948088055010a003c00180f71f7204ac08784c31f920fe406ac0d5184904ae0d8851f03c2057a07bd01720321514000840f1e66203c0c680cb00061eac3d6834d0dea1cec7f69271037e3df41648fe924024022072d019202e000c00080e520361514229812b1faa03dc7dc840f1e66047ea3086f90f62036c40b40f7831a032c2298545000604dc07b852d09aa047c7e48c250e4e1ec409a411f800603ac06d817d08c606943d58b17201e46141a7811e826f032c3c887ad026b036c231412ba02e039480d845320321514001800102563ee409a81971f9225a40cd84d503a614b40a787d51e661bd4a30413581ca406c80c901702563ee42a283b1010a003c0018c250e4e42ec3d986f709a65184799814f203a48ec798412b8002050c0ce81d281cb03947ea8829000202141d880e51faa04ac7dc901700063ccca3086f122fa1e140a0801481cb0ec4042800101ca3ee4095c40f12a1039680b90190a9e032c06d812b1f9203ac0d392d301ca05f2095d01701b640642a780cb0203000c61287270f6211aa078c6ef1131036e0008429086225747be40d59e66000c85d86f7018b3fb47be895f017b4804795408b815228da044c2e109124722042d019010a003c3498c9f16b208041ed8fe8810b003c349901916b203ec00786932032399c05e80851352000472a913b1fd209bc7be40858112404480c808b1e66003c34989890006098c0428c5b018a16741ab934b086e3df2062d019001e1a4c07d81f705ea1d6c3b38bd51a224f22042c089202240640458f33006e003c349898900060b5c1c69009028603147dc87c100d602143788d751f9102f60218ccd17a90226044800f0dc902966e08fc881473fb49a58f7c81130224809800f000603a407590df1f723f242148c250e4e42ec3d8901901463ccc8618fd514da405a051c00324b6405a044c055001e399473488850dca03b4620856b113902160758866801f0224517800f2026028c1ce84a1093e405c0528f33018e406404480851f72000c0008e651cd2153c2a28fd52036068485883f7017a3f2461290bb0dee49c47f485831586074a05ec05501d632f498040a3814a3ccc80b9019010a3ee42438003202234bca3086f122fa02f42a780a2817b000c8e29460814b0224045c00112f1021680c9017001e404c0448487000612d480d85451306133c0a1879d1c4a3f52007d019202e0004007808b0a9e15147ea901b0342050c0e9400f810a406480b83e701123ee4261851f014a3ccc8618fd50a9e003c5aa8cb3179a0d3c170817a814b000c92d8c5d2176028e7ea8c2512d23f22042d019202e11441f38089000600040428fb9098614ec05b8297001e3f548618f33018e3a94a1881951f92403c98083550a6502166979019202e022c2a780851fa9022e80c90170112121c0018983099e05143c4925b1e65022680c9017090e000c00080891b4e1a4c4ae8f7d01460fc46eb80a50f121bdc7f68f3307f2053c6978fd50a9e3e0c04540a58006399473484cf09a2151405985832035028e80b80011b4e25747be80c12032121c0019013080611440a78fd50a9e133c3ce8da8811738448698df919ba040466c40899b4e02241e69019090e00049ac80011dc63df400183f91e663fb437b878909a202a44954089a032405c0019011080a34bc1fd90d3202a10ac4c7854f0a8a3f5480d81a1280500566128fc88007000c80b4005a18a471a001c003025a1cfc00180051faa02247d091d1009a259c7998015025a0004045819d1b8a427c0d981d2811302247994015800600147ea80011cca39a400a80891f410056096896723a2110c862819d0271000e00a8003011704e47994015802a40440968001053500f62169092800700147ea819d002a40440968001025630ac00d8fa10006406409f8f3307f201ca001cf7d000a3f540ce812d18563e8401c803d006a0304809805f0006388480a4003800a3f540ce812d18563e8401c91e91f9204ac06e80290036009c0008c8d201e06446fb9007055a000c6ea81d0810b0154867403da03a0004096801520220a6c9d3403b81824b6c04340159efa00540028fd5006a10c406084650f521bf46bf401585e63df400a8049008e3fa47d0901d0b1210c401e803b0f160ee4249901880771bfc6bf4015825a005201ac45508a6407c6bc901a800b04b400083711e6600147dc812f104a3e8200ac00122e100362188742800b0dc47998001203204f42078fa0800701ec12c823d04c6407c04282ab23350006056801500023df40678003025a04ea001c0011efa033c79980d32012000c80d80151faa405c0069007000a0a0479c400d80b201fc14c850c800b00047be80cf1e66) (ReplayFast.packedGroup 6 0x402406687af09b61e548088613073a0fe46cb4047807200045d681ad197247ea022c00d1ef900e60068f7d00720114027901b008e3f2480c80071f42000c0008099087e405c80885450926133c0038fa101c2000c3df87151ab100e602780392035013e034800d1efa001c7d09019087e404424980410852011c7e480e10006013c7f48d590e361e3c80e85890771013e0068f7d240200347be8069009e10fc808800100e63f549a28faf1bf636da027c0071f4200347be8069087e404480b8429008e3f240708001012e001c7d09019092601040018045009e3ccc7f494610de61dbc38a83b90402041a034c00d1efa000404e80071f4201a480880471f9200347be80030002098c03a801f008a013c20f84211e663fa426a85cd11563f546db8297049a401c0ee82470e921bd4a30901680eb00347be8001013101ce0038fa12032011c7e480e1030e2c0480b4069801a01d47be4047801a3df40008047203613d40d380b725a605fc013801b005203d404b8f571cd6092c19c8c6f0562485c42b4047801a3df480b80392032151428f80071f42384421f9011256a124c7a98a4c807700043cc4039a032001c7d08f330066000c0a8901680272324035400da02e03040038fa10072000c80c803b2022124c6bf800d0dfe004c1f6403ba02e001c7d08039008e4054216844f0075011e023839d2032405c0038fa10072000c034901b0a8a114c01d88f908523ccc869804b07f24af2034c0472032405c003800100d23f542a780ef1e66012c1fc8073096a056a034c047073a000408780071f4200e40018fed018a10a486982cb09aa01a47e44047a032405c06080071f4200e404180032026114401d8429085a40541cf80a31faa011c87882cb09e213cc2108fc9094a13540528f3300d206ba052c39f06de002c3be4047a02e404c22890190006000480d854511f211a479987a707c6011c7dc40a388a2001c7d08039007610b480a84290182000c2a785e50f5a1cec0dd8f5d031a3f24165901a80eb00041764069800e3e8407086f10de60d2437e816b000206448078cc7191a03da023c149053500f6314870d0b3500de00181ab03423ee46cc8fd48063518471d845c800f00540038031253e00dc7dc80e9261200f47994031a032001c29f80030dee1e242698015006e3ee4003803120264a7c25a80e9262e3d4c0594037800600dc0758fc901aa00dc0008007002a20940a78fd5202e032c80880db01d63f2429f8100806f046400a8007006e3f2403a80691e66011c94f811480d33f5400a90112032001c29f800300d200d40af86f70e763d7432a8f7c80eb00dc7e49019000e14fc0018001184a1c9c85d87b30dee133c243803d104e3cca01ec003014500de00a9011006e406c01e89691a5e04440a78f33202e114c08f403d806e1564003403780b6005480880070002069c9698e0702aa02dc80a8ef909aa0a5c0408111006e3f540c49017089e032c8d34037802a4044003853f029e405c2c08f32806b00dc6494031800e00c400a929e806300c47be8035014a3ee201ac11907ce005480880070006130c29a853902aa3f2407890168063405c00a9011000e14fc22880db01820e442314015a02e005480980030002114401887ab0f4e1bd46f29015006a3df47f68f33081e20940a78fb91faa06240644035887e2572018c015202600c401a8451000e14fc01e8f33018e118c2148403285500f600a901320320004412814f0bca3f5201ad01908a200041cf9377202a37943d580351e66441c0a783bb1faa3b8c0958a6c806b001c29f80c7026e04ac2314031a0261144003853f000200c41cf8479202a3b8c7be80c1007900c6243901320321144003853f0006133c3de879d22ce1eac43c9015006a14d40184035a72e1562018c41f24a210a47be80c108c5005602a9019000e14fc001800101ba00c479983f900e6430c3728145090e3ee42ac84cf0f7a2fa429a917d02aa0052018d01700ea3df401880dd000e14fc0018035085210b480a90d311f2114c29a901a806b000c7f686f90f621bdc39d86f30dfa02ec003853f08c6114c22a844f2036407c80a92d306023f248048f5d006a3f5203ac003202e01d479980c7026e1eac37a92711fd248044af407580aa00041fc807481bb000c00080dd01d203ac7dc8fc9031e04d47be80bd236e1c9c3d88137220e3cca09bd01700022574003853f018e02fa05ec3f9203a02f49d3413581d23ee40758fc9000604d41fc885f1e6504d60748fb901d63f240c780dd000e14fc00191b7230a42ec39c86f71eba3f548618fed1e65047e003853f0006047a087c7991e6502fe214843f017e118a077c0bb00063fb407786f72582406a07bd00718be4022072c1891b32032439a40c59fda02ec6f140a581d24d2a042c429085e38447be400f9e66000c0624007801e405c80c80e520220154003854f1faa427c7dc9019014a021480b80070a9e28a47ea40a5810a405c0729011000e40642a78fd5026a03da003c0e52022405c042800f000e043c7dc80a5026b114480983f9006a257a087c055213d029600380e52022015400780f72026043c0c780a4825710b47be40f781ee406c0d080e52022015480b8085000600041ce83f91e66031c05b829728623f240758dff0a660954016410fa02e000c86080c90de2)) (q (ReplayFast.packedGroup 6 0x2541828211264200040f3858315d20012027c01b0a2a4aec19c82150126092c05b40478672389c32e8f1b0905006e02483390a2a1a8c27a801b008e013c3604047867219240118ff524ae432465c8093008d013e024804f0a7631ca027c01b082e012427a85150672013c86e802d11ce4e42027c339052a1d5404a824f0059006e024841709ea0ce4013801b05d225bc7fa90c9197231cc0498295009e1b5438f404f8a2a1a8c947932480930c1c0fc404786720a4414a844d049e239a022c12100f101062b682cd040e08244ad841d005900fe2378460807b0874000403b8016121427d4035a4364a5c2b5864b0e163eac01e40338cd20e9a018c5fb04820b94058402980524a5c98d8f928053003c2cd8571252e089479580158d1e0c12007c00f0d1e19b42cf859b252e0fe41e886590ca6193479e8dab024a22c4184917101ae3fc2007c00f000602841d080491b56283c8718e7d03ca0fe400a8f4d22e200a4319826d0bf100a636a838918c9005600180491b56438c1fc8a0f1cfa003c05083a10d1e00a406b80148053000c0248dab21c60fe45078e7d0c16003c05083a10d1e373400acd6303ca079c182801521ba0174196401586b6002c0048da5002d003e00180a1074201243478dab0c16283c871802b03ca0fe42f886251d32188406b86d521ae365400b8305001329e46478012800f19d42364005918211c2001c00700060fe41e683c90052009c05083a100921a3c002917108960b5405693451ac61abc35b830b26a2002c00784c301d2236c00482890025003e185853d0c8605e40758009002600c46474009893a3e8c7d2400580060fe42cb83cd079200a405083a10d1e049403784c311da0014007942302a6053c00a8e5512b60d6c00585f5228a4d140048031093a2452018c35b00260d0437484c70b92414a009cc1d207d003e0d382cb0dba3aba002c01714f20c140508005118211c430e8409171e0acc35c8f851c5d000e05083a10d1e37440018007002e002653c80a100120012006cc8f1fad002610e89fc800f3ebc71740038d1e000c09283088007090c6e880a107421a3c5c786d506164ff40b2400180123f5400184290002404480b8039006a4052001c003000a3ccc0038fa10066405c063806b0df21ec401c8a5f2029000600280010de6003a000c0071f42406424980051e6600e480a83930066407411d8fe900021dbc1da8429085e4efc7be4005800a00ec80c9017007240540038fa10006404402083930856124c1da87870f1a1e143c487410b9a407400884d0800b003480980091faa00e480a80071f42000c80b800521463ccc01980c70025001680b80091faa00340ce9013007240540008e651cd214fc0188149000a3df4060842d28c90016708800508860e02018d0170072405480984571e6600247ea8039202a001c7d080030066031c018806b20221be43d88463085200d62168f651ef900368098039202a3ee4006803510f100de19493f2806b001c7d080df007240541cb8457000600043c987970e4242ec20992bf184a4b0c80d8fc9201e31bc71c91fa801b405c2148039202a00247ea842d08563df47b29010801300040068f7d006e404400484291dc500260068f7d006a002402c803e8013002480b8549019600e480a8459031a02040018d5b001a3df401b901100a200d400380011cca39a414b80451f72011c02d804f203e0a7c152900925c6401a02dd013007240541cb91931656405a027c39d18821a0c2d880b70962197c094894d1a36079c17540478012405c2a480cb007240543d590a4808b001c7d08009202e15240658039202a116423383ff0f5500de01a800d1efa002480b8549007240540018031007d00d600490170a92032c01c901508b2001c7d08035202201041c9842b08c61eac3c5886d203100d601a9013001a02f47be4035801a3df400490170a92032c01c901500020e5c01b90111656464c01a4037807240541cb8009202e152406584590856118c3d59193165500d63d5804e801300e480a8009089e405a004c009203e011c807818b2032406c01c90150102001c7d08001006a3ccc01980c3192601a437b82a30e76378401b854f202d00d60038fa12036002480f8001008e403c039805b008a0a8c6f081a71f9203840d58fb9031640640d88003202e00342a78b011efa039480880352025016e80d805f2026016c1324045808e403c80c818b0072405404086090e6a000c6b4901680130024022406980b201a2004c047201e0aac0c590190072405404080071f42002479980590066030c034d13d192500260049011008e403c1559019203606c400380352026017c80b8039202a020400080cb0a9e499c3d8804f817e3b8a01ac3f9096a138a004c047201e0aac0c590190072405404080071f42000c24980351e6601a400480751efa013c01c90150726001c7d0804100060ed43c68719020501d62178d8c80d34064023900f00d201ce065901680d300e480a808103160aac01a8f330726001c7d084930082465c3c58085076900d602c80c3227a00d2027c4291c21011e80c80071f42000c80b854f008e0b3c7994047a032405c000901b001a3df4637901f0196153c0239013007240541cb901d2122464c3d585e4808f0004637901f035a00e480a8047016e32e414b82b1200e) (q (ReplayFast.packedGroup 6 0x2a06ac67721e620546e181690d11034e2b289130402171c8e640cd9f5e005a065c4770eda0db2064c6690eae294435682c303ee1ddc6c4828c80d317ec0344087810e1082063c0ed262d0316013863880cf199403340c38d4612f2060c2bf0a9902fe94f85c2817b1a942b5866d282e011c0e7898a817700d451840b98cee2bb41a381f7148a085a058d32502f900e601c931a815709e431440a78ada0b34473831b12b500ee69d8bfc803738641268617109a32242b980ab2436006c7768cf50d6e00ec38b40a586720602051d3e51212107a050c33905a2092c7c2409d86720b4415c409780820612049cbc90af1006628d801881233afc03c4087800a109a042c56d1d3d020e1e68a0a80eb0c0c34a40619ff62e740268b4b1da62ce201ac6350069016e303856910720232025c99f135d011e656859a806b015402d80470da6012c2118035171d017e00b8008806b1a0c90d856b252e14e402586d318ca18a406b803519a6421c8e0942100c1016e29c86d3130d01364f186071739012e28c80470cda1b4c02f929700961104360865304ba167457b805a8097011c026805f252e1b4c28c802100b601d402c8097003e012c2134075809a1b4c023804b1c45017e0268519008e1b4c03a80831c462394002934500be31b419e40838da62e5203ac0470cda1b4c2208b951c4501a6120822e80bf0a1412e928e80ab1b4c0e3862080a328d4629404d8da618840e386d311fd011e9a28051009a011c28c86a10cda0dec2b686d327ba43ea028c35f008d013673180468093180437040478ada011c024856d268a4fec026835924dd01369b1841e8097144413d4049859a4f4a023c56d26364d148718635228a17e201cc59510a5006e9fc91d8800b001402390e6800b00140238515009a01442c8801b0da6011c026801f003a1b3436a80171ff6001435c804b10de010c012851f1eae33ec16f865b0072150c370874721e620d411982ef00922a049a18b4a80a302442264039a43600e42ce404d808e006c02a81d8809714540238b8900960134226404b808e439c02a8444808f006c02383d50782001435c847707a60f1c11380751a361ad402a87d3010d011e00d86d300860ec400286d50d9a1ae402383e7009622fc02f801d003e0f2c02880692576009412d8f5719f60cc42df833f002e1f8c04140698a2a106c224405f8096001428a80690836322402f93050452164495d91c701a63412034c069010a19642bb8055010f001428a859109f2494c0434085809601a401583e100aa0b9c002801b0daa1ae428a92bb0b22034c057862506c22ba40f58fe480d3001400d86b900ea012c02383e70daa1b340168d4f041e0eec04285bf00d1021628a801b0d72001436a859104b602bc1b04075804e2512025c00500361ae419183c907860f5c68d804b15762f7c625404b80360f5c1e1800506461ae491a8d9500aa001428a804b0b21015600d86d50d720152025c01b0daa4d42023c01b000a145436a86b9008e471c0258449083601560428024808f001400d86d50d9a01d4023801f07ae015c02a83cb00a2027405083050125028623e800500361ae435a86a30d06197c2b9916909ea4aea04ec3050126042c2df8017096a08cc0ae82211f35024e85887e3208d011e002801b0d9a1b5435a86a3008e196c1738d1b1e5e0c140e782251e55011e002801b0d721b3436a86d300ea11f435a80851c4e05e435187d3012600ac5e491390776083c3f18fff008e4192049c01b0d721b5403a847d010a389c0bc802d0552145400d80050d721b5403a847d0d6a021471381790fa62ba404380970891021e99e8230810b14ec20d84171eae346c77940838a86029c7fd87c7144901d623e85151d42361200dc0050a2a006c10683231be2145400d80750c52480422440758d46006c002820d06460eac03a4039802e4c841828a790092087401c4075841a3cbc5c7804f8cda4e6a017c1e51145006e00d8323005d012600b89fc805f006c94b8b8e80371a8c024805f0036105c0128f57005e013c01283ab28ba18a415785b50c4100be00292ef005d01ce3db8b0503fa2e4a017c07500e61454024805f0036009420b8f57009e4a4c18784d5085211343109341066a00bc02a804b11fe319405c8083010e02147cc82351e29021e7e282351e3d0216070816f22ee1c040438f77046a3c42041cf9f1fa63f1c7bd837707d64ae203ac07300ea034c63240758092017c00d85150d46009420b8f57009e358c36040738092017c00d853b004901ae6a087f880d30c143f1801704663ff202fc5150836379c41085f50be60a840bb86590dba13e4048823080b711242c8805981a64fda027c6bd0c924322024c0050036106c20b8025114607cc8758629171e3f940f981f1003a1454351853b082a034c7f382bd0899006e00d92ba808f092464f401b800a14546148590800b145435183390036085400286c10046011c14a828d0126378431340478036145419c86a3000a1b04024804705024aea023c0230c920ce414888d7012631bc31340058a2a0ce400d8215257602540238179009e31cc1468005179205b2002c339009e1ad400d8515257608540248c73051a02540238e070d4600143418e48800b1a8c28a83391dde0c1c36a804f0d6a006c95d82150092005c53c8c73051a) (ReplayFast.packedGroup 6 0x12c04f807904ae17ac71788e72436156c0528e390015029603e807b1ee625fc7ba40a180961b5405080a5018600bc03c40c38daa19b4915804b01420294008808100f63e2c221845b05a64c1a052c04b0022020403f902c81432424043405190b2204c3b8805080df38fc465405980fa020402c40618ee201f403f805f11260bfc44a405f8ee24e7202cc89f1c7e2282028d337109d012e347887a807b1a1401bc0150057022c51840159f5e008406187a3006e0054185802b079e0ef41e68da7007a07544bb804b002e29ca025c04b1a36029405780a08097489c725403d9b4e00dc054803d1a4200ac1e6801506164e1c1e783bd03aa04547ed804b09423e44006811503aa34840108d1b06160cbc7da8133132625f44b289a5136217f41d1404b802a0c2c70b80a900560f340109387079e0ef46d38ec1021a03b407584f31fb200344118d13143212bc91f400d86b6003201ec0a90056008400a830b079e0ef42898ee5080e07540868115020214ec076871f1de6003201bc01523661a04348402b8056487c6fa402b85ae3b446978015005609e422580531bea1adc94f8da703aa426c18585e9021a307c0748531006e364c03740378616075400b804b022a3f62015cdf50d6e005401b909b002a1e6c6d38ed1005641747788229006e34bc2f4841f20ba02cc01e403785ae00ae0108df51b4e1adc00a879b051a0a541148e111e7200ac8d983091e7100ae84d830a802b030c6d3802108ea19bc7a180371bea3b4469786b7021200ac211805100be18c42af892d00c2005414a812912ba1a0c02c4015802a3d9c1348e110b0a12e2030c6b7004201847b393bf0b0a0d42030c021052a25744b3835080bf00841f8810f04320a54067868680a30b5c23a8f431b4e1ca401b8021043e01441f98d2f0056108c00b868f007b0c1453c8df9007a2f8a028c0371da201440a2840080a311d47a18da70e5200dc6fa8021043e3b44697802b08461adc2cc84c309821a041d785dd050e0b5c6d0805e805711d401b8d2f1da23d0c6d3802b11c60214347863107e20144030932718e60c141088ded016626f40044061806e3b446d38d2f00560084418863121b20fc403085eb0522033c7c24061806e2cfc6fa4051806e3b446d38d2f0056021401088310c6243646fa86b705ae215c2f58622805700ac03040378d1e369c1de80370196144c03084a100a211d47a1802d024a05941de84751e86369c01b80cb0a26018401681250942145c35b80511bf614145d5862909d6508a030c57b00c1032e0288037077a11d47a180c31b4e00843378ec10d1e20c45618251109a04843bc86191b06152c0f38291014a0c147088403096637f2028c037004219bc2478051006e0ef41e684751e86369c28984a101963d940cf83750afa20bc126836281970084037877904a22f0c016812502b2508c08c405191d60ef423a8f430186369c010866f1eca0144760837b02120a4414a81e5005901460e481c31b4e3d9401b83bd079a11d47a1851300a201be10881e900c30944090405180420a4c05b40379b4e00dc0308051063a3dfa028c037077a11d47a1802100de2e6c0658da701be10940378061006e0f341d884751e86030c010866f094e10e405986710d021a0c02840df81be470423a8f43219e28ca06fd1c11b4e018401b80c3004211d433785990252369c065842501660f341d886710d021424028c05114f101be1de8ac300c20ef423a8f431b4e00842508779025601bca088261015e216a037c125004211d47a18da70d8a288c0e54061806e0ef41e684751e8600840308e0d1b29018606183cd08ea3d0c3378d6f0196018409281092846060c0bf84c303360fe40ac40618d061a043388da701961094089803703ee0ef41e683b108ea3d0c01681e5270e01bc28488bb14f2037c028c8bb270e323c1828061206e2884270805081bf1a0c3408a791b4e14241e683b11e16132c6028d351a4e35341398c4c80df005c16b858a806f369c01b8ded00de04d41de80371bda01bc06f8109077a0f3423a8f430186369c6eb8d1b049e2ecc07c8145249103e679e82bb03e9037e23a8f431b4e00843bc8e3914020adc1b1824f282600b2037c0371bda0f3423a8f431b4e008410881e501be01bc70880b705620a4206fc403006f0ef41e684751e86369c9a683f9006e067c0d681a902b23a242ee80df06b500de08e83f91b4e11d47a1934d077a030c010866f006e009c2c18f631f5e1c7a01bc4751e86369c82289a1070e375c016853d024a2e44485815901f216141be8037288904766d3811d026a0fcc23a8f4300420ef468d84d6826b44c42978ee319720a3a08ecda707f24d341de819f035a06a474481590bba3ebc1ad40c39b4e008423a86a50d42192c32986570d461ac477f8df5084a01c489980c312ba0a5408e8b7281871a84351842500e21a94061852f023b04741fc8dec82573b441e7802c82530e5400e84a68243107c2fa411f80ee3e4208cc3f911d904560da8930821f15bc9c940cf819e0ff2083cdb91b761b02081c1e703ca0c4c86e41019c0e50f49c484a481ef34a4993828c81e32c4459a40e78bfa0ecc07340ef8c0a17c2072c5030946010a070c6ad119a1d9449940df91d63c14898809881bb2f2410c40db98fe0f4c6e88016807300e475786d506b6)))) (q (q (ReplayFast.packedGroup 6 0xa62e48ac8801b0d0c01080c880133ebc031941700120d6c18282250002005c647903f005231cc22f40099f5e0c1400b800900c6505c336856b24364a5c341804703ee0d6c6479443207a24140b6847f090203d407680f305be457c2808fcf1f4a3ef481b84df144a2dfc923875e8013018ca0b8faf0cda003400480b5035a14ec9b280710d1e005c647830522f2000481f80290ad6011c23f4029871229e42d390408013003401a80090a7a1a8c02740098d1e01942cd856f0042018ca0b8faf002e0d6c0148223060a42c400440658d1e3ebc032400d9f5e1a3c182800d0cb6438c031941700fa0bac09280ed081901f62d1800f024a03b40ae400d8d1e3ebc1868063006a075400b81150019018e031807d0cba194432d82e921c6011c04985a3078a359c9ae407d867201f405e8ff50672135a031c07d013a018ca0b809e813b06847d7803518e6075c31280bd24a5018e19c809d001e49140318291017a1024312409d8d1e0ce4a0b8faf060a3cac4af815f02c20824168809d28421c4203ed41700fa027e05e822480fb01f494b80290b3615bc8589356813b4ba446d407d814202f403e80af013a027c2b780dd1dc6438a04fc2090672346c574862480fb028405e809f01561b3403e409f84120ce4a0b8faf0cda0d8404f865d0ca2196c174942101ba438c2d18d67243e131404b92e923ea0cc2050c2090672505c7d7866d05a209e41b0865d0ca2196c871809f073a12ea04fc3610cb6194446e40979d861c22032d32100c9020633c92f7047e03ba03fc2ef05c20b8c4f4407d9f5e0196182801700c90096002940500490196032800080f715b44ad82531b26182c776406f868e0b843c187650dda0da40a38dc280c71c34895859e80c3082470d8078803300646b6405f80324b1a02cd26d02ae24c2028d32101ed013e23e804e80970cdc797832c808302a452d403d861a04440ea8115023d006600c881301be012c0ef80ca803300640fb805f00c2012c05980fd01bd0066020803d01be017c3ae810900a2224c00c80c280a31d7401e810900a2037c02f804b1b8602a4453856d012e50841d640518082017c3ae80df00a20d94025831b014101063b8875d00a201f40318759266e224a01ec06f00be1e8406f805900f600f40208861019e21c201ec07b0f421dc401e809f019e048201ec07b090e017c01e80df009601441b2801b03be21ca03dc11900bd0166040807d0f9238fc243875d00b2370c45c406f890e017c06f8113023203f4037405f807a1d4c02f807f00f60404086810f01b501fe0fb805f007a1e84025866300fe036c08680cf0a1e047206dc0df0096291402288ef23e2012a03fc1f700962224480889f040647c452288fa80f71d744408dc31105018e075889480bf018406f804b015221c42b6809103ee1d743a9884f1b86036c03f403d909e01ec01e805f0ee2037c07c81f70252027c1e98062825300f410080f98ee24cdc3ae80ea80f700f43b893370eba01ec075cdc3115d01ee3b8803d009607dc03c8201013d00f603d803d009602cc3ae875303ee370c03fc8b50202220a03dc03d00be03ac03d83d3041901ee02f875d00a203ac0fb82f501f60bbc31e803d0ea601ec03f8b8901f209c444540f98f921d4c03e808100f601fc27386ab04ea212a075c05f01be00f407583d500c61d4c03d807f10e23e3442540eb80be11e43ae805f007a03e4075851b01be04ac12b8e3081d7037c0958257005a0b8403e808101f603ac17a8133238e37ac0948f21046e3f32094c0df009617b4094413381be095c01680eb1bae01441b2804b0d0a01f403d830b1ee104ae170804b01be04ac09a81331f8603ac36d8129812204a209ac0df00fa020403f8fcb0bea03ac36d413381be10fc03181298252012a095c2e100962dd4094c0a9117903e602f881120ee1d7406f82f101f62dd407c865908f608e43028051009602a445e808d122103e602f875d05e203ec6bd403d81be1d7402f804b007a00660c281f705ea0bbc07d82df0032025c3ba405f90ca03e402f87c900fa020471f8861023221a2090c8c5266e226a08cc0df060e018202fc10d00be212c087c1f70ea6014403d807f04e10436086875300a201ec904884a80bf212c3a9805100f601fc02f93df113d017e3b8810f115a4cdc02f410f80fa1dc4028807f1dae017e040807d0f9238fc025807900be0014434405f80be2252086c7c90ee2014403e808100fe23ec4798e3f120600144888ed7119d03e60258663085203e4086850f021e046403c811d911e18043a38699122104663a981f70202212a087c429022607dc08741138166012a087c4290eba043c6e18854821f1f243b880df00a201fc453889300b241a40208894821b10a43ae804b11f601e40fb8109913e370c45b410180f601fc8d440f98f42033c43240df809601441b2801680a3012c02886770ce6230a028c05100961a240ef80110197042c439405190ba01440658870819f020403d85fd1db9032e054804a8187012c050c0a9117a370c453409f914e4cdc467406f8f921dc403e808100b2027c99b806e813f1f243b888c7266e0162028c05110263ebc36a83370f921d74050809f000a176c02c88551b8602960fb931a813f15b433686d5245601f403d807f013e4f4c48480a5024213bc7b740a5a7a6) (q (ReplayFast.packedGroup 6 0x2ae01a80b303ee004403891270aea204c3ae87b505de18f404f80ab1b363742055c0110ada1a1487183b107a24f4c91a800b10a60cfc302835d1886125c575409f811a004203cc0a913ee403450640758a32027a038c10b0021012e03a89fe802f4a5c70c861704f21892008c0110052005405580110052369c03c83cd1da20f3487180530a8d004605580110ad600a466281c107410046008801700e202aa008c04b18aa02d4021801700223ebc05c80bb017a17ec48740bd808631542928011017a30d448740bd802239046778601201a2f8205dcc55002202ec5868aa5201a2ac205dc57510321f6402180bb029628f456e40bb956a15a454c40b9938e31540218011121e157464b404b8156018c00b80ab004e1b547a68079005e350402540b5806a02aa057cda7005102ae05480cd14ea29c40088941120e02ac05785270ac220b2057c47523e2204483b88130fea02a416e8a6f0d06313c0598005141a277c977937e8157004405480ab0a5602ac05780a918460a9c08b40af8022010c054852a8157033405489c50bf629c2053ce1300390296422801c81171b54045402380461102051c02312c102860118806813f008c628409b8046360a04bc0231f6d024601192928117008c360408383de333454140758d16279a039c5150039017628593d3001618a49a890d680b7016c2b6805d0bde002c0148dd1263615b402e85f103ca33d41df82b70ada011c24186b90d6e374436a84fb012e05e468d8ff51de5017603986b90d6e15b40238dd1263611f436a8a0900ba4d0486e809680e7374401483bf00b61ae42b680472636002c30f86191b26079467a896f04b232c4001895e80b71adc2b6804726362f2420d84ff04360794241802d15f603140bc8de1204a1752024c6990cd20122020c02301364a4a00ec083006a296c04186d30116027c0208665003a2dfc58c870f14c62dec34c83470cf6171c02d89e30d4201cc5af8953099a0c6428b8b6a80e7008c048401d808229843878a5d14c61a640418075013e01cc06985c70a5238a45d38503101a0dfc00e8eda813f027c347804101062bc42ff80a0813f008c02080830d1e027c69385f70bfa34ac66b86a10042201a048c39b100d01060418035008101d603a8926803b008c3528961100e31e473181c5003901d603a8091010501d6054808314c204b40398074814300d4693409f806a020a048c03514b5020e3478082811701cc50d408394b2298402080830116023604280288117020c4ed8089016607dc52584c7204227ca044c56d1cfa00a2041c01700e746cc5308041236629844ed8071016607dc03989f31276020c0144073804600d47d780b303ee298c33986990a3a4a4c051801112762f9c5f98aa108e62fd2038cfaf004f009c014406f9ba210f49e940279aae39f496883c9179215b455f8c90803b15ec013801d109a08e419e406d8152287c0548a7500da005c054810b14dd01b603687310c0a0d1c33b8e6d05864d12036c5c901520d1c33b80170d124a8440988110eba41dc532852314b60ad403889de80770ecc46640239dce19b4011820d00761904335806d1d7638f411985bb002101b603682db05a600ec05b866b0c8e0c242ec802880db008c766866b060a19b41068e3d09b22a0c98e8073068e3aa202fc0d903ad00ee01d805f01ae4aca01dc05f00461aec33686bd0d6a19ac337915900de00ec03691870442041a036c6410d7a191c59083848077017c011806f00da4564336820d016a4c9c35d86410c921af435a866b0c8e374c8b184bf098235dc7fa8b8f238e0f941fc844d02e608cc01d893f1ca501be35e866b024e0c24389406d8c82191c29c84be80bf008c993805f0cd619b410683091ad638f4116800080bf017c35d8f4f0cda008c10693270c82191c6368127097e147c4b6860500da0914336866f1a8e32bc96b406d8cda083433582331ac238cc11a8e5880bf008c35a82770cda19ac337820d06220c1487d8e3d28d608cc6578db48057199c291802a809301bc356402b88de243200cc2010cf201b410e82e1068e00644158aed011200ac18a4019868e0b8433c85650cca454c8cc8835106e20f410281fb0b0e1d7438e876b0fc21e0c2d691c901c64fb41b58399025e062400c402b81c61844307812f00bd00a63478a37005202a405d40298052022c518802b146e00444f686770d12204c3ae804313aa385430a822a805700ac51b802900220f7c4f686771c821a24409875d137617ec71a89e28057022c5188009005300ac2b68a3713da0124046809103ee00a41b289d505c203546e187810eb61d944dd8767103a02741a991ec805301240148b3d1f5e2a1a014ca370ada023404881f7009227b433b80d5127620dc82880291f5e0274630835323ba00e2014c10b0051023602489ed011a029401a8a37013e3ebc59e8c5b204102364f68a3713aa035451c883701723ecc0464049946e012413189ed006a15b405080a716b227745a88b5b0a1641c401f8b52814f15b42cd81f7006a24ec810810b194102862b690e3146e012413190fd27a501264f680350ada198c1ef809103ee414470a89d501aa24ec024810b0a41027e9ec8802813b3ebca0b8009012706140538dd080fb02a44ef407181664e844fb406d89321a9c069406580da102a027c93b13ed) (ReplayFast.packedGroup 6 0x3ac0858010805b00d4055869d01aa0004002800b040600b431d82e100760232016c0010406011c002800b01ce00e2001c02f005a002c018805501aa024405780028063010401f8095006100be020802d007e00bc19b86a5011601cc34e8031800a00cc055402f8d4a00b419b808b015617fc2fd800100de0042016c03f00820b84055805b00960d1c605401580c601a40db805e801700a434784751b4e00540058507079a3b5476f8e9f03da4b1404280e501f61adc35f83ef0ac615bc2b881f700a600bc07580cb019a011405f8d95005a00c2022c0e9141d002e23a800b0b323c3c0d5804523824b22022ceb700171a3c0758da7002a035400080e3000a01140358699001632d4041404581c600042b28da701aa01842e384aa8063004404f804500c202a4026803080d7034c03c406780f602da016c669005a37ba02fc0470dae0c2401a820d01c63e6c088806915b5011e8d992d500724b548d980770dae073401f82130156010471a90f31ed602cc30086671e9e2b84031403d84322b9a007c00503de0102005c66501c1000e033856d008e438c1df8d1b001e0f341e4859b0d1e017c01a93d3246a395400580031e9a01aa001c305007a4d44001406780be15b487180470b364f4c1058e0f246a007467988530016019c30c809106c24d0418f80a4815f135428e401d88360072051c1770039024e20e801c810f13bc00e407b8a760072034c5350039019e289801c80c7144400e405f8d1e0272004c68f0011015e00480de80ab3ebc0654023a39202e2002c00500aa008c06e85350db1008e057800580aa03bc02b8011000a07fc05580db00aa0084011405781ae015475c80da800b012c06b80db00aa159c0118005009e0084055806900b614dc30281750081015606280af008500de2ff80aa805b0b8c170806c804b00940168063006d00b60128faf006e505c0494025805a015403d8185000203cc04a805f1f5e009403d8e1901d601540c28339051a0b0c437802d00860cfc02b80010086171c033803880f70ce40128055051a0b0c016805f067e004403180df01a10156016802500be015403d8095000203cc04340958d32012a043c0011c3203ac2b281f700861f74317405583ee00b4008806300a9015e83580b480ab0004059898d007100b602a80a30672018c00293250432040c043802d012a015c22340a380aa004403180010bee0ce47d78005003a1a7402f8025051a0b0c4378043067e030202ac0fd0052009420c86a500aa3ebc051865d0ca2196c17480c70be24d4404b82bf1bd20166182805881470ce41ec8005100a02c4864402581e20ce4051827d04a6017c192802508921adc008806300020014064823f0f3e1882078c25300c6037c05182c30022017c19f80d19f5e1a6c9c380c5018341ac02d40a384a6004411f805f00c600049c385f70ace028c00280c901e9028e129801100c600042b385f7270e08fc02f80c501ea004202fc05500be06b42ac405f8da603049db4055833e03440788faf00be028c2aa805481e303440cf8faf21b503460cf8faf01a22e8c31240d1a68a067c7d7833903ae0344148882f047e004403180010ace17dc9c380f101eb2a445d040f181e2010a079c5fd016503c6004803681df00d4000c00114e500f6000803c80b3000402c404d80020132076c0010b7903ae0008a7881c7000411940df800222ea06ec0010a11036e000848c81b3000442840d780021c9206ac0010afd01de0008076819f000464740cd80023fea065c0011d2103260008d1c818b000447e40c38002308205ec001199d02ee0008be2817300045b340b58002319a059c001148d02ae00089ca8153000459c409f80022c8a046c00117dd02260008b0e80ff00045fe407d800233c203cc001181d01c60008ab280db00045d740658002234a030c001173901760008aa680b70004512404f80022842025c001150101160008a94808300044f2403f800227f201cc00114a900460008a7c8007046c0324001805200fc01c8045016607dc0088001010a01ec001804103bd000e008803f010a011401c807b0166081c2b68061141e01c40f186851f5e0c141ad849d000604c2022c011011200fa020c8130eba01fa01fc0a9007227dc0368a7500e20044537804100f100060548001172600040388039007e2cec5928b9703723ebc5a6403f80721a1404e400180e200fc059932100721a14022804b013a0002025c07113c240344e7400181e20002022c011007201c40548b8d163a01b48068041166500fe01c8071002202a401f8045171a2c745c98307201a2cca022c089002100fe03e80350022007403e856d015e01c44ee89e113ce276401f81de800300047d78304807302a401c89df0022012c0228028809700442b68071009e15d4409875d004e011c9e992350016214c19f860506ba012a027c03900e217244f0403980e202a401c8d3100b607f401c80a9009d016e01c80a9138900e60138011011a00d402180b31caa004402d93e51c5e027c0fe856d0d0a00a4871800f00160ec41e88039067e44c491a86050c3237a40b8807f0eb641dc19981590f96048c07f405b81561a1418280110ada01c401380290166438c717838b0bf2016c02e40ab8022009c7a693d31a82002a04fc02700e2027c2e489c6813f00d4055809f0085))) (q (ReplayFast.packedGroup 4 0x540278faf00b6001c000931b001100067d7800703ee02cc02585fd000201042b6801b220a0204075400981e60002003c0290096002400085f700221a8400b802101423ebc00a835b019e238c075800700a2004c03980a700f600746398619049a0b02009c0eb00120004353801300ca030c03680190081004e075801305c60102009c009000215942fb8011002601fc015808c803b0074053902500cd005e00480010bee004447180eb000e15942ff800300e20224076805d00270b94354821d0cfa05ec3b4851f09ba029a004c02700260f640044013804e505c5e4809d1f5e008c008856d002e169407590b1019e0d6c18280128047009c2e68008803f04140274015813a000400a80110bee00b40204015804a027419c86a504a62bcc7158e6b0662197432882e90046007c00a819b0346028c01e8419012e016200ace2b0dba31cc00a882e803f094c19c86a5051a03f440582d90136007c0434023804a39ac01180fd1379008e00580c6803f026400f8ae6802b094c46b82e906720cc457980ad011e4a140498d1a8007010400180350002005403a803f006e008a00ac003006a010406a8015005b00fc011c00500b601240254015800600d400080410cd2002c02380150d3a00b405d80bd00fa008c170846f0cf61d6c31f828b0ace) (q (ReplayFast.packedGroup 2 0x1c18b400d800a3ebc055800f03fa0032007c011000a011c01a8faf01c60364000800e802300147d78002801b010c0008a51009d001602d8005008202ac0258003003d002600180d8800b005406c8041000a0004027800d0095001e07587230021000600080070c0202aa003c0070165000600380571f5e) (ReplayFast.packedGroup 1 0x347800b000a3ebc007804310de000400180090156012c00680a9007e468c356834b22f60b943b487770cfa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37845 : (runProg 6 (evenMask 217) (s37845,get4 s37845 0) p37845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h36 h64 h69 h78 h84 h90 h91 h103 h104 h107 h108 h116 h118 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s37845 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R Z7553 u108 108),(R u1 Z3 1)⟩,⟨(R u20 Z879 20),(R (R Z4966 u14 14) u78 78),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5494 u91 91),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u62 Z2792 62),(R Z6276 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4191 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R (R Z5056 u14 14) u78 78) u127 127),Z1108,Z1108⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5637 u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6452,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z460,(R Z4587 u127 127),Z460,Z460⟩,⟨(R Z1365 u28 28),Z5299,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2347,Z5769,Z2347,Z2347⟩,⟨Z3376,(R Z6690 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z4839 u36 36),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1652,(R (R Z5396 u90 90) u127 127),Z1652,Z1652⟩,⟨Z2566,Z6030,Z2566,Z2566⟩,⟨Z3616,(R Z6992 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3868,Z7604,(R u65 Z25 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4986 u14 14) u78 78),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R (R Z1920 u69 69) u103 103),Z5519,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z6324,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4283 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R Z5214 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2180,(R Z5667 u36 36),Z2180,Z2180⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6524,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4739 u14 14) u36 36) u78 78),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1479,(R (R Z5323 u90 90) u91 91),Z1479,Z1479⟩,⟨Z2403,Z5821,Z2403,Z2403⟩,⟨Z3425,Z6773,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z740 71),Z4883,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),(R (R Z5419 u36 36) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z6078,Z2613,Z2613⟩,⟨Z3672,(R Z7097 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3994,(R Z7740 u28 28),(R u1 Z44 1)⟩,⟨Z1032,(R (R Z5006 u14 14) u78 78),Z1032,Z1032⟩,⟨Z1959,Z5561,Z1959,Z1959⟩,⟨(R u121 Z2949 121),Z6366,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4362 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1177,(R Z5247 u36 36),Z1177,Z1177⟩,⟨(R (R u107 Z2239 107) u108 108),(R (R Z5704 u36 36) u127 127),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6568 u28 28),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z564,Z4777,Z564,Z564⟩,⟨Z1554,(R Z5342 u90 90),Z1554,Z1554⟩,⟨Z2455,(R Z5852 u127 127),Z2455,Z2455⟩,⟨Z3503,(R (R Z6843 u28 28) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R Z784 u14 14),(R (R Z4929 u14 14) u78 78),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1743,(R Z5439 u91 91),Z1743,Z1743⟩,⟨(R Z2664 u116 116),(R Z6150 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3727,(R (R Z7252 u28 28) u104 104),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4079 u14 14) u78 78),(R Z7809 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1075 u69 69),(R (R Z5034 u14 14) u78 78),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1997 7),(R (R Z5597 u36 36) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2965,Z6404,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z392 1),(R Z4486 u36 36),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),Z5270,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2316,Z5738,Z2316,Z2316⟩,⟨Z3325,Z6632,Z3325,Z3325⟩⟩,⟨⟨(R Z598 u108 108),(R Z4803 u91 91),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5366 u90 90),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2506 u104 104) u108 108),Z5974,(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,⟨Z3568,Z6895,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1762,(R Z5460 u91 91),Z1762,Z1762⟩,⟨Z2743,(R Z6216 u104 104),Z2743,Z2743⟩,⟨Z3763,(R Z7464 u108 108),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3833,(R Z7578 u28 28),(R u1 Z9 1)⟩,⟨Z909,(R (R Z4971 u14 14) u78 78),Z909,Z909⟩,⟨Z1877,(R Z5501 u91 91),Z1877,Z1877⟩,⟨Z2837,Z6294,Z2837,Z2837⟩⟩,⟨⟨Z270,Z4215,Z270,Z270⟩,⟨Z1116,(R Z5197 u90 90),Z1116,Z1116⟩,⟨Z2138,(R Z5646 u127 127),Z2138,Z2138⟩,⟨(R (R Z3093 u28 28) u64 64),Z6468,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z470,Z4658,Z470,Z470⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5306 u127 127),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2356 62),Z5774,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3384,(R Z6704 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),(R Z4847 u36 36),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1656,(R Z5401 u90 90),Z1656,Z1656⟩,⟨Z2576,Z6040,Z2576,Z2576⟩,⟨Z3633,(R (R Z6997 u28 28) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R (R Z7648 u28 28) u108 108),(R u65 Z32 65)⟩,⟨(R Z969 u91 91),(R (R (R Z4991 u14 14) u36 36) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1924,(R Z5526 u36 36),Z1924,Z1924⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R Z6334 u108 108),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4294 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R (R Z5221 u91 91) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,(R (R Z5686 u36 36) u127 127),Z2187,Z2187⟩,⟨(R u62 Z3188 62),(R Z6534 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z4744 u14 14) u78 78),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1487,(R (R Z5328 u36 36) u90 90),Z1487,Z1487⟩,⟨Z2411,(R Z5827 u127 127),Z2411,Z2411⟩,⟨Z3441,Z6795,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z748 71),Z4889,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),(R Z5424 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,Z6090,Z2623,Z2623⟩,⟨Z3690,(R (R Z7133 u28 28) u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4046 u127 127),(R Z7753 u28 28),(R u65 Z64 65)⟩,⟨Z1049,(R (R (R Z5011 u14 14) u78 78) u127 127),Z1049,Z1049⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5571 u127 127),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2953 121),Z6376,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4390,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u20 Z1187 20),(R Z5253 u36 36),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2255,Z5711,Z2255,Z2255⟩,⟨(R Z3233 u64 64),(R Z6582 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z577,(R Z4785 u90 90),Z577,Z577⟩,⟨Z1564,(R Z5347 u90 90),Z1564,Z1564⟩,⟨Z2463,Z5858,Z2463,Z2463⟩,⟨Z3521,(R (R Z6879 u108 108) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z801,(R (R Z4933 u14 14) u78 78),Z801,Z801⟩,⟨Z1750,(R (R Z5444 u36 36) u91 91),Z1750,Z1750⟩,⟨(R u20 Z2675 20),Z6176,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3735,(R Z7322 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4091 u14 14) u78 78),Z141,Z141⟩,⟨Z1082,(R (R Z5038 u14 14) u78 78),Z1082,Z1082⟩,⟨(R (R Z2055 u36 36) u56 56),Z5609,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6412 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4498 u36 36),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z5275,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2323,Z5743,Z2323,Z2323⟩,⟨Z3333,Z6652,Z3333,Z3333⟩⟩,⟨⟨(R Z620 u14 14),Z4813,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5372 u90 90) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z5988,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3574,(R Z6899 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4952 u14 14) u78 78) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z5466 u91 91),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2758,Z6232,Z2758,Z2758⟩,⟨Z3780,(R Z7491 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R Z7589 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4977 u14 14) u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1893,(R Z5509 u36 36),Z1893,Z1893⟩,⟨Z2843,Z6304,Z2843,Z2843⟩⟩,⟨⟨Z286,(R (R Z4254 u90 90) u91 91),Z286,Z286⟩,⟨(R Z1126 u118 118),(R Z5202 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2149,(R Z5655 u36 36),Z2149,Z2149⟩,⟨(R Z3120 u108 108),Z6484,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4691 u127 127),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1459,(R (R Z5313 u90 90) u91 91),Z1459,Z1459⟩,⟨(R u126 Z2377 126),Z5779,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,Z6717,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),Z4853,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R Z5406 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2584,Z6050,Z2584,Z2584⟩,⟨Z3642,(R Z7072 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R (R Z7695 u28 28) u116 116),(R u1 Z36 1)⟩,⟨(R u20 Z976 20),(R (R (R Z4996 u14 14) u36 36) u78 78),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1937,Z5535,Z1937,Z1937⟩,⟨(R u57 Z2941 57),Z6348,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4322 u36 36) u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),Z5231,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2230 107),(R Z5691 u36 36),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3198 126),(R Z6548 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z548,(R (R Z4749 u14 14) u78 78),Z548,Z548⟩,⟨Z1497,(R Z5333 u90 90),Z1497,Z1497⟩,⟨(R Z2426 u43 43),Z5838,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3447,Z6807,Z3447,Z3447⟩⟩,⟨⟨Z758,(R Z4903 u127 127),Z758,Z758⟩,⟨Z1712,(R (R Z5430 u91 91) u127 127),Z1712,Z1712⟩,⟨Z2651,Z6110,Z2651,Z2651⟩,⟨Z3696,(R Z7158 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4061 u14 14) u78 78) u91 91),(R (R Z7762 u28 28) u104 104),(R u65 Z68 65)⟩,⟨Z1056,(R (R Z5016 u14 14) u78 78),Z1056,Z1056⟩,⟨(R u7 Z1984 7),(R Z5580 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),(R Z6384 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4406,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1212 120),Z5260,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2266 u36 36) u43 43),(R Z5716 u127 127),(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨(R u126 Z3303 126),Z6592,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z584,(R Z4791 u90 90),Z584,Z584⟩,⟨Z1577,(R (R Z5353 u36 36) u90 90),Z1577,Z1577⟩,⟨(R Z2475 u64 64),Z5918,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3527,Z6887,Z3527,Z3527⟩⟩,⟨⟨(R Z805 u78 78),(R (R (R Z4938 u14 14) u78 78) u90 90),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1754,(R (R Z5449 u36 36) u91 91),Z1754,Z1754⟩,⟨Z2722,Z6188,Z2722,Z2722⟩,⟨Z3750,(R Z7407 u108 108),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4099 u14 14) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1097 u30 30),(R (R Z5043 u14 14) u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2091 57),Z5613,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3018,(R Z6430 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),Z4530,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5290,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2332,(R Z5752 u127 127),Z2332,Z2332⟩,⟨Z3351,Z6664,Z3351,Z3351⟩⟩,⟨⟨Z625,Z4819,Z625,Z625⟩,⟨Z1637,(R Z5377 u90 90),Z1637,Z1637⟩,⟨(R u121 Z2542 121),Z6004,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,(R Z6922 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4956 u14 14) u78 78) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1793 107),(R (R Z5472 u91 91) u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2767 u118 118),Z6244,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3789,(R Z7512 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R (R Z7593 u28 28) u108 108),(R u65 Z19 65)⟩,⟨(R u20 Z919 20),(R (R Z4981 u14 14) u78 78),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1903,Z5514,Z1903,Z1903⟩,⟨(R u120 Z2855 120),(R Z6312 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R Z4270 u90 90),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R u7 Z1132 7),(R Z5208 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2159,(R Z5659 u36 36),Z2159,Z2159⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6508,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z493,(R (R (R Z4735 u14 14) u78 78) u90 90),Z493,Z493⟩,⟨(R Z1470 u30 30),(R (R Z5319 u90 90) u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2388 126),(R Z5785 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3417,(R Z6744 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z725 7),Z4863,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1674 1),(R Z5413 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6062 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3649,Z7082,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,(R (R Z7736 u28 28) u104 104),(R u1 Z40 1)⟩,⟨(R u20 Z983 20),(R (R (R (R Z5001 u14 14) u36 36) u78 78) u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1945,(R Z5541 u127 127),Z1945,Z1945⟩,⟨(R u57 Z2945 57),Z6356,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z334,(R Z4339 u91 91),Z334,Z334⟩,⟨(R u71 Z1171 71),Z5241,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2235 107),(R Z5696 u36 36),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3203 126),(R Z6560 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z555,Z4770,Z555,Z555⟩,⟨(R u126 Z1535 126),(R Z5338 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2434 107),Z5843,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3471,(R Z6829 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4924 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1738 u36 36),(R Z5435 u91 91),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2660 u116 116),(R Z6130 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3713,(R Z7217 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4067 u14 14) u78 78),Z7770,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1070 u69 69),(R (R Z5029 u14 14) u78 78),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1992 7),(R Z5588 u36 36),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),(R Z6394 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4441,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 Z1224 120),Z5264,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2300,Z5732,Z2300,Z2300⟩,⟨Z3318,(R Z6610 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z594 u108 108),(R Z4797 u90 90),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1600 u91 91),(R (R Z5361 u36 36) u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2502 u104 104) u108 108),Z5964,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3550,(R Z6891 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z810 u78 78),(R (R (R Z4942 u14 14) u78 78) u90 90),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1758,(R Z5454 u91 91),Z1758,Z1758⟩,⟨Z2732,Z6200,Z2732,Z2732⟩,⟨Z3756,(R Z7447 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4114 u14 14) u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1103,(R (R Z5049 u14 14) u78 78),Z1103,Z1103⟩,⟨(R u121 Z2117 121),(R Z5631 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),Z6440,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z436,Z4566,Z436,Z436⟩,⟨Z1358,Z5294,Z1358,Z1358⟩,⟨Z2342,Z5764,Z2342,Z2342⟩,⟨Z3359,(R Z6680 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z644,Z4827,Z644,Z644⟩,⟨Z1643,(R Z5390 u90 90),Z1643,Z1643⟩,⟨(R u121 Z2550 121),(R Z6016 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3610,(R Z6955 u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u20 Z866 20),(R (R (R Z4961 u14 14) u78 78) u91 91),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1848,(R Z5488 u91 91),Z1848,Z1848⟩,⟨(R u62 Z2780 62),Z6260,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3806,(R (R Z7527 u28 28) u108 108),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,(R (R Z7557 u104 104) u108 108),(R u1 Z4 1)⟩,⟨Z882,(R (R (R Z4967 u14 14) u36 36) u78 78),Z882,Z882⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z5495 u91 91),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R Z2795 u56 56),Z6284,(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨Z247,(R Z4195 u91 91),Z247,Z247⟩,⟨Z1110,(R (R Z5193 u90 90) u91 91),Z1110,Z1110⟩,⟨(R u121 Z2126 121),Z5638,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6456 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4627,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5301,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2348,Z5770,Z2348,Z2348⟩,⟨Z3378,(R (R Z6694 u108 108) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R Z651 u69 69),(R Z4842 u36 36),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1653,(R Z5397 u90 90),Z1653,Z1653⟩,⟨Z2567,Z6032,Z2567,Z2567⟩,⟨Z3619,(R Z6993 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3873,(R (R Z7628 u108 108) u116 116),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R (R Z4987 u14 14) u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5522 u36 36),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6328,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4286 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),(R Z5216 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2183 u108 108),(R Z5668 u36 36),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6526 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z520,(R (R Z4740 u14 14) u78 78),Z520,Z520⟩,⟨Z1481,(R (R Z5325 u90 90) u91 91),Z1481,Z1481⟩,⟨Z2404,(R Z5822 u127 127),Z2404,Z2404⟩,⟨Z3427,(R Z6783 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z742 71),Z4884,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R Z5420 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2614,Z6080,Z2614,Z2614⟩,⟨Z3675,(R Z7118 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3997,(R Z7742 u28 28),(R u1 Z45 1)⟩,⟨Z1038,(R (R Z5007 u14 14) u78 78),Z1038,Z1038⟩,⟨Z1968,Z5562,Z1968,Z1968⟩,⟨(R u121 Z2950 121),Z6368,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4367 u91 91) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,(R Z5248 u36 36),Z1182,Z1182⟩,⟨(R (R u107 Z2240 107) u108 108),(R (R Z5707 u36 36) u127 127),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3228,Z6572,Z3228,Z3228⟩⟩,⟨⟨Z573,Z4778,Z573,Z573⟩,⟨Z1557,(R Z5344 u90 90),Z1557,Z1557⟩,⟨Z2458,Z5853,Z2458,Z2458⟩,⟨Z3505,(R (R Z6844 u28 28) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z790,(R (R Z4930 u14 14) u78 78),Z790,Z790⟩,⟨Z1744,(R Z5441 u91 91),Z1744,Z1744⟩,⟨Z2665,Z6158,Z2665,Z2665⟩,⟨Z3729,(R (R Z7253 u28 28) u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4082 u14 14) u78 78),(R Z7812 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R (R (R Z5035 u14 14) u78 78) u127 127),Z1076,Z1076⟩,⟨(R Z2052 u36 36),Z5603,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6408,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4487 u36 36),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1242 57),Z5271,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2318,Z5739,Z2318,Z2318⟩,⟨Z3326,(R Z6636 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z599,(R Z4806 u91 91),Z599,Z599⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5367 u90 90),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2507,Z5976,Z2507,Z2507⟩,⟨Z3569,(R Z6896 u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4948 u14 14) u78 78) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,(R Z5462 u91 91),Z1763,Z1763⟩,⟨Z2744,Z6224,Z2744,Z2744⟩,⟨Z3775,Z7465,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3835,(R Z7584 u108 108),(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4972 u14 14) u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1879,(R (R Z5502 u91 91) u127 127),Z1879,Z1879⟩,⟨Z2839,Z6296,Z2839,Z2839⟩⟩,⟨⟨(R Z271 u14 14),Z4223,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1119,(R Z5198 u90 90),Z1119,Z1119⟩,⟨Z2140,Z5648,Z2140,Z2140⟩,⟨(R (R Z3094 u28 28) u64 64),Z6472,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z481,Z4674,Z481,Z481⟩,⟨(R (R Z1445 u84 84) u91 91),Z5308,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u62 Z2360 62),Z5775,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3385,Z6708,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4848 u36 36) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1657,(R (R Z5402 u90 90) u127 127),Z1657,Z1657⟩,⟨Z2579,Z6042,Z2579,Z2579⟩,⟨Z3635,(R Z7025 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,(R Z7649 u28 28),(R u65 Z33 65)⟩,⟨(R u20 Z971 20),(R (R (R Z4992 u14 14) u36 36) u78 78),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1925,(R Z5527 u36 36),Z1925,Z1925⟩,⟨(R u57 Z2938 57),Z6338,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4306 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),Z5222,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2188 u108 108),(R Z5687 u36 36),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u62 Z3191 62),(R Z6536 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4745 u14 14) u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1490,(R Z5329 u90 90),Z1490,Z1490⟩,⟨Z2415,Z5833,Z2415,Z2415⟩,⟨Z3443,(R Z6796 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z749 71),Z4896,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R Z5426 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,Z6092,Z2632,Z2632⟩,⟨Z3691,(R Z7134 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4055 u14 14) u78 78),(R (R Z7754 u28 28) u104 104),(R u65 Z65 65)⟩,⟨Z1051,(R (R Z5013 u14 14) u78 78),Z1051,Z1051⟩,⟨(R Z1975 u118 118),Z5572,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2954 121),Z6378,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4391,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u20 Z1193 20),(R Z5254 u36 36),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2258,Z5712,Z2258,Z2258⟩,⟨(R Z3234 u64 64),(R Z6584 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z578,(R (R Z4787 u36 36) u90 90),Z578,Z578⟩,⟨Z1566,(R Z5350 u90 90),Z1566,Z1566⟩,⟨Z2465,(R Z5859 u127 127),Z2465,Z2465⟩,⟨Z3522,Z6884,Z3522,Z3522⟩⟩,⟨⟨Z802,(R (R Z4935 u14 14) u78 78),Z802,Z802⟩,⟨Z1751,(R (R Z5446 u36 36) u91 91),Z1751,Z1751⟩,⟨(R u20 Z2681 20),Z6178,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3737,Z7337,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4093 u14 14) u78 78),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1088,(R (R Z5040 u14 14) u78 78),Z1088,Z1088⟩,⟨(R (R Z2056 u36 36) u56 56),Z5610,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6416,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4506 u36 36),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5276 u127 127),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2325,(R Z5746 u127 127),Z2325,Z2325⟩,⟨Z3337,(R Z6654 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R Z621 u14 14),(R Z4814 u36 36),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5374 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R Z5990 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3575,Z6900,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4953 u14 14) u78 78) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1788 u36 36),(R Z5467 u91 91),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2761,Z6236,Z2761,Z2761⟩,⟨Z3782,(R Z7497 u108 108),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R Z7590 u28 28),(R u1 Z16 1)⟩,⟨(R Z915 u90 90),(R (R (R Z4978 u14 14) u78 78) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1894,Z5510,Z1894,Z1894⟩,⟨(R Z2848 u56 56),Z6308,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z289,(R (R Z4255 u90 90) u91 91),Z289,Z289⟩,⟨(R Z1127 u118 118),(R Z5204 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2151,(R Z5656 u36 36),Z2151,Z2151⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6488 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4706 u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1461,(R (R Z5314 u90 90) u91 91),Z1461,Z1461⟩,⟨(R u126 Z2380 126),Z5781,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3412,(R Z6721 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z720 7),Z4857,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R (R Z5407 u90 90) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2585,Z6052,Z2585,Z2585⟩,⟨Z3644,(R Z7077 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R (R Z7728 u108 108) u116 116),(R u1 Z37 1)⟩,⟨(R u20 Z977 20),(R (R (R Z4997 u14 14) u36 36) u78 78),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1940,Z5536,Z1940,Z1940⟩,⟨(R u57 Z2942 57),Z6350,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4326 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),Z5233,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2232 107),(R (R Z5692 u36 36) u127 127),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3199 126),(R (R Z6550 u28 28) u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z550,(R (R (R Z4750 u14 14) u78 78) u127 127),Z550,Z550⟩,⟨Z1498,(R Z5334 u90 90),Z1498,Z1498⟩,⟨(R Z2427 u43 43),Z5839,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3449,(R Z6808 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z768,(R (R (R Z4921 u14 14) u78 78) u90 90),Z768,Z768⟩,⟨Z1729,(R (R Z5431 u36 36) u91 91),Z1729,Z1729⟩,⟨Z2656,Z6114,Z2656,Z2656⟩,⟨Z3703,(R Z7164 u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4062 u14 14) u78 78) u91 91),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u65 Z69 65)⟩,⟨Z1058,(R (R Z5017 u14 14) u78 78),Z1058,Z1058⟩,⟨(R u7 Z1986 7),Z5582,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),(R Z6386 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4413,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1217 120),Z5261,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2267 u36 36) u43 43),Z5725,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6594 u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z586,(R Z4792 u90 90),Z586,Z586⟩,⟨Z1579,(R (R Z5355 u36 36) u90 90),Z1579,Z1579⟩,⟨(R Z2477 u64 64),Z5930,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3528,Z6888,Z3528,Z3528⟩⟩,⟨⟨(R Z806 u78 78),(R (R (R Z4939 u14 14) u78 78) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1755,(R (R Z5450 u36 36) u91 91),Z1755,Z1755⟩,⟨Z2723,Z6192,Z2723,Z2723⟩,⟨Z3752,(R Z7409 u116 116),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z189,(R (R Z4103 u14 14) u78 78),Z189,Z189⟩,⟨(R Z1098 u30 30),(R (R Z5045 u14 14) u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2105 u43 43),Z5615,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u57 Z3019 57),(R Z6432 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4531,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1312 u28 28),(R Z5291 u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2334,Z5761,Z2334,Z2334⟩,⟨Z3352,(R Z6668 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z637,Z4822,Z637,Z637⟩,⟨Z1638,(R Z5378 u90 90),Z1638,Z1638⟩,⟨(R u121 Z2544 121),Z6008,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3593,Z6925,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4958 u14 14) u78 78) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1799 107),(R Z5481 u91 91),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2769 u118 118),Z6248,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3801,(R Z7518 u108 108),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R Z7594 u28 28),(R u65 Z21 65)⟩,⟨(R u20 Z922 20),(R (R Z4983 u14 14) u78 78),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1905,Z5515,Z1905,Z1905⟩,⟨(R u120 Z2858 120),Z6314,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4271 u90 90),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1135 7),(R Z5209 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2161,(R (R Z5662 u36 36) u127 127),Z2161,Z2161⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6512,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z514,(R (R (R Z4736 u14 14) u78 78) u91 91),Z514,Z514⟩,⟨(R Z1471 u30 30),(R (R Z5320 u90 90) u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2391 126),(R Z5788 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3420,(R Z6754 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z733 71),Z4864,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1678 1),(R (R Z5414 u90 90) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6068,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3651,(R Z7085 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R (R Z7737 u28 28) u108 108),(R u1 Z41 1)⟩,⟨(R u20 Z986 20),(R (R Z5002 u14 14) u78 78),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1949,Z5544,Z1949,Z1949⟩,⟨(R u57 Z2946 57),Z6360,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4346 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),Z5243,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R Z5697 u36 36) u127 127),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u126 Z3205 126),(R (R Z6562 u28 28) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z557,(R Z4772 u36 36),Z557,Z557⟩,⟨(R u126 Z1541 126),(R (R Z5339 u90 90) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2440 107),Z5845,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3472,(R Z6835 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R Z780 u14 14),(R (R (R Z4925 u14 14) u36 36) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1739,(R Z5436 u91 91),Z1739,Z1739⟩,⟨(R Z2661 u116 116),(R Z6132 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3715,(R Z7228 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4070 u14 14) u78 78),(R Z7778 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u69 69),(R (R Z5030 u14 14) u78 78),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1993 7),(R Z5591 u36 36),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),(R Z6396 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4470 u36 36),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u120 Z1228 120),Z5266,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2302,Z5734,Z2302,Z2302⟩,⟨Z3319,(R Z6612 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z4798 u90 90) u127 127),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R (R Z5362 u36 36) u90 90) u127 127),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2503 u108 108),Z5968,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3563,Z6892,Z3563,Z3563⟩⟩,⟨⟨Z811,(R (R (R Z4944 u14 14) u78 78) u90 90),Z811,Z811⟩,⟨Z1759,(R Z5457 u91 91),Z1759,Z1759⟩,⟨Z2735,Z6208,Z2735,Z2735⟩,⟨Z3757,(R (R Z7449 u28 28) u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4115 u14 14) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1104,(R (R (R Z5050 u14 14) u78 78) u127 127),Z1104,Z1104⟩,⟨(R u121 Z2119 121),Z5632,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3031 57),(R Z6442 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z440,Z4567,Z440,Z440⟩,⟨Z1359,Z5296,Z1359,Z1359⟩,⟨Z2344,Z5766,Z2344,Z2344⟩,⟨Z3372,(R (R Z6682 u104 104) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z4831,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨Z1646,(R Z5392 u90 90),Z1646,Z1646⟩,⟨(R u121 Z2551 121),Z6020,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3613,(R Z6957 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z873,(R (R (R Z4962 u14 14) u78 78) u91 91),Z873,Z873⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5489 u91 91),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u62 Z2781 62),Z6264,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3809,(R Z7528 u28 28),Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R (R Z7562 u108 108) u116 116),(R u1 Z5 1)⟩,⟨Z884,(R (R Z4968 u14 14) u78 78),Z884,Z884⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z5497 u91 91),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2825,(R Z6288 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R Z268 u14 14),Z4197,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1113,(R Z5195 u90 90),Z1113,Z1113⟩,⟨(R u121 Z2128 121),Z5639,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z6460,Z3071,Z3071⟩⟩,⟨⟨(R Z463 u14 14),(R Z4646 u127 127),(R Z463 u14 14),(R Z463 u14 14)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5302 u127 127),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2351 62),Z5772,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3380,(R Z6700 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z705,(R Z4844 u36 36),Z705,Z705⟩,⟨Z1654,(R Z5398 u90 90),Z1654,Z1654⟩,⟨Z2572,Z6036,Z2572,Z2572⟩,⟨Z3620,(R Z6995 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,(R Z7633 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4989 u14 14) u78 78),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1922 u69 69),(R Z5524 u36 36),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R Z6330 u104 104),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4290 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R Z5218 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2185 u108 108),(R Z5670 u36 36),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6528 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4741 u14 14) u78 78),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1484,(R (R (R Z5326 u90 90) u91 91) u127 127),Z1484,Z1484⟩,⟨Z2405,Z5824,Z2405,Z2405⟩,⟨Z3428,(R Z6789 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z745 71),Z4887,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R Z5421 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,(R Z6082 u104 104),Z2619,Z2619⟩,⟨Z3677,(R Z7128 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4010,(R (R Z7743 u28 28) u104 104),(R u65 Z62 65)⟩,⟨Z1044,(R (R Z5008 u14 14) u78 78),Z1044,Z1044⟩,⟨(R (R Z1971 u104 104) u118 118),Z5564,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2951 121),Z6370,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4379,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u20 Z1183 20),(R Z5251 u36 36),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u107 Z2241 107),Z5709,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3231,Z6576,Z3231,Z3231⟩⟩,⟨⟨Z574,Z4782,Z574,Z574⟩,⟨Z1558,(R Z5345 u90 90),Z1558,Z1558⟩,⟨Z2459,Z5855,Z2459,Z2459⟩,⟨Z3517,(R Z6845 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z791,(R (R Z4931 u14 14) u78 78),Z791,Z791⟩,⟨Z1746,(R (R Z5442 u91 91) u127 127),Z1746,Z1746⟩,⟨Z2668,Z6172,Z2668,Z2668⟩,⟨Z3732,Z7307,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4083 u14 14) u78 78),(R (R Z7828 u108 108) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R (R Z5036 u14 14) u78 78),Z1077,Z1077⟩,⟨(R (R Z2053 u36 36) u56 56),Z5604,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6410 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4490 u36 36),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),Z5272,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2319,Z5741,Z2319,Z2319⟩,⟨Z3328,Z6644,Z3328,Z3328⟩⟩,⟨⟨Z615,(R Z4811 u91 91),Z615,Z615⟩,⟨Z1606,(R Z5369 u90 90),Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z5980,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,(R Z6897 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1764,(R (R Z5463 u91 91) u127 127),Z1764,Z1764⟩,⟨Z2745,(R Z6226 u116 116),Z2745,Z2745⟩,⟨Z3776,(R Z7480 u104 104),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3837,(R Z7586 u116 116),(R u1 Z13 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4973 u14 14) u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1885,(R (R Z5505 u91 91) u127 127),Z1885,Z1885⟩,⟨Z2840,Z6298,Z2840,Z2840⟩⟩,⟨⟨(R Z272 u14 14),Z4230,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1124 u118 118),(R Z5200 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2141,(R Z5649 u127 127),Z2141,Z2141⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6476 u104 104),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4686,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5309 u127 127),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 Z2362 62),Z5777,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3386,(R Z6712 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),Z4849,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1658,(R Z5403 u90 90),Z1658,Z1658⟩,⟨Z2581,Z6044,Z2581,Z2581⟩,⟨Z3637,(R Z7043 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3878,(R Z7676 u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨(R u20 Z973 20),(R (R (R Z4994 u14 14) u36 36) u78 78),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1928,(R (R Z5531 u36 36) u127 127),Z1928,Z1928⟩,⟨(R u57 Z2939 57),(R Z6342 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4311 u90 90) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),Z5224,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2226 107),(R Z5688 u36 36),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6538 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z546,(R (R Z4746 u14 14) u78 78),Z546,Z546⟩,⟨Z1495,(R Z5330 u90 90),Z1495,Z1495⟩,⟨(R Z2423 u43 43),(R Z5834 u127 127),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3445,(R Z6802 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z751 71),(R Z4897 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R Z5427 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2634,(R Z6094 u116 116),Z2634,Z2634⟩,⟨Z3692,(R (R Z7135 u28 28) u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4058 u14 14) u78 78) u90 90),(R (R Z7755 u28 28) u108 108),(R u65 Z66 65)⟩,⟨Z1053,(R (R Z5014 u14 14) u78 78),Z1053,Z1053⟩,⟨(R (R Z1976 u104 104) u118 118),Z5575,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2955 121),Z6380,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4397,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1206 u56 56),(R Z5256 u36 36),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2261,Z5713,Z2261,Z2261⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6588 u108 108),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z580,(R Z4788 u90 90),Z580,Z580⟩,⟨Z1568,(R (R Z5351 u90 90) u127 127),Z1568,Z1568⟩,⟨Z2467,(R Z5862 u127 127),Z2467,Z2467⟩,⟨Z3524,Z6885,Z3524,Z3524⟩⟩,⟨⟨Z803,(R (R (R Z4936 u14 14) u78 78) u127 127),Z803,Z803⟩,⟨Z1752,(R (R Z5447 u36 36) u91 91),Z1752,Z1752⟩,⟨Z2719,Z6180,Z2719,Z2719⟩,⟨Z3738,Z7347,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4094 u14 14) u78 78),Z182,Z182⟩,⟨Z1089,(R (R (R Z5041 u14 14) u78 78) u127 127),Z1089,Z1089⟩,⟨Z2083,Z5611,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6424,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4510 u36 36) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1296,Z5285,Z1296,Z1296⟩,⟨Z2326,Z5748,Z2326,Z2326⟩,⟨Z3339,(R Z6656 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z623 u14 14),Z4815,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5375 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),(R Z5992 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3579,Z6919,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z4954 u14 14) u36 36) u78 78) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z5468 u91 91),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2764,Z6238,Z2764,Z2764⟩,⟨Z3783,(R Z7499 u116 116),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,(R Z7591 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4979 u14 14) u36 36) u78 78),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1897,Z5511,Z1897,Z1897⟩,⟨(R Z2850 u56 56),(R Z6310 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z292,(R Z4259 u90 90),Z292,Z292⟩,⟨(R Z1128 u118 118),(R Z5206 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2154,(R Z5657 u36 36),Z2154,Z2154⟩,⟨(R (R Z3123 u108 108) u116 116),Z6492,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4730 u127 127),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1464,(R (R (R Z5315 u36 36) u90 90) u91 91),Z1464,Z1464⟩,⟨(R u126 Z2382 126),(R Z5782 u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3413,Z6734,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z722 7),(R Z4858 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1668 1),(R Z5410 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2586,Z6054,Z2586,Z2586⟩,⟨Z3645,(R Z7078 u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R Z7734 u28 28),(R u1 Z38 1)⟩,⟨(R u20 Z980 20),(R (R (R Z4998 u14 14) u36 36) u78 78),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1942,Z5538,Z1942,Z1942⟩,⟨(R u57 Z2943 57),Z6352,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4327 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R Z5234 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2233 107),(R Z5693 u36 36),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3200 126),(R (R Z6552 u28 28) u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z551,(R Z4768 u90 90),Z551,Z551⟩,⟨Z1499,(R Z5335 u90 90),Z1499,Z1499⟩,⟨(R u107 Z2428 107),Z5841,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3469,(R Z6814 u108 108),Z3469,Z3469⟩⟩,⟨⟨Z777,(R (R (R Z4922 u14 14) u78 78) u91 91),Z777,Z777⟩,⟨(R Z1734 u36 36),(R Z5432 u91 91),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2657,Z6118,Z2657,Z2657⟩,⟨Z3708,(R Z7192 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4063 u14 14) u78 78) u91 91),(R (R Z7765 u28 28) u108 108),(R u65 Z70 65)⟩,⟨Z1060,(R (R Z5019 u14 14) u78 78),Z1060,Z1060⟩,⟨(R u7 Z1987 7),(R Z5583 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),Z6390,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4421 u36 36),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1222,Z5262,Z1222,Z1222⟩,⟨Z2295,Z5726,Z2295,Z2295⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6596 u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z589,(R Z4793 u90 90),Z589,Z589⟩,⟨Z1581,(R (R Z5356 u36 36) u90 90),Z1581,Z1581⟩,⟨Z2484,Z5956,Z2484,Z2484⟩,⟨Z3534,Z6889,Z3534,Z3534⟩⟩,⟨⟨(R Z807 u78 78),(R (R (R (R Z4940 u14 14) u36 36) u78 78) u90 90),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1756,(R (R Z5452 u36 36) u91 91),Z1756,Z1756⟩,⟨Z2726,(R Z6194 u28 28),Z2726,Z2726⟩,⟨Z3753,(R Z7413 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4106 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1101 u30 30),(R (R (R Z5046 u14 14) u78 78) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5616 u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3020 57),(R Z6434 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4534,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5292,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2336,Z5762,Z2336,Z2336⟩,⟨Z3353,Z6672,Z3353,Z3353⟩⟩,⟨⟨Z638,(R Z4825 u127 127),Z638,Z638⟩,⟨Z1640,(R Z5380 u90 90),Z1640,Z1640⟩,⟨(R u121 Z2547 121),(R Z6012 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,Z6931,Z3594,Z3594⟩⟩,⟨⟨Z859,(R (R (R Z4959 u14 14) u78 78) u91 91),Z859,Z859⟩,⟨(R u107 Z1805 107),(R Z5484 u91 91),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2770 u118 118),Z6252,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3803,(R Z7520 u116 116),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R (R Z7595 u28 28) u116 116),(R u65 Z22 65)⟩,⟨(R u20 Z926 20),(R (R Z4984 u14 14) u78 78),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1914,Z5516,Z1914,Z1914⟩,⟨(R (R Z2877 u103 103) u127 127),Z6316,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R Z4274 u90 90),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R u7 Z1137 7),(R (R Z5210 u36 36) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2162,(R Z5665 u36 36),Z2162,Z2162⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6516 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4737 u14 14) u78 78),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1472 u30 30),(R (R Z5321 u90 90) u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2396 u78 78),Z5817,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3422,(R Z6760 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z736 71),(R Z4867 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),(R (R Z5417 u90 90) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2611 u118 118),Z6070,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3661,(R Z7091 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R Z7738 u28 28),(R u1 Z42 1)⟩,⟨(R u20 Z989 20),(R (R Z5004 u14 14) u78 78),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1955,(R Z5550 u127 127),Z1955,Z1955⟩,⟨(R u57 Z2947 57),(R Z6362 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4347 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),Z5245,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z5698 u36 36),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R u126 Z3206 126),(R (R Z6563 u28 28) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z559,Z4773,Z559,Z559⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5340 u36 36) u90 90),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z5846 u127 127),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3475,(R Z6837 u116 116),Z3475,Z3475⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z4926 u14 14) u78 78),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1740,(R Z5437 u91 91),Z1740,Z1740⟩,⟨(R Z2662 u116 116),Z6134,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3725,(R Z7248 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4071 u14 14) u78 78),(R Z7783 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1073 u69 69),(R (R Z5031 u14 14) u78 78),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1995 7),(R Z5594 u36 36),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z6398,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z387,(R Z4474 u36 36),Z387,Z387⟩,⟨(R Z1229 u84 84),(R Z5267 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2308,Z5736,Z2308,Z2308⟩,⟨Z3322,Z6620,Z3322,Z3322⟩⟩,⟨⟨(R Z596 u108 108),(R Z4799 u91 91),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5363 u90 90),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R Z2504 u104 104),Z5970,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3564,Z6893,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,(R Z5458 u91 91),Z1760,Z1760⟩,⟨Z2740,Z6212,Z2740,Z2740⟩,⟨Z3760,(R (R Z7451 u28 28) u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4118 u14 14) u78 78) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R (R Z5052 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5633,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3033 57),(R Z6444 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z450,Z4574,Z450,Z450⟩,⟨(R Z1363 u28 28),(R Z5297 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2345,(R Z5767 u127 127),Z2345,Z2345⟩,⟨Z3373,(R (R Z6684 u104 104) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4836,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨Z1649,(R Z5393 u90 90),Z1649,Z1649⟩,⟨Z2560,(R Z6022 u116 116),Z2560,Z2560⟩,⟨Z3614,(R Z6961 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u20 Z875 20),(R (R (R Z4964 u14 14) u78 78) u91 91),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5492 u91 91),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u62 Z2789 62),Z6268,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3810,(R (R Z7529 u28 28) u116 116),Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R Z7568 u28 28),(R u1 Z7 1)⟩,⟨Z897,(R (R Z4969 u14 14) u78 78),Z897,Z897⟩,⟨Z1871,(R (R Z5498 u91 91) u127 127),Z1871,Z1871⟩,⟨Z2836,Z6292,Z2836,Z2836⟩⟩,⟨⟨(R Z269 u14 14),(R Z4206 u36 36),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1114,(R (R Z5196 u36 36) u90 90),Z1114,Z1114⟩,⟨Z2136,Z5641,Z2136,Z2136⟩,⟨(R Z3092 u64 64),Z6464,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z464,Z4650,Z464,Z464⟩,⟨(R (R Z1443 u90 90) u91 91),Z5303,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u62 Z2354 62),(R Z5773 u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3382,(R Z6702 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),(R Z4845 u36 36),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1655,(R Z5399 u90 90),Z1655,Z1655⟩,⟨Z2573,Z6038,Z2573,Z2573⟩,⟨Z3632,(R (R Z6996 u28 28) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R Z7643 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z4990 u14 14) u78 78) u127 127),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5525 u36 36),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z6332 u104 104),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4291 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R Z5220 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2186 u108 108),(R (R Z5671 u36 36) u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u62 Z3181 62),Z6532,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4743 u14 14) u78 78),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1485,(R Z5327 u90 90),Z1485,Z1485⟩,⟨Z2409,Z5826,Z2409,Z2409⟩,⟨Z3430,Z6793,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z746 71),(R Z4888 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R Z5423 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,(R Z6084 u104 104),Z2620,Z2620⟩,⟨Z3689,(R (R Z7132 u28 28) u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4021,(R (R Z7752 u28 28) u116 116),(R u65 Z63 65)⟩,⟨Z1046,(R (R Z5010 u14 14) u78 78),Z1046,Z1046⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5565 u127 127),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2952 121),Z6374,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4383,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1184,(R Z5252 u36 36),Z1184,Z1184⟩,⟨Z2254,Z5710,Z2254,Z2254⟩,⟨(R Z3232 u64 64),Z6580,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z575,(R Z4783 u127 127),Z575,Z575⟩,⟨Z1560,(R Z5346 u90 90),Z1560,Z1560⟩,⟨Z2461,(R Z5856 u127 127),Z2461,Z2461⟩,⟨Z3519,(R (R Z6846 u28 28) u116 116),Z3519,Z3519⟩⟩,⟨⟨Z794,(R (R Z4932 u14 14) u78 78),Z794,Z794⟩,⟨Z1749,(R (R Z5443 u36 36) u91 91),Z1749,Z1749⟩,⟨(R u20 Z2670 20),Z6174,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3733,(R Z7318 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4089 u14 14) u78 78),(R (R Z7838 u108 108) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R (R Z5037 u14 14) u78 78),Z1079,Z1079⟩,⟨(R Z2054 u56 56),Z5606,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6411 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4494 u36 36),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1279 121),Z5273,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2320,(R Z5742 u127 127),Z2320,Z2320⟩,⟨Z3331,(R Z6648 u116 116),Z3331,Z3331⟩⟩,⟨⟨Z618,(R (R Z4812 u91 91) u127 127),Z618,Z618⟩,⟨Z1614,(R Z5371 u90 90),Z1614,Z1614⟩,⟨(R u57 Z2512 57),Z5984,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,Z6898,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4951 u14 14) u78 78) u90 90) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R Z5465 u91 91),Z1765,Z1765⟩,⟨Z2757,(R Z6228 u116 116),Z2757,Z2757⟩,⟨Z3778,Z7490,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R Z7588 u28 28),(R u1 Z14 1)⟩,⟨(R Z913 u84 84),(R (R Z4975 u14 14) u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1888,(R (R Z5508 u91 91) u127 127),Z1888,Z1888⟩,⟨Z2842,Z6300,Z2842,Z2842⟩⟩,⟨⟨Z285,Z4231,Z285,Z285⟩,⟨(R Z1125 u118 118),(R Z5201 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2145,(R Z5652 u127 127),Z2145,Z2145⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6480 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4690 u127 127),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1447,(R Z5312 u127 127),Z1447,Z1447⟩,⟨(R u62 Z2365 62),(R Z5778 u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3388,Z6713,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),Z4852,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R Z5404 u90 90),Z1659,Z1659⟩,⟨Z2582,Z6046,Z2582,Z2582⟩,⟨Z3641,(R Z7049 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z35,Z3879,(R Z7688 u28 28),Z35⟩,⟨(R u20 Z974 20),(R (R (R Z4995 u14 14) u36 36) u78 78),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1931,Z5534,Z1931,Z1931⟩,⟨(R u57 Z2940 57),(R Z6344 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4315 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),Z5229,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2228 107),(R Z5689 u36 36),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3195 126),(R Z6544 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z547,(R (R Z4747 u14 14) u78 78),Z547,Z547⟩,⟨Z1496,(R Z5332 u90 90),Z1496,Z1496⟩,⟨Z2425,(R Z5837 u127 127),Z2425,Z2425⟩,⟨Z3446,(R Z6804 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z754,Z4899,Z754,Z754⟩,⟨Z1706,(R Z5429 u91 91),Z1706,Z1706⟩,⟨Z2635,(R Z6096 u116 116),Z2635,Z2635⟩,⟨Z3694,(R Z7136 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4059 u14 14) u78 78) u90 90),(R (R Z7760 u28 28) u104 104),(R u65 Z67 65)⟩,⟨Z1054,(R (R Z5015 u14 14) u78 78),Z1054,Z1054⟩,⟨(R u7 Z1981 7),Z5577,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),(R Z6382 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4399,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1210,Z5258,Z1210,Z1210⟩,⟨(R (R Z2264 u36 36) u43 43),Z5715,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨(R u126 Z3302 126),Z6590,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z583,(R Z4789 u90 90),Z583,Z583⟩,⟨Z1571,(R (R Z5352 u36 36) u90 90),Z1571,Z1571⟩,⟨Z2472,(R Z5871 u127 127),Z2472,Z2472⟩,⟨Z3525,Z6886,Z3525,Z3525⟩⟩,⟨⟨Z804,(R (R (R (R Z4937 u14 14) u78 78) u90 90) u91 91),Z804,Z804⟩,⟨Z1753,(R (R Z5448 u36 36) u91 91),Z1753,Z1753⟩,⟨Z2720,Z6184,Z2720,Z2720⟩,⟨Z3739,(R Z7353 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z185,(R (R Z4098 u14 14) u78 78),Z185,Z185⟩,⟨Z1095,(R (R Z5042 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u57 Z2089 57),Z5612,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6428,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4511 u36 36) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5286,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2330,(R Z5749 u127 127),Z2330,Z2330⟩,⟨Z3341,(R Z6660 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R Z624 u14 14),Z4816,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1635,(R Z5376 u90 90),Z1635,Z1635⟩,⟨(R u121 Z2541 121),Z5996,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,Z6920,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4955 u14 14) u78 78) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1791 u43 43),(R Z5471 u91 91),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2766 u118 118),Z6240,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3787,(R Z7502 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R (R Z7592 u28 28) u104 104),(R u1 Z18 1)⟩,⟨Z917,(R (R Z4980 u14 14) u78 78),Z917,Z917⟩,⟨Z1902,Z5513,Z1902,Z1902⟩,⟨(R u120 Z2852 120),(R Z6311 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R (R Z4266 u36 36) u90 90),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨Z1129,(R (R Z5207 u90 90) u127 127),Z1129,Z1129⟩,⟨Z2157,(R Z5658 u36 36),Z2157,Z2157⟩,⟨Z3124,Z6500,Z3124,Z3124⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4734 u14 14) u78 78),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1469 u30 30),(R (R Z5317 u90 90) u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2386 126),Z5784,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3415,(R Z6738 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z723 7),Z4862,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R (R Z5411 u90 90) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,Z6056,Z2596,Z2596⟩,⟨Z3647,Z7079,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R Z7735 u28 28),(R u1 Z39 1)⟩,⟨(R u20 Z982 20),(R (R (R Z5000 u14 14) u36 36) u78 78),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1943,Z5540,Z1943,Z1943⟩,⟨(R u57 Z2944 57),Z6354,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R Z4331 u91 91),(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨(R u71 Z1169 71),Z5240,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2234 107),(R Z5694 u36 36),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3202 126),(R (R Z6554 u28 28) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z553,(R Z4769 u91 91),Z553,Z553⟩,⟨(R u126 Z1530 126),(R Z5336 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2431,(R Z5842 u127 127),Z2431,Z2431⟩,⟨Z3470,(R Z6816 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z778,(R (R Z4923 u14 14) u78 78),Z778,Z778⟩,⟨(R Z1735 u36 36),(R Z5433 u91 91),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2658,Z6120,Z2658,Z2658⟩,⟨Z3710,(R Z7198 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4065 u14 14) u78 78),(R (R Z7768 u28 28) u116 116),(R u65 Z71 65)⟩,⟨Z1067,(R (R (R Z5020 u14 14) u78 78) u127 127),Z1067,Z1067⟩,⟨(R u7 Z1990 7),(R Z5586 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2960 121),Z6392,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4422 u36 36),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 Z1223 120),Z5263,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2299,Z5730,Z2299,Z2299⟩,⟨(R u126 Z3306 126),Z6600,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z593,(R Z4794 u90 90),Z593,Z593⟩,⟨Z1582,(R (R Z5358 u36 36) u90 90),Z1582,Z1582⟩,⟨(R (R Z2501 u104 104) u108 108),Z5958,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3547,Z6890,Z3547,Z3547⟩⟩,⟨⟨(R Z808 u78 78),(R (R (R Z4941 u14 14) u78 78) u90 90),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1757,(R (R (R Z5453 u36 36) u91 91) u127 127),Z1757,Z1757⟩,⟨Z2729,(R Z6196 u28 28),Z2729,Z2729⟩,⟨Z3754,(R Z7444 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4107 u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1102 u30 30),(R (R Z5047 u14 14) u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2115 121),Z5630,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),(R Z6436 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4546,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1352,Z5293,Z1352,Z1352⟩,⟨Z2339,Z5763,Z2339,Z2339⟩,⟨Z3355,(R (R Z6676 u104 104) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z641,(R Z4826 u36 36),Z641,Z641⟩,⟨Z1642,(R (R Z5381 u90 90) u127 127),Z1642,Z1642⟩,⟨(R u121 Z2548 121),(R Z6014 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,Z6946,Z3596,Z3596⟩⟩,⟨⟨Z864,(R (R (R Z4960 u14 14) u78 78) u91 91),Z864,Z864⟩,⟨(R Z1814 u103 103),(R (R Z5487 u91 91) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u62 Z2777 62),(R Z6256 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3805,(R Z7522 u28 28),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R Z7596 u28 28),(R u65 Z23 65)⟩,⟨Z943,(R (R Z4985 u14 14) u78 78),Z943,Z943⟩,⟨(R (R Z1919 u69 69) u103 103),Z5517,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u120 Z2913 120),Z6318,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4275 u90 90),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u7 Z1139 7),(R Z5211 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,(R Z5666 u36 36),Z2171,Z2171⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6520 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4738 u14 14) u78 78),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1476,(R (R Z5322 u90 90) u91 91),Z1476,Z1476⟩,⟨Z2401,Z5819,Z2401,Z2401⟩,⟨Z3424,Z6765,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z739 71),Z4881,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),(R Z5418 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6076,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3663,(R Z7093 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3990 u91 91),(R (R Z7739 u28 28) u116 116),(R u1 Z43 1)⟩,⟨Z1023,(R (R Z5005 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1957,Z5559,Z1957,Z1957⟩,⟨(R u57 Z2948 57),(R Z6364 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4350 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z5246 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z5700 u36 36),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R u126 Z3209 126),(R (R Z6564 u28 28) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z561,Z4774,Z561,Z561⟩,⟨Z1553,(R Z5341 u90 90),Z1553,Z1553⟩,⟨Z2454,(R Z5849 u127 127),Z2454,Z2454⟩,⟨Z3501,(R Z6839 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z783,(R (R Z4927 u14 14) u78 78),Z783,Z783⟩,⟨Z1741,(R Z5438 u91 91),Z1741,Z1741⟩,⟨(R Z2663 u116 116),Z6136,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3726,(R Z7251 u28 28),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4074 u14 14) u36 36) u78 78),(R (R Z7787 u104 104) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1074 u69 69),(R (R Z5032 u14 14) u78 78),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1996 7),(R Z5596 u36 36),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2964 121),Z6400,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4485 u36 36),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,Z5269,Z1235,Z1235⟩,⟨Z2310,(R Z5737 u127 127),Z2310,Z2310⟩,⟨Z3323,(R Z6622 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R Z597 u108 108),(R Z4800 u91 91),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1603 u127 127),(R Z5365 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2505 u104 104) u108 108),Z5972,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3566,Z6894,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1761,(R Z5459 u91 91),Z1761,Z1761⟩,⟨Z2741,(R Z6214 u104 104),Z2741,Z2741⟩,⟨Z3762,(R Z7463 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4119 u14 14) u78 78) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1107,(R (R (R Z5053 u14 14) u78 78) u127 127),Z1107,Z1107⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5636,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3046 121),Z6448,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z456,Z4582,Z456,Z456⟩,⟨(R Z1364 u28 28),Z5298,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2346,Z5768,Z2346,Z2346⟩,⟨Z3375,(R Z6688 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R Z4837 u127 127),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨Z1650,(R Z5395 u90 90),Z1650,Z1650⟩,⟨Z2561,Z6028,Z2561,Z2561⟩,⟨Z3615,(R Z6972 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u20 Z877 20),(R (R (R (R Z4965 u14 14) u78 78) u91 91) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5493 u91 91) u127 127),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u62 Z2790 62),Z6272,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3820,(R Z7550 u116 116),Z3820,Z3820⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37845 ok37845)
