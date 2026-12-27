import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s34612 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342703) (lf 855780690384781332) (lf 90117)) (node (lf 10773132750418740527108) (lf 8043645193033766928412) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127007486173379) (lf 8855337977568157040698) (lf 127007486173379) (lf 127007486173379)) (node (lf 129757540335786) (lf 134701180911652) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 614411) (lf 98959670804491) (lf 6272631660065350516762) (lf 614411)) (node (lf 792728653582860428) (lf 7084387488397454164012) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713499443340) (lf 9150666030031676768320) (lf 112713499443340) (lf 112713499443340)) (node (lf 991349) (lf 972852292208459784) (lf 991349) (lf 991349))) (node (node (lf 11879456905) (lf 12885426187) (lf 7969849215037097885734) (lf 11879456905)) (node (lf 12550824083) (lf 8412580087702768582708) (lf 12550824083) (lf 12550824083)) (node (lf 8120901705) (lf 9372062994310682837068) (lf 8120901705) (lf 8120901705)) (node (lf 3260685) (lf 855758701360300040) (lf 3260685) (lf 3260685))) (node (node (lf 87971467575436) (lf 1008926169741606919) (lf 909834882237677636) (lf 87971467575436)) (node (lf 175926222913568) (lf 1080969471201902646) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778806307) (lf 9371981940512506298464) (lf 6778806307) (lf 6778806307)) (node (lf 3391803) (lf 7305676342096147333132) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138823) (lf 3391869) (lf 111056043720724) (lf 1138823)) (node (lf 10847144912192639614982) (lf 8412670146501176623132) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4899528713) (lf 8855464078357723643962) (lf 4899528713) (lf 4899528713)) (node (lf 13503584177088541343790) (lf 1103492971191943216) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 112711552868493) (lf 1035926879402246196) (lf 7305658338692754096160) (lf 112711552868493)) (node (lf 11879702699) (lf 9150485875051465343020) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 8486457146985404858440) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 7010456377123196321800) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801187861) (lf 981894679258415176) (lf 855785096081817648) (lf 46732801187861)) (node (lf 11437512784544503578662) (lf 8486421107193269551156) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224209946) (lf 8486529211176512684116) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195163) (lf 675616911396077580) (lf 3195163) (lf 3195163))) (node (node (lf 12819112095) (lf 1080989262411497483) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 1080976068271767606) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260036) (lf 1103464381204840456) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211591) (lf 891789697402585100) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409392645) (lf 837755301926486044) (lf 8191075027137100775446) (lf 1409392645)) (node (lf 101166882275492) (lf 9150566931048665137180) (lf 101166882275492) (lf 101166882275492)) (node (lf 110514207752328) (lf 9150485886046581620800) (lf 110514207752328) (lf 110514207752328)) (node (lf 140203773452463) (lf 134703462613062) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 647215) (lf 442379) (lf 7453376406470775062560) (lf 647215)) (node (lf 11216124826914795126800) (lf 8855419034664868462636) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901350691461164236816) (lf 8412724213885960978504) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1720444884563640414) (lf 6493992579054663139336) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5972959241) (lf 1117004867103031372) (lf 999903583229689918) (lf 5972959241)) (node (lf 105015911276715) (lf 139650057355316) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913288357382577569822) (lf 125359358771296) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162407) (lf 5682272791614206427148) (lf 3162407) (lf 3162407))) (node (node (lf 87046201075363972919820304) (lf 94568469331996) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926681079912863791333380) (lf 1008926169741606966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 1103475376589717516) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342673) (lf 792718200033984532) (lf 3342673) (lf 3342673)))) (node (node (node (lf 581639) (lf 864785690750451723) (lf 8191210135125922136086) (lf 581639)) (node (lf 26941055131685) (lf 7822230229749414133804) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698537163) (lf 8265123235300205346880) (lf 14698537163) (lf 14698537163)) (node (lf 811091) (lf 7010393326728413020168) (lf 811091) (lf 811091))) (node (node (lf 7600842271574581133446) (lf 12482723851) (lf 7969849213937586257956) (lf 7600842271574581133446)) (node (lf 12953460881) (lf 954862082686631988) (lf 12953460881) (lf 12953460881)) (node (lf 12544308436063486509076) (lf 119860458373196) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3318163) (lf 7231889363602151653384) (lf 3318163) (lf 3318163))) (node (node (lf 120409073868947) (lf 15033491552) (lf 999917876880851032) (lf 120409073868947)) (node (lf 106115691405487) (lf 9372026952319524274228) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690018337) (lf 8486511200076538052698) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178801) (lf 7305604284502109274124) (lf 3178801) (lf 3178801))) (node (node (lf 2885984291) (lf 864776894657511452) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 1117024657037197366) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121000009) (lf 134704670638100) (lf 8121000009) (lf 8121000009)) (node (lf 3375457) (lf 972865486348091412) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548871) (lf 3424627) (lf 111063023042580) (lf 548871)) (node (lf 12148056227) (lf 9150449837458353291292) (lf 12148056227) (lf 12148056227)) (node (lf 1035941177416278150) (lf 116560715481146) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1941709) (lf 101166210785318) (lf 1941709) (lf 1941709))) (node (node (lf 1663115) (lf 954862086109429812) (lf 828753601236353050) (lf 1663115)) (node (lf 1062946280693858444) (lf 9371783753541599313964) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695823) (lf 112163608428616) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 6272568599774962565128) (lf 2040053) (lf 2040053))) (node (node (lf 1543675923) (lf 1026926277485690944) (lf 891803991053746214) (lf 1543675923)) (node (lf 1387172460461703188) (lf 7527172400960118521908) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136904298930377) (lf 126458065109076) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211535) (lf 882780299124572168) (lf 3211535) (lf 3211535))) (node (node (lf 2214846491) (lf 1117012563684425818) (lf 8191264204709729747014) (lf 2214846491)) (node (lf 106115288670369) (lf 13422362678) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789603) (lf 8855473108646722584676) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 7305703363693911605260) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3506557) (lf 828747003898052630) (lf 1204363)) (node (lf 15503581351) (lf 9371900838335818137628) (lf 15503581351) (lf 15503581351)) (node (lf 5973286981) (lf 9150620990736868098106) (lf 5973286981) (lf 5973286981)) (node (lf 17114734831) (lf 1103512762401538096) (lf 17114734831) (lf 17114734831))) (node (node (lf 112711552966797) (lf 1080962875944468532) (lf 7305703374689027883040) (lf 112711552966797)) (node (lf 11745452199) (lf 8265096202707324796972) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 119860189937736) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264583256) (lf 693629114774667272) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 86871553228934) (lf 1117002667811340360) (lf 1071957878195994672) (lf 86871553228934)) (node (lf 12953526453) (lf 8265096207105371308084) (lf 12953526453) (lf 12953526453)) (node (lf 122610245001371) (lf 8855473099850629562452) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326235) (lf 747674506507747340) (lf 3326235) (lf 3326235))) (node (node (lf 14966579355) (lf 1080990363466727526) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 981901273039798326) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 1103475376321282056) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 792716001010696212) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 954848888546885643) (lf 828753600967917590) (lf 4630814725)) (node (lf 101166882259080) (lf 9150593952646429409308) (lf 101166882259080) (lf 101166882259080)) (node (lf 1663051) (lf 8486421113790339317824) (lf 1663051) (lf 1663051)) (node (lf 7584210993) (lf 134704670638160) (lf 7584210993) (lf 7584210993))) (node (node (lf 1302673) (lf 125351036895243) (lf 999887084515360800) (lf 1302673)) (node (lf 11879702701) (lf 9371954890327439704108) (lf 11879702701) (lf 11879702701)) (node (lf 14295916739) (lf 9371954905720602493000) (lf 14295916739) (lf 14295916739)) (node (lf 140204310388927) (lf 6272640657369000624136) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 50031738724379) (lf 1008922873824018516) (lf 107764488208452) (lf 50031738724379)) (node (lf 104466155454634) (lf 9150566944242804670516) (lf 104466155454634) (lf 104466155454634)) (node (lf 140202833862863) (lf 139653010145376) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309863) (lf 828744804203675660) (lf 3309863) (lf 3309863))) (node (node (lf 106113677893777) (lf 9150359765465805717532) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111478853827) (lf 1117012562409111606) (lf 117111478853827) (lf 117111478853827)) (node (lf 1071983720075411622) (lf 134699570298892) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473749) (lf 891797393312530452) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1630343) (lf 11543830572) (lf 909809593470238742) (lf 1630343)) (node (lf 1351106279510458404) (lf 8486313016404165951532) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388921925) (lf 9150566950839874437184) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023669) (lf 630578719991365640) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 1026922978950807610) (lf 891802891542118436) (lf 3288473613)) (node (lf 8855301943827497320592) (lf 1035926877187260468) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 134154714497220) (lf 136353133035596) (lf 134154714497220) (lf 134154714497220)) (node (lf 3482023) (lf 7305703361494888349704) (lf 3482023) (lf 3482023))) (node (node (lf 8043618171440365453450) (lf 15301959780) (lf 8191237178713918963774) (lf 8043618171440365453450)) (node (lf 140200686117023) (lf 1008908577555300406) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457315872) (lf 8855464095949909688410) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326257) (lf 7231844329804901122060) (lf 3326257) (lf 3326257))) (node (node (lf 11476967587) (lf 981870486713974812) (lf 11476967587) (lf 11476967587)) (node (lf 7822338331541218279556) (lf 105565599039546) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1621361844068073544) (lf 765696606900404250) (lf 1621361844068073544) (lf 1621361844068073544)) (node (lf 3514795) (lf 101166075904020) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3408249) (lf 130854232637460) (lf 286739)) (node (lf 15369347237) (lf 8412616103305648078876) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964805) (lf 131953878499386) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177901) (lf 134701315129382) (lf 16175177901) (lf 16175177901))) (node (node (lf 80999653353768227677749252) (lf 12080734260) (lf 101165405175834) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 9150449846254446313516) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 8486421118188385828936) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 7305586267904576503816) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 1116998270033264704) (lf 8191327237512327004198) (lf 12013723795)) (node (lf 1098979476296319140) (lf 8265042163909842763828) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136354006204616) (lf 8412697198885266473044) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326223) (lf 891787498379329544) (lf 3326223) (lf 3326223))) (node (node (lf 2080595991) (lf 1035951068658057312) (lf 1071965570347958342) (lf 2080595991)) (node (lf 869299194036617376) (lf 1035937872303685686) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1859779) (lf 9372026978707803340900) (lf 1859779) (lf 1859779)) (node (lf 3506497) (lf 101164465651724) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 3408255) (lf 6493974572352735019030) (lf 1597587)) (node (lf 11208532105) (lf 126454307012636) (lf 11208532105) (lf 11208532105)) (node (lf 48933703852041) (lf 9372062984415078187066) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203907735759) (lf 16443179088) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7527046286980976582794) (lf 102263909990454) (lf 891813892027105312) (lf 7527046286980976582794)) (node (lf 16040452263) (lf 119858310889516) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192783) (lf 131954818023496) (lf 62128917192783) (lf 62128917192783)) (node (lf 1121531563521802424) (lf 828750301493461000) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1543675913) (lf 13691314252) (lf 891809488611885104) (lf 1543675913)) (node (lf 136352328261812) (lf 9150539922645040398388) (lf 136352328261812) (lf 136352328261812)) (node (lf 120410617757850) (lf 9372026969911710318676) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522845) (lf 855760899175251980) (lf 3522845) (lf 3522845))) (node (node (lf 1318945) (lf 1117024658043895920) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 1080980466318344246) (lf 15235375299) (lf 15235375299)) (node (lf 7986798631) (lf 1103490769484300296) (lf 7986798631) (lf 7986798631)) (node (lf 3342667) (lf 909809593067159572) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074117765) (lf 981870490002604060) (lf 891813891356016662) (lf 11074117765)) (node (lf 10994520702000933650442) (lf 9371972895929856196636) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12175256455500821782538) (lf 8855392024062220468288) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 132507192107185) (lf 5534653800828964536328) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1433739) (lf 131950724382774) (lf 828755800930730020) (lf 1433739)) (node (lf 16174686383) (lf 8855473077860397006892) (lf 16174686383) (lf 16174686383)) (node (lf 981901281160872082) (lf 9371972920119112007752) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 140204243271870) (lf 7231871349203642138632) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 87421711769747) (lf 1026937272601968724) (lf 108863999836230) (lf 87421711769747)) (node (lf 855786745484361882) (lf 8486529193584326639668) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1144037465621479630) (lf 139653278580836) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3244331) (lf 5903651734897633214476) (lf 3244331) (lf 3244331))) (node (node (lf 864779649745649808) (lf 8043591149838238384156) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125908377182403) (lf 1144037459110920246) (lf 125908377182403) (lf 125908377182403)) (node (lf 7584145509) (lf 134701314785300) (lf 7584145509) (lf 7584145509)) (node (lf 3391835) (lf 765699900402040852) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9731907717) (lf 1026915279751708683) (lf 6272613645666841002010) (lf 9731907717)) (node (lf 97318390292645) (lf 11543167020) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495239061920104460) (lf 9371954901322555981888) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023651) (lf 693629111150739464) (lf 2023651) (lf 2023651))) (node (node (lf 5435957257) (lf 1080966174479351866) (lf 882806693175001126) (lf 5435957257)) (node (lf 3557187619) (lf 102266661453876) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769429) (lf 8486529206778466173004) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 891813890416492552) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236557) (lf 15436177510) (lf 8781541996272953114686) (lf 18143888236557)) (node (lf 1144019871287689390) (lf 1116994970222805046) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 123710025179297) (lf 9371981937213971415130) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473717) (lf 8191075021639542636556) (lf 3473717) (lf 3473717))) (node (node (lf 12013854883) (lf 1144000075715231772) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167501956) (lf 8855301948771138011194) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906660555) (lf 87968782614560) (lf 15906660555) (lf 15906660555)) (node (lf 3178857) (lf 101166210138132) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 972881979022753812) (lf 1138821)) (node (lf 8412526040113556504708) (lf 8265060165114212745244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416071) (lf 8412724206189379584058) (lf 5436416071) (lf 5436416071)) (node (lf 1957999) (lf 134702523875376) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720901) (lf 1008905281906409524) (lf 7010501426313609642016) (lf 86321394720901)) (node (lf 7449468971) (lf 109962706092076) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 116561655005256) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 8191029983444245594120) (lf 8523800679) (lf 8523800679))) (node (node (lf 945853788618670227) (lf 954873077803057163) (lf 101166478917674) (lf 945853788618670227)) (node (lf 34638307680295) (lf 9150485879449511854132) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909905947) (lf 9371927890719907987540) (lf 52232909905947) (lf 52232909905947)) (node (lf 3408153) (lf 8191264170624869285896) (lf 3408153) (lf 3408153))) (node (node (lf 6375596055) (lf 1117015862219309152) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 954875276826345526) (lf 5033730115) (lf 5033730115)) (node (lf 6778560549) (lf 9372063008604333998182) (lf 6778560549) (lf 6778560549)) (node (lf 3195205) (lf 7969849200743446724620) (lf 3195205) (lf 3195205)))) (node (node (node (lf 872488965) (lf 1105931) (lf 7305631311597431685142) (lf 872488965)) (node (lf 12416589989) (lf 8265123215508996046876) (lf 12416589989) (lf 12416589989)) (node (lf 110514274869385) (lf 8043681241621995257920) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911023) (lf 1071961172771455038) (lf 16040911023) (lf 16040911023))) (node (node (lf 385035) (lf 112159514787894) (lf 7305766425083811184672) (lf 385035)) (node (lf 62126769446959) (lf 131952938975276) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 8412697192288196706376) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007277) (lf 720650712538939400) (lf 2007277) (lf 2007277))) (node (node (lf 5972877321) (lf 1026932874555457612) (lf 891817192172601406) (lf 5972877321)) (node (lf 1414164371814629418) (lf 125356405981236) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825498701855) (lf 126458467762266) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522851) (lf 76971182817292) (lf 3522851) (lf 3522851))) (node (node (lf 35736342732817) (lf 1144050654123114616) (lf 35736342732817) (lf 35736342732817)) (node (lf 55531042054213) (lf 15435874358) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 1103512759717183496) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211601) (lf 720660604922314772) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1105927) (lf 1116978478823964700) (lf 1071957876451164182) (lf 1105927)) (node (lf 12550791339) (lf 9150666010240467468316) (lf 12550791339) (lf 12550791339)) (node (lf 120410282221763) (lf 125357211287616) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175186096) (lf 6124949611188743929864) (lf 16175186096) (lf 16175186096))) (node (node (lf 1695879) (lf 139647305891894) (lf 7010555471708161441828) (lf 1695879)) (node (lf 16174686381) (lf 9372026947921477763116) (lf 16174686381) (lf 16174686381)) (node (lf 12544308436063486623812) (lf 9150666034429723279432) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3187075) (lf 8191102041038283653128) (lf 3187075) (lf 3187075))) (node (node (lf 120407060603027) (lf 1117009265149542484) (lf 111063023091786) (lf 120407060603027)) (node (lf 69823350956087) (lf 8855473082258443518004) (lf 69823350956087) (lf 69823350956087)) (node (lf 1144037465621381278) (lf 136355548954736) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3440941) (lf 6493947545257412608012) (lf 3440941) (lf 3440941))) (node (node (lf 1008911880453079184) (lf 8855247889082935050268) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377215173) (lf 1144039658134208566) (lf 125908377215173) (lf 125908377215173)) (node (lf 7584145481) (lf 134702925594644) (lf 7584145481) (lf 7584145481)) (node (lf 3244383) (lf 882793492458504212) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1138699) (lf 1080958476085461003) (lf 7231844337501482516506) (lf 1138699)) (node (lf 130303739125901) (lf 1035922479140749356) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 9371972915721065496640) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 855758700151996424) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 900825483422728203) (lf 972878685722574886) (lf 9731940489)) (node (lf 12550840499) (lf 7379562419573154644020) (lf 12550840499) (lf 12550840499)) (node (lf 8120901717) (lf 9150621000632472748108) (lf 8120901717) (lf 8120901717)) (node (lf 3326217) (lf 1071957875511640072) (lf 3326217) (lf 3326217))) (node (node (lf 1279039888305635348) (lf 16643981323) (lf 8191327250706466537534) (lf 1279039888305635348)) (node (lf 1581121) (lf 981890277923356726) (lf 1581121) (lf 1581121)) (node (lf 123709958062240) (lf 8486529217773582450784) (lf 123709958062240) (lf 123709958062240)) (node (lf 3408183) (lf 7969732107153134878732) (lf 3408183) (lf 3408183))) (node (node (lf 8338730055520019054755) (lf 9371783744745506291740) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106338197510) (lf 109963645616186) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15235375275) (lf 1103475378200330276) (lf 15235375275) (lf 15235375275)) (node (lf 3162479) (lf 101166478606356) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 104465953177620) (lf 155653)) (node (lf 10773348923200854310916) (lf 8412580074508629049372) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 927851487757353094) (lf 9150485882748046737466) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 130857051963562) (lf 1103500666968145956) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1155211) (lf 98965375074356) (lf 6493992588950267789338) (lf 1155211)) (node (lf 1062946280693907620) (lf 102266124582956) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 129756131049612) (lf 9372026958916594040896) (lf 129756131049612) (lf 129756131049612)) (node (lf 958565) (lf 999873890375335944) (lf 958565) (lf 958565))) (node (node (lf 11879587985) (lf 12886040640) (lf 8191210143922015158310) (lf 11879587985)) (node (lf 837768498751226002) (lf 8486367063997741006900) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123709622493385) (lf 119860995244116) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293453) (lf 8191210127429340741640) (lf 3293453) (lf 3293453))) (node (node (lf 10537353356) (lf 1008926169741606923) (lf 972885277557784644) (lf 10537353356)) (node (lf 106115691389105) (lf 1116998268757737526) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 9150666047623862812768) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 7969759128750899150860) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204359) (lf 3416479) (lf 999917870841004052) (lf 1204359)) (node (lf 10847144912193109417990) (lf 8486457122796149047324) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933703852101) (lf 9150611983537613340730) (lf 48933703852101) (lf 48933703852101)) (node (lf 110621361578709332299202606) (lf 134701986218032) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 95118293049477) (lf 1035926879670681652) (lf 747685504442744864) (lf 95118293049477)) (node (lf 11879702695) (lf 112161729380396) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 8855392028460266979400) (lf 16040714443) (lf 16040714443)) (node (lf 17114783975) (lf 7231817306008113594376) (lf 17114783975) (lf 17114783975))) (node (node (lf 3691241495) (lf 1026930672914726923) (lf 101166881570864) (lf 3691241495)) (node (lf 11437512784544503578646) (lf 8855355988668131672116) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558295504352788506) (lf 8855464092651374805076) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244315) (lf 693631310173995020) (lf 3244315) (lf 3244315))) (node (node (lf 14966595743) (lf 1117018061242564708) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 1117004865827602486) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260004) (lf 1103469878763061256) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3227975) (lf 693636807732150292) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483134469) (lf 864776899690758172) (lf 8781370837496880168982) (lf 2483134469)) (node (lf 96768164659336) (lf 8412724189696705167388) (lf 96768164659336) (lf 96768164659336)) (node (lf 972888033719779464) (lf 9371846814931498893376) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9372026984762097385646) (lf 1103500669249847366) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 81605370723245044590002182) (lf 1138742) (lf 891800692518862880) (lf 81605370723245044590002182)) (node (lf 91882494649641645491191824) (lf 8412724198492798189612) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1728595) (lf 8486511190180933402696) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640382) (lf 7010501413119470108680) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1261056276323024916) (lf 14228185172) (lf 1071961177267748926) (lf 1261056276323024916)) (node (lf 105015911276699) (lf 8412697181293080428596) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195727) (lf 126458870415456) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211559) (lf 6051207673089068548108) (lf 3211559) (lf 3211559))) (node (node (lf 106113677910173) (lf 8043555121041219354652) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926681115941660810297348) (lf 1026940568519524406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805189808295) (lf 1103478675124649996) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375445) (lf 101165404733460) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122439) (lf 900814488306286603) (lf 7453367393773962166294) (lf 1122439)) (node (lf 26941055131661) (lf 98967589650476) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504387) (lf 8412697187890150195264) (lf 14698504387) (lf 14698504387)) (node (lf 811059) (lf 7231754255613330292744) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 12483387450) (lf 8191210142822503530532) (lf 1187857)) (node (lf 16174817457) (lf 12080037940) (lf 16174817457) (lf 16174817457)) (node (lf 119311307530437) (lf 123158993305676) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326211) (lf 7305676339897124077576) (lf 3326211) (lf 3326211))) (node (node (lf 6862900449933387776138) (lf 15033524320) (lf 1071975470918910040) (lf 6862900449933387776138)) (node (lf 106115691405471) (lf 900822184887795766) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332689952801) (lf 8855446081551400173658) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 6272613637970259607564) (lf 3211569) (lf 3211569))) (node (node (lf 2886000675) (lf 900805692213346332) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 1144046255204073526) (lf 125907840311429) (lf 125907840311429)) (node (lf 8121098313) (lf 134706147213332) (lf 8121098313) (lf 8121098313)) (node (lf 3408225) (lf 999887084514967572) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155659) (lf 3539315) (lf 12348686356) (lf 155659)) (node (lf 15369281699) (lf 9371810766343270563868) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177349128326) (lf 8855392020763685584954) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941677) (lf 134702523793446) (lf 1941677) (lf 1941677))) (node (node (lf 1155085) (lf 954862086377865268) (lf 6494019610548032061466) (lf 1155085)) (node (lf 1433647) (lf 8265006130714777223212) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 8043699260418551283784) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 6493929528659879837704) (lf 2007269) (lf 2007269))) (node (node (lf 1812111379) (lf 1035933476472012864) (lf 8781559997477323096102) (lf 1812111379)) (node (lf 11363716796102272647188) (lf 7822320306140008218676) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1117015867454554312) (lf 131955623329876) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244303) (lf 7969876220142187741192) (lf 3244303) (lf 3244303))) (node (node (lf 2214846487) (lf 1026943867054456843) (lf 8781560015069509140550) (lf 2214846487)) (node (lf 106115624272048) (lf 981894675969933366) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892579) (lf 9150621013826612281444) (lf 1892579) (lf 1892579)) (node (lf 3375425) (lf 7969786150348663422988) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 3539325) (lf 7010456384819777716246) (lf 1335435)) (node (lf 1035923583015338118) (lf 119857237147676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166948361) (lf 9371981919621785370682) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194319) (lf 134702926594110) (lf 16175194319) (lf 16175194319))) (node (node (lf 6346382602072256233604) (lf 1116991672695062580) (lf 792721500716531744) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 8486457131592242069548) (lf 12819226795) (lf 12819226795)) (node (lf 1071978770998051014) (lf 123158724870216) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136905775325369) (lf 8191047997842755108872) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10134634630) (lf 1117002666804314123) (lf 7969849220534656024624) (lf 10134634630)) (node (lf 136902151184565) (lf 8412670159695316156468) (lf 136902151184565) (lf 136902151184565)) (node (lf 122060489244874) (lf 9150621005030519259220) (lf 122060489244874) (lf 122060489244874)) (node (lf 3391773) (lf 765688905285664780) (lf 3391773) (lf 3391773))) (node (node (lf 12819095703) (lf 1080990363735162982) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 1008922871206674486) (lf 14161600707) (lf 14161600707)) (node (lf 6913024039) (lf 1103478674856214536) (lf 6913024039) (lf 6913024039)) (node (lf 3162443) (lf 101165136265236) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9463472261) (lf 954848892238331932) (lf 8191102048734865047574) (lf 9463472261)) (node (lf 1400875) (lf 8486529180390187106332) (lf 1400875) (lf 1400875)) (node (lf 50033081294923) (lf 9150503900445091135552) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856716849) (lf 134706147213392) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433745) (lf 126452897726518) (lf 1071944679627030560) (lf 1433745)) (node (lf 106114751783085) (lf 8486529189186280128556) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 8486529204579442917448) (lf 14295916691) (lf 14295916691)) (node (lf 140204310257855) (lf 6494001586253917896712) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 85231410240267290920763402) (lf 1008922871206674443) (lf 972885284000301124) (lf 85231410240267290920763402)) (node (lf 104466155454618) (lf 8412724202890844700724) (lf 104466155454618) (lf 104466155454618)) (node (lf 140202833862815) (lf 126459138850916) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326247) (lf 7231799293808627335180) (lf 3326247) (lf 3326247))) (node (node (lf 123705863938193) (lf 810733698457960476) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907571876035) (lf 1026943867054456886) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108012517094375590) (lf 134700240912404) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490133) (lf 972862187813158932) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122313) (lf 11543863340) (lf 8191327228716233981974) (lf 1122313)) (node (lf 1351106279510458380) (lf 9150395803058917769260) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388921869) (lf 8412724209487914467392) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007267) (lf 7969624018563054534664) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 1035930178205564986) (lf 828755801064947750) (lf 5435957261)) (node (lf 1466419) (lf 1080962874132054068) (lf 1466419) (lf 1466419)) (node (lf 134154915848388) (lf 139651667968076) (lf 134154915848388) (lf 134154915848388)) (node (lf 3514795) (lf 7453277314084833198088) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539877081226) (lf 15435874311) (lf 891817185193279550) (lf 8043618172539877081226)) (node (lf 140200551866543) (lf 1026922976333217846) (lf 140200551866543) (lf 140200551866543)) (node (lf 1585320401457250336) (lf 9150612001129799385178) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375413) (lf 7305631306099873546252) (lf 3375413) (lf 3375413))) (node (node (lf 12013838499) (lf 1026906483658768412) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 8265006138411358617658) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1621361844068057160) (lf 1103473178908606496) (lf 1621361844068057160) (lf 1621361844068057160)) (node (lf 3539297) (lf 909817289648668692) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548899) (lf 3424633) (lf 891817184522125332) (lf 548899)) (node (lf 12148056197) (lf 8486403079600620503068) (lf 12148056197) (lf 12148056197)) (node (lf 4899528773) (lf 139650460008506) (lf 4899528773) (lf 4899528773)) (node (lf 15906676941) (lf 1103503965637296166) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000833945388945089052676) (lf 981883684142137396) (lf 999900282681540634) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 9371810775139363586092) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 8855355999663247949896) (lf 5302214727) (lf 5302214727)) (node (lf 8523817079) (lf 7453160220494521352200) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161207443) (lf 1144019867797536832) (lf 828759099868315690) (lf 14161207443)) (node (lf 134152768102578) (lf 8412616116499787612212) (lf 134152768102578) (lf 134152768102578)) (node (lf 136354476007624) (lf 8486484175180238897236) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227927) (lf 7969885227341442498568) (lf 3227927) (lf 3227927))) (node (node (lf 4228112411) (lf 1035951068926492768) (lf 8191327255104513048646) (lf 4228112411)) (node (lf 106115221553312) (lf 1080973869248479286) (lf 106115221553312) (lf 106115221553312)) (node (lf 1859747) (lf 9372063007504822370404) (lf 1859747) (lf 1859747)) (node (lf 3522881) (lf 972878683977744396) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597603) (lf 3441023) (lf 828750302432985110) (lf 1597603)) (node (lf 12416589991) (lf 131951865233436) (lf 12416589991) (lf 12416589991)) (node (lf 5436416009) (lf 7527172407557188288576) (lf 5436416009) (lf 5436416009)) (node (lf 140203907735727) (lf 134704671424600) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7527046286980775231620) (lf 105562176487478) (lf 101165807829024) (lf 7527046286980775231620)) (node (lf 16040583343) (lf 123156845821996) (lf 16040583343) (lf 16040583343)) (node (lf 53331750395977) (lf 136352864600136) (lf 53331750395977) (lf 53331750395977)) (node (lf 1121531563521802424) (lf 7010483398720960593928) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5972877333) (lf 13691347020) (lf 972874282441506864) (lf 5972877333)) (node (lf 1531963) (lf 9371900851529957670964) (lf 1531963) (lf 1531963)) (node (lf 999919527894007962) (lf 9372062998708729348180) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178785) (lf 882782497342128140) (lf 3178785) (lf 3178785))) (node (node (lf 35736342749213) (lf 1117024658312331376) (lf 35736342749213) (lf 35736342749213)) (node (lf 8338874188302428700867) (lf 14630469686) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6912794663) (lf 1103492968507588616) (lf 6912794663) (lf 6912794663)) (node (lf 3457357) (lf 82468740972564) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221601413) (lf 1026906486276390940) (lf 101165136740374) (lf 13221601413)) (node (lf 11745468587) (lf 8855473069064303984668) (lf 11745468587) (lf 11745468587)) (node (lf 12175256455500754599946) (lf 9150539929242110165056) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175186156) (lf 5682227753418909384712) (lf 16175186156) (lf 16175186156))) (node (node (lf 1695883) (lf 136348502523958) (lf 7305676355290286866468) (lf 1695883)) (node (lf 132504104607919) (lf 9150620983040286703660) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933972369429) (lf 8855473093253559795784) (lf 48933972369429) (lf 48933972369429)) (node (lf 140204243140798) (lf 7305658325498614562824) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 102815008792731) (lf 1035944471588290644) (lf 972886383511928902) (lf 102815008792731)) (node (lf 1564735) (lf 8855464075059188760628) (lf 1564735) (lf 1564735)) (node (lf 1008928926708908190) (lf 131956831289446) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309867) (lf 6051225687487578062860) (lf 3309867) (lf 3309867))) (node (node (lf 1008894837821505680) (lf 8264952078723155656732) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111747322053) (lf 1035953265466703926) (lf 117111747322053) (lf 117111747322053)) (node (lf 8121016421) (lf 134701583253524) (lf 8121016421) (lf 8121016421)) (node (lf 3440987) (lf 792721498568917012) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13490004101) (lf 1026915282369413164) (lf 6493974574551758274586) (lf 13490004101)) (node (lf 97318390292621) (lf 981879282806997036) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495237412451287052) (lf 8486529200181396406336) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023635) (lf 720650709317615624) (lf 2023635) (lf 2023635))) (node (node (lf 3288604689) (lf 1116994971498381370) (lf 891813892429758502) (lf 3288604689)) (node (lf 3557187603) (lf 8486340042399976734772) (lf 3557187603) (lf 3557187603)) (node (lf 6510288981) (lf 8855464088253328293964) (lf 6510288981) (lf 6510288981)) (node (lf 3211529) (lf 101164197216264) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 16107233392) (lf 7969903271426765963326) (lf 15944730714125)) (node (lf 1144019871287689374) (lf 1144016568389681206) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15101313240) (lf 9150666044325327929434) (lf 15101313240) (lf 15101313240)) (node (lf 3506485) (lf 828752500785184780) (lf 3506485) (lf 3506485))) (node (node (lf 15235080355) (lf 7084387479601361141788) (lf 15235080355) (lf 15235080355)) (node (lf 12027628456416746422278) (lf 9150449853951027707962) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15906463915) (lf 134700912476192) (lf 15906463915) (lf 15906463915)) (node (lf 3228009) (lf 972868784883023892) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 909834881834975252) (lf 1204357)) (node (lf 1368103) (lf 8855355975473992138780) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 8486511182484352008250) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574823) (lf 1103486374122078256) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112709673787525) (lf 1026919677798285323) (lf 7305649331493499338784) (lf 112709673787525)) (node (lf 4228243495) (lf 8043681230626878980140) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 8043735289215570313288) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 5903651732698609958920) (lf 8523800631) (lf 8523800631))) (node (node (lf 3557007381) (lf 954873081494143048) (lf 972878685991010346) (lf 3557007381)) (node (lf 34638307581975) (lf 112162266251316) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 8412724220483030745172) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490073) (lf 972852292208951304) (lf 3490073) (lf 3490073))) (node (node (lf 6375858207) (lf 1035953267681312868) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 13690830902) (lf 5033746499) (lf 5033746499)) (node (lf 13134604253569890156580) (lf 9372063014101892137072) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3227973) (lf 8191210129628363997196) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 810733703893778460) (lf 7453205264187376533526) (lf 1409359877)) (node (lf 11879620745) (lf 8412697168098940895260) (lf 11879620745) (lf 11879620745)) (node (lf 119310502125705) (lf 8265042170506912530496) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114718415) (lf 1103490773510832196) (lf 17114718415) (lf 17114718415))) (node (node (lf 647179) (lf 116557292929078) (lf 855771895499833376) (lf 647179)) (node (lf 62126769446957) (lf 136350985551916) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553310987325458780586000) (lf 8486484168583169130568) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1999084) (lf 7969714090555602108424) (lf 1999084) (lf 1999084))) (node (node (lf 2214764553) (lf 1035940073810214988) (lf 909831590682116158) (lf 2214764553)) (node (lf 1414164371814629402) (lf 126455917625396) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12913153249393756454942) (lf 131956025983066) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178789) (lf 972854491231715340) (lf 3178789) (lf 3178789))) (node (node (lf 53330676293661) (lf 6641602571436743295004) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042086981) (lf 16107044918) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 76973665845260) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244369) (lf 738675003700232212) (lf 3244369) (lf 3244369)))) (node (node (node (lf 73735) (lf 1144000076588236828) (lf 7305766419586253045782) (lf 73735)) (node (lf 12550758563) (lf 9372026939125384740892) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 131954281152576) (lf 13758980291) (lf 13758980291)) (node (lf 16175169712) (lf 6272523563778688778248) (lf 16175169712) (lf 16175169712))) (node (node (lf 1433759) (lf 864793392365174842) (lf 7305703376888051138596) (lf 1433759)) (node (lf 106114751766673) (lf 9372062976718496792620) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308436063486623764) (lf 9372026963314640552008) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3195139) (lf 8781397851398063046664) (lf 3195139) (lf 3195139))) (node (node (lf 120409073885339) (lf 1144030862913814612) (lf 118759604551760) (lf 120409073885339)) (node (lf 69823350956063) (lf 9150620987438333214772) (lf 69823350956063) (lf 69823350956063)) (node (lf 1144036915530023070) (lf 139654083887216) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3457325) (lf 828747003226963980) (lf 3457325) (lf 3457325))) (node (node (lf 1008911880453062800) (lf 9150395794262824747036) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 117111478853765) (lf 1080990361923141686) (lf 117111478853765) (lf 117111478853765)) (node (lf 8121016393) (lf 134703328296980) (lf 8121016393) (lf 8121016393)) (node (lf 3277151) (lf 891800691847462932) (lf 3277151) (lf 3277151)))) (node (node (node (lf 106507) (lf 1116987274916986924) (lf 7305631313796454940698) (lf 106507)) (node (lf 97318390243469) (lf 1080958476085542956) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 8855473088855513284672) (lf 130305886871693) (lf 130305886871693)) (node (lf 1728691) (lf 882780298318872584) (lf 1728691) (lf 1728691))) (node (node (lf 10805715085) (lf 918839886428602432) (lf 999900283486847014) (lf 10805715085)) (node (lf 12148170915) (lf 105565196386356) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769417) (lf 9371981929517390020684) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178765) (lf 7231979435594699227144) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397517) (lf 16644137080) (lf 8781650082664010203198) (lf 88521223397517)) (node (lf 35738356162593) (lf 1008911876090232886) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101264032) (lf 8855464099248444571744) (lf 15101264032) (lf 15101264032)) (node (lf 3424567) (lf 828753600296828940) (lf 3424567) (lf 3424567))) (node (node (lf 1351717) (lf 7379562406379015110684) (lf 1351717) (lf 1351717)) (node (lf 113812943986883) (lf 8043681238323460374586) (lf 113812943986883) (lf 113812943986883)) (node (lf 130857723248842) (lf 1103478676735262756) (lf 130857723248842) (lf 130857723248842)) (node (lf 3244399) (lf 855777391849848852) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 107764488110100) (lf 286725)) (node (lf 10773348927598900822020) (lf 8486367050803601473564) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486430125394151096454) (lf 9371846811632964010042) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974509) (lf 1103512761596231716) (lf 1974509) (lf 1974509))) (node (node (lf 1269899) (lf 900818890580885556) (lf 828752501724708890) (lf 1269899)) (node (lf 1062946280693907596) (lf 8412553061706957799468) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1062962225558880396) (lf 9372062987713613070400) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 958549) (lf 5903633718300100444168) (lf 958549) (lf 958549))) (node (node (lf 792721505079361672) (lf 981890281211904064) (lf 8781505954281794551846) (lf 792721505079361672)) (node (lf 1482805) (lf 8855301945472603127860) (lf 1482805) (lf 1482805)) (node (lf 136904298930389) (lf 123159530176596) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326221) (lf 7305793433487435923464) (lf 3326221) (lf 3326221))) (node (node (lf 10738704524) (lf 1026940571136852058) (lf 999906875724660804) (lf 10738704524)) (node (lf 106115691389089) (lf 918844280247222326) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876195) (lf 9372026976508780085344) (lf 1876195) (lf 1876195)) (node (lf 3522875) (lf 828759097855049740) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335431) (lf 3441021) (lf 5903651740395191353366) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 8855392004271011168284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436416069) (lf 9371972912422530613306) (lf 5436416069) (lf 5436416069)) (node (lf 13503584176538181550126) (lf 1103500667773452336) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 112710479093893) (lf 1080962874132037639) (lf 7305676353091263610912) (lf 112710479093893)) (node (lf 12819243183) (lf 116559775957036) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 9150539933640156676168) (lf 14966972615) (lf 14966972615)) (node (lf 139654621749478) (lf 7305604282303086018568) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 10256632915856606773254) (lf 1035937874518523976) (lf 972878686393663536) (lf 10256632915856606773254)) (node (lf 11437512780695877238806) (lf 116560312827956) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066955) (lf 9150611997831264501844) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277083) (lf 720652908340871180) (lf 3277083) (lf 3277083))) (node (node (lf 10671579287) (lf 1144039658134208523) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 1144026463994478646) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 1103472077786349576) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260743) (lf 720658405899026452) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630618117) (lf 918820095219302428) (lf 6272631657866327261206) (lf 4630618117)) (node (lf 101166211170440) (lf 8486511165991677591580) (lf 101166211170440) (lf 101166211170440)) (node (lf 118760746303624) (lf 112163071557696) (lf 118760746303624) (lf 118760746303624)) (node (lf 1974385) (lf 1103512763877933126) (lf 1974385) (lf 1974385))) (node (node (lf 1187979) (lf 123154362794038) (lf 8781541979780278698016) (lf 1187979)) (node (lf 11216124835161333678096) (lf 8855446056262632734764) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107603027) (lf 8855446071655795523656) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563509310) (lf 7305649318299359805448) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1261056276323008520) (lf 14228217940) (lf 891820490707484740) (lf 1261056276323008520)) (node (lf 105015911211163) (lf 8486484157588052852788) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202833862875) (lf 131956428636256) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227943) (lf 6272568601973985820684) (lf 3227943) (lf 3227943))) (node (node (lf 123705863954589) (lf 8264916049926136627228) (lf 123705863954589) (lf 123705863954589)) (node (lf 97926681115943860034904068) (lf 1035947767908483126) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1108016365720846534) (lf 1103489670241091596) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391829) (lf 855768595756695572) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1237127) (lf 918828887084204043) (lf 882787995705966614) (lf 1237127)) (node (lf 24741897609229) (lf 8043591158634331406380) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 8486484164185122619456) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 679987) (lf 7305541231908302716936) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 981886982677020730) (lf 7305793448880598712356) (lf 1140957193)) (node (lf 16174686353) (lf 981883680853508148) (lf 16174686353) (lf 16174686353)) (node (lf 1098997070630109380) (lf 126457528238156) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3416479) (lf 7453250292487068925960) (lf 3416479) (lf 3416479))) (node (node (lf 8043492070650799079562) (lf 15301927012) (lf 7305793463174249873470) (lf 8043492070650799079562)) (node (lf 140200686117051) (lf 12482723894) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332287299617) (lf 9371954915616207143002) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244337) (lf 828750301761896460) (lf 3244337) (lf 3244337))) (node (node (lf 87650737709102135901454371) (lf 954848888547098652) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 125908377182341) (lf 1144050653250650166) (lf 125908377182341) (lf 125908377182341)) (node (lf 1621357445350457416) (lf 1103469879702585366) (lf 1621357445350457416) (lf 1621357445350457416)) (node (lf 3440993) (lf 765702099425329172) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286731) (lf 3252619) (lf 118759604551700) (lf 286731)) (node (lf 12148121765) (lf 109961632350236) (lf 12148121765) (lf 12148121765)) (node (lf 1646665) (lf 123157785346106) (lf 1646665) (lf 1646665)) (node (lf 16175177957) (lf 1103486373450989606) (lf 16175177957) (lf 16175177957))) (node (node (lf 42334217707533) (lf 12080701492) (lf 7010528444612839030810) (lf 42334217707533)) (node (lf 3288719403) (lf 8486367059599694495788) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 8265060189303468556360) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 828744803935240200) (lf 2007253) (lf 2007253))) (node (node (lf 1812127763) (lf 1035933476740448320) (lf 999890383050244134) (lf 1812127763)) (node (lf 1387172460461588500) (lf 109963242962996) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123159866671304) (lf 136353669906516) (lf 123159866671304) (lf 123159866671304)) (node (lf 3260687) (lf 8191237149027105013768) (lf 3260687) (lf 3260687))) (node (node (lf 4228128799) (lf 1026943869671735392) (lf 972886377069412422) (lf 4228128799)) (node (lf 106115624272032) (lf 1008916274136809526) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504007363) (lf 9371981942711529554020) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 882806691430170636) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 3359103) (lf 8191048005539336503318) (lf 1597579)) (node (lf 11879637157) (lf 123155772080156) (lf 11879637157) (lf 11879637157)) (node (lf 4899512329) (lf 9150666026733141884986) (lf 4899512329) (lf 4899512329)) (node (lf 16175194287) (lf 134703329247300) (lf 16175194287) (lf 16175194287))) (node (node (lf 7526974222789667537028) (lf 1144013269854748683) (lf 8781442900588476366880) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 8855392013067104190508) (lf 16040452267) (lf 16040452267)) (node (lf 53331750412361) (lf 125357748158536) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905708437720) (lf 6125039683181291503624) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10604437638) (lf 1144024265575612488) (lf 7305793455477668479024) (lf 10604437638)) (node (lf 16711622837) (lf 8486457135990288580660) (lf 16711622837) (lf 16711622837)) (node (lf 122060489244826) (lf 9371981933915436531796) (lf 122060489244826) (lf 122060489244826)) (node (lf 3440925) (lf 792710503452540940) (lf 3440925) (lf 3440925))) (node (node (lf 14966579351) (lf 1117019160754192486) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 1026937269984591926) (lf 15235342531) (lf 15235342531)) (node (lf 7449927751) (lf 134702523547656) (lf 7449927751) (lf 7449927751)) (node (lf 3195211) (lf 855766396733407252) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074084997) (lf 10470088732) (lf 6494019608349008805910) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 8855464061865049227292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 116561118134336) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7583965233) (lf 1103503968992739416) (lf 7583965233) (lf 7583965233))) (node (node (lf 1695889) (lf 126453166161974) (lf 8191327234213792120864) (lf 1695889)) (node (lf 132503030849709) (lf 9150611975841031946284) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 8855464086054305038408) (lf 14698569923) (lf 14698569923)) (node (lf 140203773386943) (lf 828753600028393480) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85232590831888008332066826) (lf 1008922874092453972) (lf 999906881764573252) (lf 85232590831888008332066826)) (node (lf 104466155389082) (lf 8486511179185817124916) (lf 104466155389082) (lf 104466155389082)) (node (lf 140202699612367) (lf 131956697071716) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162411) (lf 7453160222693544607756) (lf 3162411) (lf 3162411))) (node (node (lf 123708011454621) (lf 7084360458003596869660) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747289283) (lf 1035951066443415606) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720617126) (lf 134700912082964) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539285) (lf 738678302235164692) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4899020805) (lf 981879282806915083) (lf 6051252716781923729434) (lf 4899020805)) (node (lf 1351104630041640972) (lf 837764092583657516) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 42336231399437) (lf 8486511185782886891584) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 8190984947447971807240) (lf 2007251) (lf 2007251))) (node (node (lf 2214731785) (lf 1080966172666970119) (lf 828759099599880230) (lf 2214731785)) (node (lf 3691421747) (lf 7084387492795500675124) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 8855446073854818779212) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 855785093397463048) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 15436144742) (lf 7969885257028256448574) (lf 1286173)) (node (lf 140200551866527) (lf 1035930175722176566) (lf 140200551866527) (lf 140200551866527)) (node (lf 12986944728738332016672) (lf 8855473103149164445786) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3391797) (lf 7453205258689818394636) (lf 3391797) (lf 3391797))) (node (node (lf 15235063971) (lf 1035913683047727132) (lf 15235063971) (lf 15235063971)) (node (lf 8412670170696942895236) (lf 8412580091001303466042) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040960203) (lf 134702523744288) (lf 16040960203) (lf 16040960203)) (node (lf 3424613) (lf 90165322481684) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 909831583300042772) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 8855337961075482624028) (lf 15369412773) (lf 15369412773)) (node (lf 40136939708425) (lf 8412697184591615311930) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 1103512761730449446) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017446539126980612) (lf 1008905279020367879) (lf 8191210137324945391642) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 7527172396562072010796) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 9150503904843137646664) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 675614716265152520) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 918844284475113544) (lf 7305703380186586021930) (lf 12013756563)) (node (lf 134152566751396) (lf 8486403092794760036404) (lf 134152566751396) (lf 134152566751396)) (node (lf 1117015867454554312) (lf 8855419056655101018196) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3277079) (lf 8191246156226359771144) (lf 3277079) (lf 3277079))) (node (node (lf 6375596059) (lf 1080987064931844192) (lf 999910174259544138) (lf 6375596059)) (node (lf 1597507) (lf 1117002666804314166) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 9150666050922397696102) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 999900281742016524) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7010483406417541988374) (lf 7158066364012550996100)) (node (lf 11879637129) (lf 136349911810076) (lf 11879637129) (lf 11879637129)) (node (lf 5973286921) (lf 7822320312737077985344) (lf 5973286921) (lf 5973286921)) (node (lf 17114718439) (lf 134705074077790) (lf 17114718439) (lf 17114718439))) (node (node (lf 253969) (lf 105562444922934) (lf 972878685319921696) (lf 253969)) (node (lf 8781505959783715651750) (lf 125355869110316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418185) (lf 139651399532616) (lf 62127843418185) (lf 62127843418185)) (node (lf 136905573990584) (lf 7231844327605877866504) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 2214780937) (lf 1008918476045942860) (lf 8781623053369664536624) (lf 2214780937)) (node (lf 34638576050203) (lf 119858847760436) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 123159932829786) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 891789696731086860) (lf 3277089) (lf 3277089))) (node (node (lf 4362346525) (lf 1144046255204073483) (lf 4362346525) (lf 4362346525)) (node (lf 1613893) (lf 15033172022) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 134699301863432) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490125) (lf 972859988789870612) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221798021) (lf 1035913685531148316) (lf 972878684648833046) (lf 13221798021)) (node (lf 11611234467) (lf 9150620974244193681436) (lf 11611234467) (lf 11611234467)) (node (lf 120410416455883) (lf 119859653066816) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507124990128) (lf 5903588682303826657288) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1302663) (lf 136348770959414) (lf 7969759141945038684196) (lf 1302663)) (node (lf 12953460909) (lf 9371981911925203976236) (lf 12953460909) (lf 12953460909)) (node (lf 46734814781461) (lf 9150620998433449492552) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203706269886) (lf 7453232278088559411208) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 120407194837147) (lf 1117009264881107028) (lf 999907981276201030) (lf 120407194837147)) (node (lf 35738356244535) (lf 9150611980239078457396) (lf 35738356244535) (lf 35738356244535)) (node (lf 1144037465621479582) (lf 136354877866086) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3375405) (lf 6125012663782550487052) (lf 3375405) (lf 3375405))) (node (node (lf 1008911880453079196) (lf 8412526031313100505116) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125907840344261) (lf 1080989262411497526) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913040457) (lf 134701985955860) (lf 6913040457) (lf 6913040457)) (node (lf 3162463) (lf 101165807435796) (lf 3162463) (lf 3162463)))) (node (node (node (lf 13490069641) (lf 1035922481624170540) (lf 828750302701420570) (lf 13490069641)) (node (lf 95119232770189) (lf 1008900880973873196) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495239061920055308) (lf 8855464081656258527296) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023603) (lf 792708304429285384) (lf 2023603) (lf 2023603))) (node (node (lf 5436088337) (lf 1144016568994218042) (lf 909828290939273254) (lf 5436088337)) (node (lf 3959873587) (lf 8855274923874838855732) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 9150611993433217990732) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227913) (lf 972878683709308936) (lf 3227913) (lf 3227913))) (node (node (lf 18143888187405) (lf 16107266160) (lf 972881979022901310) (lf 18143888187405)) (node (lf 1144019871287591070) (lf 900825483422728246) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 123709958062240) (lf 9372026973210245202010) (lf 123709958062240) (lf 123709958062240)) (node (lf 3522869) (lf 7010501415318493364236) (lf 3522869) (lf 3522869))) (node (node (lf 12013887651) (lf 102265050841116) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 7527172404258653405242) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040878283) (lf 1103500666699710496) (lf 16040878283) (lf 16040878283)) (node (lf 3309929) (lf 999890383049900052) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 107757508788244) (lf 1335429)) (node (lf 10846928735012479320070) (lf 116558702215196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5973286983) (lf 9371954898024021098554) (lf 5973286983) (lf 5973286983)) (node (lf 13503584177088541540398) (lf 1103489672657010736) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 95118293082253) (lf 1026919680415924276) (lf 738678305187987488) (lf 95118293082253)) (node (lf 7449468967) (lf 8265042159511796252716) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 8265096218100487585864) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 6125012661583527231496) (lf 7986798647) (lf 7986798647))) (node (node (lf 5704491029) (lf 13422878792) (lf 999900283755282474) (lf 5704491029)) (node (lf 65425170161687) (lf 8043699249423435006004) (lf 65425170161687) (lf 65425170161687)) (node (lf 1558297154224275530) (lf 8855446078252865290324) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522841) (lf 999873890375827464) (lf 3522841) (lf 3522841))) (node (node (lf 10805829787) (lf 1035953267949748324) (lf 10805829787) (lf 10805829787)) (node (lf 5570617411) (lf 981896874993221686) (lf 5570617411) (lf 5570617411)) (node (lf 125909316706469) (lf 1103458883646619656) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342661) (lf 7305793435686459179020) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483101701) (lf 810733704162213916) (lf 720658409120333846) (lf 2483101701)) (node (lf 12416491657) (lf 8486484144393913319452) (lf 12416491657) (lf 12416491657)) (node (lf 119310502109321) (lf 8412616123096857378880) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114718383) (lf 134703328395332) (lf 17114718383) (lf 17114718383))) (node (node (lf 385055) (lf 116557561364534) (lf 7969849211738563002400) (lf 385055)) (node (lf 62126769446929) (lf 139649520484396) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553901283135817486237712) (lf 8855419050058031251528) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2089087) (lf 8191075019440519381000) (lf 2089087) (lf 2089087))) (node (node (lf 5972959253) (lf 1080976070084001868) (lf 104465953325118) (lf 5972959253)) (node (lf 1414164371814563866) (lf 131953475846196) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 105785658228184424664121374) (lf 136354072559706) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195173) (lf 999876089398591500) (lf 3195173) (lf 3195173))) (node (node (lf 6510092321) (lf 7084324429206577840156) (lf 6510092321) (lf 6510092321)) (node (lf 46734412128261) (lf 16643981366) (lf 46734412128261) (lf 46734412128261)) (node (lf 135805726941383) (lf 134699569807372) (lf 135805726941383) (lf 135805726941383)) (node (lf 3260753) (lf 747682203089190932) (lf 3260753) (lf 3260753)))) (node (node (node (lf 188423) (lf 810742494416699403) (lf 7453340372176197894166) (lf 188423)) (node (lf 6862972516324592599178) (lf 810742494550982700) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698520779) (lf 136352327729216) (lf 14698520779) (lf 14698520779)) (node (lf 974931) (lf 6493884492663606050824) (lf 974931) (lf 974931))) (node (node (lf 1695903) (lf 900822189384204346) (lf 7969786163542802956324) (lf 1695903)) (node (lf 132504104607917) (lf 900818886352879668) (lf 132504104607917) (lf 132504104607917)) (node (lf 102762974708232082422267924) (lf 9372062992111659581512) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3252619) (lf 6494019600652427411464) (lf 3252619) (lf 3252619))) (node (node (lf 102815008776339) (lf 14630838362) (lf 122058139484240) (lf 102815008776339)) (node (lf 69823216705591) (lf 9371981916323250487348) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 139654620758136) (lf 1843297) (lf 1843297)) (node (lf 3506477) (lf 7010456379322219577356) (lf 3506477) (lf 3506477))) (node (node (lf 1335331) (lf 9371756723147742019612) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 1117019159478976566) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121098341) (lf 134703462531092) (lf 8121098341) (lf 8121098341)) (node (lf 3318163) (lf 909815090625380372) (lf 3318163) (lf 3318163)))) (node (node (node (lf 221195) (lf 1144008871808172043) (lf 720660608143589402) (lf 221195)) (node (lf 130304007577741) (lf 1116987273641377836) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 9150620994035402981440) (lf 130305886822541) (lf 130305886822541)) (node (lf 1108019663920054450) (lf 891787497707831304) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 11879456909) (lf 954868683179196480) (lf 1071957877524906022) (lf 11879456909)) (node (lf 12148170899) (lf 8043645206227906461748) (lf 12148170899) (lf 12148170899)) (node (lf 6510288969) (lf 9150666036628746534988) (lf 6510288969) (lf 6510288969)) (node (lf 3195149) (lf 7305766411889671651336) (lf 3195149) (lf 3195149))) (node (node (lf 87971467575436) (lf 17046757502) (lf 891820483728162884) (lf 87971467575436)) (node (lf 175926223028272) (lf 1026926274868150326) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859683) (lf 9371972933313251541088) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 6494019602851450667020) (lf 3522871) (lf 3522871))) (node (node (lf 55528894275619) (lf 7822284264148849655836) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007083520195) (lf 8265042167208377647162) (lf 127007083520195) (lf 127007083520195)) (node (lf 130857723248810) (lf 134702523777060) (lf 130857723248810) (lf 130857723248810)) (node (lf 3285391) (lf 93463857414164) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 108863999754260) (lf 548869)) (node (lf 11611185315) (lf 8855301932278463594524) (lf 11611185315) (lf 11611185315)) (node (lf 1035937878814244998) (lf 112162668904506) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941733) (lf 1103478676869480486) (lf 1941733) (lf 1941733))) (node (node (lf 1400971) (lf 918833289358835764) (lf 6272640667264605274138) (lf 1400971)) (node (lf 1062944631225090188) (lf 9150422824656682041388) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 129756131000460) (lf 7822338331533634011208) (lf 129756131000460) (lf 129756131000460)) (node (lf 958517) (lf 6124994647185017716744) (lf 958517) (lf 958517))) (node (node (lf 1204243) (lf 1026926274868150283) (lf 7453376409769309945894) (lf 1204243)) (node (lf 1387172460461703204) (lf 9371810779537410097204) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 136903762026697) (lf 125358553464916) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162383) (lf 7453367386077380771848) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 1080983766665396314) (lf 909835981749305414) (lf 1302559)) (node (lf 106115691323553) (lf 954873077803057206) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789635) (lf 9372063005305799114848) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 7010555458514021908492) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597575) (lf 3473789) (lf 6272586621870053474326) (lf 1597575)) (node (lf 15503515811) (lf 9150539909450900865052) (lf 15503515811) (lf 15503515811)) (node (lf 44535120437257) (lf 8855473085556978401338) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194343) (lf 1103503966308384816) (lf 16175194343) (lf 16175194343))) (node (node (lf 112711552835717) (lf 1080962874132037643) (lf 7010555469509138186272) (lf 112711552835717)) (node (lf 16040468655) (lf 8043735273822407524396) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 9371900862525073948744) (lf 16040714439) (lf 16040714439)) (node (lf 2039929) (lf 7453178234893030866952) (lf 2039929) (lf 2039929))) (node (node (lf 86871553228934) (lf 1035937874786959432) (lf 999900284157935664) (lf 86871553228934)) (node (lf 11437512784544503480342) (lf 8043735278220454035508) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610245066907) (lf 9371972926716181774420) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293467) (lf 738667307118788620) (lf 3293467) (lf 3293467))) (node (node (lf 12819095707) (lf 1144039659006836836) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 14227767350) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820014244) (lf 1103473177297993736) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3293511) (lf 765694402843820052) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 954848891969896476) (lf 6493992586751244533782) (lf 4630683653)) (node (lf 101166882275464) (lf 8855446047466539712540) (lf 101166882275464) (lf 101166882275464)) (node (lf 118760746287240) (lf 8412634137495366893632) (lf 118760746287240) (lf 118760746287240)) (node (lf 7584211025) (lf 134703731048522) (lf 7584211025) (lf 7584211025))) (node (node (lf 1187975) (lf 123154631229494) (lf 909815091028377632) (lf 1187975)) (node (lf 11216124835161333661712) (lf 9150593961442522431532) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14698586323) (lf 9150593976835685220424) (lf 14698586323) (lf 14698586323)) (node (lf 140204310388959) (lf 7453223270889304653832) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1269787) (lf 981901276328181844) (lf 909834889216999492) (lf 1269787)) (node (lf 102816351084699) (lf 8855419039062914973748) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195679) (lf 136354475212896) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260711) (lf 6493929530858903093260) (lf 3260711) (lf 3260711))) (node (node (lf 123708011454623) (lf 8855211860285916020764) (lf 123708011454623) (lf 123708011454623)) (node (lf 112713432342723) (lf 1080983764853276726) (lf 112713432342723) (lf 112713432342723)) (node (lf 1108016365720846502) (lf 1103490769752735756) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424597) (lf 882790193923571732) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1368199) (lf 954857684640038923) (lf 891795194960723990) (lf 1368199)) (node (lf 26941055082509) (lf 8412526040109193527340) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 8855419045659984740416) (lf 1679437) (lf 1679437)) (node (lf 13651122103079349665842) (lf 7453115184498247565320) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 2214731789) (lf 1008908580441292858) (lf 882795692287361060) (lf 2214731789)) (node (lf 132504104607889) (lf 1026919677798301748) (lf 132504104607889) (lf 132504104607889)) (node (lf 134154915848402) (lf 131955086458956) (lf 134154915848402) (lf 134154915848402)) (node (lf 3449251) (lf 8191120055436793167880) (lf 3449251) (lf 3449251))) (node (node (lf 8043618172539944263818) (lf 15301640203) (lf 882809985938522174) (lf 8043618172539944263818)) (node (lf 140200686117039) (lf 981886979388424246) (lf 140200686117039) (lf 140200686117039)) (node (lf 1585320401457315920) (lf 8486529214475047567450) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309873) (lf 7010483400919983849484) (lf 3309873) (lf 3309873))) (node (node (lf 11208532131) (lf 10469425180) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167502018) (lf 7379562422871689527354) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1621361843396968520) (lf 1103478675795738646) (lf 1621361843396968520) (lf 1621361843396968520)) (node (lf 3490145) (lf 792723697592205332) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548875) (lf 3375481) (lf 122058139484180) (lf 548875)) (node (lf 11611185285) (lf 8265042150715703230492) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453701) (lf 125356808634426) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177933) (lf 1103490771497566246) (lf 16175177933) (lf 16175177933))) (node (node (lf 42334217805837) (lf 12080021515) (lf 828759098794573850) (lf 42334217805837)) (node (lf 3288719399) (lf 8855301941074556616748) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 8412634141893413404744) (lf 6376005711) (lf 6376005711)) (node (lf 2007221) (lf 7231799291609604079624) (lf 2007221) (lf 2007221))) (node (node (lf 10403111059) (lf 1080969473014235200) (lf 1071947978161913894) (lf 10403111059)) (node (lf 101716973740197) (lf 8043681235024925491252) (lf 101716973740197) (lf 101716973740197)) (node (lf 136354476007636) (lf 139652204838996) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293455) (lf 7453376393276635529224) (lf 3293455) (lf 3293455))) (node (node (lf 6375612447) (lf 1035951066443415559) (lf 999907975236288582) (lf 6375612447)) (node (lf 106115624206496) (lf 1026930672914726966) (lf 106115624206496) (lf 106115624206496)) (node (lf 15504007331) (lf 9150666049822886068324) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 909828289194442764) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 3383707) (lf 6125039690877872898070) (lf 1335443)) (node (lf 12416508069) (lf 125354795368476) (lf 12416508069) (lf 12416508069)) (node (lf 5973352521) (lf 9372026955618059157562) (lf 5973352521) (lf 5973352521)) (node (lf 140203907735783) (lf 134703463465030) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7527046280383705464964) (lf 102263641554998) (lf 855785095008075808) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 9150539918246993887276) (lf 12819226791) (lf 12819226791)) (node (lf 62127843434569) (lf 126457259802696) (lf 62127843434569) (lf 62127843434569)) (node (lf 136905708437688) (lf 6493974564656153624584) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 2214780949) (lf 954875280517398604) (lf 882802289357127728) (lf 2214780949)) (node (lf 16711688377) (lf 8855392017465150701620) (lf 16711688377) (lf 16711688377)) (node (lf 122060489179290) (lf 9150666041026793046100) (lf 122060489179290) (lf 122060489179290)) (node (lf 3490077) (lf 101164465160204) (lf 3490077) (lf 3490077))) (node (node (lf 14966841503) (lf 1144040758518464614) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 1035944469373550646) (lf 14161633475) (lf 14161633475)) (node (lf 7449927719) (lf 1103489669972656136) (lf 7449927719) (lf 7449927719)) (node (lf 3244363) (lf 891795194289242132) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221568645) (lf 10470121500) (lf 855785094336987158) (lf 13221568645)) (node (lf 10994466657705893576714) (lf 9150611967044938924060) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12175202411205714526218) (lf 8486457142587358347328) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1657386792661942320) (lf 630578715964833800) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1302667) (lf 131948911968267) (lf 828753601907441700) (lf 1302667)) (node (lf 12953460911) (lf 9371972904725949218860) (lf 12953460911) (lf 12953460911)) (node (lf 14698569875) (lf 9150611991234194735176) (lf 14698569875) (lf 14698569875)) (node (lf 140204243271902) (lf 7010510420318724866056) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 85232590957989897410068490) (lf 1026937269984591883) (lf 1071964475802632260) (lf 85232590957989897410068490)) (node (lf 102816283967642) (lf 9150593965840568942644) (lf 102816283967642) (lf 102816283967642)) (node (lf 140202699612319) (lf 136354743648356) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195179) (lf 675616915288408076) (lf 3195179) (lf 3195179))) (node (node (lf 123708011454609) (lf 98966515908636) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840311491) (lf 1080987063388209206) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 134701180551188) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359067) (lf 747685501624123412) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205138888510980100) (lf 1008900880973791243) (lf 6125039693076896153626) (lf 9740205138888510980100)) (node (lf 1351106279510409228) (lf 864785690750533676) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535388872717) (lf 8855446067257749012544) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007219) (lf 675614712372822024) (lf 2007219) (lf 2007219))) (node (node (lf 3288473609) (lf 1080966172666970123) (lf 855785095410728998) (lf 3288473609)) (node (lf 3959857203) (lf 7379535397975390371892) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332425) (lf 9371954907919625748556) (lf 53332287332425) (lf 53332287332425)) (node (lf 3383707) (lf 882806691161735176) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236565) (lf 15435874315) (lf 8191246185913173721150) (lf 18143888236565)) (node (lf 864796144299262110) (lf 1080966172666970166) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585320401054597152) (lf 9150621008329054142554) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3424565) (lf 720652911562194956) (lf 3424565) (lf 3424565))) (node (node (lf 11476983971) (lf 1080949679992520732) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 8486367067296275890234) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040960171) (lf 1103486373048336416) (lf 16040960171) (lf 16040960171)) (node (lf 3457381) (lf 765703198936973332) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 104458973855764) (lf 1106053)) (node (lf 15369281669) (lf 9150485866255372320796) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852103) (lf 8486484160886587736122) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906480301) (lf 1103478677137915946) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017453136398098442) (lf 1008905279020367883) (lf 882790194729222170) (lf 81000834017453136398098442)) (node (lf 4228243499) (lf 7822320301741961707564) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 9371864833728054919240) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 7969669054559328321544) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 954873081225707592) (lf 7969786166841337839658) (lf 14161240211)) (node (lf 134152768102564) (lf 8855337974269622157364) (lf 134152768102564) (lf 134152768102564)) (node (lf 1794139) (lf 9150566961834990714964) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 909801896888844296) (lf 3293463) (lf 3293463))) (node (node (lf 4228112407) (lf 1080987065200279648) (lf 1071975465952673872) (lf 4228112407)) (node (lf 4765294659) (lf 1144024264971190326) (lf 4765294659) (lf 4765294659)) (node (lf 6778806309) (lf 9372026979807314968678) (lf 6778806309) (lf 6778806309)) (node (lf 3178821) (lf 7231979437793722482700) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1089541) (lf 3539327) (lf 7231844335302459260950) (lf 1089541)) (node (lf 12416508041) (lf 139648446742556) (lf 12416508041) (lf 12416508041)) (node (lf 119310502125765) (lf 109964048269376) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911055) (lf 134706147819630) (lf 16040911055) (lf 16040911055))) (node (node (lf 647185) (lf 109960223064118) (lf 999900283084193824) (lf 647185)) (node (lf 1450033) (lf 126455380754476) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 8265123239698251857992) (lf 62128917192781) (lf 62128917192781)) (node (lf 3113076) (lf 7305631303900850290696) (lf 3113076) (lf 3113076))) (node (node (lf 5972959255) (lf 1026932871938015243) (lf 882809992917844030) (lf 5972959255)) (node (lf 32439015923739) (lf 123157382692916) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701915) (lf 125358956118106) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326241) (lf 909804095509004300) (lf 3326241) (lf 3326241))) (node (node (lf 6509830173) (lf 1144046256076603504) (lf 6509830173) (lf 6509830173)) (node (lf 46734412161093) (lf 15301640246) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526599) (lf 1103500665089097736) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178833) (lf 999881586956746772) (lf 3178833) (lf 3178833)))) (node (node (node (lf 882795696314450053) (lf 1080949681804935196) (lf 999900282413105174) (lf 882795696314450053)) (node (lf 12550774955) (lf 9371981903129110954012) (lf 12550774955) (lf 12550774955)) (node (lf 13893214411) (lf 123158187999296) (lf 13893214411) (lf 13893214411)) (node (lf 132507124990128) (lf 6051162634893771505672) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1433735) (lf 139647037456438) (lf 828759099465662500) (lf 1433735)) (node (lf 11879686289) (lf 9150666019036560490540) (lf 11879686289) (lf 11879686289)) (node (lf 48933972254741) (lf 9371981927318366765128) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162371) (lf 747672310303211528) (lf 3162371) (lf 3162371))) (node (node (lf 102814874558611) (lf 1117009263874179083) (lf 1071965575314260038) (lf 102814874558611)) (node (lf 69823350956091) (lf 9371972909123995729972) (lf 69823350956091) (lf 69823350956091)) (node (lf 9371954918371161129118) (lf 139653412798566) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3391789) (lf 6272586616372495335436) (lf 3391789) (lf 3391789))) (node (node (lf 8265006124671624773776) (lf 8486313007608072929308) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 112713432342661) (lf 1117018059967332406) (lf 112713432342661) (lf 112713432342661)) (node (lf 8121098343) (lf 16443179028) (lf 8121098343) (lf 8121098343)) (node (lf 3211615) (lf 855771894291628052) (lf 3211615) (lf 3211615)))) (node (node (node (lf 900799099506311300) (lf 1080958476085460999) (lf 7010483408616565243930) (lf 900799099506311300)) (node (lf 130303739125925) (lf 1026915279751790636) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 9150611986836148224064) (lf 130305886871749) (lf 130305886871749)) (node (lf 1859795) (lf 101164196724744) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 1144016569262653498) (lf 101166210482214) (lf 5436219409)) (node (lf 3959840803) (lf 9371783757939645825076) (lf 3959840803) (lf 3959840803)) (node (lf 5973385289) (lf 8855473095452583051340) (lf 5973385289) (lf 5973385289)) (node (lf 3293449) (lf 999900281473581064) (lf 3293449) (lf 3293449))) (node (node (lf 10477894764999764770828) (lf 16644104312) (lf 999903577189777470) (lf 10477894764999764770828)) (node (lf 1144019321196232862) (lf 12885426230) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15101313184) (lf 9372063002007264231514) (lf 15101313184) (lf 15101313184)) (node (lf 3359031) (lf 7305649320498383061004) (lf 3359031) (lf 3359031))) (node (node (lf 15235113123) (lf 8486340029205837201436) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106405347334) (lf 7822320309438543102010) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16040681643) (lf 1103503965234642976) (lf 16040681643) (lf 16040681643)) (node (lf 3342697) (lf 792726996127137812) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 108857020432404) (lf 1597573)) (node (lf 10847144907794593103878) (lf 8043735265026314502172) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964745) (lf 8486529196882861523002) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503521126143398363182) (lf 1103490772168654896) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 112710479126669) (lf 1035926877187244039) (lf 828753601639006240) (lf 112710479126669)) (node (lf 7449600047) (lf 8486403088396713525292) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 8412670170690432434248) (lf 13893198023) (lf 13893198023)) (node (lf 17114800375) (lf 6272586614173472079880) (lf 17114800375) (lf 17114800375))) (node (node (lf 5704687637) (lf 13422911560) (lf 7969849217236121141290) (lf 5704687637)) (node (lf 11437260579116744491030) (lf 8412634130898297126964) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1558297154224275482) (lf 9371954912317672259668) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162395) (lf 8191327221019652587528) (lf 3162395) (lf 3162395))) (node (node (lf 10805829783) (lf 1080989263955099748) (lf 10805829783) (lf 10805829783)) (node (lf 5570650179) (lf 1035940071326974006) (lf 5570650179) (lf 5570650179)) (node (lf 130307497435301) (lf 134699301371912) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162439) (lf 882782498147827724) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 85771235541020) (lf 7969714098252183502870) (lf 4630585349)) (node (lf 12416589961) (lf 8855419025868775440412) (lf 12416589961) (lf 12416589961)) (node (lf 118760746303684) (lf 8855337980866691924032) (lf 118760746303684) (lf 118760746303684)) (node (lf 140203773452495) (lf 1103500669115629636) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 647199) (lf 1105974) (lf 8191210140623480274976) (lf 647199)) (node (lf 11215908654132681342992) (lf 8265123224305089069100) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553901350691461298454544) (lf 9150566955237920948296) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 69826438225983) (lf 6272631650169745866760) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5972860937) (lf 1117004866834595916) (lf 972881985465417790) (lf 5972860937)) (node (lf 1414162721943142426) (lf 136351522422836) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913288357932668928030) (lf 139652607492186) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3227941) (lf 1071933684510261260) (lf 3227941) (lf 3227941))) (node (node (lf 53330676293649) (lf 7822194192156302082076) (lf 53330676293649) (lf 53330676293649)) (node (lf 97926090784102505085681668) (lf 17046683702) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941351) (lf 1103472078054785036) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293521) (lf 765696601867108372) (lf 3293521) (lf 3293521)))) (node (node (node (lf 319495) (lf 94561624227851) (lf 855766397941694486) (lf 319495)) (node (lf 1417261) (lf 7379508371979579588652) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 139650862661696) (lf 13893198019) (lf 13893198019)) (node (lf 974899) (lf 828739306377019400) (lf 974899) (lf 974899))) (node (node (lf 1695919) (lf 12483354682) (lf 101166076264484) (lf 1695919)) (node (lf 132503030833297) (lf 918833285130797108) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544308434414017740820) (lf 116561923440716) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293443) (lf 7010528434717234380808) (lf 3293443) (lf 3293443))) (node (node (lf 120409073901723) (lf 14630871130) (lf 130854232637520) (lf 120409073901723)) (node (lf 96114251527134608856825886) (lf 9150666023434607001652) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332690018385) (lf 8412724223781565628506) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522861) (lf 7231817308207136849932) (lf 3522861) (lf 3522861))) (node (node (lf 2617548835) (lf 837755296490635292) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 1144040757645852726) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584129097) (lf 16442327060) (lf 7584129097) (lf 7584129097)) (node (lf 3342687) (lf 87966299193364) (lf 3342687) (lf 3342687)))) (node (node (node (lf 352267) (lf 98965106638900) (lf 8191075029336124031002) (lf 352267)) (node (lf 130303739076749) (lf 1144008871808253996) (lf 130303739076749) (lf 130303739076749)) (node (lf 129756131049668) (lf 9371981922920320254016) (lf 129756131049668) (lf 129756131049668)) (node (lf 2007157) (lf 74772159561736) (lf 2007157) (lf 2007157))) (node (node (lf 10805715081) (lf 12886007872) (lf 7305766428382346068006) (lf 10805715081)) (node (lf 12550824099) (lf 8265006135112823734324) (lf 12550824099) (lf 12550824099)) (node (lf 8120967257) (lf 9372026965513663807564) (lf 8120967257) (lf 8120967257)) (node (lf 3244301) (lf 7453340364479616499720) (lf 3244301) (lf 3244301))) (node (node (lf 10738704538) (lf 17046790270) (lf 7969885260326791331908) (lf 10738704538)) (node (lf 175926223028256) (lf 1035933474257109046) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913040483) (lf 8855473106447699329120) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 828755799320117260) (lf 3359035) (lf 3359035))) (node (node (lf 55528894341157) (lf 105563585773596) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486189767) (lf 8412616119798322495546) (lf 127007486189767) (lf 127007486189767)) (node (lf 130857723052202) (lf 1103490771363348516) (lf 130857723052202) (lf 130857723052202)) (node (lf 3309935) (lf 101166881308692) (lf 3309935) (lf 3309935)))))))
set_option maxRecDepth 524288 in
private def p34612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x94296ac1a30ae2074a389c7130ea1102e034840a8e2720343898124a5a715c4968c1a30ab14b3e31486d48f6319cc36947498f121ec238fc81b0e3d1d1603d80e904ce010c048421f901a207439f87450ec6080c10f85d105811b7e00a86df0e914b3601883ee824f067c09352cb833e0382932c03307dd48d620c92648187030c3259234a5932f145e385d117854b1e02f821e8e1b1c3406152c588d633c2934c05f0636492a4f9d2690129277e4ef835913e54b0e16780e0a5830b4407052bf854a0dda95ec64b09794aee3cf86f0a5731c843d0524ba496030a91dc29524754ade3d087ad903a1eb2959c08705420382383c05b01861c1c40d86f100de001491e42df85be03823d1c10303a51c2e06187070e16206c40686f10f464acc1f952b580ce0a8c07052ad832601f495652b3800e01ba958c37b13f54abe254855aa55b043418d924ca55700e404a52a981de124c36e52a58916016c1cd92a4a54f016c952c41b07e94a8e3db84bca483490406147118e22030a950c0c30e0e206c378806ea53f158c8e4529d8dea1eea36ec42100b61b7294dc70701852a4e5408a9306ba29ba91ad235058948f691e821ea5331bd43b2529786f60b1294ac563097d492e92582228f0f1ff43c347538fba1d4a949c065035a04a23cdc80d0f351ea63c487a8a4d349a406147098e12030a922c335018649140a551c9818612fc8e48706a523485c1c0424d866a0932947c07f04994a361ab837ca51720c43c0c8230f014a263e087890e094a1e3a987dd0e05485e409878e8dbf1f7436f48218d6e204441188208d531a0426284f90d5107ce34381f28fa3208c3e8477fa42e1dfa409c81510251c3e38780c28f8b208c3e252858d0e04bc184528385de0c2290fc37d243e1dfa940c1cd071d49fe17783078d0e0c1a93ec1a706ed46868d086b6905f0bd41ae833a905b20bc41691c0a4ab49541c9474181f21d0293dc0650356049a93cc38501fe07420f9c2ef03e51d3640d874ca4ef20343a246f5901a1bd2926c05d0186493409241f3860e07cc19d5275905e1dfa939c0dd06ed48de3a7925105811bf640e86fca37748dc16048078cce1adc8dd8806a4e31bbc36252298d0248a292fc07f00be078c92f824f0e8649be40e874ea497492c3a2526d839a0e4a935c05f24bd49a6383881b0df54926074826705811d06041804b01551b8602581828db31d043a486d90dc21bc43d39248a4cf1c2c06146dd81861c1c38586d90dba1bc43d19249a49201ba932c0c307ea1c2c931c80d0f4549863a487dd0f4d497e0f1821ea4bb06ac92dc065025949661cd83f8a4af03840148128a4ab06841bb52538dfa494640e8762a49f2034389524d8e26492e406870a8ecf1b843b35249800e0fd2392c7fd0e49490e9218740a48f206c3a04721903a1c823cfc81b0f3d4916390881d0e114906920870e82cf02140b3524390361bc2920c21d247f1b843a4523d8e92030c370870ea477078c10e5239857e48de06192358ec2206c38352338192200e06583768dd31ba440152318dde1b0a0b5c08502d54836252855a86e712942b9437186e6036c1b8477d8d1a0f4c27246ed8dda1df20f9d20d0efd07c60f881f30cf948be9118566a45b086c19046eb8d3e1abe344832f0d5d1ab634485070d591aa626d87cb0d521bac40b522b836e15a2914c6ef2381489e04f8486a44b05240bc51c18d261b12372c6e5104247023b6c8230ed9484606f85588ad71adc2b5921110411bbe41686ef103f207c35b5223a4061f8a910c6890d5d487e377878aa43b1f9c375879106fd486e34d86c4a43306f41bf52178dde1e2c1bf521586fe0c8c3e3c78b0eef20bc3bb46e78f8e1b9c412c8250d6d484e3e2921190461f8a3b7c76f06fe1b9c3c7520f905a4836417876aa4170c248eec6b723ba1dba904c1bb240f0dfc902c78d24071b9441086b6a4031a0435451ff826e0c8a404c8090ccd1cb639691fd902a1f1a8fdc69f0da147e608b81150cf91c6e375871aa3ef1f0c3e7c82f0f9d47d634486aca3e707342bd47d38cce1f4c40a8808a3e320543b742d385ce0b4c07051ef813e072c0c051ed8cd61aea8f5c2ab04b947a6304845d08fd33f634d8359064107ae0f581e9069d33e625291d299eb0d941a5455587521552678ccf119ea17442ee8cf899eb33f42e98cf699e333d467985d719e1479e8f38f1b08323c4a8f3c42f083a3c428f2c2c10e82206c3b051e3819a03740e9440380d2100a8f0c06301fe01da38ac7fd0e29477e06980d90069477640a8824a3b707ac0f6867ca3b301a424f8402a3af194c32d82a723ab12a407051d38346154a359c6a10d65474629b856aa39f03fc031843d00ed1f5640d87d483b7031c06a81d683ab076c06481d48d6b142435a51cd8d121ad28e5c10305d1472640d87b6a38f0a9c32145558112127c23245518aaa03742a851c58d6e0df441088230f19468641286e70ede208437288112341470e34b84ff0d51470634086b6a37f14748dec6b70f9e46ee417881ea37307bc12e51b784d246d635b875b100a209a8d9c6170d7546c62e0919ca35f1b0c8d6c80f235720bc41651a9822e05928d3cd4509e2342a8d2c6810d2e1aa28d1c4c9099600d28d0c6a90cbe0c1a8cfc2f506aa0ce28cec1ef055208aa8cdcb8909f62ed28ccc2bb04d1) (ReplayFast.packedGroup 6 0x475a9e2c2ed06b20c8a9e1c257069d4f062c285faa77f19bc35d53bd839a0e329ddc45d0a554ee60ad852ca76f162401a53b58f96205c90053b38d2648029d8c2e307254ebe40984db0cba48029d6c1bd0add4eae9d583088b0f16242c38034a757197c90042df898e14aa166c2cd05bd18c6319863127534e942bb53a7a42e0dfa9d2c1cb038a03829d1c2bb04d54e861ec84e4a73f0d4c1bf539d84ae17f29cdc7310d6d4e66343881f05de49d419f539784ae0d229cac6290ca54e4e16e8656a713020403d9388a7231a049c7c691271b2084900538b85aa0e2a9c4c4b708e14e1e365834aa70b204c9005383898a148a9c0c05f0f4e498c91f9267001a4b1a9bfc081092e1fa284ac3a1086e100a816c053015940ae815819126fd40ae816902b03324252816c1970326066c816537f832a064c830537d873610849bdc3f525774aec037536d894a06749b685270396154a9bcc03f01de10b403753778b1617ea9bac04b01594dce0878126a6e302142a4854501c2008c0b2536f8c2e12129b6c52723514dae32385ad0c3d4ca63039328a6d3058c0b381170a5548de13081e1246d492e029924aa48301f402f829b032649029b3c6690d754d960d081d8a6c700f403752d7a64e190a8cac59325ad462628b8552a30f46242478499230d46268ca848d23114d862db85bd0cf94d7e34686baa6bb0a94174535b875a0eac33e524580fe0a5c9225243a4864b1a9acc6310d9d4d5e24787e8a6ab06841b753538c1218029a8c7c706f94d3e31d86cea69b18149a5c6290bfd4bde14a81e300fe017c387875325ed4d2616a8740a5970194965534781b607429a2c1af06dd4d0e30786baa6830cd40c9814aa67f06840e8533d86c6038299dc1af23a94ce62c58600a66f159425d5335872e0fca999c62b01c14cc6963801307e94c7e254931ea65f1294205532d851e16bc324861ea3ab0acc8ea532b894a1022994c5850c014c9e2c585caa64b1814300532387424c862528402a63f1b34980531d85de0ce298dc46f01254c66219806ea62f0fb43098482a62b0c1c3b693138f1a0df2988c5310ab54c3e93a881ea61b0e84201530b8b3e1aea984c3a107d14c1e01983eaa60b001c1f953038d121aea8f2c28f0b5e19248f292c6a5471fa495153018566190a97fc1af0aa54bb6976836ea5fb477418352fb8c0216142c98218a5f30e8420552f784a20ccc1b752f58b52102a979c3330295476e8ed8218a5e31bd403752ef8d1e1a2419848278b66209c93552ed85661b3a975c5b325d30e5c1fa52e781be0dba972c6090cb54b8e25380e0a5c30f4c23f5237851a48dc12752df8c121aea956c6cd05660dd2955c02f02220c4c10c52a987aa184c953d1ed0b414a6e1d083eca52f0c8494ad2030ef149863058284a4bf1e4c1bf5259874e0e9433e524b88fa02ba91ec1950fd127ce3bb876a905709fc35d48298f6a1ce23a3c7470e2a0492413d26107e9208e03d89f2903b017c91e481b80be492a40ac08125511b6603086d8849b01fc126480d891e4a52405c291252d202614d92ac900b125492c4801891a4a9a3ffc07b25551ff614a925e8d6b1a2435a406f80b601ba2cdc6830b35052e03e814a843b017c10e409580f60252127c07f049d053603e814c829f01f40a743f580c20fd2048c07b0121113e040844e87e701841f943f980c20fe21fbc06107ed088602f8220844b017c112422380be088a092c05d02491136040844c88a30204228409380f6024a04bc07b012d0c2e343830a86131a1c184430d8d0e0c3226ec68509b9138634284e089bf1a1426f44db8d0a136a128c07f04a1114e040845289b31a1426c47f9902a20223bdc8150ef51fb640a87ec8eaf208c3ab472b90461caa3f9c80d0fe51cfe406873e8fd3206c94d46d790361b5a3d5c81b0ff11e5640d87aa83cb1e540f247938f2a1e4a3c2c7950f091dd63ca87748ebf1e543af47318f2a1cc238ec7950e391f9e3f487e68f971fa43e547b58fd21ed2397c7e90e5d1ece40287b28fdf20143f747898f1220023fbc7890fed1f7e3c487de8f831e243e0479d8f121e723eec7dd0ffd1fd63ee87f48fb71ff43ed47358ffa1cd236dc81d0db51e6640e87988e7b207439e46b790561ada39cc8290d6d1b8e41386b68ccf202c33341e58e72079200ac6e300291b6e36d80148daf1b5c00a523b80be48ea941c687250549e60d09278a5bb1a8435651eb810e47aa67cc57119f11ace34486b288cb022423240b3810602ca057c083015d168e34585a2862b1a3c18a51b180ce46c2115c06704550976043825ca373021c8dc44e78d1a139a202c069080901de0318076815b020c05640ab810602aa058c083016104a603281288b431a2c2d045a78d16169a2d2c68b0b4913ae34684ea89cb1a3427244e98d1a13a2189c68f06250c5e347831686231a3c18846b18d121ac28d4c08523510596042816482c702140b14169810a05a2203c069080d10260348408a5b71a848fa51d9875247628e7c04f239d4676033919ca5b3184c35d52d78b2200d2095c06502550ad631e82b48eb709b43b88751900a1d6a3a7c6bb0c260ca410c412780ca049a10fc05f0ea2087c3a74f6d9eda05c40b78f369edb3db40b98fdc825b01940cf812ca4a349443a7471380fa064c19a810d00be0a6c0f1831b0e26)) (q (ReplayFast.packedGroup 6 0xcfc7ad90290f0a098c132833b211e421418d822d211124be497906f12bd251e0448087128e4ca442949478d02207c8d586970bba174c83b492f90d63d543a788c7109e1a040448087125e4ca44c686b70eea51ec44c868f128e4b7c49a4947929a02240439329131a020c016801908ce023c7ae492f90d63d543a788c7109e0224041808529064d2c497808f1eb605244a38f630a5e51b44ad54838d02480c40884f923494d2e04480830c12120a845c60526953d761f783bb1f19231e7ae8f53129a13e4a1c88c69ebb3d4c04480870d1a4ca47ae93ed132d3d567aa90d9211551ee0ff927ea1b31a04a41508d8d024e32845d47f107d42060d881809eab230c84089450d021adc3c282f520de3d54845833a9eab41bc7aa908b8292257a7aac35d06a641bca34886b0aba034c06880cf0112020c043802b010a25fc2a986d30ce21a8c300822b0c123d540478932a10f180430186050c85420634084f1286e230a83bd0730112021c4d5858b0c06186431a89b706ba1b0a839c74f01a2033c171860507164d2c1bb506d8c4e19527e1d20103ee20427ddcfd51f8605c4797474f8e9e3eec43550278c1e521a7f7c3091f831dd440c92009f770b547dd4de991b241dc19a8de89f77020c04392609efb140c2724f678fde1dc27aec5dd12d1244e041808705ba244a7acc2ed02360c227abc2ed06111d3e3a788e29ea7020c04294848e9f51fc3a74f418fba1c3a441c6810d6d1d3e194825f28d2022400c808700563d041c48385109e1d3c4418f591ea64ca410c48838106052419a8f671e62098c800474f870a0e2400c825f0106021c0158f571106046c6e98f2b1fee023c13388b90e9e3f927abc083010e02147ab81491efa3d9c79582671eb93d9e445906f0236224a7aed47b1ff63f9418d822f1fdd3d5e7ab90272116423418d8267210e08bc8404f419e82213a7a8c5030aa53d06a348083010a23647b38f5d1f763d040978f509ecf0ca446c80d1019e020c19a81491ece0ddc1c1906d1f82224a836cf6321b13f060a4801904be0224041808700564ca408d8219130a07fc7e681711e4d3eee131826502ea41cc11c906c9ebb020c0428f2304c609947e082391f753d567a08f5506363d726f4c083010a37a483b4f7d8106021c7be81731fed3e1e13282611f0d52268ee927ea1b3034c0678089010e0214298852f0cee156430186cd071d3d66041808504ca09847ac4f759eea098c86c54878112020c2414f63811202142a2852e91b3021c46c8f6302e205cc7e84f6391b2020c0438f2b02de3d8aa42c1cd03014ebe34084f10e7220943e593aea90720848e15481898a136aa3fc083010a060a837c089010a41baa3dd47b28fa0e147d6488ba8fe047408d888aa8ff20f408f884aa8fb3e8c79081711f4951ee7d383351f4551e626284f3023e51de26d94758612420e3ba87cca0e3020c04281809ea7020c04380851ea642041319082a0df131c2984de99bd20c6c7d1902502ea3d026f4c083010a41bc7de81751ea90cfe0438085067e37a49874fbf8106021ca3a49138c220a1246cc083010e02147ab907102ea3efa45ac91311b20d5c45a491386aa0d74489537d80721ba6249937c8c9f1b8c374864ea6970224043934aa8eb0b541425463841a0a1a83bc083010a3f167e28f67a8c63f5c0b98f669f8b3f1483b51bda37a147aa39c23b072551c634786baa8df0bbc905546d8a6a0d7491452158d2e0bd41aa9214a8d70d5490354698052033c09454678dce1362a32c6290cad3f167e281751eb9518e0b781711e61239629b88e4a8c3014c05741f78d0e480a0fac1f503ee19f2a2fc07f051a1c3a95bc49307360fe495b8452a8bb16d41fb545b810212543f454598536066c93354578abe14faa2ac0fd04e602baa29c6990d855146081944f83420382a26c4770d75512e0819449834603828a5d14b084e456aa23c4a7081151161508271288707a412e544183420a941c3836ea87f013403b4cd38bc217746694ccd8bae176c2e98ccc905b20b4407543da8520384042834ea87711ac2348f32a8731a04a1bc821234950d615d91c4a74f4e9c8d254339e7604e479054318c061824232542f81f63ce295dc48d08360c9e95d83f6863f0c7c32f8326a51f0984947528784c60244943928ea85b1704115542b832204340a554158086505294ed29d097950a604382ab01c1509e2aa94258c1217f2a11c109021a3c8aa10c11502d5507e02a8034a83b0784132928ea8370b6c30b80a10509494614682bf24a24a3aa0cc28d03c209841275417893616b41fa541588d6099c04a9413a4a60b02a08c64b0589503e0d2940d821e04a29f5c49f27d5502e0d3834505560dbaa04c34523d5501e13e940581fa02baa01d1f10f1d50061ae91a5235a1b129ffc0a903094ff62b488358fce20d29fdc32d06254fe619791cca7ef083418853f58cee16829f9c4c70ef94fc61558374a7df131c27253ed8c0a1aea9f5c3a908094fa634293e78dce136a9f2c6e709c14f8e18586630b354f86306865a87e31a1c37143e787ce007c1f853df87460fa29eec2ed0eea0c1a9edc7b308e14f6626384e6a7af20a423953d58dca20449d953d385f20d3a9e8c4c709d14f3e03d807f27454f361718654a7970f6427553c9842a0c5a9e3c4f92401475e08185730346) (ReplayFast.packedGroup 6 0x15b6444856d026204d48c9911109da01a4031891d12c2141c2208943076a15a490984e08adb22248c980d512a6031c0ec856d295603c406c80d500d2019c0329041207240bc2ac848d0b661b644c888cb258d2646009800526f5232e14e829b20861b3481a488981aa254c06381d900ca018c44494ab1d09222606a8953018e0764034806700c6222447f8961295652bc7568eb7219a16cc18d896d29663aca444d19301aa254c06381d9222213b406c806900ce018c4448ebd1d5a3adc86685590b664884196887f116e232c28385cd1176047c4c8488992a622228c9c0d512a6031c0ec856d086652ac8c954b780d2019403184191d21464e034806308323ada886c60d0b413fd603280632219254e19792210d4243344a994b71fe94446888856d297252ec03480631e3e106c8c954bba19a47d2a5cd4b51239444688894b580d2018c222531585da4c52825d299058115b682590cd0ada47d2a59d2ad0b9944464b084fd1239433606c80d52965412e2b694b500c6258482590cd1e3e444447f94af81aa031c03181bd03b23af2888c06500c63a6445f8137295e0e1475e50cda96a0cbc4b088ff219a03540638065037a076482050cd8ada23fc4b080d5018e07640de81392199412e032806700c6444476c8139209552d62b694b500d2019c8aa90fb0d621a84a5bc5b312d952d606c80d50d6252ce34f8558a9633bd409b8e8ca21b42dc8868e7700ca018ca56c12f1d19443603290b700c63ac285bd0b7026a04ec7d550b79faa04c481947478e8e08927dbce95025e39fa7d9c135216d15b62b680d901aa031c2ac8fb31f6e52b419781d89f6f035406c855900ca018c7db8e99025e3a0a7dbc065221a04ec7db54af80ca018c74c831b1e0552b603280631d7a44348204fb381aa15b406c85591eaa3ecc4b654a79dee415c098900ea21b03540638131026a0cbc0ec8fe29feb019c03280631db2412c0988ff49f6701a4033918f0b6644324a9c06922a925261ac921b11fb0df4462c793106d22ce00b80250c26185c10c48a182b605fa2b6c56d114206f44b048a18d3e1abc47f4889918a06f4459456d8ada0354063869f0d5e07640318eb88adb13b4814832d0d3e1abca5389531142019c0318889129222ec47e856d05da1f8c3f5876d0f260c1c1c081fb056e090a450c0d5018e07640348067111a047c7ed8fcf0b6622842e689918d0a019c0328fe31f4a3f3c3668fd70636231c462495380ca242e09a813b1f6522864c8890b1142232c4a981bd05da047c2b683090fcb47c43f254a78d3e1abc28394a6a95725840de88fea95301a4033862f0b99529e48e80d5018e076403480650842419c09a90c2a94b0d941c754a3a1064a0aa50c06900ce527e2c185ca8bf317dc2fc85c4a93b0a3c40e549b8db24b1aa4cc6770cf607e2a4bc11502fd52561cb841107e5524e0ef9491853a4b1aa47c4bb25e34bc43dd548d809603e403b548b894e1012a44c58b0c05521606e80cd03b151ee31b94778b161712943c3a308c91c9e293816a80070cd413187270296000c00892868e4f1c9c39287530e0209340028090a8db146c0a75287851a4a1a9f1c191021a04929efc05d03321c3a99cc3b10cf94c5e2948554a59b0a541125257822604a2921c7890c3d3d067a0861ea45f1a5c5dd4a21828e0cea423c8470236047c510484793aa0474595483ba45e20ec08f8846a45f047408d8888a24f019492b511d8d3e47d27b3c62f0cc31a8c36744dd8772447426e86610cca166c7b38308a23b1f243e687ef0eea4f8a849c65d0cbe51da847c1a12851135633084d50b3542162c185a0a103168c2d0805527bd41de17e8314a0cb185c05482849f2f0f2c1ee80349f2b006c9664f7f86b20dfa7aec053016537a604480872671257e3439488929b0cfc041808705aa083414048c3841a0c5a43dc3d5090115f6921806e867f238c461857d067e21ac7a9884f0e9e21ec0a4894d125e1ac24a6c08501063d6c04785050a1224cc4a0c089010600b400c9317090121ee3a78f5d125e21ec358492f81a6034404480870ce21a8434f908690f7257ca3480d1019e02240428f630a5e0ddc2b88de8867f15f47a988c3067e1d3c43d8859269602240418087010a25040479329125e25344c4492f9346250406880cf010600b400c906f1ec625641f7837713720eec1ae8f968afb0cfc497874f0afa4d2c837898910f6020c0428f7f030621627bfc94101060214047894d82923d6a2bec33f125e230c17a89590d0a25347bf8089010e1824300857d0b16201c34e89ac9eff022404284c3098a14c44c44f4f84ce3dfa4a6c74f067e24bc4cc894d1366258e171895b8c0a196a4a6c94112b202240168019010e12dc99489a307de0eec8a4492f8e9e24bc4a6895b12c6251427986850106021484088c692b7034c0678083010e0214837818110d6154c7ca9093223a0cd41319141070e449a4a6c84f125e1d3c4a680d3019e02144af855312b524be3a7892f0e9e488434f897f92be258c29b897e9e9741947a784691e954196235846d20c940a634f92209ebb0344015822b1eab1a84910495b8292424a4a6c74f125f24bc9104947896e48ba497c0d3019e022404286730d3e156429948c7a44615a219fc8c310d63d54a34874f118e251c17a86810106021449781490d6e))) (q (q (ReplayFast.packedGroup 6 0x15946fb4e4d8cca0c226facdf50ac63932a00c4ef09e22c629edc0f1291d000e1488002a48b1a6ca004f87832649127bacf871ee94f3e07b9410a793017ca2c53c1891e515a95dc0f125754dae24d936aa6e306a49b851d5810647529c4c60b29994c6e02194daa55b1084a545213832a51b2092c1990249470e24d945c99a7174c66951b981d64c6a4c5c2a528a1093614b824c901b03d4406480b81e6202a402c0611009260e24594ec92af06a4909494f81fa5312084c0410211252e158942c92330d6490d4907835e4ab2436c32927911ffe07287fe90cf1a048e1486585f20d22430c60727811c9e0d4872690530aa48dc426da36a09b2238c60508e2181c4d0888f0c1621e40ff88289093014410c482980f601fca8388788ebb1b3c36a8673068a14b23aac5b5293517ce0ad852e8acf056c296867b069d148e25482ad01c11486252909488e712dc2b34471911e1a1c4148607111e241c2908865010201ec9c4847308e2148c25a87550be6073448c857a8be7223c43289070a42181c03d808108e64e242918471096a1d543058467123215ec0e780b10be6211c1dd811b10911d56040807b10ca11cc1da93890a461d5427545218c16218429a88650d0e01f4040807b2a0a4f3c3ae86e3103e1ecc3e7938908e6148429183b5077621b4433875527dd2186343860b0c0e46d443049079296223a1f8c3f10ea24f3a430c07b00fe2184437890692972194343808100f6252c30386e327b61a1c37185230ae61d5443284b5010201ec3d98473123324644a783bb12cd253e4a785dd12ad252e43293890f660fc2495c675069121be0ff826c8be7020403d807f1e5617cc79b475d8c16181c43847558a06141430389670bbe1774495452390ca020403d807f0c16181c437898b03fe09b43aa875d0f9e1ed423983b50776252c274807d0102130c2638523130554262818572926f07342bb4923a44247d42e385c5094a425411785a492331424282892307762462432c60710c909ae8da826a90cb2194304893690cb54243058864aa1301fc03d81ff2a0f09b4a82c75f0d0e1ada432c60910c9540e35086aeaa0319cc8fa54ff86ca1b42a7ec6790b9553ee2c286070b4550c6a1885fca9f303bca4d54f785f20d2aa4dc99129354b360f192cc983f17742eb8c1ea9eb177c2ec85e31b1552be2c185c4a3cf479c21094ae99ab17442ef85dd19a933366678ccd19951c9e08b8726a3ab018c07c91d4a9e7077c14d821ca6eb03e49ba54f1898e14b2a77c67d24b2163c01a54ed873211a422654eb869e0ddaa73c049084a16641e054e58c12164422d85faa9ab079c11554cd84ae0a0a8e4c29101ee19348e454c584e652ee02980aaa96f108c237804501d612341cb94950f42498c3cc87bb077e13cc25d549185da201a36cc5b52921016603280630db20164a5b8e94a06b1bfc39f820280b3108402c46d9a9aa04c436c94de9daf131426c46d9a9ce531436c805929aa04c42068ed7297640d4a6654bb881a539276bc6ab081a52ec76b89650bbe25cc81a86ba9daf019c03194a112da16cc76b5067a0ce205aa74c6c1235a4802a73c41900b15396a5d86baa9b3181c1f55223a44615ba909c52902c9419e3f3856e8f231f9c3c844af863622fa02cd4d5095e01624cac47d0d7512be098806900ca12ba41cc2bb070114fe21694d8895f10cc83344ad825e3a4202cc06300d2019474894d51de201640978eb6821305d4073809280b301a403194e71e260194748810900b23c44909806300d2019474883851dfa065c0338ed307123ba4147831b29d203dc256924d101201ec752817b1cc912b603180691b6212b425793ed13290166031806900ca3a4408494e71e2653a4206855d039a15c47888f1529ca20e44bb94df00b23ba42f085db0bc625944b689730472160c81a85a280b3018c03480651d22066424780671da6035c06a8059051e03dc926871106361f7c77e853f0d7a0dd2a74c06700d2018c76980651d22035406392d503a23c541c4838503323ba477e8f11051e03dc18d848f10724932a73c06300d201940998e90a9cb018c0348db1081a1414a6f94b90d75538e33984e6a9c30f7c9fa84e8a9bf01a403194df29bb537478254df80c652a2a6ec4251e2152a620c94a8a9b7099c04a54d9886645f2a6bc4211cdd5356a6b94d50842018c73f54d78832535603480632955534e0ef821ca9a3186c1ac9452a99f04d47ed46d980c6533c36c84211de51b66a67841b0db1533e03180691de210cc8a854cd92e6178c4bb54cb9c82109c71d54c5a9961084a6254cb80d2018c8f354c983c62072a63c295283949ae14a926aa98b01a4a5754c38e7a1d8aa60c6110d7552fe1b78efca97b18d436854bb804e005c346868b07d939a678b846d1cd13f067e09282a973009c00b83ed0c260fa2a59c8110eda3d5aa57c433086a4632a55ce7d0866407aa54c4131e114dee2c185a28b9b1db418645c98b9a19c42e4521381aa031c0ec507b801e0fe27b0cf6120f605cc7b54f6182ea05bc7b051938d261b02888c45d0bf5410e0ef949ca06b009c00b860f0c1a0faa817c6a329513af6349938c9d3720443b683069cab39547398e4f02e239c272acebd1caa05cc74d4ebd82ea05bc729495381aa031c465c1d91fe922263b792828db301a403184191de1) (ReplayFast.packedGroup 6 0x483cabc563d83fe58f2b48c68324055a3ea468242ad1b14dc62a4c9b971659f464d539fa406231c3c6939ead170be49fd5689a432500c1845687a3f612a4a2856858942154a971c06925c55a0e01984d0ad031a1cb3fd2030f1a447427681bd118e4e7e29a939f28a159f608f9616acf7056cb135679865a40a2b3bc65b04761102b3ad35b081559ce08f84e0ace313f464c566f89ee32aab36c673244146be8d792009247160c491566b822604aab32c2bb2cc959a635186d0accf0cac81456658c9e471430c835323f5598e224847e8c9f0aec3275661837a231ab2fc32f2761597629a835328a1596eb22965980a6060ab2bc50d2239595633a9220a7e30d3c9f8834aac0b00ccb0252fd83f64bf2b29c11f241559460668558ac9f089c2e5564d89f2569ab25c5350da559260de8380a76b1a5c9da56478a6a3d9a9dad3b51dad59160bf818301f602bab21c01d00660fa2b20c04f048558fe10b85a6ac7b1d6c18354db8d2e1a545d74d1f8c260294a6d4ca79a3e13ec653540185da1a5c1904b4fa8022c645a784ef16615006b1e940109f62c2ab1ecb1109ea2ca222ac45508fd58ee04280212c41581601784d12c09565eb0a8348a823565ca0884ff1a19565e68295971a8d574e34995d2ac73016448e5637896e12e458456358942128cac4563389fa2c32b18c4b9161958be5a08537166958b625b8b1aac570e3411c838eac53018c0348440ac4f583c1a59625834205fab11c0af030958861a5834d010e5852b0fc085010e0d32b0ec0c5019e0764838561b8a0232aab0cc687240d45e68bc91770aca42fa8bcc5610abe42ea85ed0bd22ea158c8bc561785da482ab0ac2ff060200d2b09c69716ed5586ab09606ac230d941c6560f82fe060c07d81d8ac1b0aec1be560b855a1b42b04c55309521b42b03c3650da5581634582ff0b1219f2b01c4fd2b31580637786c0abff141c9fc55fd8ce6138c8fa48fd91fa1b0aafdc60d28ad57e62e585c72bef129c201552f8c2654baafad53506b223f2af9c61307be4212af8c6971f854b6634592d8abdf160c2d25205a40a0e02a3ac03505fe53baa2cd45928e957b615d81ff262957ae30985a0abd314dc93855e790324692af2d579262a1dac15b91ab299a54d29cdc6872735578e30783df0b4157862828572abbf14dc69b55dd85d6482e343920aabb7046ca95c1b52a5535de5e48c6906b235daaecc1ff0c61575e29b8d46aa770294a9d55078d02541aaeac4ed2119574e34a8d56aba310bc214841d22f9573e33c8348ab9b162410585a2aa0f3f0c412865f2a0d572e8ec85c8ab9303cc82155c783763dfaae2c4c72b87015427455c186b24712adfc60d0ca54e4e3089392ab7b0dd41a455bb83fe56e61ac9314ab6f183c32947d38d3a1f4aadac685240556ce08f84daab630eeca3355af80aa0fb2ad6c6951f8556ae2629466ab5307fc8d055a7823e424aad2c0fb0155568e334866b0b891d7633a86790b8918c6176868725f9159e2b386310eb951d61b2955a89bb13dc26e44e1a8ea1382ad0c7f50f4d55a63429568ab3f0b8c32c559d89da44729dbc4f116990f8e2d385a307c64edaacdc2e3071556660de9222ab2f13d465554678d0a519aacac2e325c9564e0ff9555aaaa469274dc2ed1d364802ac8c2e50cb1563e0ff94c4ab1b0c3418486650b32137aac5c2b72389559690188312aca54d2960c2e52581562634f86ceab0f07fc53855858a1247d2ac1c0510165560615b8658aaff13c47e1557d8c3254d2abdc1ff2af30bb41835339875e4ce2abbc1ff295155d69bd85c9045a1962ab9c1470a594f769ee86b6aae3023c13653d7811e4f5aab7c0510159558e1769562aadb0d64903556b856e0a0aa95c3592a5555a639c91dd06121f2cab3c66509bd559630c8652aac707ec18355618cea33d2726ce4d09bd557e6c9835917ad424e3439092aabb1a1c0909093a1264e3292fd25f106d556e49586d29a332ea41ac8d18aab314dc1ac9228aaaf0d240d38164aaab0bb474d5553814e0a12aa8c2dd0cb5553e941830905da2daa2e6c5cd240155362ee85e1162d552e0db8a02aa9303741ba55478a26139aaa2c3e109d1550e3498fc296ab1a043418b54aa8306eca9fc355274d24a602c8928aa7b0d649d3553b87c2121aa9cc791070154de017816a86170bb41855291a5224802354c11f0d5154d634d83590d850b3616686569bef37dc98e55338d46173aa94c3b12a5154961759524aa63483c361552f87aa4212a96c66509b554ae3b78f56aa530e8c2d0545986ca5162a93c6472445523e1ea948eaa4b051c1a555238b065472373c6e709bd517616a945caa431a6430d86c0aa3f14348e6551d8d4217122e6c5cd10214e0e16c8658a3ef13149c191f709b1546e7ab94030701546607b92a2a297452c77a5517823a1aa2a8ac2db0511544e06d81d8905b20b4900551186ae30429d7c121275d543e02a8486aa1b1a1c09093e6a96752cc8d2550b8a2215caa83d1f10611541634086851661514e30d9452a9db067407054db87c6121aa66c6190ca9531634281212951221602c8884a9534774186548f8422169aa36c4ef09e2333aa2ec2110511245e02c8916a8b317dc36a54578d161aeaa28c69f0da550b60dd8c80a82313bc2788cb2a5170b6432d4df7a5161b0a6facdf50abe)) (q (ReplayFast.packedGroup 6 0x4f644a1811f1f6a3a0406a80c700ce076408f8385203212bc7f941db92a61a7c2b6895d0ce643340ed852d028e4ee44b088bf1196158423b88ff12fa237c41787810f1a5d4a0edc9530d3e035c06a847706ea15b44ae88cb12c2158427681db27b225f441d8fb31fad440633a867302b64e1c9dc48cb88ee57fc47f80d701aa01a403389770d3e1a841ba88bf12da25f41ac88cb22da16cc88048cb88ee035406386ab11955ea642693b911bd5e9e0fd82429f6723fc1ac88be9def415c7d98ef6abff1a9c4a9c4770662254a9c8c4ff12c111de4b0939108ed537e0908f56a72313fc9c854b985de0cea4d8c4ff2f0911deaff847712ed24fe49f89b088ef19cc01380170ada1a7c866895d297214ac981962908ee181c1f754b98cd201a4031891d0d7652e4a6f92ad0a7d25764b0897d0a6e2572affc05912ee57fc48e493f896e24fabd2c06700c60b8c12357a387b24432bd0c12124155e7e097837eaf3b0bd41aa8320a9e74e7412b95cea73b182c9ce46df83be1b7ca7953cf85264f3a24ac5350929444e3029112af3702a49b751d5835e475298dc0e926352d563438b54a9231a1ca48421f851e087a491c6a112454f9634293e485970b6c16580e0af3304749f3458d8b1a100abcbc69f0d9e0acca28579584224deabc9c6a30c821b42bc8c2290b8d5e3e2d095cd1f2d5e362a58576af171c84a155789839e5dfabc3c2ef2f0b046c7f7472d898a047426d872d24495e0e1c59781854e512abbfc36906ce0382bbec3670da20a9c940577b8a8a15daa8ac5372435403604e95149deb415477a813120191216041808909095de604280890a615dde0ac977588ba14c2bb9c6730cea0462168c2d10c5a1962927c723249e4f8ab1dc0cf01a20dd4b1d577181f202ba001c0e900054df6072937c9d1704ec0978e8aaedf140448f576d89da15eabb5c0cf0ab15da62df867caecf07340c257658a6a15d2ba5d6152e955d8e26384cb02d55d2eba58034aeab032ca895537833a05aaa98d755190952b601a81572c41461e1ab953124fd453e85b8eb1295a39da8a6c3d1099213a2889c6270bf943460428087069d3d3e8898f4f21a1446ea9b825ca22f446c89282631f25437689b914d0d7e453a86ac16b03013e2e04491869f0706bc1a54f799ef2445c7c5826521b93de67bc826104ce3e0a7bccf7904c64352536c35906ae29b2bb0c68124095c9e0ac9726aebf0a8415385fcaebb0a8412e575b80aa16828dcc04523715d6617c8312aeaf069c0b55187874600d281fc0df04b93a0674b8fe11d0204d47da4e979d763a5c09d903e9d7704bc0988eba892b12548c343af875e1192aebd5d71a791dbe3b78306adcb0324b7255058d0e54129e2c69b27895d56618835517c95d4e1ab837e88b3116423f5751a27e458435f9162ae9f5b6c69e49f3aaf227cc9e2574d82aa14b2ba5c1572c4d5ce65c38b8d09e22e5295dc03d25752dc65b89738ae930a3440a574786ae2fe2b0dc4ff2c355d16089867cae8710642198ef0ae831804316825cae7f19e418a573d85f60bf401a4ac78d02574c9c644ef95422b1c2778aaea35f1a4c8d754e98d2653a2b9dc2b104555cb6b96960eae732fcc1ae8b82ae6f12cc2b75733a0ee0c5417d8034ae3b5c7462e4d33a346139a653cd332e66329ab9ac0a90905361e1ab835916c934ce66e8d3309de361ab99c4f509e23322b98d13f224a0dec85a572f9dda400c09d90aeace313ccb384cff8d4a19f25b8c35906ae2dc266dccdb096633fab77c6932ddd5cb60d1817eae570bbc1768b68ae530d5ca295727899e14b2b92cb2309662c5ab91c68b2e414cf61b0933cae43182c35d571f813a0b6c142571d89f23132b8dc4a508895c6668684f719655c5e27c8aa496b3174c2ee8b58adfb1a0c41096fcae2b056c2985713819603241ba5711838a15dab87c0cb054a0abcb84570d8ae615ec2a493a4ae170e842035709848e50fc12057078baa3652b82c32927615c0eb648310ae030d641be53858d0620949c296ff8d26356ab7ed2010d2e17745dd43b987760ee2b7dc68323b95be604c807102095bde33a91f4adeb0d0c0bf55bb857656eab79cad703fe2d7ab78cadb190a50d46cd56ef8d362ef2b76c35924be54d2b75c6a12b095ba6b3e8b0cadcf14242bd56e5819a156ab71c3590ddf1bbca2956e186b250d2b6fc36d02a60d2a1dcc3b9192918ce1b586330da15b762628aa4adb71314686560b86d6582c1a456d7adae57c2b6cc683118d5b5e27684e6ac9f19dc26495f8a5c3183c970458f8b1e593ab6ac3cd09d15b4e332851eab531a0cad4482d8d2620b2b68c6831d795b3e29a88c6ac7b0bb4b1e56cd8d2e2ecab65c3c90a255b26104821300695b1e5f196c5abb22b62b61c3752d830acc15785c88ff30bb434d87f8ad7f1a5c5db54378d0250dc5db5289a51212eab5ec4f10d0646842cc95aaad77051c0bf56b98c5e194ab5bc6832719566625b9598ad6b06f490356b38d363522b58c70d0fb614ea26ec11f09b95abe34194349acb2f041ac8d64ad5b141c88e56ab814a0612b54c2ed023e0c22b53c53524e14ff69fe86c4ad4b06f4ab656a38cba147ab50c4b724455a7e279811f104a482c8fe952cad3b0d4ca1a569b823e52a2b24c2bb2c915a66901878d10715a5e1da859aad2b14dc69d56939232) (q (ReplayFast.packedGroup 6 0x93476288f30d4651dc3668e6491e73b1447997791d4b034c067855a91e703440678087010a19cc33d947711e61b34a7548f3810a3a940438ee31dfa0d444794ec5810a3a9404497d89ccb021475280871dc6008401680191dfa5884479c33511e5093635092210d42540c1968ee90b52021475280871dc60344067801900563b4c2e581e324d619e43a1926f1cca3b1410c825f069e0934a5f4e65810e3b8c0f180851d4a020c73280d1019e0994a63824d066652fa774c0871dc6020c119822f1dd20a04762826110d524ce06780c5005a00a400c897112f661144998f0f065e04a4748936f1d6e0764813984707d54dbe0978e7c9e1f25a42e889749267020c73280891e1e00640158f0508da24cc4b485991d8a0cb49b78218b08f00b400c9027088a5fa422057d98a5e5f644c45845925e48821f1c61307c5610e019803106053c7e2988f1f0a55610613982a5069e069c070583f806a0584b10583d810e022499440ad84ae4e2414380fd015960ee1068282b07309cc3a0583789464c02c1ac6890d1a1a3c5af811f1a5d60ce07f943eb063115c2fd582f8cde1ae4043808321a20a1419f5631ac622cf2c16cb25305704744e758298d72196ac13cb5916a2175c5a958258d1a1a3c45d811f10fd608e07880ef1c45608614792c6b03f11e41f7581d83d24af2c0dc46b27b56066027929ab02f1a2c346929a944f13e4345868d1a12174c68349db944e047c4ed58158d1a1a3ca3f888ab027349469785d11a5560462eb85dd1a41603e69185d31a51475e344868d0d1e475c59f811f1a19475e27c84ed0d161a3468389451286177468591d7301b13fc68251d78d72475ac05d7810ca5475e32d91d70af5602633680d32ef2154a061c0f70185601e305858b0bf960163029394b0070ca4acd578383460674ab0568786ca5a1ca2891fb2f065842c00c58b2fff18d42fe556b86aa467c1be824b2ad55ff621d8402aff318d42c597f8aff70adc12057f98d46171abfbc36507155fd631a85c4a60f007498357f3842218542d1492392465622bf8c3df09c95e062549780afdf18d4ac457ed88ba17cabf5c33104813e0e0d48f82a93319dc33985c70bde5262bf4c3ef0a060faabf3c05b00ba018474857e38ac60702bcac5dd1495464e29b9192aee3012cbb853b589e24ed219cc35d05ea0ce2889c6152f29255e3058257069a0d2433c811512ae180283ac58b22253d6ebf190751eb55f963139376afc705d47ad57e1a27216cc87757b18b665ec2b51cc7f17de0d745bf5511a3d65d6443082188eab126c3aa521f84ca11b4551518b81ca01ba885d19f06aa487a360c53723561f3cb5186c0a20f5dfc36948c5918a3dfa83cc50523e93f2e62d95111ab53da67b491070b5a442a7b4c5b30b5e462a7afcf5f02e605bc7b44f5f9ebe05d483c4fbd9f7a3cd27b2cf651e513f2679d8fcb02e23f827e3cfc702e23f627decfdb02e23f227b2cfbd02e23f3a7adcf6502de3d6a83ac17320e95f7e429887304ca236281ac04304ce40d498d54b1a962050409a9054afbb00b41f541f583ea0972bedc1a7068a4da2beccf150a363c3abebc4a1250d5f5628b8164a53307d48f542bfa5320afabe9c32b23995f462d9949aaf9f0e6c24983f4af9b4234be5c69717115f260b197c780365f12a6cc03100361824a6c4fa385ea0cea78fc1a902c53a2e0d6925a9ceb3c7c7458e749ce33e8c09a8e70ac97015401a83d12c9516762ce964a81870a4c061525183c2098492857c580620faa389cf311e423c8c79487131e555f0e019803106064962be0c12f1e5d48e603f828d04c248e2bdfc60b26055ef652281bd1409284e50985df14a545e607f819f03b142f68bc90bcaf77583c0cf817eaf7303fc0ec57b7a4b604ac064801b00ed5ed66bc8d2109e2362abd9c49f0752102aa49c5af29261d2c3fb85e4af634e041fa97af801e004c40e57ad837a06dc4ff5337882e4cda74dc6071d355eae02e805f06495ea62a2852caf4f13e4846504b81de412c037526580aa499410c5717891612f2b25c055043157fe19682152caa0c42aeac2f90cf953e62508464955313fc27c8aa8a92b5c5c55d53b98a76053439087d6a73f03fc0e9531d84964c729c8c4630a554e1e07b848f24710b7616e838ea57b01547c552a1a23a13b49cf49f38d3627ca8b6c28f29f1433607b92bca0d7016c950504181ee0b0425e90238f821da280cc46929cd3fce24694949f6b021c15480e09f67124c1cd83f29f53042c0c4814c9e3f04ec09a8fa89d3716142fe495d83f64f724a9c6290bf9036606c8977111a22fc4b0891d89fe57c246fc6972f4e3a6a06cc88d00b2247406c85071286047cb0b88be81b3447406c48cba1f20c6c89f46b186a6592a2b6c0ef00dd136e3cd83c088ef07ec12241db8b164e7206cc0d903b625f434995d483b725dc44680d903b6047c23b894283b725dc0ed922112c225f44468977065e22fc17688ff1f665a22257c1310276410223bc5072c7103660ed896101b211dc358897688ef019403184ff1de9036623b897d095e4ecc40887c50d26036406a8559018e0194031888d0ada25749ec89431d02047c0e98fc109b605b426197a88adb0194031906b1e3e04c481144afa72211de23b896112ee15b44ae93d909e6250a23bc06500c622344bb856d12ba) (ReplayFast.packedGroup 6 0x21aa010cec500f2212c06980cf018a022404180190056021412f87730b6e4b6c283909503b212040be888b0042443410c844d06be24e447d8845110e07fc466402181060214762801902fa097c06880cf00420314044802d010e0ba41a796210cf60dd436685331126241442889870576236a42dc26504c63f9a425c07901a600b44bd84032dd6102a421c60b1bd12106342943481cf3b144a6407980f2039c4bd483f865a3d523b9c089010e5222257c08f08e90fa68578135209d03b6098900280f301e44bd84af01da0fa406780290252031404281d100d61dcc098813b20491dce7388fb881db03b41f4d071095e0fa449791f487d300b400c80cf018a0764282850912820fa448f853f884214fa076c4af019e03140e880ec895f03440678087010a1abc04686750d3e53aa076c0d301a2033c06280ed1116449c83787730a0e22e40448131027612bc81d90390a3624d23b9c06b027e3a5a076c02901a2033c076911d12761dcc42d8843025220fc1ba835911b91dce0678083005202147e48139025251f2076c0890106021407688551eda24ec48180d1010600ac0da8f2501ca00e437485a90b6608ac7e740ed907a24ec4218915108213b40678029010e0214094883f12220bb4184876b0ee61ddc3e580ed06a60d641a8885b0cf65144bbc88b910a2520442540ed80d602244b8897f01da04d418f8fb11f5e535c14a8493293525fe04480831fb63c949be8fdc92e31a7419083230b66533a49dc0cf00520cbc09490b6922b0ccc06880cf005204a41b78914926b1084490491592220cd446e4911810e3f4409a8fa691bb3f5c09a8fac91b706d408d8fd2919b06d408d8fcc9173034c067906f0a0a154a458c1bb240901e6c1e807890eb1a1c8e248559ec23ef2402ce65100a395c1308e5c900b098c1328ec08fb308dc2e5408d8e9e3b4a03cc079011a25ea3ebc36505aa0cfa3c3c0d1019e0cfc1b746258cea53f2046c08d01cf0cb4c22408db08a51fc1978237011a00640628077081a191406781d101ce222c49786ac81cf213c041808511b23d947de85b324d617a43fb874a811b033c0628089010600640438085011a1a7c88e902900ee1abc11f823d065a5614283843d05025ee4240817d11161134073835f127a23ec49a88b9108a221c32681b72a351136041808502fa02247f5901b0b325f7c79b435f810650ec073424d84c23cb20a5cf270b323cca073c0890106120404380e6811b24bc91091f50d5e034c06880cf018a020c00c8087010a08fc11e832d046e0a0403b932725ae5614283843d2f7205f4445808d119a26bc48688a32a562152046c089010612040438f69011a50ec073cfed1ffa3ce490f901c811b24e42e8893c80f32014126807902960344015822b01a6033c04380851d923a74046864311aa19e4a758ecf12220d4419a88db11620d6447b408d81a200ac11580891daa124c0418e59010a3a740438ec900c2033c76d85ad0bfe180c30586090cf221d449d94eb01ce023c0468f871d9d01e6068802b0456022404386bd00f2052c7648ed51db6124c1cd85ad053218944ce87fb269a498c4d585df07e901e603c814b8b6625c203cc07912e1039e0428e9d019e00a408680e680f300a406780d1005608ac03c80e782523a1a03cc0d1005608ac35e844d1db21b340438ec9010a3a747678335052e064408680891daa124c0418e590d7a018406780c500f21f5c2068fb30f421e9493187210f0e499c0a5835f01ce05b41bc81d11d591f5e48f85d512d111360428e9d0322022476a839b092600b400c851b0a821f643eb92630f5a0fcc226840d0826119c1f58ed091ab034c0688089010e421a402c8051266033cb61950312f5201649985a9049a02240418079010e021446a94691cc2237481588051ca23a2474c8e93052e12641cd8e9500c203ac91a48dd9cc2034c0678ea520de23744bf8559010e022477280831cb600b400c96eb07da2454770497f9d4a41bc0448083005a006404283351ca63a9c76e96eb07da3a8c48ac481255a245246ecea501a6033c2ac906f011200b400c8087010a5bac1f685310cf64ab41a888dc900b3d5473085a90106021c04288051cda3aac773833512fe1e84390942b02e63a0a4bfc0891e320e6c24983f8900b065c35085a9011200b400c8087010a12644028ea71dca0cd414b8e9f07f20fdc1cb840d1e0e0fb4837907912fd3a7e04480871dca020c733849900c201e43d0926324de499ca0e80e91d8e08e477548058b52020c04288050f421c8474f8ea11ca60cd408692129d3f20143d287db0e2a12640cb8087010a3a7c086851b27c63afc1ae85409d4316a440292630932065c0308079010a0a5c761926701d63aa2730c5a90112021477f8ea11cc23b0c7814e6181123bfc0418e610d4200b400c8edd2dd641e41f692ad1df6120448ac46d12293b76069976a9d87146c95b48d59dba24cc4dc85a911aa0932488d61f20e5235646a874f12220d6419880891dfe0e6c24980871dbe020c730830507f21e843d3873d247e49ac767822f04663b0c7ba804303c2080276ec9331372235476e8ed312213b761ac8eec9da7587c9c5833e8e9f021c042834d0e9d3b16043808527a53afe04380851d3e3b9c40292b92425399672d8ebf04ce3b72499c6a311e7162cbfa424d9266))))) (q (q (q (ReplayFast.packedGroup 6 0x12fa68dc55f1e7a068c070828b055a0ac47958f2903c631e62d992c6984b106c20b840f1c9e3cec8e78f3297d70984160461d8b5a3ccc0a58413282e56842f242718d7a0334155827105d218ec322861d1e7d2dc603f94c896d73caca058f2296d316bc935874b0f124cb4549c4911e712a2632485af051e29fc00692c724861d2a53fc28f00be3d02482c5af0afa2412536c23d1e5d27763ee87be935f3ce42d4828f0afa36f4383848d0922123c79a8f3f1e7a26dc79281351e4206b44d7457d800200342be49b78b52068c25280690b823ca414780210c72038479c80ff1c9e10cc4df89b71e6d26fe040848b0e0d26ee24589b9a3b23cda4dbcdbd136717b435d49af8252495c0889360935b04a479049ab8d7a15624d3c9a7279e16b420c8293091a26ac1fa87a70fba4daa4d5c64b052603dc2d68419091a018400783f70f4e498c3fa87dd0f76499c2f48623097e0d6c29c9228934f16b420c848d0eca498c1fb49a39e5a0a4c07b841b0eaa3ca44ccc999133b08bc79749998b5a4aec7934997891a3ce24c9d40f1e4526363238f38931302740c24415882a3c2c20d9182882b103c20a8f1a930f13e427f8d1a930b184416c983a92ff3d6c7dd497bad4630ac1aa8bde92eb2f6463c8355184925c64b88b7d06ba2fb24b8c35906ae2daa4b4d6a306b20d5c5b64959952629b453f835515112546a6a8248929b42d47588139206525165b89530927b2dec1ae8bea927704e409f81411f4924e649c826504c23d1a49ccf4304c6411a49ac935137e047c4dd493582360474530492fa8764072493c927204211b479c492788de11a479b492181e24bc4484491b872e505a48ac48d0aca105c25f49138a924d62488c05507dd2436029868b0d1a2432487c7b90f5a113a486c3a3303d24262349716920b0a743834903920616bc2d98e44920738542d68e0e91f7014cc0b48f1883210cc6d848eb87460fb214cc2990c4123a60af94f691c70d3c0d3834891b70ebc23298430cf92346511811f13ad231608f811d13b922f60fd938891730d5c1ac8b68915304540b148a398262efc1aa8c5e913b06f4a9c856891271a6434d8b9091231814981488b8cb60404435c04f00ed215e212918c90a30484ab3920a906b08ac1214533906a474226fc681238911363c9928c86a312dc2b743378112021c04283510cf614c2010d83d066e11347628851004225a42ee947f10ae1a04073886b240606d43c6837f06aa2342226c337089a008445485dd11390cde19b983d0a66137a427c083010e518a299cec500421a040448087269a181483a85ff1126186434997052462008429985d311d20d5c484453391d60d5c48644dfb07a11340108087113a174c83a88a2889b213c08d8021089a137ca838337004213fcbb68021010e14cc4b485d320ea264a427c33720e2213a43dc5030af5137e18284df066e020c042817d11160084340889110f61ce490588250f960bb48f8958d1179224e01089af0ba6269a26fc021066e11341828083010a05f444586810c1a1ce490588250f96199417691f1061a07ec2d383b509be22f2448c021066e0c14041808502fa222ca83444d80421134a3f95070236213a422c11b2a0d11360108845089921ee27c8950908b00844ba85dd12d214ce27693cb2edd0cde44889750a66211401085dd0bc6175c4b48337124e24842c195eb076a0f7c45c891a8a67224444980210a6622a42ee983d113914ce06780c50a6621ea429c2bb2ec114cec1e85329097140c9e545339096073444880890106214c49e8857023614cc8048f2f08d6402a429c84b039a21140d880210bba214c4c2811b2736482c91282eb21a223a2425c1b100421a0446d884b0bba263446289389097224c44880cf018a076442588e30042265c27f95f111a1236e06780c503b2212c04188da91c7008404188a90bba227446dc61528b9212e4488021019e03140ec86810112021c46d90d12c3e0d9433c8353307a180c425861911bb1a4c91848db819e031419f81d8918b13fcb504891819e031444881d912260cfc04390d12c3e0d9433c907511a92246462889091b31a349f648c5b07a224c0628019010e00ac1bc8913039a0864171907306664344b0f867b070a092403b88c51116233628184e6918b402c7f48fff1ff203dc92848b989f256aa44cc65d2119224e0738891819e031443dd47f03a121ae01089090bba243a42cd22f2119214601088e90bba23c2425c021136e17744d34845819e0314a3f81d1010a02240e985310cf643447b1883d81a2033c1bb808c8a670e143a7444d89f2251203cc8c51231008606780c5109600844cc807913121134299947f03a514ce837895909e6020c042817d0a6606dc42c4533810602140be8fe1023a2162226d06f0a1d01e6010807928fe21621afcec5067d01e628b80211096266406980cf018a020c042816d036e074c03c89b90aae14dc7b8907f02e63f8a19bc089010621ea03cc021307a422c4d189b30ba226b431a8772804301e4069802d081601e4069802d0806540c41f92dd0042212c48180cf018a0764041808502fa222c1af88e305de226441e81bb11b20cdc7dc402180f21a84344884b005a00a476280210a2e1dcc2db92db0a0e134433e82eb06bf224406780c503b2020c042817d1116482a010c0211086) (ReplayFast.packedGroup 6 0x69609b8f3a80173ce43da8b691e5201f405c8f23034a069c790800b1e61243e0088f25121e01f479181a51d59243e79c87b510122da479481871c8a1c1a008cf390f6a20245b48f29030e00440ce81a11c9e3c8c798807d05361c1a3dac0f101ea1ed2404c5a90fb63cd479c88091c9e09347928dbb087210ec7998f3b0aca1f6c79a97b31e723cdc4938399121e12ea6ddc7db1e6a037420448098b521f6c79a818701ba3a7c6dd840527d60e8479b8f330102202274fcb691e52391614d8ea51e6136ee2d48e9f0fb63cd40c384371e6600fc83580811b75202601f906a8fb72da479488091e4206ac798829b1e72067c79280f51c8a393c20d848d293616d479f8f3910123c840cf8f2501ea12340d28f2300fa061c5b48f2900be06ac798829b0fd21edc0d68f3d0ac63914727841b0976119c74986450e1a1f6c06e80db0b52190c35e853d0a2e146c79b906b250e00fc7994e4590123c8472297b69d43103c99a4e459e7212344048f21034a3c8c03e818716d23ca402f819f1e4a03d40d58f3105361c343ed926724c606b479e80dd01b6103474986451c8a3cec9e083f723861af42d486431e7d0c6618c8ea11e7d3916206843d25d63cca404cf3910123c9407a848d16d23ca402f81871d7e3cc40d38f2300fa3b04722926724c610641fb4e4596d23ca41478f2d10123c9409a8e449d832da42d98f289d7f3ce44048f25091a03d45b48f29053616cc00548099e7212345b48f29002206740d08e4f1e463cc407888089c8b39147274eb1806204aa752c1a103563a92756c1351e41241614e89049d57162c2fb85c69d4f06b40d18ea59e423a0e09a8f249b775ecc79b4b69830e2da4792824d033a068c0d08e4f1e463cf4798807d1e5e08cc1178f2d1e4e03bc148803d1e720e7e219839e96d33a0c0c381351e423cbc0d581a5035a08cc7988f231e7a3cb403e8b691e72016c219848f23912da609a8f21035a3cf42b18f38901703cc07787b59e4a093472745b185262da22d5d0951e690e7e247906a86333cec74f8e4f030e36ec1268f25026e3c8479781a5046e08fc11e8f231e523cb4793807d00be0a6c0ef837b01e639b440e924124721c2439d87610b6216ac18c8f2b0f5a202c32685d124161ce42fb8807040a1ed479b839f009211d42274ea1833e3c9479781411c9e0694791807d035a3cf40c3849d046e08fc11e8f291e5a3c9c2d795c89d3f3ceca198141033e3c92741c14b1c9d346e7968beb84663cba5b4c649058929b679d90951e65209e034802101c250a415782a51e563ca45b48f2c8a730a7424484a5093e188c79e8f391e6e10cc07889bf0a7212fa3d3c0f120d51d1e2e08717894e102a389c103259518762458399089d0fd611a89a71e590936008814b846e3cba008c0ff1e5218743898f3b239e004479a843b0e2e4784a1f8f2b003e00dc793814b03c60932008c7131e76209c79e91cf1e661874794802101fe16cc209839709320fd43d39263247e1eec9358f2b055a004479092cb09463ce479b8e451e5a03dc110c64d1211004679485b30e263cec8e78f3308260e5c4138f3d09320fd43d3923f24d63cac3d287150c3a004418d8f2f1e6208f411f81a11e4e1d1c79640118442004409247139e723a0c30e8f29004203fc0318d1b1e6a129c38b8f2b14da038496581a1033a1c4a536c61d1e520a9c79680f70c9a29b40f182951e663c9c0a5804904c22faca618202849b522c2d4926b0e861cf47978203047e093230ec61d1d07473c79d804f01fe01dc21c8f391a363cd230ecf291e7e3ccc74f861d1e7610a45368e828c3b3cfc74f8f331e52187474184251e71187607f943f08763ce430e8f349d3f19247284e839e4e052ca494e5d881a10b420283a11e651c5e25380ff00c6021c84782ad1e620384965829b034606747908f3d0636508c0928717247e534c7414747855a021c07f80631e723974070422585523cac03f82a31e5a0ac479f805d051603dc248864b1e81002e0cb805d0636002c933924d24ee0044112400b801600343a34e9d8c96546274cc12902225d1274bc13513593a563cf91b1233a3cd42d4842107ed3a4e247929e9d1306bc36685f726213a1e797822f1e4d3a0e5368f269ce3018c08080e09cdb063414887e8936f01fc14b9266816f02dc05f848d0916123c2488f351e6e3cf479f80892f665e044db8f2c9ccb02dc05f942f02061234245848f09223cb479a8f371e7a3cfc4db97b29cc34964a0f482780c603fc8e781a30ae23cccbdc8e611e6a3ce41cb848d081e008430e84a901c20a2c15682b11e56209c7944e6188764caca8185129cbb077c147848d01ee12a42518f3d1e6e020472e8f25031e16cca4e4e5d810212340308c251cba498c9338199032a3c849b98f229cbb0e6c72dc5b307e9264e0cc819513263c8272cc0ff285e393c6128e57807a394e078806e8c3b346c79d91cf1e660e5c79f89a70c8e3cb411d861c9a37008407f8c2500c612340308e53001e0e6c79b8e571a36128c72c85b31e520ac407081870346068479e8f310abe47247284e59984a12341fb4e539ca6395e79f89a71ca1394e612848d07e6346e01080ff184a018c24687a724c648fc3dd8e531c8a3cb468d8e0e9ca7498c3dd8c25091a12a479e855f1c1e39467968e45847e3cba707c0f70c9a)) (q (ReplayFast.packedGroup 6 0x3cfc796833504e2088c794831b1e62114c79e880b0322114403e805d09261c443ef87090e42041c38386bd0a82146c2fb8f368e0f002c1bb85f70666396a229c029004600c400d86cd06ee5854229834e8927346c79082231e5209c418d8f311e5a0cd436c8f3f028e069479a80310036008c014800b0932124c79e8f370d9a17dc36ec3772c2a53aa138c1a51e6a265c796880b04e10cd640586d91e7e088c7948d1b1e4206440d28f3508a2041c00580df05660ab47988f2b06360cd43918271029e126428b8f3d0c7a156a36cce89034a3cd424d82231e5216d468d8f21032201f402e84510e1e1c4491f87a90db2004c1fc4223805e088c36e880b1e5a0a8e151822a8dbb088c3838d1b1e42064403e81a51e6a114440e8f3f1e5e08dc72785ad0db92076111802f2e751c1e0d28f35005e126cb9d8f3e8b6f1b34b7242719a363c8403e8191020e11449264223834a3cd44cb8e890b52346c790819100fa069479a84511e5e08dc36e8e4e834b346c790805d034a36f448282231e5209c4791819108a201f4744870f0fba170479f85a9131a187a138c115022e1d1a111c2231a363c8409180311a363c84111831b1e62114448285a9034a16dc7278e6500163cbc75f8f2d07063ce43da837500ba2dc4795940b1e4601f440e87070e1e077c20687dd1e4e09c42014ebf8b6e393c0d289050b521144018880b1d7e129c201840d0afa1c1a75fc80b034a2a2479f4e65854a0aac7968f2b10162dc22dbc14b120a069468d8f21049a3c940c58f390f6a16a46de8f2f047e08f47968f2720862a2403e8f3f1e4616f42db91f88297052c79447db9e72123c79e41a59cca393c1268f25120a16a468d8f21034a04dcbe08f3b047e08dc11e8a931e5a3ca47938f390fb63cfa732c4890446346c7908023005200bc005813515263c9479f894b1e520c6c79882b31cca0382482c031120a102a4d5c451233a3cac03f906a920b346c7908031005e037c24484a5094e08ac79e8f391e7e3ca40cc87b5080e3c8420681a5120a393a111cd1b1e42114408382230912129424f8f3d1e6e3ce40cc80810f6a4932111c0310446100a008c24d0021209e2b680050439088e2068d1b1e4200c40058dbd1d9e3cc476480b5017e06640c581911e7a3c947918115022e3b04794840b04464d84a178789904e3cfa111cebf1e5a1144018800b1b7a102c2d4936104463cfc3a5864b0f821e2425f86230aba26aa760c2af1d813b267678f31081a346c79084510062008c01481a50816393c2d49433026a42547928f331e72262c01f87b5016e3b22767c40d1a363c8422880310046065c20585a9034a393ca198135212a3c947998f39016e00fc3da8ebf1d933b1c7968f290c9a17048358659119d3b1e2be881a834b093421d81a51e493afe68d8f2100ba11440188ec705460a941508f291e623cac0cb807f1d7e3a249334ec79a363c84011802900163a7a760c0290046002c0708d1b1e4200c46de81990316064479e8f251e464db408a8ec09d872fac7944ec18e8e102a75fd27725ea4b32391c72324ee078c753c31b04393a9679b85a92f653a4e61287551c9d3a263da8f389a37002c92d47478b76170c33e4451805e36f414584511a363cfc11587471e42044408985b88e8f00a414580230016346c79f802f08a208ac31b80e10b521d1c79a80c11d12393c210813507ee3cbc79287a9045e1be472c8f269d13093411b97c11e491d1e22887471a363cfa3a3c0310e8d346e22882931a35396e9098f368e9308ac2dcc5b92ed1114679482951e560a6c7988e93068a396c14e8f3f0016114479e84538d9a3a24267855a88a33ca414a8f2b053a3cfc2fb8f3705363cc474983451e460ccc1478f2d001600a41458e5b1ce2393c011898b1e4a3ce406081070a36484c394874908a611441cd943b1e6a42540a08f3a9d273ca41478f2d001600a41458e5b05363cc401180e1052a3cac01791eb05b60dba72dcf2905363cc4145800b1d260ddc14e8f3f09463cdc2538f35073612a479e8f39052a3cac14d8f310182041c19983451e46484c39192630832396a749c29d0c763cfa536c18f1d2514e62d7829d258e1d2c3e087890a7126e6017800b135a16a44dc82271e5126e64dc802b004a002c536807f01023cac79b82a1093e3a7e73880e11b77393c5b4c1031d0529b614e84910f6a077440e49b9805600940cc818b032e3cf47928f31094a262a487c5a90b82200479a4809851e093479280f3094e062c02f843b0fb616a420293eb26560e541d08f371e7a3ccca2d943b0f2e539a3edc28f01e6077c9638743247e1e643ed8f3d091e4f7c04089b88fb7129c8ec852108063cdc799839520310c6679581ad80fe09848dd400b835a393c005840d0fb62da479a41ad80163ce43ed8f3501ba10c42138a6c80173ce4005848f1e7a06b47538e4e835b3ce4005848b1e6e1f6c79a81ad1e7610ec8ec41ad9e72002c2478f3d035a3c840d18011826e3c92005cf390f6a20240088f25121e393c18c8f310356002c7904b6981ba032474f400b80163ce43da87db1e6a2da47948187019204dcbe08f3b087650fc11f8f2720863cb218ccf390f6a20244878e4f0fb63cd406e80c91b763c8418c843b1d3f100c722c01f00ed0c6618c8f3a9b772da47948f390f6a002c0c3829b24d1) (q (ReplayFast.packedGroup 6 0xa64a1783f680030adc00881fb048600fc0f18f25285e0044727807f1e56003c00082b71a363c84071919d0b5204e4326843300de1bc437b879f0f561d9c3fa890f058a17a479f86590c4654f446741e38022393c68d8eac834b0044727803f01c64c62061c03f01c60cd205fc4f1189900fe1458f35007e02fc25289931e7902fe1458f35007e346c79081971e62002c0c88f23010a01a40cc8f3d26761e2201fcf39017e0a2c79a832703de3ca414780111c9e202c0618f33007e109c835857d01023a92061c0c31e56021c05f828b1e6a01a419381ef1e520a3c0088e4f1016016c00583a1034a499c0408f37093e03841568f3f03c616a42be840d23b1078e0f78f290b5e25ba0d2c28b1e6a069420181a51e7202fc1458f35064e07bc794880b094e127c79f8f370c96020420385a914fd030e79c80bf05163cd419381ef1e520a3c0088e4f1016016c005807f03c62dc4a2f92670b521d4c3ee86f505323ccc1d081a52916101479f80df0c96030c128862106f20d5c97b8f30834b00447278f390dea0a64799828b1e6a10dc0d24299807e109c72940bf8022393c68d94330fb60a2c79a85211e663ce40088e4f017e0a2c79a832703de3ca424584271e6e0a64bd941238046002c09189ac85173ce419381ef1e520a3c0088e4f1016106c24697d08447016c38541ef864e0adc0088e4f03de0ac479f8f39044608964d18f34844708940f783271e720aa4795880b0022393c219839b04523c9c9f58222844b07bc1588f3f064e3ce4325849105523cac03f82af1e620a2c0688067101600447278023001610341cd8f2703ce269c79a839f1e7a0d6c2d481291e42065c112439f8022393c02d802303360e7c3f480370f6e11421cdc03d00de1bc43a694188447079c19380111c9e07bc15482b10516037c068806700463cdc11193791e66015401a83a70c0507be79c8067064e0adc005802101c207bc0088e4f064e202c011800b0a723cd42e084a5093e3cfc79e8f37044e04a424b839a8a730c9c4d386371e7d125e0cc8f20892700fc2138920864f0c9c79644538836394a1fbce971e490c9e76183270042002c2d785b31e7e3cd415392e2864f0044727832700ce01a47448f291e6a108479782391e4e077c01e806f0de21e7c92392c701820fda193c4531e7e00840088e4f0016124c1938f290b920a7424b92b301c23cac74482a500fe49ac79892770a72346c790819706362a4c76345398022393c21684351e663cec2908a9327923cf2193c49308a63cfc010800b256a14e479a822d1e4e3a2419345398912008c252840107fe3ce479e8539006e26e48ef45398022393c79c84330c8e1ed472986f70df21fd43e085e9097e1a9c2ae855f0a263cea249c4931d850c9e0088e4f084200f424483268927114c79f80111c9e002c14e849725663cac744926b248e1bc429c8f350936124a29cc0111c9e39740088e4f00de00fc68d8f3328660e8421b8404892f0a740088e4f09123a242498f35094a127c79c8f3d1e6e191c21989bf0a7206540cd81e31e463cc47958345288a077c79344938842526a229c0210022393c00582a71e7203843da8489094e128c2548f351e6e3cf4952808124c61ba401e8f27045a3ca431d80111c9e008c00593c91e623a5c1ba83871e49114601a814b87420ea47998f37084a2422008ce511e72052c011800b002226b2126c28f091a10642d98e0f0f76498c93b933080230a3c405824d1e4a062c0088f35091a1064bd84011849a3c940c5880b00223cec21d89bb1e5e2a2411e8f3f10123c9a1fcc3ab09d10fd6246840f25d107be796864d101608ac0f381ef1e4e48dc795439b8866016c040829309123a74835943b006e0e848ef435b97d61294796840b07423ccc01f83a91e6e0e6c79d843106b50e6e29084331e665ecc01f8f3717d63cb41adc64d12410696011800b03490a6640589ae84e3182c14442238016019c7da8f2b0dee1d9c37887ab00b6008407092b505620abc7968f3f1e62202c324849726fe16c41ad8298834b04a4a194023834a3cd44cb8f391d12088c79481a51e6a346c790845100463c940c583348047069479a82231e523094014802304e23cfc1cd8f3d2f023cb41268e4f0b6645b2138cf39034a3cd41118f290b6a3a2468d8f2108a209c40c58f25049a3a4a111cd1b1e42088c79281352f8208dc7274223849a393c1fa8d1b01be032c1cd8f3d04463c8c005943325aa15c40ac855287eb088c7918117022a00bc6de83f91e720fd472781a513323cd21fcc7491e7d0fd60d283f51e690e6e1cd8f291a363c840cc81a51e6a11445f58f2d1e5e202c11b822f07f2393c793803d00de1be44d5906b0f5216a483d43f9846e1084727439b9d12346c7908199034a3cd422883358b6609c69c097af07f1088e11186d91e7e346c79080230052002c1538e891d3e1b6479f8d1b1e42064403e81a51e6a0174228848909461c4479b8f390f5209c2111c6d91e7e346c790819100fa069479a805d08a23cb440584930e221ea411184a31e6e3ce4138c39b08320fca111cf2d1016346c790819108a201f402e84930e221f7c1118f2904e20c6c79883350db23cfc0a380310036008c014800b08a63cf438386dd1a363c8436c8f3f032236f435e85410a3626cc79b47079a363c8400581470db2) (ReplayFast.packedGroup 6 0x3b76338867910112daeba9921716d53b6eb31851c9db31dec1904ed585c23b4e0e483929da3185c1a395532c293b3e34a908c9d9315349ac4ec78d424dec117949e9d87111c97c84449d8306ec03c4ebf89fe4232756c1bd09e615a2753c50509cd3a9630d96ec9d3f1a14bcc4e9d8a0a4fe274bd6910f191ff63c2979d0ffa467a74ad2172ea50c9e193918c87d30fa47764e939d1a03842a791069d1b15349a74e89811e46d41374e878c6a4ddc301860b10513a0e0ad96449ccb1a0c3428c9e9cbb13e46874e5b8c0217ec15686429cb31404728c4f91931393ec05865a932f59c4b378d049273265c49c8f449b7b040c0ec4dbbb0864d6a68dc21b2ff507e612d81f899f3427c82481351d993356157822a99a70d54b5a4ccd8236585a4d5c9ab0da51f1e3e3832098870d944d596068b4f181c2d34c258d0e480c91495430f1a15841bf4beb891a12f25b8c1ad0cee5dd25b5c4ff27652da6343969a965f1a1cb4f4a9389f64eca544c2d3071d29fe8ca93248b7f16fc2dc89fd83e20c0a4dfc2e1072526ee0c086cd035e0acc25489b98ab6056c1bb49b38236047c4fe49afaa0625342e449ad8d46152431f86ce93570e341c597810da1269e8e087d190621e043e896d30675268e0b18169035214aa4cecf0908d63c1a4cccf4b20c5265e0458939208a099c82649938116098c7a7498da6b6100a4a6c2af26892486065934687c700bc019964307c60fb2468c8d1023a046c596490f81f602c2483c6a30da5241697686d2919f2ff40de8be6904f0d541ae8c42903b01440c141d7818a033c0eb481b8c224d7a40ad6550625202e17e812a90134d6c20347db8d1e4884187867c8f6b361c5bb46c18a6e1b043f085688f5358c459b474b8c0a182c1744023804653d43a585e10bb636223a5d4f50e96363a3c4c60922211d3633491b28e971654a7a97068e9300cc12e82ad29c91c8e3058257050d1c3e31486d08b0f5e3cae685871f2e58fa385d579241e54d2383c62703b51b7630895508c5b18b499946d9ae7e1692310c1b5240d16d632e93e68b5716ac08e811f13b116ae512811b165d1146228857d89f260322a0c4f91a1114e604484a12891125e52c811b16bd11466a384f31a19101682983f7a01604c477943a78a6e35121cfc19d273d0d6e0d49684866b3bd419a8fab027e3a3219ac139026639da193c415084e3c4a14ac29516e10c66a58894c85530bb4bc2428b87a613aa128c60b0bf5089617692fd29f508769d98359103246bc3c986192b020df20f7d25b2ee5078e30582570c0106b622e9352834b031c91392bd0905052e0ce97592235030e30b9734816f123c0cd87e880db0acca27403f81ea4d5a011cccd19a6335466c401180a63e2a007c64309461802005c60926ed000668d8f210022393c7418001007e040c796828d1e560a4c79f828f1e5203040088e4f00163a54378400b807e040c796800b1e6a00041478f291cb23a1a005c001051a3cac1498f3f051e46c47944001807e031c000800b016e50ba005c0110016041401f400b9a363c8401f80111b7500060078f290002346c790803f01c6032c0088e4f00b6002c09a8f2f1e4a08bc1c2942f02063c9cb89836f1e5a008c03681230662030cac48f351cb219343788e950631048e17c8314818701b4000800f1e52008c01f8d1b1e42004472781351e4a040c7968f2f070a5c4c1178f27285e038c02d83312b1246c4326831880db00040078f29004600fc68d8f210022393c09a8f2502063cb479780cb00160e141b7822f1e4e50bca1980e300b615c448381d51e7e192c0d68f2b0682268cb3d8cf91e69008e0088e4f1a363c84797803f0196002c09a8f25070a0dbc081942f032206647918f3d0686241c01182251e7d008e01f942f1a363c840cc8f3d03223c8c0088e4f1b7a0d6c9b68746801f346c79080231e4e077c03686f1248e08747978001007e038c0088e4f00b604d40918f250fd20e14007406d80463c9c0088e4f007a346c790803f019a50cc09a8f25285e0a6422985ab1e65008e68d8f21007e031c0088e4f004604d4792942f00da1bc414c8f3301861d2c91f87a9029601fc0408f2b303a3cda0a5c0111c9e00fc68d8f21026a3c94a1782991e6650cc07193df1e7a148479a841b260a114a061c03f1a363c840088e4f026a3c94a17806d0de20a647998055034a1edc0818f2d2866038c963821d0b52048c0618f35151219340a5843729163cfa0d2c0111c9e0a64799803f018e031401181dd000a00d422983a11e6901b600080111c9e346c7908f2f026a3c941c2803f01c6016c6de9247001e1fa40918191043a48ec79181dd1e56502413b86ba801f01fc03e8b6a8003346c790803f0022393c0008b691e59000601f80e30022393c02d8d1b1e423cc40cb800124ce49dc3f486f1019a003c79981a51e520c6c40d88271e7216a4036845325f23cd20d2cd1b1e423cc40cb80111c9e016c01f80e300021fa4378800f1e66069401b803d1e4e079c01f80cb018e03140088e4f004608ac2d480351f160e8479b88151e69069668d8f211e62065c0088e4f00b600fc07180010fd21bc4011800b1d2e3c940d2942e80033cc468d8f21007e031c011807f010200347958f3700023c9c0f492bd1e66003c37892471d4e2674794400f807e004472780230016)))) (q (q (ReplayFast.packedGroup 6 0x22ac46982ed00d2018c22288af2ca625528d0c05900ce018c1948246a06740cc1894fc1823e3f028cbd033062945c609a812f1b3d4416047826e933724ec599899aa0ab0be47fe50338cf6139a817d0790a0a538a767c68b0c0e1aea74ac1fb29f5249608689249253145c23249258a2e053206ac20d0245016606a805912d9035647a89252c7223d481780d4924b13b47674917862a23fe33d84e8916f1a1c4124885815e05f230ac61526bd016647a80d511fe3a54494832d110a249448b80592cfa22da817c977065a24b274ac0d51d2a036419688ff12ed3a5647f88f50a1225da4bec20d062923fe47a84ed11fe40bc74a48ff89da23fc4be86a3294240cc4b2497d80ce01a42e48619117e3fb44be50338bba25ca74ace9512f93fd610a94fa9d2b019c03485c90c3223fc7f688be93370194031893b1d0a04cc7394943a20a16cc8b848f5a96a58e246bd57911971dd4441487f8afe52421bac5d7133503561ba80d5119625dc0328063066a13b446b95a710fd235e0328063066a13b48d288110eda5aa444648cba066250a457c50301b1035e465905481ab3fd406a80c703b206c41ba88ff00ca018c19a9759062613b42b88675120a25dc06b88af1d2a235a06bc8ff06ea035406b836f12ee018c47a80ed06b2228a47ac065242a413c1ac88f4a06758e406a80c700ca018c81981d90a060cd2819d63906ea23fc03280630632140c4bb806512c206f48198063063213b40338cf9117e0c6c9d3518d89d2462e33d8312925b142406c49258a0a03621bac8ff01ae0354063806700ca018c8148375124a1ad44b088bf03b206f467c83e9063640ca492c0d701aa40a41ba88ff205201a40338059116e24b41ac92210d425f84492517d87b23ba21a7c25b069d45b626391a8a28719f41a381f498870d94b0f8c42a26b1a5c45f5133848e172c893c2e30045360e66385df1b054486bbf89aaa23717ec30082ad03e94446745925d28a144363bd979ca1a3184ca7050cda3b22182865c3d52bd542de08b9644a15f19cc28393a08b1316240f385a2a15b191c3269134a10f0214a7641198cda19bc08c5083ac5e2cda27ac4f51f2203dc7c244f581d203ac89144ef89ea13ba7b9c2611ee541fe1d08439019a100a42bc41310ad277607b89dca0f7149425083aea0e70d240b549dd81ea42a2311d04713ba1244149864b0c4541c634186851a4941ae8d184e8a0d30ff43ae4f4d8cfa133e26784cd00693d2e5f08c8106aa30b24cccf4b13323d342379068a0c7185c243504d8da2156a823c4910c9612fa822c103070e0ba281dc57b034615ca7a2cf451cb540e60f184a3273940ae15b88bca04b469c6ac50219b0a366c5b093af1a61285661f8a150376331212ac60b0b2609542fe5019a33a17f2076c0ed1dd927e612b926093e30584454c4cf0231088607b84250441148e04385228eab01f491e4343834e0d0c45440e581ca1d524efc9df13e227e2804c53719693ff61b283489fdb46948d6953489eb13d42788a9c9fd707fc4af4fe98c0a19527f3d75906e13f8e2c884630c0517c633b85f10a613f865d384f91779216e42d80009fbb465c32491329b3336646cd85d11b253f6e1b8961527e13f5e5698ad71fa3174456644598da25e0436943c7878e11627e7c07f051a499a7e6c38b2f120e4a7e4c65b090603f47d84fbd84ae3a6a7ddc67b0992132cb6483149f73497ca294d47ac3632cc27e8d469f6b19d433c85c69f63120ca5d847e9f5f033406e81d09f5b140c27546c58d3214dc3624fa986aa1f1e3e3837e9f4f1db43584fa5a3ea13b474f4f75a10652027b8c1bb1edb05243bfc3550efe3cda7b4d31b24a64922602d74718093d9631a93769ec30064bee473ba4061ac63f1878d037a1ac490c46d78dae1cec10146b18d6215a24d3c537134d3d6e2518464905f05244174e6f83422412599c1371cdd28a61ab9206918b2314514811b16653d1e12590749e8b18e49bb4f4385da5e824d3c149134d277e4f889de9e7b081c107803493e327c479e8a0a9e7f07c418187469e7b0d744f04f3b83625d9279cc37f0f1a1e3c3b6881327553a7ea5194809663131474f49db93b6047408d8b30905f4c3c4174f3786aa3e8a4f8c35706aa27c279ac11b1d3e19949054f3385de594a798cf31215619248654f318c9a191c8564f2fa27a448432591429e5b2d2c4ea81bb16013a5674a93b2852f0a6c14b90ea9e57360ca168a589e535cac18449fb93f606f45074f27a33a08ac1588e9a92eb05bcba9497192e225d2792c35729713c8e088927a9e4318d4a184f198d2e1a4c5df4f1381ba037c069961506dd3a1e2c58e8696d706f45b5491581ea24523ebc7d70119064e24890cc8007064c0014e578866395a76ec66b1db93c4630b948e9d431234750459d83da1672787c0cf30113bfe01c918a9dd705bc7d449538c0a254a72cc02d1cb13ba630392a69dcf1814bf24ee58c0a5d02771c68723413b8607494148ff31a1c3fc4edf80364aaa75dc1331d75396600c963a92a33964b8c491b89e659ba306c60d2ae90fe61d083f888f34764241443192a2091a215c6810d0e2d221adc52906b5107e02983a308f20faa20ac0e928260242208c41312350c9e1938415083e105c2088f08864f0c9c218842b08463c42218d17d08623c12193c32722fd) (ReplayFast.packedGroup 6 0x1bac48d4bff857622c248dc91b2cae2be248dccb115f2058448d8e650d3e151436983530d1246cc5ff8c369237246c3758af8986b4da4297491b923632c2510c01701ba4ea248dc1611cca288429a854524061f8c48d8c87193a265c239491b986e058451085450a6a399448d92030fc630d47568c8c986b11cc6554a21995a2be45fc81611cca288461c8c352cfe327261ccaf92b3a05845fc8af9195a3994644881f24ea51441a983bb28ce130c33295730675288645784ed193251441a9881f24ea2884a338b4f87763222510c4c30cca2884bd44b179132519a57cccb1153732b42ee8cb294bf005c35189ad220d234e2a2950a89df12dc8c1416189de1a240b0934314bd1f4e34f94511cde15da277c16114be183c2778c9f194a174c3e944ef962e2be40b08a5f0c1e51c42778cb9197e2c3c54d8cb703fe13c477144ef82c2297c307947117f22c5c57c8e6511a62d3c2778feb17ef51b466048d397ee183ca3888d317f72c647f58aa091a71314ad5881f076a1f3c2e98bfb2d7a234a5fdc60f28e22c54b238eda97ef183ca388ccf170f2c4cad696b919952be65fc8a5f02c2399458b8b87195a2be44a884c50c1e519c1da847f089246fc29a950a970f1a3c9a14b1782c2297c585c60f05b2519257ccb0f1fd62a6a53fc6092ffd297e53f86eb14bd2bbea10817e94bf29fc344816114be2fdc6518c9f186a59e458591b3152e0aec0ff8c8b170d297e53f869f02c2399488e902909da2bbcb3c8a5f197a2fec58b4a5f9cca59e43448c8f14be30e45878b8b23660d54b548a9b0eda0aec9894a5f8d124474276869f2366297c5fd8af894bf56ac2cc895f14be50d41aa8adc991f1a7c65c8b1317f7047c7d24aef97f6131439c87cb065a56cc5774c8b86aa4c525ffd435153129fe0b08023080b182420249af97fe177460049a9972617745ca499f987e177462042cd802e244c166497381fa060246dc62f2b3d1f4eb5c8ca082c360140b0457f85b20dd228ec01713560da489082cb1da50586644851d02c20cac3368cbb2f7e26748fd91eb0ad700bcb41451d80460ec649997f9075f1554743432b8ce60ebc83d934e82c339940b084490aaa267c344869f2c6a11941d8867d05d615ac1958c8b190e323c64884c50afe1aec2f695890a6a2e143e9851c8ad75fbc31a89af23f50cae00b963508ca0ec434f8689011239944b98ca32f7e2a5c35d85ed23f656241a98535135230d4bbf88db065629fc1708c9d072612dc0d8856a935350d4651497392e637bc73289a8933f05842aa8933004505860b0899b133e32ec649cc93192217446474cbb933625cc4cd8cbb1bde328c2e88ca09bdf0eecace95aa997739944d48c9e94ff005c89082e11f9926a626287390f9659e488e8b1309da56ca4cfc1610046266e2c586350c0505860b0899b0d1247ec4cec5ef0d75266e0b08995804625de35194bc92e732e465e85d11975058615581610d72182c0fa86a30d3e008a0b0d3030d7619ac2fd86350045026e00b977502c24eec22e8605068a29fc2ff933b0136120a4b6c2572b9e078a4b2d75f01fa0ba24b0c961068a5dd24b0c60908ba06b42ff858b263d25569dd97ed0cee24b249fc4a90ab124c66608b8d2bda2a72496c45d035a5f6c29743b9994a0ee466744cf802e133c9c8803491eb151433b86710a5617d444648df8bde1b52469d5a9153922fe28288ae9167005c8ca48af8a8a15ca455c63503b522362a286ce90d3005cb81484d802e0824b6485911e9920ee1ad85fa8b3b0dac31e86d0888732ec30384058c6a24cc8ec937686eb1814a3240d9ac0e19cca2c852a818f027c2414069a43a15ba033c6350cc10196a9b818480c7184c2434059868a059a013c99d1cc5005e02c8017065e58e400b88f5125a016400b8f5512da5e94aff89730ba22592012c50f0889005e02c802711560b54063801700c6588c031802506ea009c4ca818480c701a4b1c8059004e073428794b4804b009c02c868f004a073406c4025802e1a3c455805905aa0094345821900ce018c0328383048901960318065080a45c46e68def06366092202c06700c637ac09a8da680cb01940318de51b9604ec6d04375ac5258e2034d63900d2018c1ba8443231a1012221c3752c720164034806306521016457844286eb58e402c806900c60dd419488af08890dd6b1c83d307b222ac02c82d500ce018c00b802511a622ac02c82d5002e031c057802705c601a4033806500c60c5c18997670c4a2584202893f06ea22aa013c8ab00b20b54434883b00b2237c44680631156019c16a80270cee13a42ce82449077223403380591156005c46f8063018e0b54055883b0002213449888b304892136047884c804f0194446806700b2237c031833500d21a3445786bb004e19cc3039132804f237c032888d00c60cd406c868d0d7613a401380170c0e1824bf4488d92ee016489a88ab0712237c45f806500c6213444682a90236266a459c8ab00b20b5400b8025043222cca2b48df92ee22ac02c8329062e019c03483130c4a0dd2072c29d01c9234e10c824486eb085402c82e311be234c1ba88df8ba617744d448d380b20b8c10a899e9157468445548bb8c1251c2455c88d115658e4469806900c6111427688af2b4e22ea469d6391156019c03194b509da237a455d6392342)) (q (ReplayFast.packedGroup 6 0x2e4a50bc2ef103e481c905927513f605bca5c473b8e762ff2498cc41198e285c4989208969f2e1413f84ed132a2d3c34189a9133e0d5464a8c3fa74e177450a4c3b85920b5c0704b8582c214141a2c4ed04fe26545a78cb30d060d125a7cccf187a2e3c3408355169d2bbea728403126524c66018c4106aa2e5244ed3550da909fe0b0868d25be058444e827f12622bbca52868d0d7613ac0c28053280d2bbe9ec81cd0386139c33991349263227413f83652c3e3fac498498982a60b2a498c1610d1a4b7c44e827f02c22624577893103092bbe1b2961f1262529407e817f28c2054c2748ed30ce62a5631d86d0931309fc44e898905aa52924c4c89d12630734289427f913a1bac13f446d870e1162234c46d126211ac2348f8c9263451c2378f8e804f009c734846908de399a236cf9122b211b48a44907851a43aa13fc1610d1a1aec304827e8f0f1e1c731441faeae05ac2a586d280cb01940c1427f84fe058428993d909ce13ac26584c907d646fc029806484ff22740b0827f083e19cc0e6976709d2518449b977b019603240668aee883f3d4cbbe89070a92151420f49078d9e18ec7d2441f8a962bba13fc89d23e6058444e91ad04fe073434686bb2ece05fc051827d071e0da4bb184e92f865fa213fcf53039a1a3435d976702fe262413f827d20ee245c1c7841f1cc65d5c2a482de913b30dc6588af902c21a3458892df23de30ec44e8683120e24c454a84b72cca2a6254aca95170a06f4abd9403107124c649883530ba247ec31a8cc2913b2274b458af898772c4444e8af92d163304b408b12962330fc57c4b09a8fe0b9a44ecc37113a32c2483cb11161258ccacc489d995a360c61d8907234247bc88e84ed0d06334c8fc853515320aec0ff8c8b113a2e328fcc68319a651441a996b5126147be0b091c38c164d7a8e0cb8d2b322e128dad7c307d5334e5888cd315b9468634188cf97fa233c9504d83920e30fe34f907902c130ee48381610d1a1aec6c18cad0d06468429a972d0e4e46d427384ed238230ce61f8c33128e30ea8e0c4e709da598465551b5a8fe5514b6a8ca527f5468634f9451232a24126c1c5051d4e465c27584c900aa0fac23e95e10e4e060a483c9072c3a241c8da91a116aa47046a3899f0a6a470cb308d82a387177466281bd2d9e33128e0ccc1187a2d540de8cc1199e13fcb6751bfacb20faa64accd91b06566464a51b5804646b431a86cea35b1a8c01151a9848a09048d1c10100ed46860b089071f76551a4d7d40f2f7526564d78c02920f241c4ca4a21b0862632483ca21120e152c4a6836f01964682510ca2106612bbe34686bb28fe2bbc373976302fd241e483971114420cc4b87836ea3430a94b845195834e5892510c1610d1a51fc35d8a21120e15142a58fbb15df139c2748571030a05fc23e80532f8a05aa483c907004528860b08a210a8a152c34686bb28fe0dbc0658aef1f76139c274857124960612577d47f1f76083427383150ae22bba510c1610d1a1aeca3f8fbb09d2182c34686bb28fe1824a6c930723d6288436786750ce20c547cb860294431b241598a2112093fae1978feaa26b0d94b04960691d30d94194814b2fee584447482e103a544ce1708ed2a243073c2bd5107839e038282ac14b01b3151406c414b86ca53dc82a82f906525fdcb0893f7059e052a835c8c72cba48220b0c1611931131607e80b082c30584b2b84c4802f005c8354523802e148a843c017210d423e00b91209e9b005c7a64c43802e310a7ddc0171f75116600b84589e7b005c79e4fdb802e3f6a789c0171e253fae00b96869d27005c74949ab802e26aa727c0171c9d3b4600b8ed09f9b005c9604539802e14e21f1c01707c53e9600b93a89513005c544462d802e18b2008c0170021398600b8e609f2f005c95e406d802e01b27c5c01730813b6e00b983e9da7005c9614ec9802e441a756c0172c95399600b95968597005c1654e63802e5dfa6f7c0172f1134ce00b97808b0f005c2c34ccb802e52b265ec0172e9532ee00b8f8a9973005c99e4cb7802e34ca652c0172e79327e00b9732993b005cb644c91802e5852647c01728e9323600b94ee97f7005c7cb4bf7802e423a5c3c01725652c6600b944a9317005ca144953802e50f23e9c01713151b9e00b93a48c67005c99d42d3802e0b4a070c01701c100d600b80348acf005c8d144c582c25044732834519650ee630896b882c32e1c4488160868b480c40891a5171105860b08bf7068a285c58c89511e690d16b268b0c82c305845c38bf728fe0d142b387d3195a2fec58c8cbf023e13141dc4345802e4d0c33786690cd65b7c31989130e1e254c070834523dd0ee673283b90dcd159e00b85450acd2feeb2685d316291f4e35186330fa52fde6438b8799322be4b3c96e917112d3e3108a10961722cc9ce44ef99b232541dc84ef198d246e2ee8cb091a715149dd47d38a220b9e00b970c82c30b9c34f86af02c20b9cb2b85450fa50b9e64c816117f20b9c48d860f161651c44698b4f17f6504454c95a916192d3e6678bf7170d0b9e64c816112362d3c00b86290c0a422c9f686691d921c3cbbf82e70cad2d3e6468cad28222d3ca33865d211a32ca646c91b18720582643c68f27d930e63148545111a23d4967867312a6502cbd44889836a046c444491b95f2) (q (ReplayFast.packedGroup 6 0x16d634085b52f4d19060108503171e1a8c320979105cd4af61b59792a5731a8c7a646418a06008432082e6a56b36442e98d96a567056c9f852ad8a062842955c545135a19843208fa484f709eca0252a798ea174c63d529fa45e4a7a952cb5521194a7e75f8bcea38347042eb9794a51b13e46854bab975613c45d34d7f9af6174c6bf51c194a6174c5264cbf8c2632fa594d5d915710f0e1e191c116510f0e2788b24802b00543ce83c2a5172f542e98bdaa4f755e45d84e698ba639a2934c1b70add499e6a992618ba6353292fc4ff1a81495e82781391dd9494e5d885dd1759005e01a83c9002d49462e98968a497577c6a05245a9ee21940a9825901c1490e34b92418d2a2f4a91fd3bf06913e0e222844707fa0fba0afc15f247e14bc33d8f82a47f057c298497b8fea17924b4c96912f548ee19884308cbb423432e86970d2a536c91d8b9ea47b46fc846523bab622f4a8dfc695237d2eae27c8baaa46b34e429b8d42a44b13e4627521f97b2174c5ef521d979a174c5e5521ba76e2cb24f8c30113e148661718249048e5354157838aa42f06bc1c65215a31a0c4c909c3db07923292907c31704262a26652831286ef032c06480cd03920ddc544462381ee188a43dc1c710f548161b18864a3f314d403c51ad85da1a5c403c6810d6e1dd41838597235a201a8f7c3ff0aa547062788b36930b18444c2820d05b24674b478288a37f1a5c5dc506b811e41aa8d6c4c32dad3306660828297272e442eb8b92994732842eb8ca28ac3207c8d5891906b2158490351a18a8a0d0c369453f8a7e4ab4a6e5159ae863bcc2109150a28f06a42ac49fb86b227ea89ad08d224313b48f9506b823a000282ac41f02aa15144824fef8ed61ddc67e4cf3876a2c5a1dbc3b719e53fae06582292e113f2634a8b3a9f835ee47ddd77103093e8e06682e89f1f3a6c994863b08c93e36050848280a301440c24ed38b06527c1d095f89ca3140c7be8e510992132c7334e7f823e13e42e64e69ac9a34a2733c217041600d2728c5a50cee1392727c2bb236d360e21084191cfd334e2788ce2817f02fc62b4cc7836a5ef2662c1bb2e6d3306ab78284997f0f7c9fa97f088ab11542ac4cab8d02481a653c4f91a0d32567ae9771088d226644c95b0987f0b649c44c3da65e1102169c62b05a530ce2ed8d8c982b4f44be494f0980b0324b284c0380a60612600c60517fb189c3294bf58d1a131c33e4be787b613aa5cbc60f1f912e3e33b84e68b1b17242e384a50b192e36010860f0ae6393c2bd4b8580aa5902589c4c7162516d608e85b496eb0f2401a4b63a24203825aac4ff1a892d3e93f940325191aa64cf86a9182922a60ac88a896271a34ae291da96234ecc40c8793235e19241be4ac3a86a2b0a4dfc1cf137d2bbe0db835095bb06d4ab64a9b8c3207ec38547d186ba545429b81490fa106fe1ae95150a6e20c403c89492d261e040df9237233d285e4748cb29353189c9e64995b0065c14401c1a11006074a498c6970d0257a2474c9a9171223a450b8bf90d0226544988ca8935326a45064a179ca25f324fdd207036227ea4d4caf911b226a4a0889a9142e2a6cb688cac95371a5c06a8cd1194e5ada50bc9a901aa2e5c5c797392da126a657c88d913522e244748bf912a2491429a8936942b32a429b8caa93c751fc7dd49a997122fe457c80d5104e26a44748c37195a50e42768a1110362c3417a8a9903fe278a508d47f067126a64d48b8893f75a9c2ba49e393e604dc3b749a992a250e24cfc4f91f81265640f835d235649d490d85351f46051ca7849318d0220ba48dc91b19590ce67dd84e686430bd4349811f1fdd0a561ae82f50d263fb48d2953f1022203c40c9245031e1e043bb8793093a0ce4190928d01e60a52226c2bb089923a606a8cb490b318dc31c80e0904f21644138b74919f3c64846482790b2209c5f3449f8c6e51ec24f937690b330141aa9747172d20eea0794f68e775f1c00b47318c224a2a397c6290c0a1c3c96786750ce220ec1a54161abb22a7a06ac16111b2035213fd5d91531035639780d50e7609fc34186b70eea3d64586427f999a2c4a0bcc9390272201206acb110e5e035413f8b8f0d06278c5c68add036e046c35b873102f2051c42c8b632bba33d242cc11b28dd1cbe06a966715f111ce82a88e8868b18249af40d5986e0d1488e847301aa1cec5aa88250e722c348f8872f036a046c903830902f20d4ca9240d5996209fc2398cad141a1a0c2ee92030f1a06d441c80d5154111ce61b8345223a0d14658816127b209fc6568a0d0d06207c93a85dd180632fc0a48f3717290d1661b8161068a32b4239850504fe1a0c2768859132a233c0da86832406481c3c68353107251444ab8a9c90b30584239850504fe24c4656447389da2a6c42c434588e640a41a24995942a41ac66248cf8376233a498c4ed141e27ec467c6832db25974903485990b2336239dc27f141911ce13f816108e614146568c370d06233c39d832d142d1cee4f18b8d036a4a82239c27f09da11cc4ca873b199e30f45088cc12a822e3a39dc6831352267c4988355187d11ce2398023135a18d4577447384fe13b40b08b4f0a0a32b434187390fce0cb439d853518662e1450b8c0117ea11cc5fe4a1799a60d5450b473b986e514434f83530e76285c6694b85a382) (ReplayFast.packedGroup 6 0xca4804820d2eb20d7c01282e32762566c9028994804b0394194831305fa4024106835f0426329433c975904123c6c8f592731e164c047f18f1b06525d6493980e520120834189835f0426329410491eb1e164c0433c80250752180a012c3292eb2200c19480e520120c4c106835f0cea488411d802524261102785c3fd0eba189431c822d1e153c6e19492f101ca0c4c33a922120123c6c90a9254a59b08ec76152558a1e4c241c54f1b865203941899009041a0d7c1098ca52eb2495478d92cca61308ec19a52cd871658ac11d91e31d853c6e33c867507fa3c6a92ac3292012083407283130cea48841af867b0a1e484c2744fe3a42e3f8cbab96449e37172c11682311e3648d61d18440a42f116c9a9520586ee49cc0368658a31716443014d6f887a091a695c555087d2cc63778a551a562cc46b75153838603848a5c3fb088942b69418cc9177533c61ff858b28612b1e6788ac7215a41645668e89149d41664109058a15b17442ee8a551d122b4a563cac714b23a2456b50598bae46945e9501ba036415c2e895df1aa1415e91a8d56a037406c2e88d40a03748d46c0500986520c5a7f5d5d71ab93e4e1d1843e9e9319e433a863b0d9e12843014f1b90523c2c158860281db03b482743b7876e348a784cacd0bbe2b5a497c3e72669249e8f39309085f3c6c21a8429085e3c22277c927125e406a272c03107d90f36c19831681cb0ca4272934d09de039434783290a2607347a9926d0a2246340c292cd0d760f34a0344efafa61a3c96f84ef01ca3d2410a84ef01ca53ec7a4ca1107cd13be77488bb01ca47cc2758951190e3c6c48d84ee9e37415c212842d1e35039619480e4992719ec18a40e581ca139696582e101fe0e4a072c0e511b20c5c07384e50412324c9668a8907424ccc7f589332eb23c2e92a838a99ff4b3404483a31511324e116820909ca4b3440a868f01ce2a2401883a10dbe324c17c84730d4a3982649c215102a139407392cd15120e848ac8a168dbf189418944e5862e0824272933309ca091c1098ee91e1620540728feb01ce21a45448c930b161a3c1d987470b86402417c81f50c0513961098ee9102a0394347822d059e0b84272808923b221a4544859108be038429f80d50dbe572c50b85f72409139617082cf0412084c785881501ca1a3c0738869151216441d984e51cd65d7417c847319fd13962c883b3080203842728513038e485c2bb4f0b841a42b2777c1c7072539ae8ec933c9cbf04c48284c93a3b214fc57c46df942e1a94aea4469a3b214fa1b9d1e307250c9e8c584e481cb0ca418b80e5065208ecc19839281cb1a3c9f68373065209249a7837306524bc410a82130412083436f914b064e03549a188bb01660e2c66a8c9308d260dc0728e6b1de63bc477794b71cbd39ae7858e6b08de3c6a072d3551f2604e48288f4901ca41627c9cf9322a603948b15355a1f204e4824514b87ce0fb41d1860929ca164430082ad22950c9e1948373269e084c10686df26860c9a36fd1d9288e3b7430186df07154d0e104837306524d0c288534faa06144419492f10669452ebac825c86e70ca41b98316870f4764afb860286e70b8c10a934d00464d3428880e7045a085416782e106524d3c1c3914b038e038442c85c908020dca8a5c9510a22074c8f1819d29ee285c8f384030742452a9a7d34d06524bc42888318a69b0ca440a53478cea0c4a8abd3470b5e16cc8ab5347a1e616b487e5343aa064cca99ed4470c05003e00785fc9077497441d533b855a097299bc5fd0bfe022445953358a7e285a82bd18308663c2a804c5c1288d0dce201837323c533268a09057063643ea654c0cb01b6074a50aca15195240246645333848e33541c548038726200c1c55331845e57e2996d32d1ab14b2ea1f8316879b0f349655283a5063512997d32b288e5622996c5df1a9d4b5692e8e8b0da54a0eb4a8d5aa4e7037c9394e5187b23942906d509087e40ec9064f25a7b24b549e849759e4a25d4941532585621b4295cc58325713f6e6658fdb0069034606280d105d1468635191a10cf94c7e0668ec2a5974b2c1894a8b836e2a2a8cac1b5140d3f6e0ab91951fb54c661489386a62740ec0e84885a4b6503c064819f11094c464f184e8a61f4cac2bb4a07940e06f45234a03940606d4aa58c6aa59719ec96552ab9ec64aaa474c6a711d11e1e1b28786a08f03dc82343e380560f8a97cc0f525f14bde07a92f6a34319d48d05215a8fe485202cc1a700b14116152904499a3035466850718d0241c2982c4c92da91b7e0f49510834b027c0d2405f80be1b7a7c5c0831f153b6e0ca93b8843f077c10f42a98d2e0aa24c9c2b713250f8e00e83e29cdb03cc736403f831e00fa19bc3371db502b630580aca5fb15046aa52f9891a4cda97bc18f2fc53996b0f8e649407280c0de8a4293d7046c4f552f5945a13c450e52f182560bf418952ed91c656f28d0c67b23425ea2975c6e702fd327e1ed83c9193d4ba685b8f7ca5c7029402b52d587a6144a967c209042632da966c213062d4b2eaa28ca4a58713b42bd8450a5830db41b589529cdf39bc36947d98fb21102434c3290cf6132c2648868a16f0f6c466c567119942b616a82489fbb42b47ee5077a16e19f25c7cc270ba630825bac3fd0c4925f64be8917922e41dc17d83db16e9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2241d4920e89ab1b8c9f294670fde13523a4d00120263fec73c97492029121630484852f36483c2c886df8e92485a188c8bb062112a629585310952451a328cc1d18e20d545e84311902a0c421f4c0cb019a190a1d9c67b0cf20ecc46a920e8623230c01280d712e228441f486df104e265c0398d990622082410a8d8d07dd0c464cb89710dbe0fa4bb8868f0622285433d86750cf2194488d4d99804a035c4b886df087e209a6c6c59110d1265e01280d712e21b7c222882794225044afd882707ce215a36fc02501ae25c450883e9132e1114bb880751ada285410a823108a200941b886df08e6361e8b99175258a3e6250ac02501ae28442288a15048220a47bc4d6d854e0ba250ac37112b245cc8ba8f9908d62a8a4cbc02501ae25c45089411104e215c7fa83e692e3035c28992150a1d228e82e92b720b50fa646180d70112483c1d1918d004a1a3c1f48311042a4ce445191cd132d228e00f88850746143428786a1142a25c23dac7b5114528562f6967692e3128c1b8864301b60ac42318559142a0dc44b889690ba242b24cbc43f10ae285a1f4c3e91ada265a6bac473227d35b60448f93241d265e044920f07d20e8c8c68025132e215c413c371104d0fa633a8089241e0e8c8c683e899bb076486a4be98d361b0c76c88328f6b1ed41ae8d8717d1334666b8cdd0ba633426a3cd310bba349a42bd5d110ae460c20c917e99ff0ea43ae4cc987fa396a5cacc231b1e31dc6c997291b15294e5298c271ada20bc5ed4aabb01e34ba151c24905460912490c5510b320d7c8b448b59052172219ac60926a64cec2fd40d7aeb2035a18ccd691a46545c52640d786320cd435a88c301ad21b6989857a81af321c06b4327a51a177465340d7862e08544368025064e2a24838837112422aac11d823101ae5c748278137240d035e1b880d72256233c45a4921866a0c9c0128317042a2a2483884ed1242233c118843b240620c46ae8c890c3217246ac94531aa924860128317042a0c9c544837109da233c838972f1242472c6ac8b95198f3574644d6ef24612e5630c8f2e958f5c747f083591cb91cb63968d989557495c89f4a8992e225142ee8fca94df182424348ff9a522aac8cc8c4e8633205418c48f78d361a645dc48e58876189218cd759062e08340128371042a075419388e510da0c64228823b04625cc406b8b7691cb0c9c28743e9a442143a193c335064e140c8194327866a0fa418988e5064d0fa61f4831291cf032c05543e9866a009417c88ff242610f41f448e58042484a1f4c37120de0fa2239c97124a2251219ad75906260cd4965867b018a01c465282fd08e60f342bb8ac72dc90cd6bac8334916b29f45c182bb17c1202e06d832908611f6e48d8c41172a0d6466e433586261f6c40583348fb70c5c189867b0cea19e43ed8511206611cc012868f0a0a0c5c189821505fa285c09593ed06e2169c4a280ec8b4f17842f18d4c8aaf08542d34473804a075423980c5259629ba1f4d46901a6033c0ea855707d23bdc45a88e711ca23da537d469229d28561af9140937f037c7d149aba5965234080827088e711cc461c60b28e111ce18b821308e60c4c401c2f9194a1d24401447388e6547c4614827904e44fa461c317042602cc10a8473004a1454a08886d03aa230a4cad4110a2a230e7f383130cea19ecbac868f229e4b2c11d823101965cc406b81f5222e29ba436cedf025511ce46c847290d3181477285fa88e70c5c10482131512159cbac803102560854104802503aa0dc41b984732596523411d823101960334434883f0b22097490b80310256190c8c58cff0aa20dc4856886d104e285464491771f3611bc8b4486d8aa207541af85d91e6233246638b7e90d3351c289973101ae2e0c364cb810bba2df2239c031025607548a7437380622b1a194c0db01920ba2128d0a70c9a42ea073c409207e39aa012c32901ce402410980251511052e2e88d54804b009419480e7029626fc18986750b2200cc84784730c76117c128414b81ce0094072967906524024104820d06e648549078ed50a1e052c239cc431356423c8f588c286e70ca49a3802508e640241098215041a082419480e501ce59e44d5837323d61b2428783131e92200c7c18ec28d9308341048329004a039c4d591eb06ce084c072868f151221a41e48591242e19f47a493d11cc60ec4170843082971b24880814a8d933b544ca86c923d621b473149959daa0e341c582cf0476454a461c63b10db117c8c548038cf2485c652437380ea08ec1b9908e8e5b4ad42eb85dd1b190d7e80d928282d321642e4402592c60ca44618025137e0c5c109975906260d7c05580e50cea4884436820901ce200c83892f1194a0bf433d88bb1aea2b1c0b4872d132a0d4c8f58fd7066a356411d91171fc24bf46ae869b1663186c918499587163bbc11d914a8e5b26543964ac788c63c7a0b4c4ed02d21cb45638353166251cc8a74ac789da07ec1c582b720e22b1a396d0711e3606c439685dd20b13c6e83881fb07260adc5634eef937e0e2cb1582cf038e03826bac6790cea26fc1fe85c50c4a21641168eee966341c427685711aba14b45988d588e5b4f546178a5b1aea1cb46984f0b9aba5bbc9384995a5fa4a342e88ca69007039485b88691ef90d7e9de926d039a4afc0d78576804b) (ReplayFast.packedGroup 6 0x1cc9714081804e169c0128ec5024608241098081255a4c441e48cbc81031a3c012802d065a169c0138ec50246082410992df1d060be441d822f047208f40fd858b081a41c45e884ed0a1e15747ed964507fa051c0a985c90b965f9cb6181690c321a441a481cb020a092c220808b076a28548468d7710ae5b6c68691f71dae020422587c90f861ecc3e784750a3e066c8e484a882bb242c78040279186169c016832d004a009c0ae831709da0cf41048213045e05e419dc7730b92159c19d433d804e169c18b84ed005a00940ae832d067a05e630c8178867b1dcc48b8314867710dc2744317804e0c5c01092ce862f465c013415d8b4e009c45d8025005a1a3c76282f902460824109823d047208bcac1883b119a07540ae8639133a4bb20aec68f0b160be409182091d8a084c2b3867d0b920ff41ff8c9d2ee627c40ae943104b2041407041ef8b16509441485c682f31ed44678994804f05e40128027005a0cb430c831720e212ac4b84179804a009c016832d20e2162c2d3877302f213b428781ef045e2a242e485c707fa19cc3488c9d067a33c48468d5d24e214d42bb852d0362051c903833b17060bd45f9433d8d222a24838824b2886036c92d9773028e42346ae86b7135648c43c28649067a30b20f7c5a7004e05e4016832d0a1e07bc2768773004a0c543ae9069194a10dc21d8057121e15dc29a87b520e2233c78541ef8b16009430494251052172421b843b14de2594121821311ce510a0bcc5a7004a009c1b8802d065a07bc64a894b062a0bf47da812b046608dc4148ac70f6a21b40718c1d02f2525260ecfdd2256438491b911e9297169c0168213047a3e0a0f7c773004e162c36f8789001650944148eab0b92252ca218c9d01b6059c0f7494b8b4e00b419680251296182460e87410872121a60ec60904860ca4baf91cb24b63a02013c02505f2009c31c92ed0bde51c24ccc68f07fa4d8408b8c9c804f2f44276802d065a048c11e858b1d8a20ec45d9583045e169c2e485c707fa10dc3488c9d13e215548468ce909de009c098899897a300b40918ba3847a084c45d8f830b4d2b1e0ea8ac38a1e11447404aa18f6a2856846899493571adc8e28785067a2fca4cac9951b262b6c6cd8997ad5e32124cacc89130b1a0c6a74971864e331a4a5d07109565c741938621146924e65aa85dd24bd24862ee928c91d74a346ac48d5a81e05fa434d19d1dba39aa42bcba318960d64680433585fa0bec33c947f066a1174401483f959a20fcaaf8c768b4f230c2d347db927204c440245a7805a009419685a70fb600b42d3832d265920fe6c7943518ed169e2d3891a904f14442174815a40e31723edc7db19b2333c62096af154101e60da807890171a0cab64803899a014c03245598a2628422abceb32176426495d90b88677207c903927506762fca28ad4470ca512164758482876731ac5618d7a862f1ed483888cf198d0c46baf82e884f71a14b71402d8d1e4fb4016416ba6b6477cb3a40e782d60192016d759005a0c4a06bc5d11ab100b606b802d0cf22354907801f05f619ec1888317041a085428a880308c609ec35a8ea701ce0f9c1d9427b81ae00b433c88d5241e007c18b851508c60bec17e84cf042a04ac012837108e6400c13d8133209d09ee016867911aa035c907801f041a200c10a831104f606142b88d8684f709ec05797710909145610684cd85fa0194401964502d702bc064816a805b5d6401644a9a36e2aea016c313005a0084907402d907e009401683fd07f212a2016c31101ae0c5c31282310eba0ac401682fd025618dc373914e8953254428884a889572b1c4a244a986e21ed489f445f82b613342318530879b117c255435f81be5522188d75901ae0094254831101ae0d7c1e69591003e00c4019802529ca18142c885fb266e118c28a93f7041a0b6412990690456090228ac0af04ba036c66e43cd86be0c443028591079a17ec9fb8cff13090f3600f80310066181499b975d0cad0d7e18894e506bd0eb6a4292d286bf0c4401280d706be20541d6851507f60f3228ac55706be0eb440a8033062214522abc35f075a035c40a8311004a10041e645158bf6182c07343cd803e00c401680330bf6462c305825d0196036c1e6450b8b5e16b487f4485819610c21afc01f006200b4019831101ae00942c8835f0bf6462c305825d0196036c06f83cd815e33742ac84ce86bf0c442c883cd2a3a121491a84630aa210341d18557003e00c401283710a1608343059337233a1ed41af917722f6438c88186471242524a285c551004a0dc4bb887b506be45bc8bb916922f63e6c2d6864708de33da242c3110b220f34a8e80d708c61214285820d1355142e018977100c9121600f803100660094151820d101605acb2243cd8746155c1e6843f0746463428743cda31a285c28588568623009406b8311102a0f34b0e920f074212121e6c0d7004a0f34254d61d241d0f36188881500660eb44a583cd10d2083416c8240879b0c44019894b079a129c25483fd238e091c21d91cc8953129c20483a1231a143435943cd86220e842ab83110066252c1d6801f102a129c1e6820d0c1633248d443cd86220eac00f803101ae20541e683fd09520fa40578064879b0c441d0918d0066252c00f8025142e14548d489272ee23ac41e68994902b)) (q (ReplayFast.packedGroup 6 0x4a6436843358d4e112c263906f00221a8c2c58bf527a2484caa342ab990e1334012801111760aac2768a11066a158476283388ac313b445783b10aaf0f2460791c118b21a043108355176d0f262ee9266866b24e415543198762112a155c4cd00221a9c155831914224c44a3f923d061e0cd21b9c05301cd0ceea3f93110792484c64e83148633009435382ab017e22ec2668011063241bc225830f27b24f4419acc9f0a250c661d8831914060cd44418793067654fc920908c86331a0418c938c85570aac91e82f900221a3c351858b061e324c33e42ab899a004445d80250d1e0aac956931128fe4c1cbe3965b20aa19d418a821301ce151426742ab855615149ec88f5098e0dcc8d0850327a2305498383eb01b60ca41158b84855748f435186350b16019cb34854b06de253415585cf284e266a28fc20d0895135631495b6899b0044255d8050953113423acca7286d113649096fc8767151447a88d3125a1ec219dcbed18423064b248a8486331a5434b85dd17b50836351863503dd069646f8348817f1a3c9f697590632048c05f821304123b140128a1126225b2c65e40bf8022048c187823d0426082401282f906323b1405f91a70cba1824b138157193a22cc90b94e5281618ec0d29244817f02fc2ee8987041a0d4c1a5940f0a1e3a04a428ec3004502fe05f85dd28722df2106c681041a0eca18cd75900220c64091830f251643646bf431985f20c641a983490496177419d86810022048c0fd830f1c9e175c565433b804a316c01285dd0675112e8df8098867731ac86c8b7c8633009419d8318867b06d44e2433b8d020cec2ee9195240d0cee3408a03240d0c660128318866b31d45018c6b16fa311c27f8867096e419a18cc6c90d02480c408886707661774637430f845e5fe217ac1bd036a2922164c13706fd09463408560841b06f465541ab8ca222e449e41799aca31820b4c24b028e2dc20aac5371d810546302865280d306f40344011990e004206bc685246100467fa8010810356d43c640278d065b8a008c0110b4e0094016832d004e020406b815102aa363c6cd868302d105564a281551b26265c56d415582d21a0c5ca8c23159a31dc226883681af02042d380d702a30834305884f12f9035e0088027004a00b4196815124c2035a0a8c025005a0cb400880270bae035e4b495d30d021cb40a880d7184e2f6c63d9691240e4f5417a877923fd035e34085dd02a102060138011004a00b4196907102aa0834305808102f206ac6188c8501ae2f920d5c9450c1641c40d58c8117c2035c61641aba0e21bba0bcc60b20e231f45ee8c2901af480c35b878d0f0a55aa040c02d065a004439680112ba605540138025005a0cb406b860b041a0cb40128081254e174c55593c710321e4c4088781184255ac5ea40819a52309c5ed808118f5035e2eb896901ad0556016832d20e2009c008802502aa2514b78907102d325140d592030d321de4418923128a632045f08c2d0b5e5e720aac02d065a004401281550e59035e06b8aab25164a9c0408b8e81af17746398d2109f22c42040c4f90529009e2d380251d8a0be4040802701ae4ab4988831507920f6c1048cbc81af0044016832d0e5a02040128169005a0cb4838801102f2035c0d5cc7d1b2a2f74b708ad282f341c441f4169802200b4196872d01020094016832d002205560b485dd02aa2aaa0b4d07102a205762eb926682ab520c94541519596362463996e117a5020617c8025041a095c9c482c925d9009e012802d1d8a00442d3832d004e0554091820904262334396815d0d0602042e8815082bb280c6c58d8f17ae3a9463b4155804e169c008812304263b1410488cd2ba6026649c908c804f00940168011065a41c401380990e5a20fc0a885d114b2320456e8be082a331f452a8add17b9009e0918213004a00b417c80271d8a0cb434789f10d4a213204cd5d30132174c2ee97a71a51026618c85d71a9502066408be11e5655b2013d40f27e206ac1a540119186009c2c585a7005a0cb4012868f010200441048213045e0c3c04c89e3142219f4276833b0d2218645504099802200b4187802728fe084c11c823d03f602042d38025065a0264276850f11762214b2281510c3218e431b89990dce11041da87b520e20dc40aa815d1b1e1354697415d84a205a40ae4155a35e2c5c6a34151804e00b41968011061e51fc10980990a1e22ecb22888509da08bc04085a7004a17241fe83ff193a22a40a8855b0aee06c43da9071119e205204cc02d17460046013947f0b4e0c54008921326210046013831528fe169c0168011013208dc4724099804e51fc008831505fa19d42d3858b010216a4012802d065a026465283fd20d2172ca3d8639046620a4095850f0dce133428b84630f6a0dc40aa416984a2193473a41558aae228c0c5812f0e910266013947f002213b418a85a701020094016832d02f2007c33a947f0b16171c3ae850f045220a41ff843725d633c402b815501320382008c3150b4e00b40088073046e2dd465240118b4e009c2c5808102d23e0c01683150b1605a417e82fb065a00940088639088e0cd412185c108890cd60298317a3960612008c6750b16171c3ae8233045220a41ff8603088e596400893171f4a11447bc8fdd157105a618a82fd05f61b7ca3f8335006a) (q (ReplayFast.packedGroup 6 0x211458f488ba9f6005c4338885a4be21ee921908c90cf213c00b94fb0bba601404cd22f013121962e985dd304e4a2cac98ad0909f53ec4278d5127aa005ca7d884f24bd21164ea8aef148621145a54857abb22b52427c017109e177442b883f16a9215e2e98681104a47c400b94fb09fe0044516921d1eb22d32427c5dd0ba64f54426884f17c60aa452d484fa9f618144d4921f0552295a426c01116c22d7441fc605135120ee34096a087b717749ea83af95b2564c5f140178022258ca7d83af107620fc2eb85e31236140c6a58b39176e1a3401096d7099613ac1ed8017044e526435d483fa9f6353241dc8150bba28cc6668bba875f258ca7d8327075e211c41d8b38875f258ca7d83270bba16ac41d8814865b25dc49997f9065a0d941d7483ba966424c92948158bba2cf2401c01116791f5e5268b531eb22f5234ac2e1059e1f5c070408d811a1a541c745938d4e33442f08c3289431a8c25041f98b2607e23e7c58b14fd16462c892168d5b42bc3564025804a3cfa2dfc0110b7d1f2600897ea8f8700448ed477f81ea29b204dc09b12c225523aec58b1e411d260428ed08e7703f47c547178c16403435d8fbf0cd23a4a2dac25712ae556a056c257015a16d400d801f27a21c5c33c955727851c5e0f1903908c91bbe12b896d069a53cc251898885a721ec16946dfa7de4832169c0210c0a256c16986528db30cac2fd46a58d02237219bc25b066d1a560e391068b9f173c575465d87ba0f2c665465184b632f231bc9ad0c6a1a8c7b2888d250d173e7ab83092a5a2ec20a4c149168d16d605680530e4515ae27c85b48ac3023c55745598a7e110406a44a18b1629fc25044cf8ad607c2250c58b0cfa107e033907b13350fee31a8e9a856b0dac12c82b4859b184436586cd05990f3640e964486e718f431d80e0862b1a8c31a80670da20c5497f43678d46198436885c5035e47ba19dc3672f250ce6351860b0c6a3d9403386d109420da42a9432d9ec61514bbd81cf14bd0c5631a858b07fe1284743953282470ff4678402d977a1a746aa4011805a00440129759061e048a17ed1eb0da10bee03283732cb50be631a980700ce59a41298748804b00440168025063100b645d802c85eb222c1214215a6ba1b52109d71b1d8502fe06280768163456406a402d816200b434793ed1fea02fcb3c814a841312e425a8a1882d73e3c1d1932881cf0d5403440b39ebe3f1c00040b1918602c401280b30412039c17c967a81cf0cb405f816b016202cc0128209135e004419680bf062a19ec17d82fd0ac2039cb078fc10a1e11447408dbd0b9d082605980b1002200941048123042a0c52104c0b1016600442a2972728fe082410984ce842b1514b93867b0cea1a52059c0b3017e0cb40b5c215002260140a540b3804a0cb400880b10166048c18a867505fa039c35286df1f75039e196833b0ab102ce643832d0166048c10a80b128fe084cb228157193a08e411e820910760be4008868f017e008c07385770672110417a816a8673004405880b328fe048c109964502ae32743478215017e0cb401180e70aee08e411e820910760be473082f58d8e35642ab8f310c9a06964858fb681cf0be4b6f81cb01ce0dac4a9863b07f615241e640e785f21a3c35d8865034a09642b88b08816702c4a3f8011065a00940598209042a084c11e964501ce00c417a83ef06720354288892686730ce422385710882102c38b80df113902ce0588011065a009418a867505fa107c032964502fe596cbb8801f01661b649888447080e24ba2b3c5991a9d13161158cd5264902c646180b0867330f42bb42f58ace4ba439d40b1990e02c2059c5711cdd02c619680bf016602c40128ff520e218dc17a8451098a143c0ea8123107608f474042f59fea02cc0588025065a02fc31b8d5905ea048c41d823d04720ce40da8e750576272219cd07124061e3441c865c85eb02fc1968d59016202cc7fa8025017e0cb431b907106720bd4bbd80108c6f2a445048c4b20d6314a262c6511ab10bd637786830c6e06d451a40b381660bd219cc1b10c6d0bd67fa82f4829735640a58d4e85eb0cb405f8d59004a0cb405f89850672174463e82f515a50ce663b82f5159902ce7fa832d0042008c28183388163560c2628741016202cc12180cb003a08aa3a4c54b06dd0bd617a96988ddf293c0da8d6b149e308c7b68bd68d4b1a9436fd48523a639ba364c1a10da51a960958ac28b9f051c228850f1d0206c40bd81d9019609747bc85cf18b91a5682a97a88cbb3f44569465185ea18da225c5ef089518de35b92070f2620e4543835514f918862fe85ff0b2211920b3c167034e06a436945cf950e1dfc53e45618a9e5d322abce751fa63abc0989030895304bc74740bf91863fd405f4453807a114a19ec85b1fc90c4e2fb8658817f321c05f42ab837a0cf205fc2ab2eb2004405f82ab0d1e155c35d856109524854988947f0626536440145618a8a3d8cb93920f0066007c2674557804a00442ab83198d4618d42c58560817f0c6400886a3004a18d42c586a7017e15862e386350d46019c4a686d086330c642b045a797aa175c5e94561a37e42344c385dd234d05a679b8169233d147e27c8c08899b4a9c2ee85d718e50c6635380bf0022147c18c4335983e2e3a18cc6a7017e0cd418c80108897) (ReplayFast.packedGroup 6 0x1cee353847316ba2d1457989a716991c8e5838aed15fe1f4457e46df8ba62e340a88c0109da18645ae8fed1605134e2e985dd08ba1b7c5ac8b0502922d8400587850c32134a36fc45d1dce2cea2ffc3011e7905265828af502d2052479b40a18c12095c39180a7014216440418c911cca238c960837308ae17fa36cc25727121c8c2c88083014e3244732835f0e7519be12b92ec8b37409c2cd463984b63992056c0110bba18e405686dd245d18e604785dd0bc202b436e86390dba177495246638bba174c3418a531b2d18e612f860906f2119c2ae91c30d7616ac6ef82d51baa03dc1639023098102b60478609015a18e49af85950bba023c2f080d509aa198c93383678c6a162c1b346638b2a135430485dd08ba469c7b288648c73174c2ee980508aa08346a94617abb22b42056c08f0c124d7c2e985dd011e185c056959516c22f8c7a18d308c2f258c2ca969110220c9c9d9459b8c2e117496f866d0cd614ac298878903523e34316457f86a625da22ad2df0cd219bc304836519ea3ff4b0596070da24dc42fb81cf090611fc4a7838e87a711745cb41b987a606e204dc45d03c625b433b809a85bf117430484c707a60b7cbba81a908a9023e2ca808e861b095c0ed863925d9023e008808e8373140c36f408f811e17740dc8ce70ba61f5a0dcc5dd0372023c00b81fb0d02258c9ee8ba083732c6c047c1b9011e0c3400b81fb0bba1a0436c81fb1dce3b8c27686810c621b8c35b87ef0eea0c1c331859b076a466c5d593d91a550c3600b81fb0ba618c45dc408f802e023c0dc85e10ba615fc0fd830d0bc2246c1bc868110a21b8c35b87ef0eea219a186c5dd0ba61a04186457f9802181400b81fb1dc613b42bf865b0ca618ac966457f8c622e420dcc08f06f215fc0dc88148aff023c1bc85dd002e174c2bf8b592a9a276457588a7114a06cc4288b610a065fe40fe8be703ce08622bfcc0113ae2ba44b7889f036615e2186d3dd17b5023e047857f002e07ec18647ed8d021b6641291f12af22eea186c8cb02360c322bfc5d30bba15fc5828c01160515fe2ee8963167902b652b883f14b5023e2ee801703f6174c340808f27ba27844f6883f13dd023e4e689d7107e276200bc01129f6023c2bf80170d0235045178bb7037655b46a892092ec20d5415b8c0f27120dd455a88531a99005e2bf86d9015a005c3f641f985fe07e200bd4fb011e5afc00b86811aa22edc3fc8d4d0bae352c0fe89772d3a2ad23fcc2ed1872181431485971f865e8427684e71a0d1fb6a7d808f167102b6a7d808f0afe02b45db46d9811e53ec51745978cee1b622bfc01729f6023c62c44498892092c30044d3906e54d217cc0d5192d07f645582f8815b1a5c84684ed0d0227ea047c0ad0022023c0fe85dd19da2e845918a1b0d2e094617689b083fb02b40478011102a07f412891ad002e53ec2ee881509a60bb434b86a7109e57642bf8f43037640845558aad2ff222ac10d8fa9181515feabf8a2489a71a5c2ee8a471e86201c68e42518bba4a7a0fec0170bba316a047c0ad011e18142e981fd04a2134cb5c8ce489a71a5c75f8cee84a32e7cb5c8ba483fb005c00886a70d022e6c6228b1b05da576455182d90f92086c94a8cfc811f174c00b80ad29f606e404781fd04a207f42e986052bb260145fe86a70d02360452b8ad5241230fc2394251802e1814aec82512d72317a128cc7f0afe2a320fec2ed0d024f5490188252bb2585c3bc878d106247c4abc859703fa1fe4269825106b25c0467e9535240e03cc8f2425189da576434b85d30c0a2ff435e86a70d02313c6368a8d27b230fc63284732bd1023e00b80ad0372174c302808f04a25ae45df4251802e2f7c5bf8bcd13da0dd40dd82b72ec1023e3409203104a207c35b878d23e249d43af8b7704a241d412589e712ea2d9461f808f14e109462e98bb8811f023c43741b98ba618140088ae303720944b5c8b3a84a300445a041b98c8a4f5457d825113a6225444b81b282c3004457140ad82c202b42ee8ce6815b211400894fb0bba48bc00b885110ae02b440394fb0bc2246c28185dd002e2e040dc8be2815b53ec2f0891b0bba48bc00b86812406209440f88070f1a47c43f69275170227bc4ba8b6f015a29ec0ff8867860e198cb4b8fac90af53ec2f0891b0a06177400b85a913b22bac58288a7114a06cc5b081b992ee15ec1a981b1195506ce340956d06b247140d981b90d4a48a4149849d1e8121462ee922f0d022cf4427964d24a634c417689772ff20d4c10d9296909f177434093d5104a47c48fe884f18a2494caed8a24909f0eec726885109a627bca4885972af1211600894fb0d4e17749459827238248bc7a18aab100f0bb440347d78fae3004302939519f51f5e2e98605180200446248b21173e1cc43298aa30c3207fc3854161980205842e986050af21f5c61f86530c52215c5ef47d782c2174c00b86050d020544314865b18fe25a4ac545798c0a00449ca8b5c82c330042e980170c0a1a043eb8c3f108a0584329865b0c320adc349868127aa480cb0084ed0f1a14d42bc950903620e0491241618bc2174c0b08b90908b0044581956515d11f5e35e85d302a225a430c86a48cbf18148364017a9f6219c00b884f1116236c008925f11061dd43eb8681240642343f1865f0d2e21144f5920a908b)))) (q (q (ReplayFast.packedGroup 6 0x4419880990c12023c2ca800b08ba47a424183d701060554054858b255606b44b28241038617cc41440a9802202a20aac21903d24bea005c099081a02b4353801106621574304808f269648f42d4858b02aa456c14a81c503962164188800b284a458c892845717ee188c4bb855b2ea10a562bd8098843b0a7c30f4155811e026491e81551e325ada0aac609041a1f3c4bb89ad12660d040aa92c08387182422e85430a8e120c04f80e11e8a19dcbbb88b282d3116c01a40998bba165404c415f852a19dc0af4155a12a489a056c0110137258c0b491c30b2a0c9c04780ad02d2177416a928106a6182cbb3809d013648bc9b381cd0042087424f8cb9167a4804408878102aa30420b4c963011e02b48908595015a177491785e11236023c0b481b38a0647ca0b4c5dd167a17742ca920110221db43e2836924a6047c2e7409b8b2a02b404d85dd065a499a056c5d30bba008404781690366601440d9393015a1864313862d2ba6070c16e835306c615048d7884d1a5a267c61541b38bba2d542f08595123605a404781b308d90876353859527aa1cb20d9c60b00424d7c10e81b316b10876351833b06ce5fe47468717045e14720d9c5dd1cd105a64b185dd16aa17740478021013616542f0891b015205a42c586a3067618d449983672ff21b44749822706ca07248f585fd083e1ae43a3949707a505a61ed8b3c81531654432409b811e026c0d9808f013605a42ee8b3d0136023c2ca89370a6a18249af83270bba08749b391ed10ca0ebc41694e906a618649de92810466171a04dc021011e026c05483370309026eaca85dd16aa026c236c5dd27090da62ee95932966047c556409b8c12023c010936701360da40e181c9070a0dcc36843698c124d9c8f685dd004216541b486d10c6a499a04dc60926ce134c621846d038607242cd860923da026c1c5459b8c1247b49b380a1211d134eb08833f0c120e348f68368899b22d4a1243d393fa19f21e3c4a5094e1b521bbc54d0c7e19821b4c369030a027c0508786866f07240e182d520ca094c070845701850c3637789f885bf5394a12825b00690a5622e971482bf11743c497ed02be24fa10ec08f126e15242a5869525021e1c04f9766836702a4bb34169839a15dc3078f5305c6194c9408633013e26ea0aad6bb2971052631c8cca815b18441bb82572e3d028630483733061026e939806d17ee5092047c0110292023c34180ad02aa05a404d895d0141026e0b48155013602b42ee81b32ff2086c55c957b0ed61ddc0dfc57f280106ce2e985dd0c2d05a604d881482ab052404d8595015a1774571928b043a22ac53d40ad8b2a026c05685dd0292174c010808f0d4e5bfc0b48155037e0bb40d982570db216440fd95790ed61ddcbd582950e5a3cf4180830c852b097c17683592b7227cc38596930ede062c30c8293093a03cc0ed896f237506ce2ee96c50ba6177414a95d910ee21e40d94295abb2271a0dfc15502d2177404d85d3037d05562ca809b015a17740a48021011e2b8c945821d02aa29ea10ec5dd03fe1fb20dfc8a713b222940d98b6083734fcc28182de82d3026c0a485d30bba0084056808f160a2e0463d95d9151e055612b86d902d20c3204dc08f09aa026c31395b7011d026e0a485d3004202b404781bf052a026c19b8155037208741e3891d1b010f1e1ac8c250ba625bc2ee898f0365087652b8a3d2ab229120aacb5d13ae2d1410e84ed171a05545a64337aba62b8c4f686df1d7e2f3204dc60908ba026c1e391e91f620f5c065971319220cdc9764295815a05240df85d30bc2023c66b8b910e460adc97241bf8ba600840478b7f16060b44aec8a8d04ae1b6433781698b2217fa0a4c14909a602b41e981690632174c2ee8595099a47042cd8c2682d30f4c0a484d30d2e02b42ee808f037e05a42c582950b36174c2ee8c2f11da23bc0d9459b86aa222214ac68317e2320c417835d18ce1e240d68619049637da0b4c0ad037e0f4c0a484d30ba617740478595099a365c6138663052a05a4276878327b247c4a6f8d2887a7052426980ad011e13540df83d30c4e162c83a86590f12092c15b859b2216304c391c35909bd166eaec859b18be1a0c4178c548b370b6454043d3815a023c2f0859511d213540df814909a6174c35384730e460f4c0dc859b0e6235c47b88d808e63174c341882f184a35822cdcc2b182e24c460d41b9971a06e427694b3043a23121e9c59b07a51c8e26a85d30d062fbc63f882f18ca11749708c4f2b1e1cc454644d389a62b8a0dfc14909a617842ca88e90bba02b404789df1466174c2ee87230e7606fc31390750cb2092c15b87d1221627d23e8ca0b145a24c450041bf94ae28f44fb8a05037e291239dc5d3171a30040dc84ed14ae27dc1908a228e47174c22e8ee71461134e2ca85dd011e02b426984d506324a2a269c5dd015a279c2698b8117c62dbc1ab888889a7023c05685d30bc2165447489e70d06134c22e8b770dbe1c8c3138659056e22c45da47238d4e11cc5ef8b6d178a269c90e46df971a30040dc84ed2aba2eba269c5d31dce4b845d7958f0e6229e20a4c5dd015a023c4e78ae30d2e134c26a8b59160a2bd40a497f90f06086c88644d3811e02b42ee8ae3139e2cf42ca84d30ba61b7c391873b0c4e41d432c824b21060adc885894915ed) (ReplayFast.packedGroup 6 0x1be43e08e0e807f3b3401c90f7091e108cc0d400980f643dc87d848f0efa1e5401f80090f0643d4235844e8f07016c766807523b11df621190f701c603343db84bb08de11ac87890f5212a476487c843902823b32211d0f7019a10343be90f90846105c878930d21e51e0602e90488efb43dc066877d084a4254878477da1ee10648794771a112503c82447498bee43aa39dc717213d04260848ff08e63427c391cecd0e2f04ec7f846ef8d3e56249a286d08dbf1a741ac861b11f91b7633587888db315040ec4695857656e2337c6a10a21198e4c58523209916469cb825729e625b44ab85910cea0d34a0d84a31d92471c3a443e98c16095ca79896d12ae516425183e9238e3302294c8470016276a158cde910b1003e158919d001d126e29494f888cb05cc020810b00fa018424d82930e1a1c2439286fd029a024c28b846708c90c4634183108ca308bca7d433d89c60fb20f7c1ef0ca10a2e3ed828b0679194e0088b3e8ca3004459c421d8b2a174c0568b59251631ec1768697043a1f1a31cc6a7015a0cc2315d1d51375184632384bc81372f8404d8bd48aa3145c2a8460d8c123ec2090c12114d5179e4308555295d16e60fd8d1a86af0bb41ac9688864b160c3509330860b42142908ec684ff047c27986b104df1db43e2827e827309bc09c8ecf19590b8e303930284ff0c2433295b284d318a4adf4139827232bc2ca80d5196a224c1348bf904fe0c1465882e303fe461c5a786192b010b8e09c8caf0b2a035465a889304d22fe413f830519620b8c54c430586ae1a1c59842e38b2a035465a826917f209fc308938317121864385953503f620c441b87810f2655aa13fc2690b2a30dc50b8139195e09fc17181ff06090b8e1348bf905de49fc3b5877705c50c1636e8a9885c704e42ca80d5196a224c19782e32cbe566c90c8b8901fe0d4c916970884d3165406a8cb504d230dc182860517120d641928a9903fe5792192cc3f15364e0a182c13904fe32ba134c139195e09a4659889104ff17446584269860a026a09cc13904d109be0088b0c84d309bc1348af8827309bc656813901aa32d434186192a0630dc90188312a6a2e22137c27f0b2a16a42f39113153209a4658827f1966540c61b8011161a2e2434385a904de47742c185a30c26004413f8cb30d4257bc769822722262c345c4868b0272247cb548f59193228341f2914d2bfa596c01a81150b7109be3fb86f90fe2491c15d8011161a07ecabc95b90ee232d43a89029233209bc11e822f047249ac77f8eca84ff2e24340801129f6257458642698c4e04e609c8cb11dce4764306862b0b1600445868cad1712285c9ce827e827318ac65981390bba32b209cc011161a2e24176813910221db474a830682733a6c3158cb30c7200445868a9910c22e248ec94af0d4632d417697cb04964ecca7d95cb03f608bc118821b060e1dc43b587510eee09a4192864902723be231cd1130c8a2be4315c183195a18ac65a858b00222c34a81951d186e47649bb8ee71712182c65895bb153118ae49180d483074334a9140658ce647d43399079290a18ac264867b0cee1a3427185072bf226342e29303056219cc83c94850cf61a344c681d50996131c0c18065033a5ee429f80d50bde4bb2315d50109c63ba205fc019017d188ebeb857285a3033406e82d08c2f4bd451a460f940e06dc8ca8c6e85f74f6427384eb09960bea2ffd24b1aa1173e00883308b3707a40088218861b0d9418685b483c74f0c33c81e28af32884201455b8d0e52a2074c0e91f9d151e2078bea8a8703dc8dd92a304be119cbb843cd90560f322a0c1a10346514228ed48507d2544c32144e59d0224ec2728ebb027a3a12272c93b166639ca269d2b30ab50f4e1e9898c899b10cc20c8efc86d306141b4818288e7006c27242a5854a47ea236cfdf1d7204c481e445b8812101c0668e4488af4caca2386ce883f00bc1edc01b04310f4e25285768413283c1048a46875f13c441d4369833a36f219bc26522290c9e29a972721050c4e0da8a2c86231a143438b2a85bb32ec24142d18c0a18b43294121955e04844e4429f83fe2da214ad7ad0add0a2e000885b04ce3fda129d65909d1091630480cd08ae3ec20f7cb5f0ba22d6a0e1c3e70a7d06e66698cde82bf21642e340a7814e0f5c83140c38a060a2a005c15f0016023c16c90650626030a0afc00b0c12023c2ca815f204e174c5c695b705a24e5460084ed0c3218ac7d2853529d2487c56a95930af1057e008800b015a182404786a70b2a057ca9d93050bc2174c1689395038623a40dc833104a6162c83a8627099a07bca2188290ce6091421d877c84a715441b8847320ae45020e1ce5919221944976415f8d4e114405686a70b2a002c26a82d10ba6070ca4281b100220cc4047850f1e32057c83a86271dce564432c853917ee0adcba8929118bd070e3538451015a1a9c2ca800b0bc213542e9801106621914233808f02da143c78c915b216a480407a88190f26057c2c590750c4e3b9cac8865922c61e2422b82b7170e12442a884bd22c21efc3de85630fba1cd430f818703820a7c1be415f8386057c1b88d748387154482b916081535aac1f64099814a543a005c3451242023c04c800b26964ffc0e280c308ae1b9c61d825320c9002e00585950bc2246a005c0ad0d4e)) (q (ReplayFast.packedGroup 6 0x43c87d82b9213e158c247842301c601040ba810121e2002494480928013002487b80cd08ce11ac94390f48013043c01f867b0a2e14b4082803f001205b408a80c902c60d1c875807f068643bc14b810f21f6066c01c8ecd01fe03a201cd0f7021e43ec247842300721e9a004c03f0012041c84f4009807e00248778f2300b30164824410188de4a248dc4009821e43ec87b81b1027e3dec01f80c900124bdc1bd90ed020233e408881288013043c87d818f21ee158c03d848f0846038c39987370faa1f0429e84bb0d7e11ac87e90f50bee0a5c00487e900c243ca09fd0f7021e43ec247803f01c603e407e80fb1d9a43b484f805b027e3c8c877837b05224bdc39987550a7504fe07d80f919f1043e087846481d303a484f410f8572427c07c8f7b01d2043c87890f701f23dec237810121da04fc01f82b9213e062c21191b90df61c1438f87c1032643f40c08f23068616dc82489252111060608090ed027e0ae484f90ef07220dec4ff413f857204fc23280f9030104fe232816d021e43c401f82b9213e062c33c8675084643dc07180c91c16040407c90ed1ef6011423791b9027e1c0438187050e6a1d9c3e0819321fa18ac877837b0522070416184b11d321e04411410f807e0ae484f818b084643dc07185251d9a040407c90ed1ef601ec2a390f90a4210f48798061091a03a40878ff102fa010409f80910df607743f490ef052626ec87e410f8572427c2928ecd01f23dec2a390f901d210f4080803f08460634791810f20910636876909f21de0e44958418b831a062c8778f232091151e15c909f007e19e433a80c91c1604dc74c90488a4b01ac232c2b9007e19e433a80c91c163a6467c42b9807e041e33c86750192382c07f81071d9905c60b98ff0820f3a640839048827f00fc33c86750cf6032c705825f04c6450c875410f821203fc02c909e82133b34083c1311fe101660978ff0807f00fc766805921f204fc7f8403f81f203fc7bd909f007e03a60ba8ff0807f03e47bd90f7007e43c4237805921f203fc84f8565020243b421180e323721c143e0864d098100fe01f907f21e500fe07c8f7b00f603fc84f810121da016487c803f21ee038c07490f10212119c23590f507465f5c24d8517211205c40c4810f029a041c08692932091043e24680610aca1ca4392871f0f821c34399891505720702084d0f701fe427c02c90f925f21ee437e80f91ef603fc084909e81d303fc84f80f91ef643dc23792f90f76498c7f94059a1ee038c07490f30efa3dec02c810101fe43b484f846521e211bc326810f0a8d119602c80ff213e0404876877d1ef601ec87b80e921e61234030803f01c60334292846708d643d41d197d70936145c84481891fe23bac232872521fa1c342fb89068a4b016408090ed0efa3dec87b80e921e6123421180e30a4a433c98d87050f82193425e452580b210f408090ed0efa3dec07490f3007e108c87b852501aa167c326865b1961149607f909f21ee123421180e3180a157408784ba80b31df47bd90f701d243cc246803f019a032c0628ecd0e46427c58c90ed00b21df47668f7b08461c4c01f877d1ef643dc23790f1018a03340658723213e2c6487684230f76149425b92d306ea35bc6584525a1ee03a4879848d0846383a227c79f1d4107761a9837b1cda0e4447c40e981d204163888f7a81d3382c066803f0a4243c421190f701c611bc07490ed0206077412790fd020a5eccb3a90f50d8e242432291c6849f12443084105a1e243dc237808b007e108c0718e0b26c2041487a848b0976157431a8c0483bb427c087c7b90dfa0422082ca6f20f503a601f852121e243dc237808b1c16033421182b70c9a03a421d8ecd020a01642b891d30926124487a90fd2f6614949b040e9a656263465885bd0cb1016621190f701c63bfc326929c807f00fc87b90fb0ac6427c07f8103048d00fe87d805921e61c447bd844f213e03fc074803f21e903a607f8ecd00721cec87b848f08464f6c08190ed01fe3b3403d806121ee123c21180e3019211bc2fb90f121d60a34074926f0ea61c249ef81952092503484440e984c60a34030824f283207748678f970e2603a40ca81992112043c824444f80f6018487b8423089e1dfc38b8ecd02021934876444f8e7643dc24784230e2e3b3408090ed051a43ac22787bb24c617dc7d990f48e7743f439d90ed0202040c398473b80f6018487b848f0846038c14990470f6e1fa43aa81990ee11c4607e80f9048d114e7668453219d016687d871100b243d439d8f7b01fa1d2239dd0fb0e22016487a873b1d9a04043a4d0ed05260a343a490fc8e7743dc247878321da040c39d47838846113c3dd87138dea3bfa02cd0f7091e1c4c3dd87b90dea1eb437e805921da03f40818f7b213e11ac0844059884643dc148828d21de43ac3be8f7b00b243c477f907f1d9901664c191b90a2e146c0b6805921111df607c80fb0e611c4e21190f701c612ec2358f7b01fa383c8764711a1ee43ec247842300123dec07c80fd01f643b47078ecd00b643dc24780e30f6e1d5467c853ba81e4222227c4231c1e43da004d0f721f6123c21180e300f60024824805d03321fa438887b70fbe12ec233846b21ea155428b853a801343dc87d848f0846038c06680cb018a002484f80ff0e263b34876803900de) (q (ReplayFast.packedGroup 6 0x3647b1810302ea51040d087d3032a223488081d0832b068406c8545094606462f981d082eb040c2a286d30daa19cc153852b094605d20c5c0d90a8a57ec0c581032e4635b410a418b81b215140c5852f0a5619cc369940b2651062e2a2818b01b21b5444686732f52502c74d418d81be3ebc0ad889c83173d8c2a284a30c7a1b9c1d985850bda05d42b980ff030222fc2849080831326cc4e641818022036491d41759ec61514843806d0f625ea206ccf630a8a0364bbd81c71bde073c070863d0da905ce2eb85db19610366bbd80dd0a8a03640e68461186905c645e830682df4b646a7416386e62c2a0a6c1f70fc504fe34387388253119c00b41258b0a5e8a087c6a120f1042e28493f8821312b475b4107884204e2082d75b0b4502d61b881390f6a02d2080c3890b9d03e60e781c7067626b407040f593b60002077c11d02362b82075d48d02f903a60d789b8817b52340c240b5899a45ac2108f0080c30cec03040ab8c0e18dc77440938b06168484a8ec680c3160c30383fb2886168a02cc05507d6141c48840338066007c10c404db04e07ba025c0ef073501261ac88fc808f443c2d991908083109c09c403f886604e201cc01b06024f0c055401584ce0a4c324841480270bb47f78f56801343dc00a80130082427c7058049008e012c766804d00120054020909f0092011c0e8803f016a02f41bc8e0b0026012c01c90f304be1aec415827d21da0afc2294047802a004c023948d26ea1d0435a80c31e2200442948ff0808f0104023909e807f012400a80130082427c70581c700963b3401f804dab4a3fc400d81310252412201fce0b002600540258ecd01e20de401c90f3091a018441586bb219e09e413e803e80974dd48d987408093005401c90f300c2004c020909f0012074c0ea8187033a068c0d08379211243ec877807d00921d049a4825f263243b2024c041213e002400a81d3008f067c0849048802b010484f8ff1002a013201fd0ed247243aa00ac0130082427c7f8817b2112042c0b6803921e612340048e0b291a012c2068049209204cc87c803f21e200542ae857121f61aec7508edb24c6146c3dd90f51c1e11eca0390ec802b00e487980610012004c020909f1fe201640249049026643e401f90f1072e012c0bd9089032201f4a46840d091a042c00a804702da38240ec972d034243ec8778ea10f421e9439087990db61c54a15814d2682539c1e0858105ee049428c81e5063a199a02cc013291a103402580410072382c02c86bb25be501a02cd09f06f20044879848d00c243b407b864d00b243f48ab86590b9216c43b087690fee1eac2f2821d0bd101660bd824121da03dc7f89089021605b4705838b079a475423390fb032a024a01cc0130082427c02c948d087643e47f88133007101667f88041213e01367668131007304b4824401380924124009803921f1004e00990f100924124004803f02110126020812d213d00e60998ff0802710947bd846f008a0ed400980490072013404490f509020e641df8011020e221a026c2b71d9a016c237804501d6010484f8e0902020a649ed86f30df21bd42ae86fd0f8246e43ff84bd02da097c32287a3208a061c87789b708ee46da01cc0131d9a3dec3ce80388093004c76690ed1ef61c4c23786ff0f5e1eec3ff819304c643f487585f70c3a43d2009cf7b08de011402c8019009a433c7f8859901ea0124876931b206a1bfc00984da809311bc0228041213e040402480e921e61e6c21d83c509ae43e207ac59908de0114020909f00125c2408080e90e7e1e6ca7380f5078903a623780eb0082427c37f87bb237212ec0b681730aba0e7c844404988de01141cb80490781016600480771ef611bc02280eb00b208ec867859901d243f4323824f0f76498c3cd87f308220f142f590f309f210ec87c40e98082427c010800900ee01640808f7b0476433c07490890b3201ac23780451c1234cc87d80f90209041e08f8ff0820b11bc07586ff0f7646e425d81732406157c38c81448203124424790fd1a6643ea074c0210082427c004819d01d212242488c3b1f9a44cc6b690fc81d31664237804501d603a48dc86ff01f31cfc3cd94e7078a3fc407ac013023e0812074c041213e0674004816d03a6157425d87bb1fe21e6c08e83c480b300447bd846f008a0ed40758041213e002487682410c9a0164844819d01d212f43dc86fd237202540b6825f04c6074c8758fad0b364f842d58ff081d31244246848b091e43f487990f521f60ea424d85ed090d0166326802108de03ac020909f001201641108193098212f487a90fd0aba1224247806d21f643bc29c8ca9055a05b400190ea80b31ee437e81712371010602080588093113c3cb40158012119c057825f009208eca2a8015219e43ac1dd83bd03c21b5a024d0ed048219342a18275120d005611d9455219e43ac024859903c20052049c07d21da09043268543097a0a4414687b921de43ac39081e904ea4bcc8f54041a81e1c5c7668ff1027a43e474580090256006c03b843b21e6018487b848d01ea10340188029005e00fc87890891fe2042c0b7818921f6158c0808f7b00824974877404180fa0d4c8e48f8721da43ac15082733072332c12e403f887a013c8d4823b2e1100e637c8efe80130ae40048f7b01f21cc2004cff121ee) (ReplayFast.packedGroup 6 0xd0e32280d502e6110a091cd3f04fe048c19e80d504fe004421582251715048e7678d3f068635ac69f85d70246359a1aac5d71acd0d0e05685d11aaa048e35186352ff224cc368812306ca20a219ec011166909fe19e83430d3e1abc62a8011166a1a7cac28d030d3e09fc69a4343867a004464d8b0e867b5ab409c426f823e09ba19dc26304ce434a132c33b04ca099c70b433b9bf2098c6fd431f9e9e264c13290d6861b0e3c97742cd885a04e2164c2c9225219348af42c98c8e1924891427784ee166a150c68104f909b62d9915484bb0cec1bb80e0842b34440568d172a06076e2e88d12837f175409c40bb8d0e55da05cc6b904ba112c00e87272c8901fe1b2830d04ae556ca79809d069a06a41b9407d854204e203dc47d030900361b78811059a01f400680b9234a175c2f1896f00f601fc05d88ab10c645f4a9780ab155102ee05d807f00f65c8c43e40bb842a02e41b7807f29f607ec03d800d00fa20c41ac95350c3219247de931506ad01fe03d800d059a085405c836f0bae25bc2ee807d106221c445581db2afa269203dc00d059a085405c836f0bae25bc2ee878d05765c041be835300f625dc4d2407b859a08541b7878d0172003415d837d06a65c0403d807f27461d642eb896f040a25dc19e40b9801a0854008888101722324b9183f110bd02e600685dd05990036460836f10620b3410a83790d4e06fc1ac95350c3200342d485af04da3a6c8ce85cf001100361b78811042a0b348d2878d0ef2003405d80b90c3e1fec93b92c705920c7a136c2cd06de1de42e985af28020d0a0dfc2cd037e25bc2e9835504da60144d2426dae460dec136980510f90deec02833c84db09b4a7d4355859a06fc4b785d30022268459e972329f621e4136c1fb04d906fe166836f0ef20d544da80112ff22cf410d81be86ab01f430287072d7221f419e83552bf626921a1c011113508561668901015a08544b3426d80f601fc1a14215859a240400880ad04da0854460426d913653ec0fd821110ba0b34340807b00fe09b21b7c6e505990d5e008885c86ab01ec03f963c86871d6cabc433d802222b2166c2cd12f10c8615d86de863b047c1ab4307823e341217cd7b322ad0bde9e1825706020d341b68162859b004434484710d7501f600888e1111e01f403f9398857b002c346972102d207dc2ca85e1123630042e98a9e8017002c0fb81690b2a174c2f08a9d1236330c38388e880170b342788899059a07dc00585950bc20af417c42cd8bc207dc0b48595123623a454b85d30e0e32820fbc0ad03ee584c75f8c568587004457d41f7811e02b40b486a703ee0b0c1668a71176a173c90a84ff037a2b8cbb0902b1dc50b360fb8169059a23642ee8ab8859b1a5c04780ad03ee1a3435385cf242a1774a608b551f862cf2161c1f702d20b0c8e18a82858705a41618a71176a5a4440884ff16d6174c90085dd177e2ee41dc922e858705a434086972d221adc2e987790ff907de00581690ba617740fb81b91546182c66f8ce51736339c00896b90e0e2c6c6758321180d07de2ee85d3058605a41668c091a162e9c552860506aa00440fb8b24859b0b0c353868107760b3435b8b170f0a2eac2789025233e3d1c6a142cd8776147c58b42c385860eec35382cd162e13c481287071a850b360b48aa9162d0b0e0b48d091a161c1c55242bd89e25b420b4c0110ba6177415e82bf180205a215fd5d917710af62ee85d3167a300459d4169abb22eea052c60908fe121c05281688573377c6ea864b1bc50ace7948b36834b0694236427d8d6e1dd413e9579304d075eb0e81d682d302240b442ad8bfa3d6c30042ab9bae1aea153c12d1d1615d2152c4fd097249a2077c0ef13ca047c4e542a1a3ce5c2c217429787f2100a146c7d308b10a0e03b804f09d1052e0ae814a829b05341a8427da51617742d3415d879205746a5427995566044c0942758a961b24bc64273854e0a92127c5412f7109061558a8b1379088e0d28433084a12a473d4221a06e3ad40988fd8843b047cab441e1851a078494742158d020892102d4fb23e2558a0fbc68710ea257c35b82b703f61e1498e82828317160c0c5419ba40620c43c688250ef60d64ae0837f057a066a0f7c1f70d6107961da93b483bb3dd47ab41d9874a0cf20e9c111025500b68df802c804b170c01241d18a960b320e7c68b2571071e03a931e83871d5c0e0ce9b049646620cfce952b71066e1769535123218c467e849d031e410a0cac59107d1024e3508607093e024a0c5c6a11da616920c0ce971071018631a86a329fe01820bad57108924f5a058c0b10a8a019a058c0b12ef5038e0718a131495038e2ea85d9149903668ac81388163036461c81810162151436a86d30ce65ea40ce8f6306e502c60c085450da619ccbd4940f0daa14ac2fb97b328a200440c5817501b2038c0e580ff01f60cc4058840d2a120634000900b1ff23ffc73b8fab201e401c03d848f051a0664111418d93b6023c4234181831605d42a2818d0196072c2b980ff030222fc284932f01aa0ecc0e14191802248ea0c6c1a101b23d8c2a2818d00da0acc251819106dd06360d08353031605d40c682af06d61514ac4801101b20cc444686732f52051c29597b30482455c0fd8d55009a07cc19a418d8a8a223433997a901b23d8c0c680e082eb))))) (q (q (q (ReplayFast.packedGroup 6 0x2ae7718b3c805700ac055806103fa5c8c0ae40ab805602ac2ee8011167a2ca45dd40ab9d9e11d2015c02b0232244c05880610c521c3c845860504ea1b3c310854b2816198c0e589730cad00ae047847525b204fc0158159002257ec59e85850c0e005c0fd86811dd2175c05583b514d22c840ba89d682b3023c00b81fb002201843408a671602275458f8e89056e0aec1ba8b3c80571a04015816f002e07ec46b808f176d00ae047801703f61a0401593dd175900ae030801703f604fc05886812bf63ba4055816b04961adc412875f040a23fc2eb8bb0803300ac00c983d043104fe08c813f0e1e422c31481d10d9d04feb91801100c21a9c0fe82792c9a609a08cc13f0232004435181592bf62cf42eb802c82b304fc08c86a300226014c13413f82ce046608c813f09f2056408c416fa9f607ec11294c513cd046608c860726cd046634f811901625d3c3518d550d222ef443f8d4e827f1a7c686816f023204fcafd80b100221a7ca8286a300c206e4a7d81fb1dd205ac12588250dc647c43a888ff0bae49ec59e41b9827e57ec33886a3032b432c0b9cca302e6178c694416f827e19c4bf9413f8d461a7cc028278823304fc08c815980221a7ca82938e827f04fc0ac816f0d3e2ef20b7c1670d3e0464686819505da59ca09fc1670d3e0464ba7816f1a1a065426c87cb027d065667483b507763ba46a7416f8d3e5d3c0b386a31aaa1a445de887f02dd059e34f865282b319c433987890d8e4eea08cc69f08a103e60dc8ce8818f133c26240b985f22182053cf4f063e3dcc7c240a190920002030c0610c0e515c030c061015a2eda030c697015a01841df408d930e4232030c0ad00c25afc89a4061815a023403080b90142258c05386350c7618f407c80c7067e0462063c0610172023405680a112c6029c31a80f90c7a18ec35e840d00fe470c0ac8ca7018d05669a58119a0762d8a053c963015a023403086bd0172103403f81592386182c12a8ca7018e53949a5874d014e1aec0b392d5023200d2063c6a7002206341d880c7304e3a7c19a41598142258c0ac801703f60cb400882a082b30284046833f015a258c05c80610c12091410680f90af640ec2b98def26ce413207cc0110d7a103403f86a709da140c0c680c729021f343ba954f304d031e353827881430044056808d014220fc921925f1672303cbc38a2e8143023405c8061062a02b40088681104a47c4c1385a71eb24702046c36512ee031c1b2961f00c200440569243011a5fdc621961105c20b3c33a86712f0603847fe8cf50142096c0b283db002d023607c80c706ca01840088455002e107c11c822f032a0ad40b2808d0a92558207cc0ad077d031e1b285b4817302e406386a7224d031e05c86a706ea008a05cc63501721a8c03080c70da102e60ac89ad0d4618d4330858d108603e405c8393045e101400b40b985960b6c05c415980c20ce40308977018f0d9410683b08173152c7644061b00a031c05c80610d4e00440ac91c30319056606380b900c202c4353801102b23c940c64159818e018405c801703f60044353818d05421a8c58940c781720f0429a83bd00c202c400880ad2d7e497c9008811102e1db43f382b32a9e48ac4ea40b9878202c405c854f00c251fc056925f04ba48f2062c38f071a1d3c89940b98782031c1de80b1018a032c0e482e1071e1b341b786cb0d72182c1ad80b90a4e05640fa86032df222ca05cc60b0be202e4301436f87820724170838f0d9a02c435d866b0bf60d6e1ad817e818f153c2a680b106de117430492df0c7a3c3c06380e0878302b403080b100ce22121dfd25f21190ef603080b106ca1cbc1de863502b90ef61b280ad00c202c439780110da20dbc3519101002e609c2d381fb24be5552030d4fb04220ef403080b10af90186030923c877b53ec34583bd26164fba1dec0b10d4e45f428943b98a661b121d9c02d0a16250a023c0470b5e16b488443a989263bb21c8cb371f92423427d921b22fa2c52016c01116760afcbdf8bb905da0afc6aa802d1f86482c8eb9720860354d448c849d06b20bb43c987750dda0df41bf957919fa03cc0c78390857f0c046a5801116760afc55b430180220c0459d439f9a8625ac69c80b11aae24641ac8f7f2a6a12741be80f3031e0a4c1cc43018d0e08945dc41cf86320c040e7439b846e062a1a8c3510f2220e20cdd20b0cca4fa2006c00d033502de00680b687330034b58405f801a017a1c8c00d20850e2600687e886f700349264377ac6e5c921b7c6dd25bd070625b864f0dc653ec30c875103f607021abd8010d7212821aac537176907de35e980503ed069e0d381a928a109fe489902704eb4b9413a8fcc842b06d451541f79a76177c03f4123a23a34fa03fcd3f00fe048a0cad7832949048ec028d3a80ff048cb918d3f024609fc03f81951a7e17740fe8354832b34dc0fb80d480ff01fc19e91c32e465b3405686a9042901fe32283652c3e0d9403f88ab032909fe69f827f1a79048e69f827f024634f21a1c5851dd2432c94341239a7e048c19e8ab106860dbc1ab85dd0c6a0d521abd4fb03f616147748635219605ac125835686df17741b78c6317860aec2eb8d672ff2086c2bf935128010dbea7d858510c23a6c0fd90cb0aaa092c499835786ae175c5e24357840a1d642eb919918c9) (ReplayFast.packedGroup 6 0x5c34586690d121a34347804b04ce04847eb85f91ba505f66d285991b5d05d608082651b8636fc1308dc08283040412141199bba16cc6e841138c72329a080c1010d121a340be81410272046408984a7261a06b46d741418226040408c95f7003e468a08cc19102fa0404345866b0cd21a242e5802305b205046d88e41047605d408c4141820205f409c8419028236d20c8c17d0321044e0be8113032308d41198dac82270644080868b0d121ae408985150045044e0c88113020204e434586890046240c16c8d550bc22b2a0c8d5a30d7219ac08091d90bf505f60c881010d7247640ca817d08f10656345868d02020f9c0ca41918d1a040409c8689086a10842888e428227040409c868b0cd619a4346868f04be044c019823b2b5e08b4afc8407032106b621485111b6d065608081390d121a344a88511085a38fa0c8c191299636c20c8c413084236ba089c1950226050611f8e30822706540898141020204e40c88db50333108472041958226050412f8101027205d44788191820204e4344868d11f6209a0bac1010d725dc40ba91d902fb23ec23f4175847e38bc0808173883204e20a0c10102721a2c34686b91b9205046e283e708f2120c6e383a308360fb40278d9c8283040409fc4250271044e045810102721a2c34686b9027e046423c83e7028205bc0898dae82df10b40b3c4251b690506345868d02021ae4045813f023211e41f381390d1208fc7168429084a1444724411982721a2c34686b91c8210942198e3b023236c209fc10102721084045810102721a2c34686b90826106471e8db502330f9c23983e3009e0b72080c101010e1ae433580890c01040634586890d1a1a3c0808119047e059c0c68dcd1b3e04d40a0813f1bc2143c745857682cf040408c823f02ce368c0b7940f22e236820b7c10102fd05ae2d9802c82cf04040b38dcd02fe04c4a078de482cf040409a813b02fe503c6e5416386f2173a08cc101020619ac33482350012046471785b30b9600b208cc6890d1a10ec9618e32820737b435c8dad02760aaa080c1010232040a0acc68b0d12052a08cc6690cda03740d1819d051a38d42968119038a0562081c66b0d725d7c34481030d1619a407082d1093e052a080c6890201056634586891fd60af42ff41198d161a2434686b90d1e046209fc68b0d121a34347818d1b9504660c682aa822710cc71e4105a4061adc418830081f31a0c35b877524061de47ab8359278a04bc90340d5823e066a055c377166d02a634396e3001902960cc837a8147360ca55408d9eb21f94152402b803a028c046802b014a601405440a5814600ac00e808f011a029426a815901460074047808d10f50296008806101460074046802b300a023c0528b2b167a2c7c79683ae814b1a9c05240a9811e35ec2eb8d78814b47049d78278814753ec0fd80a50146059a052c08d014a536c84640a599e63ba2051c0a304b6007408c85852c0a06b4105801681471a9c01582690b0a0464303983d0d1602340518e9b265218ec08285a12a520ed464891bf0cfa3d342618f8f0686504490088110f8a13640ca40a3a9f607ec008808d04d2028c01586a728223b8c05585d70721028e04691bf003a095c353802b0c0e161434094fb03f6168486583b5211a2aa407c81750c2d023608c84ab0c6a218404691d9295d02361fd86070c6a1dcc030937b2a5e42140f485e707ba073c5fd401d8056002c046801d29f5027e17f834e803b027c00e816f013a00440f5881d0432029401880a2814b027c0b7801d03d600ac40e8609290e0184665836d2c1d028e1e780a4813f0074c02816f013a0464008809f03f600640f584ab0d1616143038217014602a4018858701aa0e8449981730a02178c05540d59dd212aa054c119005605bc008809d013e006400e81eb09561a2c2c282170146167430380610d4e332c7338c9106da19f4089832b0b2e3d941b980a92ee203f40c840a982fa03fc2e7850f08a23bd2051c45f19223d3204fd4fb0955007604f801d0133085ca7d401d803a05bc0a9815b0056601434081190146035490188110132019c2a983ff11e50266005924302b2480200ec09f003e00740b7815302ae056c0159805013a018435380991a3e04fc02783d7015205ac0dc825906d6058a0dcc01f07ae02a402791cb0b9e09220b5c0610c7a18d48e58834827f02640a98061027e5aaa0b1c16328490266304809882c719e4839409f82de055c04298050d020044459809f03f6058c16f863525be1a2c13e4163813e02140b7815702b604640b18e671dd21a2c92c834702d505ce01598050d7a01fc65885d71dd205cc5c981e51985058e015800b300a05bc04e80110b36086417f835702c5027e0b7815b0056002cc0294fb013e028c06a836702c7490c0ac908c8147002c2f18bd51ad235ec69183b72769027e030980502de0274a7d808502ae22cc0a986a705be18f431a8373013e0c5c01180750321027612b860b013a0a1c4fc82d7041e028c0f1808905ed028e12b860b013a0a1c10789f905ae02140b1409d8106027405182f702c7055c0a9816282df00ac005816f011b5afc046416f82325c8ca7d820b02de06e499d82fc83730fec91e416f83f6059e01580110a3e257c1e141598d4e0564bda85d71af5056635384f104f104fe0bd97b900ad)) (q (ReplayFast.packedGroup 6 0x1421c805b0122040435c865b0d121a3426b806f1a5e37ec3268e008123040435c865b0076387471e864d306901be34586890d1a135c2cc8d2480b7040435c865b0d161a247128e031c9238fc32685991b1d012e1378718807b1a2401d868b007a376c2b38dce807b00140078237000200ec33586690d1210e42e581191aa9000601e81390076003c00281010d161a2434686b90d1e08f4a4680bd0512276c07a8dcf1baa099c11b800105ea3c2201ec03b001e001434586890d1a1ae434780ff047a01dc05f948d009e00044ed86e1033a18b4158802280031ae408082890d161a246e78dd51bb600042cc8267159900ee007803b036200f4346802b000a01ac345868f0c72012c6938b5717b2047c0a2871d2bcd01563ec814a807b4f54025800e807700f401d800f000a040401080750c660c3201ec03d007614d4346802b0c321a2c09c91d729d2178c2f085930c4e364201ec03d001e3784025c68b0d1a1a3c089403d807614d4007861909da53a408086b90cb61a34015868b0d1e37546ef864d012100ee2bb86890d1a143c00785770076040434586b91c4a39246fa865b0c9a06b46bd400f8d121a34007850f1c6600ee344868d08a1003e002868b0d1a38c40078139084a106471698191c5d003e20681011c3238c407b803b0aba001434586890c9a00f421d843d1c5e38b4246824d097e00243dd823124c637f41fa85990b52003c6c7403d82023864718864d004200ec00286890d7215ec81d8e330ae603fc2918633071638ac91f8f4b0562289a002c00500770404c1440078c921a92002c005009600f4003803b0c9a04ec6f9403b800a00f43268dde800f00ec02a86890d1a377c003850f08a2392201dc0050c9a00f2003c68b0d121a3434785cf039a0632002c101000e091c04a86890d1e2cf4080804b3046016c01e80070d16025c14792ef06f20e3c162809b06a61d9417686f524ee4d8c037800500766084185869d0ed61ddc19181351b99025e08098231c224bbc6f5810106f20e3cc1780b700de1bdc37c87670f820b149e7880d0182385470984bf0c661b342ae8c04812b0404025982300b600f4003868b0d121a3c02a809506f20e1404d809704be02847068291058a1d9437a806f016f00ec6e840a18d161a3c14782c50eca1bd49b1806f0076373c6ec841f0636049c6e540978202608c16387650dea01bc01d8dd11bb20c6c0968dca812b1a242e780558202001c123404b9b3e1a3c02a8b3d0d1a19fc02584ed306a00ac75e811f1a61024631c8d908097012c02d84470271015601e864d1b69012e6da803d0c9a00f402580550122367404a80071b4e0a3c6da80f700b61a2c34682c10ec61da437e87c1012e081c050846708d63e547cb8db28143040435c809100b636d401e80f70096367402a8095000e369c14782c10ec61bf43b487c1012e0a148208193091636e42fb8db2812f1a243478b3d0d161a349328aad15ae119c04b93af09810256345825f04c6166c6d44091812236d44868db30916012c01e80071b4e0a3c07b805b0d161a3432690410582119c3b2891124c60e846d885b32f9d0246486804b00aa1a2c35c868f04be055202dc0070202090c206868b0d1a016c0488daf1b6a56bc1d084191b6102460b3805b8866016c0b78e3c80b710cc20681990d161a340038101170a4a6a025c0070281002e346868b07ce1ae4005403d8202388c6d580071c0e608c01e86f100b604046ea81311bce497470d829b016e3a2c713403d820200f4037803b1ba900f608082991c3a1a2c34686b9081a106c1f38e1f001723ec23c400782b2002c0808007045e3862005c00b0202001c6d58e23086616a46fd8e570dee09243fa81b8801704040038dab1c4610cc09c80f10b521a2434686b90c8e38a42e08e1f0882111424684ed001608bc4c88dfb1cae00f437886f30dd21e7c37e873d1c422004486839d1b860a242fb81750406080404a80910bba54342b0400b82023864003c5a90242001c324864d1c9617047188e41084204e4220810130461ae41178195007a4d8c37486f31c8e1bf44868dc905124c6c3a2846702da012a003c1210b5205f420680a10526002c11781b90202608c2d487f10fee1e7c37c806f26c6001c0ca8e05100217046ff400b81420a4c2d4812102fa10341148e31001638dc3f887f70b821e7c37c8e2f1ca6001c40040a18b5204840be840d044e08a43478b3d0202608c3458191032a058c124800b0fe61fdc3b286f90582394c77f825f00760282005c40d004216a4334868d0d7217942f4808f0016127c373810282c7103408098230d12058c0dcc5e90bca06b6347863882c71fcc3b2816305890656700822f1c61064601e856d20961bdc0ff897a82fb1a2c346813902de10842198e411c7a4a6c2e083e711f6015472584671b9205f470041218d161a346da864d024204e40b784191b5e36c41f388fb253617042338d9d00aa36e46d2817d85263da2090c68f1b6a193459e80f70b52086c345868d081a04840be802b2dfe06442f28bd51b221fcc9008765101e20648d587770602500414882c4832302b49778dac82fb36dc2068db50c9a040434586890d721a3c2f48d8f0fe21e7c6d6822f1b4a05f4b798437051236c448697cf1b650486344868d11d5003e335868d0d7200ac00790188097) (q (ReplayFast.packedGroup 6 0x1e3c1bf8e9513e604dcaaa404986b234f434b9723002202340cf8a652c1a0124a7d878d0c3207ec0e1408dae46004415d8a65040a20cc324953481173b3c69b80ad1a79001e303983d1a7a34fc340800f1dd253ec2f195cd03f604e4954865d01160d4c412824b000e08148db8a72811716143039329055a0e8c7744075896a04e2037c3590ed61db48d5878d12323cec1bf403d844a2de2007c075011a04e4007803d109601ba01ec095007a022c00796cd012228ec50f84f90141024604a8091001e023403f964d2bb62ea204ac00f002227442b58b268117023c007c00f18aa2ecc04d8a2b036a023409c8075012a5bac03f80112bb60d64045409b945606d404a808d00fe02dcaed809b01772f0cafd8bc6816f023409c80750a1201fc0088ae523f215ca04dc08d00fe28acaed8a2b0236025c05d8a72812f0004b904095811a01fc008800f148231a45a495db1791023604a8d3d012e023408d96cd0a02023c05b81b50b9a3ce4948920105525e1cbc281fb1022205c17882f302521cac38d8143206a065c04d8176816f5b340078c6301433a542e6408d802202545a496cd0a020234900409ba49e053a04bc09514825b3400885011f86274204aca2b01220cf404a8bb32bb6048a04ac095001e085462a4095867a01d4282803d09da340c1378719028a2ecc176842d09c1022e7dc8b4480eb004403a95fb0122022c4e88b37168606ec34181f71a7e55b4572408b812201d404595fb012a1af40fb869f00fe28ec6af8bc309fa3e9c7ac409594562ecc69f95db0123003c5bc8a010022333457e408b80ea003c0458c6118d201bc007801115fa28049d78c4d024a53ec09c81fb09f655545bc408b811634d2046c42b1041022e69e806f00ea09a469f85850116049409c8a93102e1f9caf184fb14563314670408b80ea09a469f869301160234abf8a1e811b09a4008842b275e3464904408b802227440dd842b00ea01bc57282692ada34fa03acd3b001e31540088b3500ea022c51586870376023469f807f0972178c69e959d2445023634381bb015228a45b3408b80ea004459b8a390d0e046c8ee82b280eb01d40458ccd0679022e03a8bc100222b940078b79178e06ec343808b178648244128bff2d220d4c8f88a730f1a4e5c1c082eb056e05c2045c6872e462ffc539407593d200444e8800f140228fc0548a3f002227440078a010d0e28e403f84b92c05016e276819a80ab00048d9403d8236047c50f400f80b6003c037803d0422005a01ec06f00aa178c77483d50271003e02a807500de004401e842b104a1b8c8f887b30bc604e477494fb0c0e16141da83d5079607ec156824b001e46dcabc864d13a212bc58e4075802201d45328a7313863d0c553407580de0154026c5e3009901be0478d3680ab00f402a806f1ae6023c6b4406f867a00f4037807514822f247a18d1680eb01bc02a833d011e2f0c51d8f431a2101be02a833d00b601840478d3f178628ec34982ed00de26c46af406f80b6015404782d3107e04e42ed8d6680b700f469e4055867a004401e842b2bf608945e3404da2fa04e201ed3f9007a141419e804b976659f4681403d807a04e40088b35176634d4515808d12c634ea01ed3f90a0e0cf468184ed1e6a28aa015cd372bf634ea007c9e914e655c45ce400b8016023c62c400b801e002c01585a90bae1354933402b802e07ec3538011001e16a4340802b27ba0132015d8050017002c04786810056002c00785a90d4e1cb4047800b14a21a5c0088b5705da00f440891a509da2e344d88d7c807b002c0478b5714a21db47ac400f8016023c0078d508057005c0fd801127ba2d5a011c01116ad003e000802d0042004401586a30c6a5fe4499800f0c12182c03386d1002e0c64252836d083e00cc0f38b131d5a1d741a084eb1ea22632007c02d1eca24cc015808f23b2003c51780110d2e2ce41288d40801f02c406185548017004401186a7001e181401e82b70096015410d8fe90c32002c385405585da0adc1ac94cd17d1012e04780230022003c01e82b70cbe2d4201ec64506b2023c34b894900925c043c788130ef6469401e829d28022ce201ec49d0c3e1fec3f985010bc9003e34095c106b2001c0478011001d008e2d483590d2e1a9c008802300925c0430c878f0ef616bca0081510099008e15b80110bae023c4ad800f949a576c59e400b83f61f22002cb7d14ee00140088ae6800b0aec34084df10a60d4c0d88005049609ac0458184800b0d241758853241604f49ea4001800a002c00081010d121a3435c8657004623ac15c981509da11442b9903b00ea003c345843f094a038401e814a801f001400580010872568c08086b90caa008c344868d11d64bf448182370591002e0058001000a19ac334800f046e171a005c1390046002c20e8e2e801704e4011800b085238b2011c00102021ae432a8001000a1a2c33586690d12008c0258e33046e171c0a5404b8002001421d95a302b1008e344868d0a220004002868b0cd619a434480230b8e08dc719403d800219ac33497908077012c0a2400f8002040435c86570d161a240114001800a003c11e8001000a00ec08086b90cb610f421d800f0d1619ac334868900a900ee01d800f02021a2c33586690d121ae432d803d0b96052a01ec237000900ee01e80010076) (ReplayFast.packedGroup 6 0x6941118433084a3ad2000c097223a1424000807100f64cac2a4932100224764019814b133501ee000807100c6447428481390a7e4cac81482332ff101c600085490a96447428480bf00e209cc738407180e24474284902900024cac11b97f880e3447427685090272018ca469029047a01c428280970162001c008807b0142298c55c8ab5154a047c2ec95ef03ba29e2050d5fb156901ee2ef85d515721964317802c80e301c4212814f08320562038c071082644bc87382671f3d01c67d0913104ce43a2031d11d0a12018c28282e307cd018e04b8063019601c430680a100e244742848139012e1824243847f0e8211a2038c063223a142400085710a9204e403880bd0a7e4cac95e814080e34474000857100f601ba031d11d0a0a14244a080010ae215242a580e100c601c403d930280e318249134063a23a004428280630a122504000854b0a92038434f827f0c1204e403880a308d211fa051c5210146211c2ef85aa80e352340388485090d018e88e80010a1204e428295fb0c26018c2909029060a058c11e94fa82c7004405185ab0bb22342031c613223a00042848139012e018c8428741265614fa000c0011dd20004814911d0d3e57ec36980970aee41148e786510486167c0374001a23a5e5c34f86d30a0a1424814800112263d9c997827f07ce156405f8fa502cd000634f86d3223a142428280970162058c2bb9045239e05a4bf7800082d32e1412181d90201058eac481690aee072ca3f816282d3447434f850902d25fbc22b4169a0521a7c369855902cf49e42bb41638a820dca0acd0e504ce3e720aacea30a363c1a071c0e30271053e20c912c82971a7c0a080f50682090c8d891fa828b14fc09c41418d3e004408c41378a1204e400f8131a64214fa063c141018e31640a180c718b204c40a58c57026e31141a28c4d00222cbc57d4137826204dc62b80c718b205140a5d6eb0ba200b20a2c139018e177c62c4137818e316409b81438bbe04e209bc13718be031c62c801115f604c488e8507028504de16180c718b2177c09c8137028731341dd821c826f031c62c96910fc612dc0988507026e2ddcb0b93d9000e04f48e840c7828631340088afb023e031a0a1c60726bd04c662e813118b2004457d804d2c2653ec0fd917d1cfe31320a0c09518b504de2838687128e447462f93d92d1904c62ee85d318b630040164129add600b2093c0b1000d031e77483b52ad1000600080c6824b00048da4123800236ea090c00107a504660008578822700044044103800241da080c0010f8503de0009142804b000401240f580022632079c0010b7d03c6000874681870004be140c18002323a05dc001191902de00081f081430004a26409b800219f204cd587176d024692f9436811b418485f81351e0501fe59f811b146901be00086ba809b3b3c01ec03d0bc204e201ec03d176d012e00095c30f8500f634b81390a024232015c001000a4fb45ea401d80021aec0e6807a8027181c2c48f26800f004c01e801d000e04e401595030bb200b201ec0072a06258c01685d11a7500760088b35000e0074356804a803b004459a800700264fe42838d371a060a7cbdf8ab0802731540088b35009a1af400e825f00de1574048807f002600f405d407f81320244046806f037a013400382ed0d360d6403f87c703f6086c69b86ad03150266048808d00de00743438bc3017657cc0e08b9c812301bc0de801d009a0a7c0ff807f175223640c08bc6811b01bc0de801d009a024414f81ff00fe2ea400e809100de06f402681ff00fe2364046409180de06f400e825f009a02441ac8f7f0f1646ac15f945300550246037855d003a097c02686bd000e2f0c05d8bc5007a1ab4045c5d9027101be003806f012202645e18bc10d5a141409c92db01150266048806f003a01340038099205e357c6b095fb0642358a04cc04d003a024403780991abe57ec6b18e950d2902660878006812301bc04895fb1a6d0246003809b01225bac09c80a101322ea2050c09100de0074026835901425aa43b6878d06fa0aec01540a1800e344496d80931ea9024600e804d0122345468983211751026e0268013178102460488bb28133047c27b819a812301bc02696a90ed61db48d5878d2a6a0e7c30d802a811702ec2ec8bc480df0074026800703fe022c04880950132026c26e81390a1201bc046409b83b6345204cc0950122001c00e81ff009a5bac09c84dd1a2a1a545d4409580024fb2048d02f000d01be037957a811b1654964408b803a07fc026808b1ac61a545e0408b803a07fc5b488d91a0901fe17683590edd01367678d3f03ee34da009c01306b2012634396b480270d644c08d052d52047c3b5876d002646ac3c6953512320df41bf829d031e12740798398807b1a1c1bc8d3f007a50d468c8b2f02f100f65398aa7063a2afa003c00127da001a007c00125bd001e69e8007001e35a404b81691581007604b8ab0801f34f400385dd178600445a1808b18c6178c054807e800f00440458d3d0d02001c01e8afc800f01245e38d3d001e001c026801c800f53ec0fd8049011a5c8c69f809105762d3c0038b6681235c8c539408d80222b92024cd3d013260f40078011009234fc03f801d29f6082c2f18d3d29f607ec5a3955509da32da024cd3d00220d640248b47040a)))) (q (q (ReplayFast.packedGroup 6 0x2dc1a5867b0205016e072896300b6342a0dcc2ef05da2dca02dc0050332047c02d41b3800a48847aa8963033200b40d9967d1e662d920d9c69101ca06643438d0b1a1e2e9c604835d166106b6a3c8d0e835305fc1c982d5281e003c7dd914e833f455c016419992c600140088b3d2a0600b400885d11d9e2ce20cbd503000906561838b36832714dc51640e5800a0cbc0724021800a57ec010417d9eaa0012072c0052a064fe40be850701ca258c0198179167a046c5194191805e107c151402ba3b2100c00e8031005505f6002832f02f9055601f813f02e63c1200ec18f02aa0644166801d1d5106468c0851b212d055601f813f02a9063e0c7803f027e3c320bec00502fa488433984e8831f46141668f1c82fb0014197800527f2141c7aa8ed510d60576b8580d8829702dc1a5405b80b64fe201dc11f00750106b858041226d04e62d486452fc25ecc21b843b227644dc1d4913c8083010489e40c5920a03149739188815329d40548ac8826f47340024127a3b2059a085c53901b64842070c0e1090503a608b814a81a3268c08140c5a3122a542a840af82ba397c803409f820e05cc77940638cf219d42e384a70c49013605b800680570674bea401d9e2e146c78e400ba192431c28d907c800b3b3c0158005001601340ff801d2af1018605b801904a602dcb22400b812e002a028d61d016e0064081809f04a6034465e403d816e04c200ed6fb0009005e01e8011003a00acb0b8016809b004400b403d8216540c197801d006700cc802970b200e05cc8054033827e402a00ec963003a004401e804d2a062344019808b0b5500ce008801d007a042c026401d839a15dc0e6817f012e5d9c01e81a900664ef41c780c5065e08fc07e91f3094a1444220801d28c100ce0e6817f00c2503c04b9767001e5dc42728063002200f4a828535028e14440288127006646f2028d77102fe01441b080e9019a1294a30844080a35dc4919927d015e0abc028824280c707340bf940f012e5d9c1c1914f001e5dc2030c0972ece0cbc9fc810b1daa018ca4680af28c204da01ec095031e00f40be9767039a52340bf940f229d00f601e8e9d0022018201ec5771d1600f2090c1212186041c75c412182e600fc75b403d831e064427486730cf6048401e81a50326088402081391d6d064e09d812f1d1e04e4748403d831e064427486771d3a004411e948d2ece00f42d28143000906460c78191291a5d9c0be4191831e4c8c084c1a5007e05cc084418f8a0647cc0be4061839a01820bece9d00220182051cf912246099c86f4025a0a604bc8594021804a57f42c186a107be0f441f283d922263d7404d91130d423b4c0108c911052089c01a8111022a540c7aa8325046e08cc05184032bee3c4c1e3828b03aa09044ac8f311f8a271a051c1d502fa020c4e04025a22657f42c186a10136028c1e883e500423244a8186a107a20f642018ed3290a525c01240a38d420f7c1e883e50042163c01a80a3022a596a051c5830d42028a041c805020e020a0c6cf03020e45ba0c0ca030286183a0bece55020e21520bcc08b005905de00c84e682eb004458141718a2219bc910416f834646220b3c019011d059620683f28273103c09c4163882e04e20aec41b0271056e209813882b313dc09c414f897204e20a5c51709a1001e2968006826314bc00341038a62001a070c45d000d03462318006816f056c00340a589320292058c001049d00560218014815b000436c40a38036040a041c08301463e041308f8881470cec19b409189d21432043c0b70989020e8698f7704c6436a03fc4b3027100160028d4e80c3001403f404d800a276a01ec005092d00ce00296da805700145de4017800a2cfa005cabb000b001400b803d1d9e002c5db4023ae4e001a00cc4c7000d00160268097004600f404880a3068a001428182fa800b005c0118095003200140634019802e004401e86a7010e020c439801901a20cc40534005804600f40088b390046028c04a803d081a1a0441292030ef620c4002802b00660aec567864102b900ce011803d1a9900ae00b803d005618c4a9a82ed0152524c67e4005802e00f4011868101460254901878d0a0621d41a98d4d00663544b80800480670b9c2ce82591255005e0268017004745f4051401781462364056803d0162028c3408345002e07ec41291f1004655e45db40238d02028c1a2803d016200cc0088061002e07ec09884ed01c21b8c3a892031062001c59b8b3d14ce008c58f89d5232619248824131807a4f54771802281c34f640514033802202c40518345002e107c019804d01c2140c0378be704ee0864732809f06c64f640b240b1814601340d980b081c3028c02680e10a0647cc051804d01c2140c0a5903b0261052ea8480a28263028c030804d01c2140c056883d1ca200441a2801717ce4f642758623043207b42cd92af0c050386051804d22fa02c60308f19211a00f492f40ada386028e767803d08e902869e88006807b025c01e408f8a56001a01ec0ad007901eea788006807b0af404a85dd00222cf403d803d2d8e2eec07c95d9151d01ee04a844c807b023c2ca806f007a18142ca85dd0c82499a031c139039a007405e806280e3228400340638aee01ec2069293006204c2000d11d0a1204e403180710a7e018c774800080f7) (ReplayFast.packedGroup 6 0x48a780ed036e07d2019c13700da004406c803311a2037c0b280a7001216cc06c800101de4142053d48d002246741188235014e0a0449a40efa27206dc0fa812f216100ce09b81650065037e008813700da03640b280010066231407783590312047409440d983fe05740b8813702ca07fc06f80d902ca4c3a06fc1ff026e000c0e5817102ca0554204886901be5c240e4806e83ff04dc0b2817108b652340c281cb000604fc0ff4171826e01b40b2817083ff01ac09b816502e607f20aec13700da05940b8815c80ef01dc1ac8bce83fb45144358ef0803f06dc00f411781ba5f5208ac117022a026a081c1d9076501fe104807f029e286a062c1031a91005e00b80c48313005c0c44181802e0602002d67f000905d600b8174800300040024141828200120fbc2730009069e0d3800483eb005c99f41f1802e5d520ebc01703ad02c600b80b10009024e049800480b3016400240b5802e02d2032c005002e0192056c005002e02b20f6c0170dde00120c1c183000907ae00b851c83d3150400241e7802e36f20f2c017135d078e00b831883bb005c19441db802e0d7a0d5c0170355076600b87b483ab4cbc00241d1a22200120e7c0171f5d073600b91ca8393005c3a541c7802e25a20e1d0790009070600b97b88377005cbd641b7802e5c4a0dac017290906ceb738004835f005cb9641a3ab0a00120d0c0172c4d066600b961c832f57f4002418b802e4fc20c3d589000905e6a8e800482db4474002416ba5ba00120b2c509000905668fa8004827b1aac002413b8d42001209ac69f000904ce28380048253005c6264127802e0dc2087c01718d5043600b82e8818f005c0ea40a5a4420012051c01716f501de00b8c6e80db141400240698252001202fc3a71ab5017696d800480b7010c133874324ee1cf43b2820302864922023c017137d0116002823d073500de00282330472062a012c0170759005600b80c7002200541ac8ae2802b004400a8017018e2c942798068803f005c9b2401580222cdc0b08017002a0d640634015802a005c0128b250d7a00dc92e971306be4cfc0d2807710d6007c201982b203a056c80f4037964a60ac80b4015964a00940ac8037002a0114745857120be42ec09a80bd1e01011600b8b250d0a15dc0d89207018d0056002801700062c940128159006e1aac35e83712e260d7c72c80150aee3e9403682af008e03d4b608044808f005c35e835f1f6a1024022c0470059005600b8371035e15c4b7a8014806f001435e91750ae640ecb7b8014804b001435e850923ea19d402d857320760a9c00a917520be04cc80b4015802e0dc41af84d28007000c779801520a6402c09d812d216500561fb800380060054012900a802b001400b80112016000c85980152f6e1ad40ca81bd018d005600280150a0e5eda00ac0032166456c09e900a8007001407f80030d6a04b403b886b20a6402c00f91490266456c282815b22a205c42034003800a005c07f80b103aa5214baa97b922f205b484381a30342414c848915d227a000ca46900b0266456c8e7843b229245441cb849902ca1ed43d083332f15000e00280ff1f22000c01b8045008601dc8a490df087a10e411886b322a205ac0044003800a005c7c8917920a60174bdc81a1227a068c8ae948501fe5d548439091030e07540b680b100be0024118823521be448c27a80a30e8a00541488003082a1bec8af91190c8a0e2428e85c10bee125202fc005239a005c8bc90532f72068489e831b0536521407f9755210e424408681a322ba473c8a4805f21be08eca1f84f5087602948a8405f8636017c1ca83972ffa4542081c14f19b502ae991812680f3005c1b4827080a3005c0284027804e2d0400b8005011e06d403c800103aa040c087800525ba000459b8179015637c49504179800a000459b95f316a61a0c950410f802e00140008b3700f2023c0ea810325ba58cc0da814f275a1f8c6f89202820703940bc8b3c81cb5ab40024079804e60145a04027800a039403c8505171a001400b80790a0a03940878cbf018e2cf40168b39004e2b8a03cc0e500f2005c59b80c70376040cafd8b3910162b8a081cb37167a1ea4b19856f0fc65a4459c95f302f10396081807901ca005c00285050af621b407f807c81cb01e40724103800a01e408780e5802e2cdcb198b1b00fe0a543f58793002e031cae38ae2811f005c0634079802e031c0b0808f00222cdc03c85352a1103568178004811f00142838ec10a6e05da02dc005002e1424b7581c710d900ae98691d90806007c1d591e10056023a00bc005065e00140cc93f909da03540728103143a00140728103029a005c4b18d0500b6065c0cc868727f213b408d81b71faa478c65486432a4e40420d4c0b302b621520a6d0290009040e00286eb000a016c0d981030352003c0d8819927f213b40a68cea8367040c0d481cd1a91040e07281a9039a0664081810b9a0a59f45da4103800a3d5447b805b036606a40e6800f03924fe4276810b0a6a040a085c005038606cc0d48f5500b6073400781c927f213b40e0810322ba1a6408541c1800a06cc0d481cd06aa07020e1c0051eaa016c0d981a9039a003c0e493f909da1a6c08185350a6e070605b966d000d040e0d8856927fa1f841a991ab2a42040c8ae810b896e3392081c10b0aa2)) (q (ReplayFast.packedGroup 6 0x58c1dc4049831a45bc8e7815b22d100a6022801103b2023c0248b408047008c09980450aba00a42a881768053008c0998045024e076485e4023807a01142ae80230aa2301400c802910d60242014c03d006a008c05a801102464c82011c03d006a049c03286770cf6138c26481d9004600e4afc811300510196032807303b2019a017c109005e0692033c011007a00d4022812700ce00cc01c80030b9200a401c804f10d6032c066812525ca4b5a033c067024101ce01e8035002201142ae81270232033406e925b03b2024443581a5011a00fc2b18eb280cb00f401a801100ca048c2034065807a011409384e900ca04840ec806780ce158c0c64067a2d6041c7804065806a049c019886b0072032c066895b25ae040a022c04501aa06aa022c0d5008a57ec008808f176a352459b80f91a8101160478d49176a5acc0308011166e30346a28065008a1b0c30c8183012e3504af68ab280cb35146a48bb5011e00b4022972880c304cc01e405d80da15ea02bc61902a2015c30d8bba80af023c02b801106b2186c30c8b3d2bf6181432a82b706fa3a5c59c4057811e22dc8f88057278a0bb43438359250a481a02bc687252901161768831106620dc3b6877b0f260c24bcf93c4808313cc0ca403d89ce19cc0ac401b8036338a001c045000500de01b80028077024c0014039846e000a01ac13d000500ce11f8002806308f4001402b8882051200dc53719d50026051813b0012031c0e181a3003600aa017c173007e39f2015c0030276017400480c70346073c2b8802b028a08dc9934009812e0022014c029027e056c8b54029a2ce05cc8b24023804604fc1668f008047459c01f8efa8013000c02e813b0012068c2b88023005e072c0e281c30b16216402080290b8a08dc11491d90dce180c01e8401003a03a407b402f810a022405f80248053162c008813b10b201042e2882902460e1a011c0090276068c0e180a30037003c1f3400d82e6041c78e4009801e002402e81b50a1a025c00d81e3001a018200dc003001201742868c010b1606d40f88011014604ec00d81190b8a4b5c11b814509c65f1c079401b8362017427680a303e206d40048c010a1a006c04b81cd0b1604ec0308023028e06740bd80650382012c07b84e9212a171430c86c101062af2011c05d001214349af81b525a2007c2c5834b069a19ec2f7825302f24784019401b9802352400d807700460d640a18bca8047050c087401b80222cdc3439207011d00360f4918900cd002604b800f00ba04cc0da8011014604ec00680290036107c7ca800901620a342ac82430b76029a004c031003600a40178011014601740998311036a13b40d8801f25a2332c01180090076231a006c58b001900260088009166e3ccc606400d80ba028c0d8806f006a10dc302801102660c4427685a91266003201ac003006a01cc02e80a30362300401c80ad061e03ec02b4039802204cc18884ed0b52003600680110072002201ac06f03325914302805d033a07040f3817b028e04cc008812d03e2028c276813b006a0ed41f783a524ca030c07b80a5016d00d6051805d0266004418884ed0b5206c422083fd006a089cbfc8243003e07ec0a4809f001b003491140a7822a5912052c28b2dba519c55240a38006024c02e409f966e06ac0f98c0c808304ec2c5815e807714dc19381b9035900e659b80392cfa028a01ccb370d0a00e401d80a9158900ee01d8d852d52500c7bf403b90721e343b696a880732f3cb4c8a74802718fc2528186801305940998d04800f023c0dd8312800704dc01d800324b60374009817d025600c4205802f01b608ac00d80c9019e04b492e8e8b2cd6503c0b29805005a04e400481d904da052401c897f000e064c51b403b802605f4afd800300225edc92d812b0322036c16c84308067476484a8025803a04c2009c00302560444018802f24b6037406d812d24ba0744a078013014a04ec115864308160d2c8ab81c72e5d004e0be813700065edc0a6812b005e496c06e80db087608ac321819e8007023c0be802d00060534afd8033026e00440098b41177e35246ad8041026659f46874013800657ec008802517762cf401d8619002602e201dc2ed06b257d438585b917d100960128041000657ec019808b1a89009600195fb006604dc2768133004a00ec6828d45176a09bc41894d08077000c09b81332bf600ec5d38d0b037a3a9201dcb2f004b0044001813702661a64afd8b3d02c22c9430d835901ad000e0478025002200cc001803b166e0654b0b403b80760094008800306225a92012c01115c6000c0198bb5165e2e9a001c03b0d7a05f401980a7003e000c09b8133036a102435e8025015e027c0f580d9239e04fc86e40d9a94e03b435f8ef8813f04dc0998409014a256c33982e509d20ed4435809f03f9029e0be81370266453c22d8003014e04dc0998172814f4144858812f200d00ee0a6803a80d7005c30480e08083053c001403b807601040df8d50807700440a68b41011e00cc09b8133029a13b45df8d0f1a920bb408f9479014a06f4b44867500760d4c0ec814b00d6031c8a7404182fa00b2006c041096e0c4458d8ceb001a2cbc5cc400d801a023a020cb3d1ab62eec1888105011d00ce0b880df026e0594000803308b610240ed80411dd900ce06f803301b2) (q (ReplayFast.packedGroup 6 0x47c094800d025e00149e2877b0f1e0df415d8007012e2a92006c0070016000c08f81292c32002600380030016047c0948359000e047c5d3400395c600045a0800306b2023a001c003001200340d88001011e2d0459e8fb900d10026006800900022cdc00f81eb011e003c5a080570059003e0038b3d1c7250d45318b4100aa58b400a400d800e2b8c0058001001a2cdc009800f3059004e00380411649003e003808f037a2d04592869b0d0a4ff429b807128d62bc2006c1b30007001c006800b167a2c9408e89cf01162354016808f02862ce40019113006e155c15d8a62801b00045a08ae300122cf4006805702ea025c009400d801206c400696ed02e900360d88fb9011d002e04b8011011e002c5718007001e00340058359164a21045314013800e004c15d8a6104f629a2009c00706b21b7c1be80811659003e005800116810036401800b812e585c037855b0c0e0262002c007174d00060b684ed001600140008007033604a2000c007000201640854005811e001c0088001164a1a140028b368017001c00680010022065404780070022002c592400d800e047c0948001002201140ca400b8d0a0012003c00702d6002c06e82970046002c064800702d6004a005c00702d6003405f80070276003c00580172a8a4c14648858b0135003600d800b000e04ecaf988d90032070c0b5800d0302048200dc00f001613a4003813b2be6005c02a954502b205ac98288d9261a034c0668047192221ac07881688017001c0b5813b001e005c274801b261a0e84069800b1da60f9464880f08017001c09d815902d6003c274801b261a03344358019205a02ac29091d911b2070c00697c72faa00740c0800a803b0064003813b038605ac006807f007e395200dc00f09d22364003816b001a0084be38f61003a006c0904021800e04ec0e18020803b001c09d800f009e02ec00380390c49006e00c80070276070c0b58180803300340bf80070276070c00b801b03ca05ac0cc800d001e055c00c8063007213a40c2805301821004017401b801a05fc00784e9000e04ec0ac816b002e055c00c8679281e003484a85cb007200ba00cc0070276070c0cc800d001e13a460180ba800f003402e80190066006c003801900c200c4a46801d08120034013909d2156430c7b780390049009e00c80610062523400e8409001a005c19981731ed6426c85489dd0086099c32680392142087c14781df03c23b848f290a5218217dc8624025a1460a3c0ef805b18f100760308019001e0334141401b8032005c0cc801b009e00740998cb7006200e40fc401d8032003405e401b801e13a200cc0170032018400d80350046044c8ec970b080e511c995801d068e462a011c061001a005c017925d03a6503c1a5401b80c201f200cc01902ce5ecc00d81330889006e00c81672f66008a00cc019003604cc109401ba656006a011c01900370034033401980a2005a006c00f002e006c01e806d001a013405b81ae801b005c00d803d00da075c00781b5006a4d7c00c8009001a0a340438243013a181c025400d807a04cc0368019001206d4204816f001a2364016808b00bd006e00784e700da031a00cc06101fe004e141800f802e19cc33d819703860564099800f0012031c08981a102a60704015400f801e008c00c86730386004c2a881590266132c0cb867b0056476407a81170049003e01180190ce6070c009855102b204cc0cb800f11b207940d280c5031e14dc00d80751a89008e3398159026652340c280230ce6056409980392c9e00cc4ad8677032e00c42d280e28047008c06e867302b204cc0cb8013003213241a28929038619ec07a948d0022130c01381a90d0e051c8de801b023613ba011c67302b204cca46818522da004c33d818b002d004e33981590266065c33b98050026008ca468031007216942e58029030a45b402440298cf6005c0d3836d0695004e3398159026619ec0ea801301e9008e33981590266065c0a24017811e005c01198050c2a05b4014917d00020194606806b179e022c01d8bcc80d72acc6a282bb1d2a322a032c08f004605b4276802900b304d40f740458d0e0012014c0230022005c8be980500021ea430a90d1011e6014008816d09da000459b81bd00522bac56f835114b900a60b684ed00222bc4008800101ce2cda00bc0230052005c49980230026050200bc0290046075400b8045028a02c405e404580466014000804502da07440ea8011026a030c0cb805907d6021c5c2804f00a607dc03c81cd005d01160119805000204d40228055032e0f840328101010e090c0fb810d03ba03f40354017804600a40ea8001002e011403280c700cf001c09040658046000409a948d10d603240354045804607540a2948d14dd005e0118029002204d400b80190142021c06197c707d64c1c0688b85060607dc04d85f503d9005e01480230002031c02281d103aa04d400b80c9034e0194435802e80cb601400080c7028a523405980e2808b008c01481d5300a000409a83b5028a02c4a468045002e069c07580498352038a022c3b5004600040b6802900320242014c0e500450036006918f007e3c52011c127008a1574011800903b206d49688061081200a403280490a6e01ec0ce81c10169019600488f70aba06d420481b102ee14dc01693fd22de) (ReplayFast.packedGroup 1 0x12a0044003800b0006047c0008d0f000e000c005811f1a16001c00480030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34612 : (runProg 6 (evenMask 217) (s34612,get4 s34612 0) p34612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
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
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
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
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h52 h54 h61 h64 h74 h76 h84 h91 h94 h104 h107 h110 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34612 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3825,(R Z7119 u74 74),(R u1 Z4 1)⟩,⟨(R Z885 u20 20),Z4983,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1803,Z5529,Z1803,Z1803⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6382 u104 104),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4255 u91 91),Z7308,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1123 u94 94),Z5222,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5650,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6744 u74 74),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4435 u43 43) u107 107),Z7601,(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),Z5346,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u12 Z2262 12),Z5752,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3376,(R Z6851 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4621,(R Z7803 u104 104),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5440 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2516 57),Z5846,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3591,Z6975,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3874,(R (R Z7158 u74 74) u104 104),(R u65 Z24 65)⟩,⟨(R Z941 u20 20),Z5015,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u52 Z1828 52),Z5574,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2849 u53 53),Z6510,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z289,Z4294,Z7416,Z289⟩,⟨(R u71 Z1158 71),Z5256,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),Z5667,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),Z6770,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z459,Z4484,(R Z7688 u28 28),Z459⟩,⟨(R Z1363 u28 28),Z5368,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5774,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3443,(R Z6884 u74 74),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z739 71),Z4683,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),(R Z5461 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2607 u116 116),Z5962,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3644,(R Z7017 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4068,Z7199,(R u1 Z40 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5034,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5596,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2869,(R Z6634 u104 104),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4335 u43 43) u91 91) u107 107),Z7468,(R u7 Z316 7)⟩,⟨(R Z1205 u20 20),Z5289,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2056,Z5687,Z2056,Z2056⟩,⟨(R (R Z3232 u61 61) u64 64),Z6795,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z564 12),Z4548,(R Z7738 u28 28),(R u12 Z564 12)⟩,⟨Z1484,(R (R Z5389 u43 43) u107 107),Z1484,Z1484⟩,⟨(R Z2427 u43 43),(R (R Z5796 u43 43) u107 107),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3498,Z6901,Z3498,Z3498⟩⟩,⟨⟨Z782,(R (R Z4928 u43 43) u107 107),Z782,Z782⟩,⟨Z1735,(R Z5481 u91 91),Z1735,Z1735⟩,⟨Z2658,Z6054,Z2658,Z2658⟩,⟨Z3696,(R Z7057 u74 74),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4203,Z7262,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,Z5198,Z1077,Z1077⟩,⟨(R u117 Z1911 117),Z5625,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2945 57),Z6722,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4387 u43 43) u107 107),Z7535,(R u71 Z333 71)⟩,⟨(R u84 Z1225 84),(R Z5317 u91 91),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2162 u46 46),(R (R Z5717 u43 43) u107 107),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3326,Z6821,Z3326,Z3326⟩⟩,⟨⟨Z644,(R (R Z4594 u43 43) u107 107),(R Z7763 u28 28),Z644⟩,⟨Z1581,Z5416,Z1581,Z1581⟩,⟨Z2461,Z5818,Z2461,Z2461⟩,⟨Z3545,Z6925,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z817 1),(R Z4953 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R Z5506 u91 91),Z1756,Z1756⟩,⟨(R u52 Z2680 52),(R Z6154 u74 74),(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3758,(R Z7078 u74 74),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3837,(R (R Z7131 u28 28) u74 74),(R u1 Z11 1)⟩,⟨(R u84 Z892 84),Z4989,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1816 u107 107),(R (R Z5542 u43 43) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6409 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4274,(R Z7322 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u94 94),Z5234,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1977,(R (R Z5654 u43 43) u107 107),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6752,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4448,(R Z7613 u104 104),(R u1 Z389 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5352,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2285,(R (R Z5756 u43 43) u107 107),Z2285,Z2285⟩,⟨Z3384,(R Z6858 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z707 7),Z4644,Z7820,(R u7 Z707 7)⟩,⟨Z1649,(R (R (R Z5445 u43 43) u91 91) u107 107),Z1649,Z1649⟩,⟨(R u121 Z2542 121),Z5854,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,Z6985,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3878,(R Z7178 u28 28),(R u65 Z28 65)⟩,⟨(R u84 Z950 84),Z5020,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u52 Z1832 52),Z5579,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u117 Z2853 117),Z6530,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z293,Z4304,Z7437,Z293⟩,⟨(R u71 Z1167 71),Z5270,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),(R (R Z5672 u43 43) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6774 u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4506,(R Z7696 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨(R u84 Z1431 84),Z5375,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2336,Z5780,Z2336,Z2336⟩,⟨Z3449,(R Z6888 u74 74),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z746 71),Z4698,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),(R Z5465 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z5982,Z2613,Z2613⟩,⟨Z3651,(R Z7042 u74 74),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4083,(R Z7217 u28 28),(R u1 Z45 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5040,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1871,Z5603,Z1871,Z1871⟩,⟨(R u52 Z2885 52),(R Z6674 u104 104),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4347 u91 91),(R Z7480 u104 104),(R u71 Z320 71)⟩,⟨(R u84 Z1209 84),Z5297,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2117 121),Z5692,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3255,Z6806,Z3255,Z3255⟩⟩,⟨⟨Z609,Z4562,(R (R Z7743 u28 28) u104 104),Z609⟩,⟨(R (R Z1495 u94 94) u125 125),Z5395,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2435,(R (R Z5801 u43 43) u107 107),Z2435,Z2435⟩,⟨Z3505,(R Z6907 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z798,Z4935,Z798,Z798⟩,⟨Z1740,(R Z5486 u91 91),Z1740,Z1740⟩,⟨(R Z2662 u116 116),(R Z6082 u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3712,(R Z7061 u74 74),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4218 u43 43) u107 107),(R Z7278 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5203,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1925,Z5630,Z1925,Z1925⟩,⟨(R u121 Z2949 121),(R Z6726 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4400,(R Z7547 u104 104),(R u7 Z337 7)⟩,⟨Z1232,(R Z5322 u91 91),Z1232,Z1232⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R Z5723 u43 43) u107 107),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3335,Z6832,Z3335,Z3335⟩⟩,⟨⟨Z650,(R (R Z4600 u43 43) u107 107),Z7773,Z650⟩,⟨Z1589,(R Z5424 u91 91),Z1589,Z1589⟩,⟨(R (R Z2477 u46 46) u64 64),Z5825,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3551,Z6938,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z843 65),(R Z4958 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1760,(R (R Z5512 u43 43) u107 107),Z1760,Z1760⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6245,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,⟨Z3763,(R (R Z7085 u28 28) u74 74),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R (R Z7136 u28 28) u74 74),(R u1 Z15 1)⟩,⟨(R u84 Z903 84),Z4996,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1820,(R (R Z5556 u43 43) u107 107),Z1820,Z1820⟩,⟨(R u126 Z2813 126),(R Z6430 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z268,(R (R Z4280 u43 43) u107 107),(R (R Z7357 u28 28) u104 104),Z268⟩,⟨(R u7 Z1137 7),Z5245,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),Z5658,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,Z6757,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z427 65),Z4464,Z7627,(R u65 Z427 65)⟩,⟨(R Z1336 u94 94),Z5356,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2292 u76 76) u107 107),Z5762,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3390,(R Z6864 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z716 7),Z4654,(R Z7826 u104 104),(R u7 Z716 7)⟩,⟨(R Z1657 u128 128),(R Z5449 u91 91),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5861,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3618,(R (R Z6996 u28 28) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,Z7191,(R u65 Z32 65)⟩,⟨(R u84 Z999 84),(R (R Z5024 u43 43) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1836,Z5586,Z1836,Z1836⟩,⟨Z2859,(R (R Z6550 u28 28) u104 104),Z2859,Z2859⟩⟩,⟨⟨Z297,(R Z4316 u91 91),(R Z7446 u28 28),Z297⟩,⟨(R u71 Z1174 71),(R (R Z5277 u43 43) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2038,(R (R Z5677 u43 43) u107 107),Z2038,Z2038⟩,⟨(R Z3120 u128 128),(R Z6783 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4518 u43 43) u107 107),(R Z7713 u104 104),(R u12 Z548 12)⟩,⟨(R (R Z1443 u76 76) u91 91),Z5380,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5787,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3458,(R Z6892 u74 74),Z3458,Z3458⟩⟩,⟨⟨Z758,Z4722,Z758,Z758⟩,⟨(R u65 Z1704 65),(R Z5470 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2622 52),Z6002,(R u52 Z2622 52),(R u52 Z2622 52)⟩,⟨Z3670,(R Z7047 u74 74),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4092,(R Z7250 u28 28),(R u65 Z67 65)⟩,⟨(R Z1049 u53 53),Z5046,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1895 u53 53),Z5614,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2908,Z6714,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z325 71),(R Z4360 u91 91),(R Z7502 u28 28),(R u71 Z325 71)⟩,⟨(R u84 Z1215 84),Z5304,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2131 u107 107),Z5697,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6810,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z626,Z4568,(R (R Z7749 u28 28) u104 104),Z626⟩,⟨(R Z1499 u125 125),Z5403,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2448 u107 107),(R (R Z5806 u43 43) u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3521,Z6917,Z3521,Z3521⟩⟩,⟨⟨(R Z805 u76 76),Z4944,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1746,(R Z5493 u91 91),Z1746,Z1746⟩,⟨(R u52 Z2667 52),(R Z6118 u74 74),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3735,(R Z7070 u74 74),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4231,Z7295,(R u84 Z179 84)⟩,⟨Z1103,(R (R (R Z5213 u43 43) u91 91) u107 107),Z1103,Z1103⟩,⟨(R (R Z1948 u46 46) u54 54),Z5637,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),(R Z6732 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4412,(R Z7589 u28 28),(R u7 Z341 7)⟩,⟨(R u57 Z1244 57),(R (R Z5331 u43 43) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2254,Z5738,Z2254,Z2254⟩,⟨Z3351,(R Z6841 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z654,(R (R Z4604 u43 43) u107 107),Z7781,Z654⟩,⟨(R Z1601 u91 91),(R Z5429 u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2487,Z5831,Z2487,Z2487⟩,⟨Z3568,Z6943,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z851 65),(R Z4965 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1764,Z5518,Z1764,Z1764⟩,⟨(R u117 Z2751 117),(R Z6329 u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3793,(R (R Z7097 u28 28) u74 74),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R Z7141 u74 74),(R u65 Z20 65)⟩,⟨Z915,Z5005,Z915,Z915⟩,⟨(R u52 Z1824 52),Z5566,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2825,(R Z6494 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z284,Z4288,Z7402,Z284⟩,⟨(R u7 Z1145 7),(R (R Z5249 u43 43) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),(R (R Z5663 u43 43) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),Z6761,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z436 u74 74),Z4475,(R (R Z7647 u28 28) u104 104),(R Z436 u74 74)⟩,⟨Z1352,Z5361,Z1352,Z1352⟩,⟨Z2308,Z5767,Z2308,Z2308⟩,⟨Z3433,Z6871,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z723 7),Z4668,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R Z5454 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2576 52),Z5868,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3633,Z7005,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3939 u43 43) u107 107),Z7195,(R u1 Z36 1)⟩,⟨(R u84 Z1007 84),Z5029,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1848,Z5590,Z1848,Z1848⟩,⟨(R u117 Z2864 117),Z6597,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4328 u91 91),Z7454,(R u7 Z309 7)⟩,⟨Z1191,(R (R Z5282 u43 43) u107 107),Z1191,Z1191⟩,⟨Z2047,Z5681,Z2047,Z2047⟩,⟨(R u126 Z3204 126),(R Z6788 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z555 12),Z4532,(R Z7734 u28 28),(R u12 Z555 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5384 u43 43) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2411,(R (R Z5791 u43 43) u107 107),Z2411,Z2411⟩,⟨Z3486,(R (R Z6896 u74 74) u104 104),Z3486,Z3486⟩⟩,⟨⟨Z772,Z4732,Z772,Z772⟩,⟨Z1726,(R (R (R Z5476 u43 43) u91 91) u107 107),Z1726,Z1726⟩,⟨Z2652,Z6026,Z2652,Z2652⟩,⟨Z3690,(R Z7053 u74 74),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z88,Z4116,(R Z7256 u28 28),Z88⟩,⟨(R u117 Z1064 117),Z5054,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1902,(R (R Z5619 u43 43) u107 107),Z1902,Z1902⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6718,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4368 u91 91),Z7513,(R u71 Z329 71)⟩,⟨(R u84 Z1221 84),Z5311,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2157 u46 46),Z5705,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3318,Z6815,Z3318,Z3318⟩⟩,⟨⟨Z632,Z4584,(R (R Z7754 u28 28) u104 104),Z632⟩,⟨Z1560,Z5409,Z1560,Z1560⟩,⟨(R Z2452 u107 107),(R (R Z5814 u43 43) u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3530,Z6921,Z3530,Z3530⟩⟩,⟨⟨(R Z809 u76 76),Z4949,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1752,(R Z5498 u91 91),Z1752,Z1752⟩,⟨(R u52 Z2672 52),(R Z6134 u74 74),(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3753,(R Z7074 u74 74),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z194,Z4243,Z7299,Z194⟩,⟨Z1112,(R Z5217 u91 91),Z1112,Z1112⟩,⟨Z1957,Z5642,Z1957,Z1957⟩,⟨(R u121 Z2962 121),(R Z6739 u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4423,(R Z7593 u28 28),(R u71 Z361 71)⟩,⟨(R u121 Z1268 121),Z5340,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u12 Z2258 12),Z5745,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3359,(R Z6847 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4615 u43 43) u107 107),Z7791,(R (R Z675 u30 30) u46 46)⟩,⟨Z1606,(R Z5435 u91 91),Z1606,Z1606⟩,⟨(R (R Z2505 u104 104) u128 128),Z5838,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3574,Z6955,Z3574,Z3574⟩⟩,⟨⟨Z859,Z4978,Z859,Z859⟩,⟨(R Z1791 u43 43),(R (R Z5523 u43 43) u107 107),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u117 Z2764 117),Z6354,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3818,(R (R Z7108 u28 28) u74 74),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R (R Z7128 u28 28) u74 74),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),Z4985,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1813 u107 107),Z5530,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6386,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4256 u91 91),Z7309,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z5226 u43 43) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5651,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6745 u74 74),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4436 u43 43) u107 107),Z7602,(R u71 Z368 71)⟩,⟨(R Z1282 u91 91),Z5347,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2279,(R (R Z5753 u43 43) u107 107),Z2279,Z2279⟩,⟨Z3378,Z6853,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4623,(R Z7808 u104 104),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1637,(R Z5441 u91 91),Z1637,Z1637⟩,⟨(R u121 Z2535 121),Z5850,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,Z6978,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3875,(R Z7167 u74 74),(R u65 Z25 65)⟩,⟨(R Z942 u20 20),Z5016,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1829,Z5575,Z1829,Z1829⟩,⟨Z2850,(R Z6514 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z290,Z4296,(R Z7418 u104 104),Z290⟩,⟨(R u71 Z1161 71),(R (R Z5259 u43 43) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),Z5669,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3055 121),Z6771,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u12 Z499 12),Z4491,(R (R Z7692 u28 28) u104 104),(R u12 Z499 12)⟩,⟨(R Z1364 u28 28),Z5370,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5776,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3445,(R Z6885 u74 74),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z740 71),Z4688,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),(R Z5462 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2608 u116 116),Z5970,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3645,(R Z7037 u74 74),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4072,Z7201,(R u1 Z41 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5036,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1868 u116 116),Z5597,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2876,Z6638,Z2876,Z2876⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4336 u43 43) u91 91) u107 107),(R Z7469 u104 104),(R u7 Z317 7)⟩,⟨Z1206,Z5292,Z1206,Z1206⟩,⟨Z2083,Z5688,Z2083,Z2083⟩,⟨(R (R Z3233 u61 61) u64 64),Z6797,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z4554 u43 43) u107 107),(R Z7740 u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1485,Z5391,Z1485,Z1485⟩,⟨Z2429,(R (R Z5797 u43 43) u107 107),Z2429,Z2429⟩,⟨Z3500,Z6903,Z3500,Z3500⟩⟩,⟨⟨Z787,Z4929,Z787,Z787⟩,⟨Z1736,(R Z5482 u91 91),Z1736,Z1736⟩,⟨Z2659,Z6058,Z2659,Z2659⟩,⟨Z3707,(R (R Z7058 u28 28) u74 74),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4207,Z7266,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R (R Z5199 u43 43) u107 107),Z1079,Z1079⟩,⟨(R u117 Z1914 117),Z5626,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2946 57),Z6723,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,(R (R Z4388 u43 43) u107 107),Z7536,Z334⟩,⟨(R u84 Z1226 84),(R (R (R Z5318 u43 43) u91 91) u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2164,(R (R Z5718 u43 43) u107 107),Z2164,Z2164⟩,⟨Z3327,Z6822,Z3327,Z3327⟩⟩,⟨⟨Z646,(R (R Z4596 u43 43) u107 107),(R Z7765 u28 28),Z646⟩,⟨Z1582,(R Z5419 u91 91),Z1582,Z1582⟩,⟨Z2463,Z5820,Z2463,Z2463⟩,⟨Z3546,Z6934,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z823 1),(R Z4954 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,(R Z5507 u91 91),Z1757,Z1757⟩,⟨(R u52 Z2683 52),(R Z6166 u74 74),(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3759,(R Z7079 u74 74),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3841,(R (R (R Z7132 u28 28) u74 74) u104 104),(R u1 Z12 1)⟩,⟨(R u84 Z894 84),Z4990,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1817 u107 107),Z5548,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6410 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z247,Z4276,Z7332,Z247⟩,⟨Z1129,Z5240,Z1129,Z1129⟩,⟨(R u7 Z1981 7),Z5655,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6753,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4450,Z7622,(R u1 Z392 1)⟩,⟨(R Z1312 u28 28),Z5353,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2289 u107 107),(R (R Z5758 u43 43) u107 107),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3385,Z6859,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z710 7),Z4651,Z7822,(R u7 Z710 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5446 u91 91),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5855,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3614,Z6988,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,Z7179,(R u65 Z29 65)⟩,⟨(R Z969 u91 91),(R (R Z5021 u43 43) u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1833,Z5580,Z1833,Z1833⟩,⟨(R u117 Z2854 117),(R Z6534 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z294,Z4306,(R Z7439 u104 104),Z294⟩,⟨(R u71 Z1169 71),Z5272,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2024 u104 104),(R (R Z5673 u43 43) u107 107),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3107,Z6776,Z3107,Z3107⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4507,Z7701,(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1433,Z5376,Z1433,Z1433⟩,⟨(R (R Z2342 u110 110) u125 125),Z5781,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3452,(R Z6889 u74 74),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z748 71),Z4700,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),(R Z5466 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2617 52),Z5986,(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3661,(R (R Z7043 u28 28) u74 74),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4084,Z7224,(R u65 Z62 65)⟩,⟨Z1023,Z5042,Z1023,Z1023⟩,⟨Z1873,Z5606,Z1873,Z1873⟩,⟨Z2888,(R Z6686 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z321 71),(R Z4350 u91 91),(R Z7482 u104 104),(R u71 Z321 71)⟩,⟨Z1210,Z5298,Z1210,Z1210⟩,⟨(R u121 Z2119 121),Z5693,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3256,Z6807,Z3256,Z3256⟩⟩,⟨⟨Z620,Z4563,(R Z7744 u28 28),Z620⟩,⟨(R (R Z1496 u94 94) u125 125),Z5397,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2437,(R (R Z5802 u43 43) u107 107),Z2437,Z2437⟩,⟨Z3506,Z6909,Z3506,Z3506⟩⟩,⟨⟨Z799,(R Z4937 u91 91),Z799,Z799⟩,⟨Z1741,(R Z5488 u91 91),Z1741,Z1741⟩,⟨(R Z2663 u116 116),(R Z6102 u74 74),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3713,(R Z7064 u74 74),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4220 u43 43) u107 107),Z7287,Z141⟩,⟨(R (R Z1100 u30 30) u54 54),Z5206,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1928,Z5632,Z1928,Z1928⟩,⟨(R u121 Z2951 121),Z6727,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4404,(R Z7568 u28 28),(R u7 Z338 7)⟩,⟨Z1235,(R Z5324 u91 91),Z1235,Z1235⟩,⟨(R (R Z2188 u74 74) u110 110),(R (R Z5724 u43 43) u107 107),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3337,Z6833,Z3337,Z3337⟩⟩,⟨⟨Z651,(R (R Z4601 u43 43) u107 107),(R Z7777 u104 104),Z651⟩,⟨Z1594,(R Z5425 u91 91),Z1594,Z1594⟩,⟨(R (R Z2478 u46 46) u64 64),Z5826,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3563,Z6939,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z845 65),(R Z4960 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,Z5514,Z1761,Z1761⟩,⟨(R u52 (R Z2692 u20 20) 52),Z6298,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,⟨Z3764,(R Z7089 u74 74),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,(R Z7138 u74 74),(R u1 Z17 1)⟩,⟨(R u84 Z904 84),Z4997,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u52 Z1821 52),(R (R Z5558 u43 43) u107 107),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u126 Z2815 126),Z6438,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z269,Z4284,(R Z7359 u28 28),Z269⟩,⟨(R u7 Z1139 7),Z5246,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),Z5660,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3019 57),Z6758,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4468,(R Z7633 u28 28),(R u65 Z428 65)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5357,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R (R Z2293 u76 76) u107 107),Z5763,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3425,Z6865,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z719 7),Z4656,Z7827,(R u7 Z719 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5451 u91 91),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5862,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3619,(R Z6997 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,(R Z7192 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z1001 84),(R (R Z5026 u43 43) u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u52 Z1837 52),Z5587,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2860,(R Z6554 u28 28),Z2860,Z2860⟩⟩,⟨⟨Z298,(R Z4318 u91 91),(R (R Z7448 u28 28) u104 104),Z298⟩,⟨(R u71 Z1175 71),(R (R Z5278 u43 43) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2041,(R (R Z5678 u43 43) u107 107),Z2041,Z2041⟩,⟨(R Z3121 u116 116),Z6784,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4520 u43 43) u107 107),(R Z7723 u104 104),(R u12 Z550 12)⟩,⟨Z1447,Z5381,Z1447,Z1447⟩,⟨(R Z2347 u125 125),Z5788,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3469,(R Z6893 u74 74),Z3469,Z3469⟩⟩,⟨⟨Z761,Z4724,Z761,Z761⟩,⟨Z1706,(R (R (R Z5473 u43 43) u91 91) u107 107),Z1706,Z1706⟩,⟨(R u52 Z2623 52),Z6006,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3675,(R (R Z7048 u74 74) u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4100,(R (R Z7252 u28 28) u104 104),(R u65 Z68 65)⟩,⟨(R u117 Z1053 117),Z5048,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1897 u53 53),Z5615,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6715,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4362 u91 91),Z7505,(R u71 Z326 71)⟩,⟨Z1217,Z5305,Z1217,Z1217⟩,⟨Z2140,Z5699,Z2140,Z2140⟩,⟨(R (R Z3260 u125 125) u128 128),Z6811,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z628,Z4570,(R Z7750 u28 28),Z628⟩,⟨Z1553,Z5405,Z1553,Z1553⟩,⟨(R Z2449 u107 107),(R (R Z5808 u43 43) u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3524,Z6918,Z3524,Z3524⟩⟩,⟨⟨(R Z806 u76 76),Z4945,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1749,(R Z5494 u91 91),Z1749,Z1749⟩,⟨(R u52 Z2668 52),(R Z6122 u74 74),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3737,(R Z7071 u74 74),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4232,Z7296,(R u84 Z183 84)⟩,⟨Z1105,(R Z5214 u91 91),Z1105,Z1105⟩,⟨(R (R Z1949 u46 46) u54 54),Z5638,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),(R Z6733 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4416,(R Z7590 u28 28),(R u7 Z342 7)⟩,⟨(R u57 Z1245 57),Z5335,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u12 Z2255 12),Z5740,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3352,(R (R Z6843 u28 28) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z657,(R (R Z4610 u43 43) u107 107),Z7783,Z657⟩,⟨(R Z1602 u91 91),(R Z5430 u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z5835,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3569,(R Z6949 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z853 65),Z4966,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1787 u43 43),Z5519,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u117 Z2755 117),(R Z6330 u104 104),(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3795,(R Z7103 u74 74),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R Z7146 u74 74),(R u65 Z21 65)⟩,⟨Z917,Z5009,Z917,Z917⟩,⟨Z1825,Z5567,Z1825,Z1825⟩,⟨Z2830,Z6498,Z2830,Z2830⟩⟩,⟨⟨Z286,Z4291,Z7404,Z286⟩,⟨(R u7 Z1146 7),Z5250,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),Z5664,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),Z6764,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z452 12),Z4476,(R Z7648 u28 28),(R u12 Z452 12)⟩,⟨Z1358,(R (R Z5364 u43 43) u107 107),Z1358,Z1358⟩,⟨Z2310,Z5768,Z2310,Z2310⟩,⟨Z3437,(R Z6874 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z725 7),Z4674,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R (R (R Z5455 u43 43) u91 91) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2585 u54 54),Z5872,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3635,Z7006,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4058,Z7196,(R u1 Z37 1)⟩,⟨(R u84 Z1008 84),Z5030,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1853,Z5591,Z1853,Z1853⟩,⟨(R u117 Z2865 117),Z6602,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4330 u91 91),(R Z7456 u104 104),(R u7 Z310 7)⟩,⟨Z1197,(R (R Z5283 u43 43) u107 107),Z1197,Z1197⟩,⟨Z2052,Z5682,Z2052,Z2052⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z6789,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u12 Z557 12),Z4536,(R Z7735 u28 28),(R u12 Z557 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5385 u43 43) u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2423 u43 43),(R (R Z5793 u43 43) u107 107),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3488,(R Z6897 u74 74),Z3488,Z3488⟩⟩,⟨⟨Z774,Z4921,Z774,Z774⟩,⟨Z1729,(R (R (R Z5478 u43 43) u91 91) u107 107),Z1729,Z1729⟩,⟨Z2655,(R Z6029 u74 74),Z2655,Z2655⟩,⟨Z3691,(R Z7054 u74 74),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4120,Z7258,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1067 117),Z5055,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),(R (R Z5622 u43 43) u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6719,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4372,Z7515,(R u71 Z330 71)⟩,⟨Z1222,Z5312,Z1222,Z1222⟩,⟨(R Z2159 u46 46),Z5706,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3319,Z6817,Z3319,Z3319⟩⟩,⟨⟨Z635,Z4588,(R (R Z7759 u28 28) u104 104),Z635⟩,⟨Z1563,Z5410,Z1563,Z1563⟩,⟨(R Z2453 u107 107),(R (R Z5815 u43 43) u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3531,(R Z6922 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z810 u76 76),Z4950,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1753,(R Z5500 u91 91),Z1753,Z1753⟩,⟨(R u52 Z2674 52),(R Z6138 u74 74),(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3754,(R Z7075 u74 74),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4248,Z7300,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R Z5219 u91 91),Z1114,Z1114⟩,⟨Z1960,Z5644,Z1960,Z1960⟩,⟨(R u121 Z2963 121),(R Z6740 u74 74),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4428,(R Z7594 u28 28),(R u71 Z362 71)⟩,⟨(R u121 Z1270 121),(R (R Z5343 u43 43) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2259,Z5746,Z2259,Z2259⟩,⟨Z3372,Z6848,Z3372,Z3372⟩⟩,⟨⟨Z680,(R (R Z4616 u43 43) u107 107),Z7795,Z680⟩,⟨Z1614,(R Z5436 u91 91),Z1614,Z1614⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z5840,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3575,(R Z6961 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z864,Z4979,Z864,Z864⟩,⟨Z1792,Z5524,Z1792,Z1792⟩,⟨(R (R u117 Z2766 117) u125 125),Z6358,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3821,(R Z7109 u74 74),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R (R Z7129 u28 28) u74 74),(R u1 Z6 1)⟩,⟨(R Z888 u20 20),Z4986,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1814,Z5531,Z1814,Z1814⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6398,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4266,(R Z7310 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u94 94),Z5229,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1975 u110 110),Z5652,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6749,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z386 u104 104),Z4440,Z7604,(R Z386 u104 104)⟩,⟨Z1288,Z5349,Z1288,Z1288⟩,⟨Z2280,(R (R Z5754 u43 43) u107 107),Z2280,Z2280⟩,⟨Z3380,Z6856,Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z4628,(R Z7809 u104 104),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨Z1638,(R Z5443 u91 91),Z1638,Z1638⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5851,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3596,(R Z6982 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3876,Z7173,(R u65 Z26 65)⟩,⟨Z943,Z5018,Z943,Z943⟩,⟨(R u52 Z1830 52),Z5576,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2851 u53 53),Z6518,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z291,Z4301,Z7427,Z291⟩,⟨(R u71 Z1163 71),(R (R Z5268 u43 43) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),Z5670,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3069 u91 91) u107 107),Z6772,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R Z519 u43 43),Z4494,(R Z7693 u28 28),(R Z519 u43 43)⟩,⟨(R Z1365 u28 28),(R (R Z5373 u43 43) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2332,Z5777,Z2332,Z2332⟩,⟨Z3446,(R Z6886 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z742 71),Z4691,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),(R Z5463 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2610 u116 116),Z5974,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3647,(R Z7038 u74 74),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4080,Z7203,(R u1 Z42 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5037,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5599 u43 43) u107 107),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2878,Z6650,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z318 71),(R Z4342 u91 91),Z7473,(R u71 Z318 71)⟩,⟨(R Z1207 u20 20),Z5295,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2089 57),Z5690,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6799,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z4556 u43 43) u107 107),(R Z7741 u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1487,Z5392,Z1487,Z1487⟩,⟨Z2430,(R (R Z5799 u43 43) u107 107),Z2430,Z2430⟩,⟨Z3501,Z6905,Z3501,Z3501⟩⟩,⟨⟨Z788,Z4930,Z788,Z788⟩,⟨Z1738,(R Z5483 u91 91),Z1738,Z1738⟩,⟨(R Z2660 u116 116),Z6070,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3708,(R Z7059 u74 74),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4211,(R Z7267 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,Z5200,Z1082,Z1082⟩,⟨Z1919,Z5627,Z1919,Z1919⟩,⟨(R u57 Z2947 57),Z6724,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4392,Z7539,(R u7 Z335 7)⟩,⟨(R u84 Z1227 84),(R Z5319 u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2183 u110 110),(R (R Z5720 u43 43) u107 107),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3331,Z6823,Z3331,Z3331⟩⟩,⟨⟨Z647,(R (R Z4598 u43 43) u107 107),Z7769,Z647⟩,⟨Z1583,(R (R (R Z5422 u43 43) u91 91) u107 107),Z1583,Z1583⟩,⟨Z2472,Z5822,Z2472,Z2472⟩,⟨Z3547,(R Z6936 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z833,(R Z4956 u91 91),Z833,Z833⟩,⟨Z1758,(R Z5508 u91 91),Z1758,Z1758⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6174,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,⟨Z3760,(R Z7083 u74 74),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R (R Z7133 u28 28) u74 74),(R u1 Z13 1)⟩,⟨(R u84 Z901 84),(R (R Z4993 u43 43) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1818,(R (R Z5552 u43 43) u107 107),Z1818,Z1818⟩,⟨(R u126 Z2809 126),Z6414,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z263,(R (R Z4278 u43 43) u107 107),Z7334,Z263⟩,⟨(R u7 Z1132 7),Z5242,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),Z5656,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6754 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4452,(R Z7624 u104 104),(R u1 Z398 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5354 u43 43) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z5759 u43 43) u107 107),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3386,Z6860,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z713 7),Z4652,(R Z7823 u104 104),(R u7 Z713 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5447 u91 91),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z5856,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,(R Z6993 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,Z7185,(R u65 Z30 65)⟩,⟨(R u84 Z997 84),(R (R Z5022 u43 43) u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u52 Z1834 52),Z5584,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u117 Z2855 117),(R Z6538 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z295,Z4311,Z7443,Z295⟩,⟨(R u71 Z1171 71),Z5274,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2035,(R (R Z5674 u43 43) u107 107),Z2035,Z2035⟩,⟨(R (R Z3118 u116 116) u128 128),Z6780,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4510,Z7705,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u84 Z1435 84),Z5377,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5782,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3454,(R Z6890 u74 74),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z749 71),Z4704,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),(R Z5467 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2619 52),(R Z5990 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3663,(R Z7044 u74 74),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4086 u43 43) u107 107),Z7227,(R u65 Z64 65)⟩,⟨Z1044,Z5044,Z1044,Z1044⟩,⟨Z1893,(R (R Z5608 u43 43) u107 107),Z1893,Z1893⟩,⟨(R u52 Z2897 52),Z6690,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4352 u91 91),Z7483,(R u71 Z322 71)⟩,⟨Z1212,Z5301,Z1212,Z1212⟩,⟨(R u121 Z2126 121),Z5695,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3257,(R Z6808 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z621,Z4564,(R Z7745 u28 28),Z621⟩,⟨(R (R Z1497 u94 94) u125 125),Z5398,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2441,(R (R Z5804 u43 43) u107 107),Z2441,Z2441⟩,⟨Z3517,Z6911,Z3517,Z3517⟩⟩,⟨⟨Z800,Z4939,Z800,Z800⟩,⟨Z1743,(R Z5489 u91 91),Z1743,Z1743⟩,⟨(R Z2664 u116 116),(R Z6110 u74 74),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3715,(R Z7068 u74 74),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4223,Z7293,(R u12 Z156 12)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5208 u91 91),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1931,Z5633,Z1931,Z1931⟩,⟨(R u121 Z2952 121),Z6728,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4409,(R Z7578 u28 28),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),Z5327,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z5735,Z2242,Z2242⟩,⟨Z3339,(R Z6839 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z652,(R (R Z4602 u43 43) u107 107),Z7778,Z652⟩,⟨Z1595,(R Z5426 u91 91),Z1595,Z1595⟩,⟨(R Z2479 u64 64),Z5829,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3564,Z6940,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z847 65),(R Z4961 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1762,Z5515,Z1762,Z1762⟩,⟨(R u117 Z2748 117),(R Z6310 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3778,(R (R Z7090 u74 74) u104 104),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R Z7139 u74 74),(R u1 Z18 1)⟩,⟨(R u84 Z905 84),Z4999,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1822,Z5560,Z1822,Z1822⟩,⟨(R u126 Z2816 126),Z6446,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z270,Z4285,Z7367,Z270⟩,⟨(R u7 Z1141 7),Z5247,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),Z5661,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R Z6759 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4472,Z7636,(R u65 Z430 65)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5358,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R Z2294 u76 76),Z5765,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3427,Z6866,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z720 7),Z4662,(R Z7834 u104 104),(R u7 Z720 7)⟩,⟨Z1659,(R Z5452 u91 91),Z1659,Z1659⟩,⟨Z2560,Z5866,Z2560,Z2560⟩,⟨Z3620,(R Z6998 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,Z7193,(R u65 Z34 65)⟩,⟨(R u84 Z1002 84),(R (R Z5027 u43 43) u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u52 Z1838 52),Z5588,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u117 Z2862 117),(R Z6558 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4320 u91 91),(R Z7449 u28 28),(R u7 Z304 7)⟩,⟨Z1177,(R (R Z5279 u43 43) u107 107),Z1177,Z1177⟩,⟨Z2042,(R (R Z5679 u43 43) u107 107),Z2042,Z2042⟩,⟨(R (R Z3123 u116 116) u128 128),Z6785,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z551 12),Z4528,Z7729,(R u12 Z551 12)⟩,⟨Z1461,(R (R Z5382 u43 43) u107 107),Z1461,Z1461⟩,⟨Z2401,(R (R Z5789 u43 43) u107 107),Z2401,Z2401⟩,⟨Z3472,(R Z6894 u74 74),Z3472,Z3472⟩⟩,⟨⟨(R u12 Z770 12),Z4727,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1712,(R (R (R Z5474 u43 43) u91 91) u107 107),Z1712,Z1712⟩,⟨Z2632,(R Z6010 u104 104),Z2632,Z2632⟩,⟨Z3677,(R Z7049 u74 74),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4104,(R Z7253 u28 28),(R u65 Z71 65)⟩,⟨(R u117 Z1056 117),Z5049,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1899,(R (R Z5617 u43 43) u107 107),Z1899,Z1899⟩,⟨(R (R Z2926 u116 116) u128 128),Z6716,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4364 u91 91),Z7508,(R u71 Z327 71)⟩,⟨(R u84 Z1219 84),Z5306,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2145,Z5700,Z2145,Z2145⟩,⟨(R (R Z3261 u125 125) u128 128),Z6812,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z629,Z4582,(R Z7751 u28 28),Z629⟩,⟨Z1554,Z5406,Z1554,Z1554⟩,⟨(R Z2450 u107 107),(R (R Z5809 u43 43) u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3527,Z6919,Z3527,Z3527⟩⟩,⟨⟨(R Z807 u76 76),Z4946,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1750,(R Z5496 u91 91),Z1750,Z1750⟩,⟨(R u52 Z2669 52),(R Z6126 u74 74),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3750,(R (R Z7072 u28 28) u74 74),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4236,(R Z7297 u28 28),(R u84 Z186 84)⟩,⟨Z1108,(R Z5215 u91 91),Z1108,Z1108⟩,⟨(R (R Z1950 u46 46) u54 54),Z5640,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),(R Z6737 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4418,(R Z7591 u28 28),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),Z5337,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,Z5741,Z2256,Z2256⟩,⟨Z3353,(R Z6844 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z663,(R (R Z4612 u43 43) u107 107),(R Z7787 u104 104),Z663⟩,⟨(R Z1604 u91 91),(R Z5431 u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5836,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3570,Z6950,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4970 u43 43) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z5521,Z1788,Z1788⟩,⟨(R u117 Z2757 117),Z6334,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3799,(R Z7104 u74 74),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R (R Z7147 u74 74) u104 104),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R (R Z5012 u43 43) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u52 Z1826 52),Z5571,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2847 u53 53),Z6502,(R Z2847 u53 53),(R Z2847 u53 53)⟩⟩,⟨⟨Z287,Z4292,(R Z7406 u104 104),Z287⟩,⟨(R u7 Z1148 7),Z5251,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),Z5665,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),Z6766,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4478 u43 43) u107 107),(R Z7649 u28 28),(R u12 Z453 12)⟩,⟨Z1360,Z5365,Z1360,Z1360⟩,⟨(R (R Z2316 u46 46) u61 61),Z5771,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3439,(R Z6875 u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z733 71),Z4676,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1674 1),(R Z5456 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2596,Z5954,Z2596,Z2596⟩,⟨Z3641,Z7009,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4060,(R Z7197 u104 104),(R u1 Z38 1)⟩,⟨(R u84 Z1010 84),Z5031,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1859,Z5592,Z1859,Z1859⟩,⟨(R u117 Z2866 117),(R Z6610 u104 104),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4332 u91 91),Z7457,(R u7 Z314 7)⟩,⟨Z1202,(R (R Z5284 u43 43) u107 107),Z1202,Z1202⟩,⟨Z2053,Z5684,Z2053,Z2053⟩,⟨Z3211,Z6790,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z559 12),Z4544,(R (R Z7736 u28 28) u104 104),(R u12 Z559 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5387 u43 43) u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2425,(R (R Z5794 u43 43) u107 107),Z2425,Z2425⟩,⟨Z3489,(R Z6898 u74 74),Z3489,Z3489⟩⟩,⟨⟨(R u12 Z777 12),Z4924,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1730,(R (R (R Z5479 u43 43) u91 91) u107 107),Z1730,Z1730⟩,⟨Z2656,(R Z6030 u74 74),Z2656,Z2656⟩,⟨Z3692,(R Z7055 u74 74),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4191,Z7259,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,(R Z5193 u91 91),Z1070,Z1070⟩,⟨(R u117 Z1905 117),(R (R Z5623 u43 43) u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2940 57),Z6720,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4376,Z7518,(R u71 Z331 71)⟩,⟨Z1223,(R Z5315 u91 91),Z1223,Z1223⟩,⟨Z2160,Z5707,Z2160,Z2160⟩,⟨Z3322,Z6818,Z3322,Z3322⟩⟩,⟨⟨Z637,(R (R Z4590 u43 43) u107 107),(R (R Z7760 u28 28) u104 104),Z637⟩,⟨Z1566,Z5411,Z1566,Z1566⟩,⟨Z2454,(R (R Z5816 u43 43) u107 107),Z2454,Z2454⟩,⟨Z3533,Z6923,Z3533,Z3533⟩⟩,⟨⟨Z811,Z4951,Z811,Z811⟩,⟨Z1754,(R Z5501 u91 91),Z1754,Z1754⟩,⟨(R u52 Z2677 52),(R Z6142 u74 74),(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3756,(R Z7076 u74 74),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4251,(R Z7302 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,(R Z5220 u91 91),Z1118,Z1118⟩,⟨Z1969,Z5645,Z1969,Z1969⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6741 u74 74),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4430,(R Z7596 u28 28),(R u71 Z363 71)⟩,⟨(R u121 Z1271 121),Z5344,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2260 12),Z5750,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3373,Z6849,Z3373,Z3373⟩⟩,⟨⟨(R (R Z700 u74 74) u110 110),(R (R Z4618 u43 43) u107 107),(R Z7798 u104 104),(R (R Z700 u74 74) u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5437 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z5842,Z2507,Z2507⟩,⟨Z3579,Z6971,Z3579,Z3579⟩⟩,⟨⟨Z873,Z4981,Z873,Z873⟩,⟨Z1794,Z5525,Z1794,Z1794⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6362 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3823,(R (R Z7113 u74 74) u104 104),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R (R Z7130 u28 28) u74 74),(R u1 Z7 1)⟩,⟨(R u84 Z891 84),Z4988,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1815 u107 107),(R (R Z5533 u43 43) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6406,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4272,Z7320,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u94 94),Z5233,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5653,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6751,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z387,Z4447,Z7612,Z387⟩,⟨(R (R Z1310 u28 28) u30 30),Z5351,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2282,(R (R Z5755 u43 43) u107 107),Z2282,Z2282⟩,⟨Z3382,Z6857,Z3382,Z3382⟩⟩,⟨⟨Z705,Z4640,(R Z7818 u104 104),Z705⟩,⟨Z1640,(R Z5444 u91 91),Z1640,Z1640⟩,⟨(R u121 Z2541 121),Z5852,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,Z6983,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3877,Z7176,(R u65 Z27 65)⟩,⟨(R u84 Z947 84),Z5019,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1831,Z5578,Z1831,Z1831⟩,⟨(R u117 Z2852 117),Z6522,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z292,Z4303,Z7435,Z292⟩,⟨(R u71 Z1165 71),Z5269,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),Z5671,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3071,Z6773,Z3071,Z3071⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4496,(R Z7694 u28 28),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1366 u28 28),Z5374,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2334,Z5778,Z2334,Z2334⟩,⟨Z3447,(R Z6887 u74 74),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z745 71),Z4692,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),(R (R (R Z5464 u43 43) u91 91) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2612 u116 116),Z5978,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3649,(R Z7041 u74 74),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4082,Z7204,(R u1 Z44 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5039,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5602,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u52 Z2884 52),(R Z6654 u104 104),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4344 u91 91),(R Z7474 u104 104),(R u71 Z319 71)⟩,⟨(R Z1208 u20 20),Z5296,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u121 Z2115 121),Z5691,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3254,Z6800,Z3254,Z3254⟩⟩,⟨⟨Z599,Z4560,(R Z7742 u28 28),Z599⟩,⟨Z1490,Z5394,Z1490,Z1490⟩,⟨Z2431,(R (R Z5800 u43 43) u107 107),Z2431,Z2431⟩,⟨Z3503,Z6906,Z3503,Z3503⟩⟩,⟨⟨Z794,Z4934,Z794,Z794⟩,⟨Z1739,(R Z5485 u91 91),Z1739,Z1739⟩,⟨(R Z2661 u116 116),Z6074,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3710,(R Z7060 u74 74),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4215,(R Z7273 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,Z5202,Z1088,Z1088⟩,⟨Z1924,Z5629,Z1924,Z1924⟩,⟨(R (R u57 Z2948 57) u61 61),Z6725,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4396,(R Z7541 u104 104),(R u7 Z336 7)⟩,⟨Z1228,(R Z5321 u91 91),Z1228,Z1228⟩,⟨(R (R Z2185 u74 74) u110 110),(R (R Z5722 u43 43) u107 107),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3333,Z6826,Z3333,Z3333⟩⟩,⟨⟨Z649,(R (R Z4599 u43 43) u107 107),(R Z7771 u104 104),Z649⟩,⟨Z1588,(R Z5423 u91 91),Z1588,Z1588⟩,⟨(R (R Z2475 u46 46) u64 64),Z5823,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3550,Z6937,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4957 u43 43) u91 91) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1759,Z5509,Z1759,Z1759⟩,⟨(R u52 (R Z2690 u20 20) 52),Z6190,(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩,⟨Z3762,(R Z7084 u74 74),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,(R (R Z7134 u28 28) u74 74),(R u1 Z14 1)⟩,⟨(R u84 Z902 84),Z4995,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1819,(R (R Z5553 u43 43) u107 107),Z1819,Z1819⟩,⟨(R u126 Z2812 126),Z6422,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z267,(R (R Z4279 u43 43) u107 107),(R Z7343 u28 28),Z267⟩,⟨(R u7 Z1135 7),Z5244,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),Z5657,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6756,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4460,(R Z7626 u104 104),(R u65 Z424 65)⟩,⟨Z1316,Z5355,Z1316,Z1316⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5760 u43 43) u107 107),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3388,Z6863,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z714 7),Z4653,(R Z7824 u104 104),(R u7 Z714 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5448 u91 91),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z5860,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,(R Z6995 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,Z7189,(R u65 Z31 65)⟩,⟨(R u84 Z998 84),(R (R Z5023 u43 43) u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u52 Z1835 52),Z5585,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2856,(R Z6542 u28 28),Z2856,Z2856⟩⟩,⟨⟨Z296,(R Z4314 u91 91),(R Z7444 u28 28),Z296⟩,⟨(R u71 Z1172 71),Z5275,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2036,(R (R Z5675 u43 43) u107 107),Z2036,Z2036⟩,⟨(R (R Z3119 u116 116) u128 128),Z6782,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z547 12),Z4516,(R Z7707 u104 104),(R u12 Z547 12)⟩,⟨(R u84 Z1438 84),Z5379,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5786,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3456,(R (R Z6891 u28 28) u74 74),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z751 71),Z4708,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),(R Z5468 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2620 52),Z5998,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3665,(R Z7046 u74 74),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4088 u43 43) u107 107),(R Z7248 u28 28),(R u65 Z65 65)⟩,⟨(R Z1046 u53 53),Z5045,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1894 u53 53),Z5612,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6713 u74 74),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4359 u91 91),(R Z7491 u28 28),(R u71 Z324 71)⟩,⟨(R u84 Z1213 84),Z5302,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2128 121),Z5696,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6809,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z625,Z4567,(R Z7747 u28 28),Z625⟩,⟨(R (R Z1498 u94 94) u125 125),Z5401,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2443,(R (R Z5805 u43 43) u107 107),Z2443,Z2443⟩,⟨Z3519,(R Z6912 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z804,(R (R Z4943 u43 43) u107 107),Z804,Z804⟩,⟨Z1744,(R Z5491 u91 91),Z1744,Z1744⟩,⟨Z2665,(R Z6114 u74 74),Z2665,Z2665⟩,⟨Z3733,(R Z7069 u74 74),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4227,Z7294,(R Z164 u20 20)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5209 u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1937,Z5635,Z1937,Z1937⟩,⟨(R u121 Z2953 121),(R Z6731 u74 74),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4411,(R Z7588 u28 28),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),Z5328,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2253,Z5737,Z2253,Z2253⟩,⟨Z3341,(R Z6840 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z653,(R (R Z4603 u43 43) u107 107),Z7779,Z653⟩,⟨(R Z1600 u91 91),(R Z5428 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5830,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3566,(R Z6941 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z849 65),(R Z4963 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,Z5516,Z1763,Z1763⟩,⟨(R u117 Z2749 117),Z6314,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3780,(R Z7095 u74 74),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R (R Z7140 u74 74) u104 104),(R u65 Z19 65)⟩,⟨(R u84 Z906 84),Z5000,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1823,Z5561,Z1823,Z1823⟩,⟨(R u126 Z2818 126),Z6450,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z271,Z4287,(R Z7372 u104 104),Z271⟩,⟨(R u7 Z1143 7),Z5248,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),Z5662,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),Z6760,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4474,Z7639,(R u65 Z431 65)⟩,⟨(R (R Z1340 u74 74) u94 94),Z5360,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2295,Z5766,Z2295,Z2295⟩,⟨Z3428,(R Z6869 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z722 7),Z4664,(R Z7845 u104 104),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R Z5453 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2564 52),Z5867,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3632,Z7001,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,Z3886,Z7194,Z35⟩,⟨(R u84 Z1004 84),(R (R Z5028 u43 43) u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1846,(R (R Z5589 u43 43) u107 107),Z1846,Z1846⟩,⟨(R u117 Z2863 117),(R Z6566 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4322 u91 91),(R Z7450 u28 28),(R u7 Z306 7)⟩,⟨Z1182,(R (R Z5280 u43 43) u107 107),Z1182,Z1182⟩,⟨Z2044,Z5680,Z2044,Z2044⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6786,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u12 Z553 12),Z4531,(R Z7733 u28 28),(R u12 Z553 12)⟩,⟨Z1464,(R (R Z5383 u43 43) u107 107),Z1464,Z1464⟩,⟨Z2404,(R (R Z5790 u43 43) u107 107),Z2404,Z2404⟩,⟨Z3475,(R Z6895 u74 74),Z3475,Z3475⟩⟩,⟨⟨(R u12 Z771 12),Z4728,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1723,(R (R (R Z5475 u43 43) u91 91) u107 107),Z1723,Z1723⟩,⟨Z2651,Z6014,Z2651,Z2651⟩,⟨Z3689,(R Z7050 u74 74),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4112,(R Z7254 u28 28),(R Z87 u74 74)⟩,⟨(R u117 Z1058 117),Z5050,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1900 117),(R (R Z5618 u43 43) u107 107),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6717,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4366 u91 91),(R Z7512 u28 28),(R u71 Z328 71)⟩,⟨(R u84 Z1220 84),Z5310,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2151,Z5701,Z2151,Z2151⟩,⟨Z3317,(R Z6813 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z631,Z4583,(R Z7753 u28 28),Z631⟩,⟨Z1557,Z5407,Z1557,Z1557⟩,⟨Z2451,(R (R Z5810 u43 43) u107 107),Z2451,Z2451⟩,⟨Z3528,Z6920,Z3528,Z3528⟩⟩,⟨⟨Z808,Z4947,Z808,Z808⟩,⟨Z1751,(R Z5497 u91 91),Z1751,Z1751⟩,⟨(R u52 Z2671 52),(R (R Z6130 u28 28) u74 74),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3752,(R Z7073 u74 74),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4241,Z7298,(R Z189 u76 76)⟩,⟨Z1109,(R Z5216 u91 91),Z1109,Z1109⟩,⟨Z1956,Z5641,Z1956,Z1956⟩,⟨(R u121 Z2961 121),(R (R Z6738 u28 28) u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4420,(R (R Z7592 u28 28) u104 104),(R u7 Z344 7)⟩,⟨(R u57 Z1253 57),Z5339,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u12 Z2257 12),Z5744,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3357,(R Z6845 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4614 u43 43) u107 107),(R Z7788 u104 104),(R Z673 u30 30)⟩,⟨(R Z1605 u91 91),(R (R (R Z5434 u43 43) u91 91) u107 107),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z5837,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3572,Z6952,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z856 65),Z4974,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1790 u43 43),Z5522,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u117 Z2761 117),Z6338,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3800,(R Z7107 u74 74),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R (R Z7153 u74 74) u104 104),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),Z5013,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1827,Z5572,Z1827,Z1827⟩,⟨(R Z2848 u53 53),Z6506,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z288,Z4293,(R Z7413 u28 28),Z288⟩,⟨(R u7 Z1149 7),Z5253,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),Z5666,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3045 121),Z6767,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4480 u43 43) u107 107),Z7656,(R u12 Z456 12)⟩,⟨(R Z1362 u28 28),Z5367,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5773,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3441,Z6878,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z736 71),Z4682,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1677 1),(R Z5459 u91 91),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2605,(R Z5958 u74 74),Z2605,Z2605⟩,⟨Z3642,(R Z7011 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4064 u91 91),Z7198,(R u1 Z39 1)⟩,⟨(R u84 Z1013 84),Z5033,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5595,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2868,Z6614,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4334 u43 43) u91 91) u107 107),Z7458,(R u7 Z315 7)⟩,⟨(R Z1203 u20 20),Z5285,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2055,Z5685,Z2055,Z2055⟩,⟨Z3231,Z6794,Z3231,Z3231⟩⟩,⟨⟨(R u12 Z561 12),Z4546,(R Z7737 u28 28),(R u12 Z561 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5388 u43 43) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2426 u43 43),(R (R Z5795 u43 43) u107 107),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3491,(R Z6900 u74 74),Z3491,Z3491⟩⟩,⟨⟨Z778,Z4927,Z778,Z778⟩,⟨Z1734,(R (R (R Z5480 u43 43) u91 91) u107 107),Z1734,Z1734⟩,⟨Z2657,Z6046,Z2657,Z2657⟩,⟨Z3694,(R Z7056 u74 74),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4195 u91 91),(R Z7260 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,Z5196,Z1076,Z1076⟩,⟨(R u117 Z1909 117),(R (R Z5624 u43 43) u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2941 57),(R Z6721 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4386 u43 43) u107 107),(R (R Z7526 u28 28) u104 104),(R u71 Z332 71)⟩,⟨Z1224,(R Z5316 u91 91),Z1224,Z1224⟩,⟨(R Z2161 u46 46),(R (R Z5708 u43 43) u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3325,Z6820,Z3325,Z3325⟩⟩,⟨⟨Z641,(R (R Z4592 u43 43) u107 107),(R (R Z7762 u28 28) u104 104),Z641⟩,⟨Z1577,Z5415,Z1577,Z1577⟩,⟨Z2459,Z5817,Z2459,Z2459⟩,⟨Z3534,Z6924,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z814 1),(R Z4952 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,(R Z5502 u91 91),Z1755,Z1755⟩,⟨(R u52 Z2678 52),(R (R Z6150 u74 74) u104 104),(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3757,(R (R Z7077 u74 74) u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4254 u91 91),Z7304,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R Z5221 u91 91),Z1121,Z1121⟩,⟨(R (R Z1971 u104 104) u110 110),Z5646,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2965,(R (R Z6743 u74 74) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4434 u43 43) u107 107),Z7598,(R u71 Z365 71)⟩,⟨(R u121 Z1279 121),Z5345,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u12 Z2261 12),Z5751,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3375,Z6850,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R Z4620 u43 43) u107 107),Z7799,(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5438 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z5844,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,(R Z6972 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z882,(R (R Z4982 u43 43) u107 107),Z882,Z882⟩,⟨Z1797,Z5526,Z1797,Z1797⟩,⟨(R (R u117 Z2769 117) u125 125),Z6374,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3824,(R (R Z7118 u28 28) u74 74),Z3824,Z3824⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34612 ok34612)
