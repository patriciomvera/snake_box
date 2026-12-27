import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s32754 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348502523944) (lf 8781505947684724785178) (lf 90117)) (node (lf 12953329809) (lf 126459138850856) (lf 12953329809) (lf 12953329809)) (node (lf 127557845983428) (lf 1130496974353940492) (lf 127557845983428) (lf 127557845983428)) (node (lf 2040055) (lf 792726996127137800) (lf 2040055) (lf 2040055))) (node (node (lf 1269899) (lf 1116998269764829248) (lf 101166076182564) (lf 1269899)) (node (lf 103915728511147) (lf 15302492212) (lf 103915728511147) (lf 103915728511147)) (node (lf 47834326425623) (lf 134700912394272) (lf 47834326425623) (lf 47834326425623)) (node (lf 3514795) (lf 675616912469835788) (lf 3514795) (lf 3514795))) (node (node (lf 12013723795) (lf 16644104312) (lf 936859784979234864) (lf 12013723795)) (node (lf 104465954128022) (lf 126456722931776) (lf 104465954128022) (lf 104465954128022)) (node (lf 1843297) (lf 138003206242352) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 936833394820726804) (lf 3359035) (lf 3359035))) (node (node (lf 18143888187405) (lf 1144039660147687452) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197744801) (lf 1144050653250650198) (lf 141300197744801) (lf 141300197744801)) (node (lf 8121032745) (lf 999876089398525960) (lf 8121032745) (lf 8121032745)) (node (lf 3391859) (lf 8191075027137100775446) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597573) (lf 1409035) (lf 882793492458553376) (lf 1597573)) (node (lf 12013887651) (lf 864793394579767354) (lf 12013887651) (lf 12013887651)) (node (lf 121509793849541) (lf 1130500273425743892) (lf 121509793849541) (lf 121509793849541)) (node (lf 9445854497302812229816) (lf 111063023042568) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7526974222789667537028) (lf 1671179) (lf 104465953177638) (lf 7526974222789667537028)) (node (lf 3288719399) (lf 15435874356) (lf 3288719399) (lf 3288719399)) (node (lf 1558295504352788506) (lf 134701180829732) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244303) (lf 936836692818788364) (lf 3244303) (lf 3244303))) (node (node (lf 1237015) (lf 900814493943660572) (lf 118760410644548) (lf 1237015)) (node (lf 105016045559963) (lf 9371927884122838220872) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890896033) (lf 1130514569895690302) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178821) (lf 114359141711892) (lf 3178821) (lf 3178821))) (node (node (lf 121506572181645) (lf 136350985551912) (lf 121506572181645) (lf 121506572181645)) (node (lf 6644342851) (lf 9372063005305799114848) (lf 6644342851) (lf 6644342851)) (node (lf 69826438291535) (lf 720658405899026440) (lf 69826438291535) (lf 69826438291535)) (node (lf 3441023) (lf 882806692101259286) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630585349) (lf 425995) (lf 999900283084193824) (lf 4630585349)) (node (lf 10846892702916925472774) (lf 13423181896) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7449731143) (lf 1103486372377247766) (lf 7449731143) (lf 7449731143)) (node (lf 69826438225983) (lf 127550328717320) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302667) (lf 704523) (lf 14496088102) (lf 1302667)) (node (lf 35737416622121) (lf 981886979388637242) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832853197) (lf 138001863180326) (lf 14832853197) (lf 14832853197)) (node (lf 3293467) (lf 828759097855049740) (lf 3293467) (lf 3293467))) (node (node (lf 14564139169) (lf 8043645193033766928412) (lf 122060287705182) (lf 14564139169)) (node (lf 864795044787617948) (lf 14631403610) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15369789603) (lf 16846028870) (lf 15369789603) (lf 15369789603)) (node (lf 3375445) (lf 882786895523250196) (lf 3375445) (lf 3375445))) (node (node (lf 6375596055) (lf 1035933474257109032) (lf 6375596055) (lf 6375596055)) (node (lf 125907571875973) (lf 137999446966280) (lf 125907571875973) (lf 125907571875973)) (node (lf 974899) (lf 738678302235164680) (lf 974899) (lf 974899)) (node (lf 112160656121884) (lf 999881586957139990) (lf 112160656121884) (lf 112160656121884)))) (node (node (node (lf 188423) (lf 1008908580172857402) (lf 999917875270238240) (lf 188423)) (node (lf 10920940892388331929608) (lf 15033794656) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 8265082710607389065360) (lf 138001058578458) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17249018081) (lf 5903624713299868942348) (lf 17249018081) (lf 17249018081))) (node (node (lf 3288604689) (lf 15033171979) (lf 1044953872215113770) (lf 3288604689)) (node (lf 3557187603) (lf 139650460008506) (lf 3557187603) (lf 3557187603)) (node (lf 105784551419033653416149022) (lf 1130511270018580522) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326247) (lf 118756651614220) (lf 3326247) (lf 3326247))) (node (node (lf 102815008792731) (lf 1144000075715477532) (lf 1071975471724216388) (lf 102815008792731)) (node (lf 12819325103) (lf 15033172052) (lf 12819325103) (lf 12819325103)) (node (lf 56631493189671) (lf 138004682965102) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408225) (lf 8560289130689348747284) (lf 3408225) (lf 3408225))) (node (node (lf 53330676293649) (lf 5772050472) (lf 53330676293649) (lf 53330676293649)) (node (lf 98531217821735768226848774) (lf 138002265882632) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056371) (lf 101166075904008) (lf 2056371) (lf 2056371)) (node (lf 11543052299) (lf 114359544365082) (lf 11543052299) (lf 11543052299))))) (node (node (node (node (lf 548871) (lf 102266124582923) (lf 114359544627226) (lf 548871)) (node (lf 8265006124671624773776) (lf 15435874344) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12175256455500754599946) (lf 134699570216972) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2039929) (lf 101166881308680) (lf 2039929) (lf 2039929))) (node (node (lf 9887580933094851559428) (lf 109960223178824) (lf 114360215715876) (lf 9887580933094851559428)) (node (lf 103915460059277) (lf 139651667968052) (lf 103915460059277) (lf 103915460059277)) (node (lf 12618104422856248672278) (lf 1130525562998865952) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227913) (lf 936831195260567564) (lf 3227913) (lf 3227913))) (node (node (lf 7748434236364146507923) (lf 17046683659) (lf 1044953872617766960) (lf 7748434236364146507923)) (node (lf 135252682408086) (lf 13691846728) (lf 135252682408086) (lf 135252682408086)) (node (lf 193520556818464) (lf 134703329247300) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522875) (lf 720657308937617428) (lf 3522875) (lf 3522875))) (node (node (lf 88521223397525) (lf 139648446742556) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115288670369) (lf 9150593986731289870426) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608659657) (lf 792714901499052040) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408249) (lf 972867689532129302) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597575) (lf 105557411659787) (lf 999887084515016736) (lf 1597575)) (node (lf 29139809902627) (lf 981886984891613242) (lf 29139809902627) (lf 29139809902627)) (node (lf 121510062301325) (lf 1130531059751780372) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056379) (lf 127555697704968) (lf 2056379) (lf 2056379))) (node (node (lf 385041) (lf 688139) (lf 13960151078) (lf 385041)) (node (lf 4228243499) (lf 864793388674187322) (lf 4228243499) (lf 4228243499)) (node (lf 121510733439131) (lf 138002669273124) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195157) (lf 6493992581253686394892) (lf 3195157) (lf 3195157))) (node (node (lf 10256777031044682629126) (lf 1008900885000749084) (lf 111063023042630) (lf 10256777031044682629126)) (node (lf 102816351084699) (lf 15302459464) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345375905) (lf 1103509464806129726) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211591) (lf 8191120062033862934548) (lf 3211591) (lf 3211591))) (node (node (lf 8117414157133615939724) (lf 15301247016) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15235326147) (lf 136354877866086) (lf 15235326147) (lf 15235326147)) (node (lf 139654017630414) (lf 882787994900283400) (lf 139654017630414) (lf 139654017630414)) (node (lf 85770966892555) (lf 118759605059606) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 2483200005) (lf 139647037456436) (lf 936856485370560544) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 15302230100) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040730831) (lf 137998776188950) (lf 16040730831) (lf 16040730831)) (node (lf 141304358953183) (lf 14497218568) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1433735) (lf 139646433148939) (lf 127557308317734) (lf 1433735)) (node (lf 11215908654132681310224) (lf 981886979388653626) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14832738461) (lf 16443375654) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 8560081960708442816524) (lf 3490077) (lf 3490077))) (node (node (lf 118759605141654) (lf 8043681221830785957916) (lf 1071984267011932264) (lf 118759605141654)) (node (lf 69823350956079) (lf 136354744336504) (lf 69823350956079) (lf 69823350956079)) (node (lf 128108474425509) (lf 134705744511046) (lf 128108474425509) (lf 128108474425509)) (node (lf 3539285) (lf 909808493555925012) (lf 3539285) (lf 3539285))) (node (node (lf 12819112095) (lf 109956934729768) (lf 12819112095) (lf 12819112095)) (node (lf 1026930679425286276) (lf 16844636168) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1666396739890462770) (lf 101165807435784) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 85771235786780) (lf 1044949472826425366) (lf 85771235786780) (lf 85771235786780)))) (node (node (node (lf 40134926016521) (lf 12482723851) (lf 90164651409444) (lf 40134926016521)) (node (lf 10994520702000933650442) (lf 15436447846) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1008921229187940496) (lf 1130514567479771162) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3162371) (lf 6493920523659648335884) (lf 3162371) (lf 3162371))) (node (node (lf 11879587985) (lf 1144037459110920203) (lf 114361558761520) (lf 11879587985)) (node (lf 12550824099) (lf 13691781184) (lf 12550824099) (lf 12550824099)) (node (lf 123710025195727) (lf 1130525563669954602) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244331) (lf 1071971069919608844) (lf 3244331) (lf 3244331))) (node (node (lf 120409073885339) (lf 10469687324) (lf 127557845188678) (lf 120409073885339)) (node (lf 140200551866527) (lf 1144040757645852756) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407277777123) (lf 1130534363923857512) (lf 131407277777123) (lf 131407277777123)) (node (lf 3539297) (lf 7231817313704694988822) (lf 3539297) (lf 3539297))) (node (node (lf 10805829789) (lf 126450682986536) (lf 10805829789) (lf 10805829789)) (node (lf 40136939708425) (lf 16846094344) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224480056518695862450) (lf 93461307244552) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 109960223064104) (lf 828755800259641370) (lf 109960223064104) (lf 109960223064104))))) (node (node (node (node (lf 286739) (lf 11543429131) (lf 8781650062872800903194) (lf 286739)) (node (lf 3422855203) (lf 109962706092084) (lf 3422855203) (lf 3422855203)) (node (lf 8043708269824413548682) (lf 1130525561656688652) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 25233924200) (lf 909823886718533640) (lf 25233924200) (lf 25233924200))) (node (node (lf 95118293082253) (lf 1117002667811340360) (lf 999917875538673700) (lf 95118293082253)) (node (lf 103915460010125) (lf 704564) (lf 103915460010125) (lf 103915460010125)) (node (lf 16711885001) (lf 137999715450916) (lf 16711885001) (lf 16711885001)) (node (lf 3178765) (lf 693631310979350540) (lf 3178765) (lf 3178765))) (node (node (lf 46732801122323) (lf 85767544438812) (lf 104465953243198) (lf 46732801122323)) (node (lf 2039993) (lf 1144024264971288648) (lf 2039993) (lf 2039993)) (node (lf 123710025212065) (lf 16443375800) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309887) (lf 738671705299648532) (lf 3309887) (lf 3309887))) (node (node (lf 103914386186389) (lf 13691617320) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602264933595545776) (lf 136354072559706) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136355080093924) (lf 81368558239752) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506553) (lf 114359275929622) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335443) (lf 5637570571) (lf 7231916398394055458848) (lf 1335443)) (node (lf 125905692565637) (lf 105564659679296) (lf 125905692565637) (lf 125905692565637)) (node (lf 990906280989769868) (lf 1130491477466808342) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2105589) (lf 118760006991880) (lf 2105589) (lf 2105589))) (node (node (lf 647199) (lf 139647037456468) (lf 130854232637478) (lf 647199)) (node (lf 7449600047) (lf 8043681238323460374586) (lf 7449600047) (lf 7449600047)) (node (lf 122610245001371) (lf 1130534359360454692) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 882782497342275596) (lf 3227927) (lf 3227927))) (node (node (lf 12416376981) (lf 1116987276057837596) (lf 127555697705030) (lf 12416376981)) (node (lf 9224218816401005428890) (lf 139651399532616) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9445746397716005126304) (lf 138002669535300) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3342663) (lf 936845489448812564) (lf 3342663) (lf 3342663))) (node (node (lf 2214846491) (lf 102260353220648) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 134699569741832) (lf 1613893) (lf 1613893)) (node (lf 1144045712428351662) (lf 118757322309640) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 9060401163) (lf 936853186164539414) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 11074117765) (lf 900822184887795723) (lf 909815090625691680) (lf 11074117765)) (node (lf 26940786663433) (lf 139649520484436) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912858317001) (lf 1130525562327777302) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773386943) (lf 122060286967816) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1695919) (lf 14630469643) (lf 828759099868315690) (lf 1695919)) (node (lf 105564995961004) (lf 119859250413626) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332690001999) (lf 138003608223782) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244321) (lf 999900281742016524) (lf 3244321) (lf 3244321))) (node (node (lf 50031738724379) (lf 112160655720476) (lf 999917877283504190) (lf 50031738724379)) (node (lf 11732696719070832476190) (lf 119852807929940) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1099005867797004452) (lf 1130525565817438282) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3359067) (lf 936859783100186644) (lf 3359067) (lf 3359067))) (node (node (lf 14966579355) (lf 13422362664) (lf 14966579355) (lf 14966579355)) (node (lf 56629748359235) (lf 16443179016) (lf 56629748359235) (lf 56629748359235)) (node (lf 2007251) (lf 909815090625380360) (lf 2007251) (lf 2007251)) (node (lf 981870486713761803) (lf 8560289131788860375062) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 9740205152082650513412) (lf 1144016568389681163) (lf 828759099465662500) (lf 9740205152082650513412)) (node (lf 102815948431523) (lf 900825483422728244) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107619411) (lf 1130534358689366042) (lf 6107619411) (lf 6107619411)) (node (lf 3227907) (lf 666609715362562060) (lf 3227907) (lf 3227907))) (node (node (lf 1543675923) (lf 136354743771256) (lf 855780690921766960) (lf 1543675923)) (node (lf 169328347856916) (lf 981890277923536960) (lf 169328347856916) (lf 169328347856916)) (node (lf 140202699612367) (lf 1130507971886301232) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211569) (lf 6493929535256949604372) (lf 3211569) (lf 3211569))) (node (node (lf 8043492070650799079562) (lf 8486484144393913319452) (lf 1044953874362597450) (lf 8043492070650799079562)) (node (lf 1581121) (lf 125358956036182) (lf 1581121) (lf 1581121)) (node (lf 135255501365474) (lf 720652908340805640) (lf 135255501365474) (lf 135255501365474)) (node (lf 3285391) (lf 6051252714582900473878) (lf 3285391) (lf 3285391))) (node (node (lf 15100813471) (lf 126450683002920) (lf 15100813471) (lf 15100813471)) (node (lf 1477237857281687560) (lf 138004682096648) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 8523817079) (lf 107756703236104) (lf 8523817079) (lf 8523817079)) (node (lf 119855827861544) (lf 972874286870429722) (lf 119855827861544) (lf 119855827861544))))) (node (node (node (node (lf 1106053) (lf 126455381024870) (lf 738678304516898848) (lf 1106053)) (node (lf 6644097059) (lf 15302230068) (lf 6644097059) (lf 6644097059)) (node (lf 981897982089117834) (lf 1130488178797658132) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 141303956185305) (lf 1071953475719790600) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 112710479093893) (lf 119860458373131) (lf 96761721258022) (lf 112710479093893)) (node (lf 846771849111306380) (lf 15033172020) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232909840411) (lf 138001058660388) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 720652908743622668) (lf 3293453) (lf 3293453))) (node (node (lf 10182981046450943836164) (lf 125354794876956) (lf 1044939579503476798) (lf 10182981046450943836164)) (node (lf 1414164371814629418) (lf 1144024264971305032) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 141302345490641) (lf 134705745166440) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440961) (lf 792714901499199508) (lf 3440961) (lf 3440961))) (node (node (lf 103914654638229) (lf 123156845821992) (lf 103914654638229) (lf 103914654638229)) (node (lf 9445602263833815416992) (lf 126458870415456) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1957999) (lf 999880487445102600) (lf 1957999) (lf 1957999)) (node (lf 3416479) (lf 936845489583030294) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1089541) (lf 15301246987) (lf 8560081971703559094304) (lf 1089541)) (node (lf 125355399856260) (lf 125357211877440) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214727) (lf 1130496975025029142) (lf 5302214727) (lf 5302214727)) (node (lf 2007229) (lf 999906875724562440) (lf 2007229) (lf 2007229))) (node (node (lf 1187975) (lf 123154362794070) (lf 118760409694246) (lf 1187975)) (node (lf 12819226795) (lf 981896881435787322) (lf 12819226795) (lf 12819226795)) (node (lf 9224371956933029609626) (lf 16443179046) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162395) (lf 118756651352076) (lf 3162395) (lf 3162395))) (node (node (lf 14564139159) (lf 918836589034422300) (lf 14497218744) (lf 14564139159)) (node (lf 12685107357) (lf 1671252) (lf 12685107357) (lf 12685107357)) (node (lf 6913024035) (lf 1103509465208782916) (lf 6913024035) (lf 6913024035)) (node (lf 3244363) (lf 101165002440724) (lf 3244363) (lf 3244363))) (node (node (lf 2080595991) (lf 12482723880) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 134700240912392) (lf 125907571876035) (lf 125907571876035)) (node (lf 860209) (lf 882790193923571720) (lf 860209) (lf 860209)) (node (lf 837755296490422283) (lf 8191237156723686408214) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 13221798021) (lf 102263641784378) (lf 1044923081460072480) (lf 13221798021)) (node (lf 57727649128485) (lf 125358956707930) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724066449) (lf 1130493676758532122) (lf 114912724066449) (lf 114912724066449)) (node (lf 9408965512754617893054) (lf 1071978764487606280) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2214731789) (lf 1144034161180262490) (lf 114361558712362) (lf 2214731789)) (node (lf 105564995944592) (lf 15302344762) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232909938767) (lf 1103478677137915946) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211559) (lf 936853185493450764) (lf 3211559) (lf 3211559))) (node (node (lf 85232590831888008332066826) (lf 1117004868243882012) (lf 118761216049220) (lf 85232590831888008332066826)) (node (lf 12953575583) (lf 125358956036180) (lf 12953575583) (lf 12953575583)) (node (lf 57731273482311) (lf 138003609157726) (lf 57731273482311) (lf 57731273482311)) (node (lf 3277151) (lf 999913476418420756) (lf 3277151) (lf 3277151))) (node (node (lf 1318945) (lf 15302492200) (lf 1318945) (lf 1318945)) (node (lf 56630687883331) (lf 138001863180296) (lf 56630687883331) (lf 56630687883331)) (node (lf 2023635) (lf 1044923081459761160) (lf 2023635) (lf 2023635)) (node (lf 1116978478555529244) (lf 738675005982015514) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 221195) (lf 105558888153099) (lf 972874287541518372) (lf 221195)) (node (lf 837765199746654346) (lf 1035937872303685684) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 186922681647172) (lf 1130500274231050272) (lf 186922681647172) (lf 186922681647172)) (node (lf 3293443) (lf 8191020978444014092300) (lf 3293443) (lf 3293443))) (node (node (lf 10403094675) (lf 1117019160485757030) (lf 8191237171017337569328) (lf 10403094675)) (node (lf 12819308695) (lf 119859653066816) (lf 12819308695) (lf 12819308695)) (node (lf 1144037465621479582) (lf 1130514568956166192) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3391797) (lf 972859992816402452) (lf 3391797) (lf 3391797))) (node (node (lf 1286173) (lf 8486511165991677591580) (lf 1071984269159415912) (lf 1286173)) (node (lf 175926222913568) (lf 1867862) (lf 175926222913568) (lf 175926222913568)) (node (lf 7047274569) (lf 101164465094664) (lf 7047274569) (lf 7047274569)) (node (lf 3457393) (lf 7231844335302459260950) (lf 3457393) (lf 3457393))) (node (node (lf 15100813469) (lf 1144034160575987752) (lf 15100813469) (lf 15100813469)) (node (lf 128107668906181) (lf 1130488178260787212) (lf 128107668906181) (lf 128107668906181)) (node (lf 8523800663) (lf 14495825928) (lf 8523800663) (lf 8523800663)) (node (lf 15301148683) (lf 909828290133966874) (lf 15301148683) (lf 15301148683)))))) (node (node (node (node (node (lf 155653) (lf 136348770959400) (lf 882790194058133530) (lf 155653)) (node (lf 15100813457) (lf 1867816) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 1130500272888872972) (lf 1663051) (lf 1663051)) (node (lf 17114783975) (lf 101166478606344) (lf 17114783975) (lf 17114783975))) (node (node (lf 1400971) (lf 1144019867529101376) (lf 114361558663204) (lf 1400971)) (node (lf 97318390292621) (lf 126457528238132) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 137999447277600) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 6493929530858903093260) (lf 3383707) (lf 3383707))) (node (node (lf 14161207443) (lf 16643981323) (lf 118761215885360) (lf 14161207443)) (node (lf 135252682408114) (lf 136352327729216) (lf 135252682408114) (lf 135252682408114)) (node (lf 23623114846) (lf 1130525564072607792) (lf 23623114846) (lf 23623114846)) (node (lf 3391803) (lf 8191048004439824875540) (lf 3391803) (lf 3391803))) (node (node (lf 1279039888305635348) (lf 126454307012636) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115557171377) (lf 1026943874973302874) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047028777) (lf 675621309442588680) (lf 7047028777) (lf 7047028777)) (node (lf 3506547) (lf 8560009908611962896406) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1138823) (lf 1409163) (lf 87965628153888) (lf 1138823)) (node (lf 15235113123) (lf 900822191598796858) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 1103489670777962516) (lf 112713566560397) (lf 112713566560397)) (node (lf 9187586568371679461560) (lf 13960151048) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 7527046280383705464964) (lf 9060401236) (lf 107764488110118) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 16643981364) (lf 4228259887) (lf 4228259887)) (node (lf 12765570287405265141786) (lf 137999715713060) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260687) (lf 972865489837752332) (lf 3260687) (lf 3260687))) (node (node (lf 1252017190627065862) (lf 112161730035740) (lf 999906881764573252) (lf 1252017190627065862)) (node (lf 103916399583387) (lf 8486511190180933402696) (lf 103916399583387) (lf 103916399583387)) (node (lf 141302345441489) (lf 138002669486142) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195205) (lf 118757188222996) (lf 3195205) (lf 3195205))) (node (node (lf 6936696433977169445004) (lf 139649520484392) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5033746499) (lf 1117019166726881382) (lf 5033746499) (lf 5033746499)) (node (lf 13503584176538181550126) (lf 82465922400264) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3473791) (lf 101165136658454) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1409392645) (lf 1138740) (lf 1044936279357980704) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 119860459044954) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449862223) (lf 1130507970141470742) (lf 7449862223) (lf 7449862223)) (node (lf 1720444884563640414) (lf 130849266253832) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1433739) (lf 136348502523990) (lf 114362765885478) (lf 1433739)) (node (lf 35737416572945) (lf 125356808503354) (lf 35737416572945) (lf 35737416572945)) (node (lf 14832853149) (lf 16442245158) (lf 14832853149) (lf 14832853149)) (node (lf 3375389) (lf 7231916387398939181068) (lf 3375389) (lf 3375389))) (node (node (lf 101165808402580) (lf 8486367050803601473564) (lf 127557845844072) (lf 101165808402580)) (node (lf 1564735) (lf 1117012568046501978) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 16443441222) (lf 15504007363) (lf 15504007363)) (node (lf 3391829) (lf 936856484565254164) (lf 3391829) (lf 3391829))) (node (node (lf 6375858207) (lf 12885426216) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 134701180551176) (lf 125907840311429) (lf 125907840311429)) (node (lf 811091) (lf 87963480621064) (lf 811091) (lf 811091)) (node (lf 112160655245323) (lf 936859783234404374) (lf 112160655245323) (lf 112160655245323)))) (node (node (node (lf 319495) (lf 125356808290315) (lf 1044953871544025120) (lf 319495)) (node (lf 10920940892388331913224) (lf 1867948) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 941365585509941392) (lf 1130507970409906202) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17249018049) (lf 6051198665889813790732) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805715085) (lf 1117015861950873696) (lf 855785096081817648) (lf 10805715085)) (node (lf 1532083) (lf 918844288031850560) (lf 1532083) (lf 1532083)) (node (lf 105785658228184424664121374) (lf 138000118366250) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457321) (lf 972888579582279692) (lf 3457321) (lf 3457321))) (node (node (lf 120407194837147) (lf 981870486714236956) (lf 14497218630) (lf 120407194837147)) (node (lf 12819325087) (lf 1867860) (lf 12819325087) (lf 12819325087)) (node (lf 61029808136231) (lf 1103509466953613406) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440993) (lf 8781695095570539806740) (lf 3440993) (lf 3440993))) (node (node (lf 10625612834976808796176) (lf 119852807913512) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217821735768159698950) (lf 16443375624) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859795) (lf 909817289648668680) (lf 1859795) (lf 1859795)) (node (lf 11543863336) (lf 118757590876186) (lf 11543863336) (lf 11543863336))))) (node (node (node (node (lf 155659) (lf 105564659515403) (lf 118757591138330) (lf 155659)) (node (lf 1335331) (lf 1144040757645852712) (lf 1335331) (lf 1335331)) (node (lf 113813212455107) (lf 137998105100300) (lf 113813212455107) (lf 113813212455107)) (node (lf 206716307161192) (lf 855780690384781320) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 9887580933094851559428) (lf 981894678989979720) (lf 118758262226980) (lf 9887580933094851559428)) (node (lf 103915728511141) (lf 688180) (lf 103915728511141) (lf 103915728511141)) (node (lf 12618104419007622332438) (lf 1103509462792863776) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260681) (lf 972859992279531532) (lf 3260681) (lf 3260681))) (node (node (lf 1220629) (lf 1144050653854679160) (lf 1071975470382039088) (lf 1220629)) (node (lf 135252682358934) (lf 981894675970031688) (lf 135252682358934) (lf 135252682358934)) (node (lf 23623114784) (lf 16443179078) (lf 23623114784) (lf 23623114784)) (node (lf 3211583) (lf 936836693355659284) (lf 3211583) (lf 3211583))) (node (node (lf 88521223397517) (lf 102266124582952) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197695665) (lf 15302606938) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835915977) (lf 101165002031112) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424633) (lf 8191093041535610290198) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1204363) (lf 109960223064116) (lf 1044923081459810336) (lf 1204363)) (node (lf 29139809902597) (lf 12483657786) (lf 29139809902597) (lf 29139809902597)) (node (lf 121509793800333) (lf 1130534358286712852) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105595) (lf 130854232637448) (lf 2105595) (lf 2105595))) (node (node (lf 647185) (lf 1138772) (lf 14497021990) (lf 647185)) (node (lf 7449468971) (lf 8043645209526441345082) (lf 7449468971) (lf 7449468971)) (node (lf 121510733373595) (lf 134704671260708) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227925) (lf 936838891842076684) (lf 3227925) (lf 3227925))) (node (node (lf 1237139) (lf 125355869569052) (lf 13960151110) (lf 1237139)) (node (lf 9224227824150620029098) (lf 1117018065336205384) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9445746397716005191888) (lf 1130534361105285182) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3227975) (lf 7231916391796985692180) (lf 3227975) (lf 3227975))) (node (node (lf 8117414155484147122316) (lf 126450682724392) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161633475) (lf 139653412798566) (lf 14161633475) (lf 14161633475)) (node (lf 139654017630382) (lf 82468069883912) (lf 139654017630382) (lf 139654017630382)) (node (lf 9060024331) (lf 999900282413105174) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 4630683653) (lf 139646432870411) (lf 972885282389524512) (lf 4630683653)) (node (lf 26940786663461) (lf 126455380754516) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972619) (lf 1130514567211335702) (lf 14966972619) (lf 14966972619)) (node (lf 141304358953151) (lf 122059750096904) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1695879) (lf 1008926169741606923) (lf 122060286967846) (lf 1695879)) (node (lf 106114751783085) (lf 8265123232001670463546) (lf 106114751783085) (lf 106114751783085)) (node (lf 1826911) (lf 16846028838) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 101164465569804) (lf 3522845) (lf 3522845))) (node (node (lf 118759605141652) (lf 8486403079600620503068) (lf 972885284402790462) (lf 118759605141652)) (node (lf 69823350956063) (lf 15436709990) (lf 69823350956063) (lf 69823350956063)) (node (lf 125909316706469) (lf 138004682096710) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359063) (lf 114359141974036) (lf 3359063) (lf 3359063))) (node (node (lf 14966595743) (lf 1008916274136809512) (lf 14966595743) (lf 14966595743)) (node (lf 1026932878448541828) (lf 138000118136840) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2023669) (lf 855771894291628040) (lf 2023669) (lf 2023669)) (node (lf 85770967367708) (lf 999917874599149590) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 9740061023700435124228) (lf 1116994971229945914) (lf 114360215453732) (lf 9740061023700435124228)) (node (lf 1342097980609806346) (lf 16644407416) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1728595) (lf 138002669191194) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 828743704692031500) (lf 3187075) (lf 3187075))) (node (node (lf 14027071633) (lf 1867911) (lf 118759605272624) (lf 14027071633)) (node (lf 12550824083) (lf 1144026468424073280) (lf 12550824083) (lf 12550824083)) (node (lf 140202833862875) (lf 1130534359763107882) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260715) (lf 999917873928060940) (lf 3260715) (lf 3260715))) (node (node (lf 120409073901723) (lf 1144000075715493916) (lf 130856380121158) (lf 120409073901723)) (node (lf 17114325167) (lf 16643981396) (lf 17114325167) (lf 17114325167)) (node (lf 135805726957799) (lf 666609712007053320) (lf 135805726957799) (lf 135805726957799)) (node (lf 3309923) (lf 693636810684973078) (lf 3309923) (lf 3309923))) (node (node (lf 106113677910173) (lf 688168) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729259986953) (lf 134705073340424) (lf 57729259986953) (lf 57729259986953)) (node (lf 2040053) (lf 96760244781064) (lf 2040053) (lf 2040053)) (node (lf 13691314216) (lf 765696603746287642) (lf 13691314216) (lf 13691314216))))) (node (node (node (node (lf 548883) (lf 123156845821963) (lf 738678302369415200) (lf 548883)) (node (lf 6644080675) (lf 11543429172) (lf 6644080675) (lf 6644080675)) (node (lf 927853687049044106) (lf 1103509461450686476) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 141303956300009) (lf 114361020841992) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 112710479126669) (lf 1144024265575612488) (lf 8781695104366632828964) (lf 112710479126669)) (node (lf 846773498580123812) (lf 125358956036148) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 136354476007624) (lf 1130496975964553252) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195149) (lf 6272586616372495335436) (lf 3195149) (lf 3195149))) (node (node (lf 46732801187861) (lf 85767678656540) (lf 909831590682116158) (lf 46732801187861)) (node (lf 16711688377) (lf 981894675970048072) (lf 16711688377) (lf 16711688377)) (node (lf 123710025179345) (lf 16846028984) (lf 123710025179345) (lf 123710025179345)) (node (lf 3350935) (lf 6493992585651732906004) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186381) (lf 11543412776) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602264933595545760) (lf 139652607492186) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108541542600) (lf 909808493555515400) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539321) (lf 118757322440726) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597587) (lf 9060401204) (lf 792721500045443104) (lf 1597587)) (node (lf 94569074278532) (lf 105564659695680) (lf 94569074278532) (lf 94569074278532)) (node (lf 990904631520952460) (lf 1130493676490096662) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2105565) (lf 909834881834975240) (lf 2105565) (lf 2105565))) (node (node (lf 647215) (lf 139646433132555) (lf 118760006991910) (lf 647215)) (node (lf 11879702699) (lf 8486403096093294919738) (lf 11879702699) (lf 11879702699)) (node (lf 120410684874907) (lf 138000118136870) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 76970511876108) (lf 3277079) (lf 3277079))) (node (node (lf 14563860629) (lf 1144008873822109724) (lf 130854232637510) (lf 14563860629)) (node (lf 9224227823600260169882) (lf 9372062992111659581512) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9445746397715736690848) (lf 134704671522884) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3457353) (lf 972874286467776532) (lf 3457353) (lf 3457353))) (node (node (lf 2214846487) (lf 981886979388424232) (lf 2214846487) (lf 2214846487)) (node (lf 46734143692867) (lf 137998104625160) (lf 46734143692867) (lf 46734143692867)) (node (lf 1144045712428351662) (lf 999881586956746760) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 136348502523915) (lf 7453367393773962166294) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 13221601413) (lf 112162668757003) (lf 114359947280416) (lf 13221601413)) (node (lf 57727649128487) (lf 15302230102) (lf 57727649128487) (lf 57727649128487)) (node (lf 123709085573325) (lf 1103509462121775126) (lf 123709085573325) (lf 123709085573325)) (node (lf 9445881521099734106334) (lf 127557845188616) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7600842271574581133446) (lf 14630871130) (lf 792726997603581994) (lf 7600842271574581133446)) (node (lf 97318457409680) (lf 9150566947541339553850) (lf 97318457409680) (lf 97318457409680)) (node (lf 69825498701911) (lf 134705744511014) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277089) (lf 1044936278015803404) (lf 3277089) (lf 3277089))) (node (node (lf 50031738740763) (lf 125358017052700) (lf 114362363199556) (lf 50031738740763)) (node (lf 12953575611) (lf 15301525588) (lf 12953575611) (lf 12953575611)) (node (lf 1099004218327990436) (lf 1103509465611436106) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391835) (lf 8191264177221939052564) (lf 3391835) (lf 3391835))) (node (node (lf 12819095703) (lf 1117002666804314152) (lf 12819095703) (lf 12819095703)) (node (lf 47834058006599) (lf 16845832200) (lf 47834058006599) (lf 47834058006599)) (node (lf 2007219) (lf 114359946969096) (lf 2007219) (lf 2007219)) (node (lf 981870490002604060) (lf 8781695096670051434518) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 9740205152083120300038) (lf 1144016569262653498) (lf 7231916400593078714404) (lf 9740205152083120300038)) (node (lf 102816082649251) (lf 981890277923356724) (lf 102816082649251) (lf 102816082649251)) (node (lf 14698569923) (lf 1130493677161185312) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 7453151215494289850380) (lf 3252619) (lf 3252619))) (node (node (lf 1812111379) (lf 139653278654590) (lf 972881984928333872) (lf 1812111379)) (node (lf 1387137825643986964) (lf 12885606464) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 140202699612319) (lf 1103489672657010736) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244337) (lf 7231799298206673846292) (lf 3244337) (lf 3244337))) (node (node (lf 8043618172539944263818) (lf 119857237147676) (lf 122060287901790) (lf 8043618172539944263818)) (node (lf 35738356162593) (lf 14630469718) (lf 35738356162593) (lf 35738356162593)) (node (lf 135255904018658) (lf 76968364179464) (lf 135255904018658) (lf 135255904018658)) (node (lf 3309935) (lf 720658406301761558) (lf 3309935) (lf 3309935))) (node (node (lf 123708011454623) (lf 704552) (lf 123708011454623) (lf 123708011454623)) (node (lf 1477237857281671176) (lf 1103463281961631756) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 8121147495) (lf 4697931784) (lf 8121147495) (lf 8121147495)) (node (lf 123154362794024) (lf 8781442897289941483546) (lf 123154362794024) (lf 123154362794024))))) (node (node (node (node (lf 1138821) (lf 126455381057638) (lf 936838893184253984) (lf 1138821)) (node (lf 11476967587) (lf 126455380754484) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082885) (lf 1130491477332590612) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303956185273) (lf 104465953177608) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 112711552835717) (lf 15302492295) (lf 114361020842022) (lf 112711552835717)) (node (lf 846773498580074636) (lf 1867828) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1558297154224275530) (lf 1130507971080994852) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326221) (lf 6493974566855176880140) (lf 3326221) (lf 3326221))) (node (node (lf 10537312403) (lf 1035913683047612444) (lf 107764488126532) (lf 10537312403)) (node (lf 1414164371814629402) (lf 8265123239698251857992) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025113761) (lf 138004682702958) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506497) (lf 101165002178580) (lf 3506497) (lf 3506497))) (node (node (lf 103914654638221) (lf 15302230056) (lf 103914654638221) (lf 103914654638221)) (node (lf 1597507) (lf 9371981940512506298464) (lf 1597507) (lf 1597507)) (node (lf 8523735143) (lf 1044916484389896200) (lf 8523735143) (lf 8523735143)) (node (lf 3359103) (lf 972874286601994262) (lf 3359103) (lf 3359103)))) (node (node (node (lf 872488965) (lf 126452897726516) (lf 882806692772347936) (lf 872488965)) (node (lf 1026915284114751620) (lf 12886310976) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 1103478675795738646) (lf 6375989323) (lf 6375989323)) (node (lf 1810621) (lf 13959217160) (lf 1810621) (lf 1810621))) (node (node (lf 1302673) (lf 123151745466379) (lf 999906875724562470) (lf 1302673)) (node (lf 16040452267) (lf 13691732026) (lf 16040452267) (lf 16040452267)) (node (lf 9224362949183415074970) (lf 16845832230) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195163) (lf 999876089398738956) (lf 3195163) (lf 3195163))) (node (node (lf 12416458901) (lf 8043618171436002656284) (lf 122059750834270) (lf 12416458901)) (node (lf 12953559213) (lf 136353133035604) (lf 12953559213) (lf 12953559213)) (node (lf 1594330349826490402) (lf 1130534361507938372) (lf 1594330349826490402) (lf 1594330349826490402)) (node (lf 3260747) (lf 114361558532116) (lf 3260747) (lf 3260747))) (node (node (lf 4228112411) (lf 1144016568389681192) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 137998775795720) (lf 125907840311491) (lf 125907840311491)) (node (lf 202317522337840) (lf 909811792090447880) (lf 202317522337840) (lf 202317522337840)) (node (lf 864776894657298443) (lf 8560172038198548529174) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 882795696851353733) (lf 102260353220619) (lf 936859783905493024) (lf 882795696851353733)) (node (lf 57727112224777) (lf 14631141466) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709085556881) (lf 137999044362266) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249067257) (lf 1071984262045827080) (lf 17249067257) (lf 17249067257))) (node (node (lf 3288473613) (lf 1144034160575987723) (lf 999900283755282474) (lf 3288473613)) (node (lf 1466419) (lf 126456320278586) (lf 1466419) (lf 1466419)) (node (lf 69825364451415) (lf 1130500274902138922) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227943) (lf 8191210129628363997196) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897477251082) (lf 1144026466008154140) (lf 999913479639646276) (lf 85232590957989897477251082)) (node (lf 17114341567) (lf 1035947767908483156) (lf 17114341567) (lf 17114341567)) (node (lf 61029942616135) (lf 134705745363048) (lf 61029942616135) (lf 61029942616135)) (node (lf 3318163) (lf 1044949472692207636) (lf 3318163) (lf 3318163))) (node (node (lf 35736342732817) (lf 126457528238120) (lf 35736342732817) (lf 35736342732817)) (node (lf 56630687948871) (lf 16442245128) (lf 56630687948871) (lf 56630687948871)) (node (lf 2023603) (lf 90162503909384) (lf 2023603) (lf 2023603)) (node (lf 1144000076319801372) (lf 8781388854094412939290) (lf 1144000076319801372) (lf 1144000076319801372)))) (node (node (node (lf 352267) (lf 981890277923356683) (lf 8560081973902582349860) (lf 352267)) (node (lf 837764100167843978) (lf 13422362676) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 186922681647124) (lf 138001058627616) (lf 186922681647124) (lf 186922681647124)) (node (lf 3318163) (lf 8559955859918876213260) (lf 3318163) (lf 3318163))) (node (node (lf 12013707411) (lf 1117019160754192486) (lf 114361021022256) (lf 12013707411)) (node (lf 16577454265) (lf 9371927879724791709760) (lf 16577454265) (lf 16577454265)) (node (lf 9371954918371161129118) (lf 134704134488112) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3424565) (lf 8191029990041315360788) (lf 3424565) (lf 3424565))) (node (node (lf 18143888236565) (lf 123155772080156) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 15435874390) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047274537) (lf 909804095508938760) (lf 7047274537) (lf 7047274537)) (node (lf 3482023) (lf 720658408449245206) (lf 3482023) (lf 3482023))) (node (node (lf 106113677893777) (lf 125359358738472) (lf 106113677893777) (lf 106113677893777)) (node (lf 128107668971721) (lf 1130491476795719692) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986798679) (lf 122052099227656) (lf 7986798679) (lf 7986798679)) (node (lf 126452897726504) (lf 114361558581274) (lf 126452897726504) (lf 126452897726504)))))) (node (node (node (node (node (lf 286725) (lf 139647037456424) (lf 936856484967907354) (lf 286725)) (node (lf 15101075617) (lf 136354743648296) (lf 15101075617) (lf 15101075617)) (node (lf 12175256455500754599946) (lf 138001058463756) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2089207) (lf 909820588183601160) (lf 2089207) (lf 2089207))) (node (node (lf 1663115) (lf 1144019866924613643) (lf 1044936279626416164) (lf 1663115)) (node (lf 103915460059301) (lf 1671220) (lf 103915460059301) (lf 103915460059301)) (node (lf 65426780905495) (lf 1130514567882424352) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178761) (lf 7231799293808627335180) (lf 3178761) (lf 3178761))) (node (node (lf 12013756563) (lf 16644137080) (lf 1044949474571255856) (lf 12013756563)) (node (lf 1107989974287270038) (lf 139650862661696) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 193520556818464) (lf 1103509463866605616) (lf 193520556818464) (lf 193520556818464)) (node (lf 3440955) (lf 8559982885914686996500) (lf 3440955) (lf 3440955))) (node (node (lf 1279039888305635340) (lf 9371981903129110954012) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115557171361) (lf 8486511200076538052698) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500509225) (lf 720657306387382280) (lf 66527500509225) (lf 66527500509225)) (node (lf 3252619) (lf 828752501456273430) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204359) (lf 139649520558206) (lf 114359947018272) (lf 1204359)) (node (lf 1017911383730454691) (lf 112162669690938) (lf 1017911383730454691) (lf 1017911383730454691)) (node (lf 121510062301381) (lf 134700107087892) (lf 121510062301381) (lf 121510062301381)) (node (lf 2089211) (lf 14497021960) (lf 2089211) (lf 2089211))) (node (node (lf 139275) (lf 5772050443) (lf 12348604454) (lf 139275)) (node (lf 7449485359) (lf 17046683700) (lf 7449485359) (lf 7449485359)) (node (lf 122610379350219) (lf 1130514568150859812) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293455) (lf 8191075021639542636556) (lf 3293455) (lf 3293455))) (node (node (lf 10256777031044682629126) (lf 94568469659676) (lf 1044942878038360132) (lf 10256777031044682629126)) (node (lf 105015911276715) (lf 123158724870216) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709622460577) (lf 138003206357054) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227973) (lf 999880487445250068) (lf 3227973) (lf 3227973))) (node (node (lf 8117288054694580748428) (lf 109955995041832) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13624713411) (lf 1144040764491153510) (lf 13624713411) (lf 13624713411)) (node (lf 140203773452495) (lf 765694402843820040) (lf 140203773452495) (lf 140203773452495)) (node (lf 3506559) (lf 909828289865531414) (lf 3506559) (lf 3506559)))) (node (node (node (lf 2483134469) (lf 136348502523956) (lf 855771894828744736) (lf 2483134469)) (node (lf 10847144904496058220550) (lf 1671340) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027448523) (lf 1103489670912180246) (lf 14027448523) (lf 14027448523)) (node (lf 1720444884563640382) (lf 114362765885448) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1695883) (lf 136347495612427) (lf 14497218598) (lf 1695883)) (node (lf 4362477609) (lf 12482936890) (lf 4362477609) (lf 4362477609)) (node (lf 15101305037) (lf 16844898342) (lf 15101305037) (lf 15101305037)) (node (lf 3391773) (lf 792710504929165324) (lf 3391773) (lf 3391773))) (node (node (lf 118757994446996) (lf 105563585773596) (lf 130856380727406) (lf 118757994446996)) (node (lf 35738356244527) (lf 15034056800) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007331) (lf 16846094406) (lf 15504007331) (lf 15504007331)) (node (lf 3424597) (lf 972885281584218132) (lf 3424597) (lf 3424597))) (node (node (lf 10805829787) (lf 112163608395816) (lf 10805829787) (lf 10805829787)) (node (lf 1026932878649893058) (lf 137999715434504) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 811059) (lf 765699900402040840) (lf 811059) (lf 811059)) (node (lf 85770967351324) (lf 118761215672342) (lf 85770967351324) (lf 85770967351324)))) (node (node (node (lf 581639) (lf 1035930177937129530) (lf 792723697592221732) (lf 581639)) (node (lf 1400875) (lf 136354744074360) (lf 1400875) (lf 1400875)) (node (lf 1008921229322190992) (lf 134700509741082) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17248821441) (lf 666609713215078412) (lf 17248821441) (lf 17248821441))) (node (node (lf 11879456909) (lf 1117015860944044043) (lf 882806693846089776) (lf 11879456909)) (node (lf 1466531) (lf 8486403099391829803072) (lf 1466531) (lf 1466531)) (node (lf 105785658228184424395685918) (lf 1130514568553513002) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162411) (lf 999913475881549836) (lf 3162411) (lf 3162411))) (node (node (lf 102814874558611) (lf 1008892084881113116) (lf 127557308317766) (lf 102814874558611)) (node (lf 17114325179) (lf 139653278580820) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798918) (lf 1130534363252768862) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490145) (lf 5903651740395191353366) (lf 3490145) (lf 3490145))) (node (node (lf 10625756950164884652048) (lf 123151745450024) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1646665) (lf 16846028808) (lf 1646665) (lf 1646665)) (node (lf 1859763) (lf 1044925280483049480) (lf 1859763) (lf 1859763)) (node (lf 9060122664) (lf 999883785980133402) (lf 9060122664) (lf 9060122664))))) (node (node (node (node (lf 286731) (lf 109962706608200) (lf 999883785980395546) (lf 286731)) (node (lf 2617548835) (lf 16643981352) (lf 2617548835) (lf 2617548835)) (node (lf 120410416455883) (lf 1130514566540247052) (lf 120410416455883) (lf 120410416455883)) (node (lf 206716307161192) (lf 882802288551657480) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1206973497100812292) (lf 1035937874786959432) (lf 118761215787044) (lf 1206973497100812292)) (node (lf 97318390243469) (lf 119852807929908) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101272265) (lf 1130534359092019232) (lf 15101272265) (lf 15101272265)) (node (lf 3293449) (lf 8191029985643268849676) (lf 3293449) (lf 3293449))) (node (node (lf 29139004465171) (lf 1144050653250650123) (lf 8781695110963702595632) (lf 29139004465171)) (node (lf 1581241) (lf 1035937872303784008) (lf 1581241) (lf 1581241)) (node (lf 123710025212121) (lf 16845832262) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244351) (lf 8191075026037589147668) (lf 3244351) (lf 3244351))) (node (node (lf 103914654638235) (lf 105564659515432) (lf 103914654638235) (lf 103914654638235)) (node (lf 141300197630113) (lf 126458467762266) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904835899593) (lf 855765297221763080) (lf 136904835899593) (lf 136904835899593)) (node (lf 3449251) (lf 101165136396310) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 109955995041803) (lf 765699902281170976) (lf 1335435)) (node (lf 1315073083908046852) (lf 900825490133680192) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 990906280989769924) (lf 1130488178931875862) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2056413) (lf 909831583300042760) (lf 2056413) (lf 2056413))) (node (node (lf 253963) (lf 136348502523988) (lf 122058139484198) (lf 253963)) (node (lf 4228243495) (lf 105565599039546) (lf 4228243495) (lf 4228243495)) (node (lf 122610245066955) (lf 1130525563267301412) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 972867688861040652) (lf 3162391) (lf 3162391))) (node (node (lf 1302679) (lf 1035922482765021212) (lf 14497022022) (lf 1302679)) (node (lf 9224227824150620029082) (lf 126457259802696) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8302034753247350751392) (lf 134703328313412) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3260743) (lf 792714902975676436) (lf 3260743) (lf 3260743))) (node (node (lf 8117414157133615890572) (lf 426024) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15235375299) (lf 9372063008604333998182) (lf 15235375299) (lf 15235375299)) (node (lf 131407076245678) (lf 909809593067159560) (lf 131407076245678) (lf 131407076245678)) (node (lf 105562176487435) (lf 1044936278686892054) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 4630814725) (lf 864793387331960843) (lf 8191237162221244547104) (lf 4630814725)) (node (lf 22542605918217) (lf 1409108) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714443) (lf 138002669158422) (lf 16040714443) (lf 16040714443)) (node (lf 141304358756543) (lf 127557308317704) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1433759) (lf 125358956036107) (lf 127557845188646) (lf 1433759)) (node (lf 106114751766673) (lf 1026940574290886714) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332690034775) (lf 16443441190) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 114361558466572) (lf 3178785) (lf 3178785))) (node (node (lf 1269787) (lf 109961632350236) (lf 8191237178713918963774) (lf 1269787)) (node (lf 11732417495893935505438) (lf 16644669560) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 128108474179749) (lf 138002669584458) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424599) (lf 118757188485140) (lf 3424599) (lf 3424599))) (node (node (lf 10671579287) (lf 125357747929128) (lf 10671579287) (lf 10671579287)) (node (lf 1026932878649892996) (lf 134701985955848) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2056437) (lf 882793492458504200) (lf 2056437) (lf 2056437)) (node (lf 85767678558219) (lf 1044953870872936470) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 9740205138888510980100) (lf 1116994970222805003) (lf 118758261964836) (lf 9740205138888510980100)) (node (lf 10994520702000933650442) (lf 17047060606) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5839167571) (lf 138003206062106) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 7010429357724455305228) (lf 3195139) (lf 3195139))) (node (node (lf 14027202705) (lf 1867787) (lf 1044936280431722544) (lf 14027202705)) (node (lf 29140480991253) (lf 12885590080) (lf 29140480991253) (lf 29140480991253)) (node (lf 140202833862863) (lf 134702523875376) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309867) (lf 5903633724897170210836) (lf 3309867) (lf 3309867))) (node (node (lf 120409073868947) (lf 8265123215508996046876) (lf 1071984262045827142) (lf 120409073868947)) (node (lf 17114325151) (lf 17046683732) (lf 17114325151) (lf 17114325151)) (node (lf 1108016365787996386) (lf 675616911396012040) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3424615) (lf 936833394954944534) (lf 3424615) (lf 3424615))) (node (node (lf 123705863954589) (lf 139646433132584) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729259970569) (lf 138003608223752) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007269) (lf 12348342280) (lf 2007269) (lf 2007269)) (node (lf 9060384808) (lf 936842191316533274) (lf 9060384808) (lf 9060384808))))) (node (node (node (node (lf 548899) (lf 15302230023) (lf 6493992592248802672672) (lf 548899)) (node (lf 2886000675) (lf 119858310889524) (lf 2886000675) (lf 2886000675)) (node (lf 981897982156300426) (lf 1130534357749841932) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 141303956299993) (lf 118759067353096) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 112711552868493) (lf 1144024264971190283) (lf 101166478606374) (lf 112711552868493)) (node (lf 792728653582860428) (lf 14630469684) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1794139) (lf 1103478676735262756) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 828747003226963980) (lf 3244301) (lf 3244301))) (node (node (lf 46732801122309) (lf 981870486713860124) (lf 114361961480254) (lf 46732801122309)) (node (lf 1531963) (lf 1008916274136924232) (lf 1531963) (lf 1531963)) (node (lf 141302345490649) (lf 16443441336) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375425) (lf 936838892378947604) (lf 3375425) (lf 3375425))) (node (node (lf 121506572230797) (lf 11543429160) (lf 121506572230797) (lf 121506572230797)) (node (lf 9445602264933595480224) (lf 9372063002007264231514) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136355080093896) (lf 114359141564424) (lf 136355080093896) (lf 136355080093896)) (node (lf 3187075) (lf 999881586956877846) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597603) (lf 5771788299) (lf 936845490254118944) (lf 1597603)) (node (lf 125355869642914) (lf 981890283426496576) (lf 125355869642914) (lf 125355869642914)) (node (lf 990906280989720716) (lf 134700241043478) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2105533) (lf 114362363183112) (lf 2105533) (lf 2105533))) (node (node (lf 81605370723245044590002182) (lf 119855827861590) (lf 999903577189629990) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 109963645616186) (lf 12819243183) (lf 12819243183)) (node (lf 9224371956933029675210) (lf 134701985955878) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293463) (lf 909804095509151756) (lf 3293463) (lf 3293463))) (node (node (lf 12416458903) (lf 981870486713958428) (lf 114362766786634) (lf 12416458903)) (node (lf 12953559227) (lf 15302492244) (lf 12953559227) (lf 12953559227)) (node (lf 9445746396616225063072) (lf 138003206406212) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3162443) (lf 8560081965106489327636) (lf 3162443) (lf 3162443))) (node (node (lf 4228128799) (lf 125356808290344) (lf 4228128799) (lf 4228128799)) (node (lf 46734143692805) (lf 134700106678280) (lf 46734143692805) (lf 46734143692805)) (node (lf 909361) (lf 720660604922314760) (lf 909361) (lf 909361)) (node (lf 94568469200907) (lf 936856484699471894) (lf 94568469200907) (lf 94568469200907)))) (node (node (node (lf 11074183301) (lf 102263641767994) (lf 118757993791520) (lf 11074183301)) (node (lf 57727112241161) (lf 1409110) (lf 57727112241161) (lf 57727112241161)) (node (lf 123709085573321) (lf 1130534358420930582) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445881521099734106302) (lf 130856380121096) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1187857) (lf 1117012563415990362) (lf 972874287944171562) (lf 1187857)) (node (lf 864788446912544912) (lf 9371927876426256826426) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 69825498701903) (lf 138004279394342) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195173) (lf 1071957875780075532) (lf 3195173) (lf 3195173))) (node (node (lf 50031738707987) (lf 1035940074951065628) (lf 118760409710660) (lf 50031738707987)) (node (lf 140200686117051) (lf 704596) (lf 140200686117051) (lf 140200686117051)) (node (lf 1099005867796758692) (lf 1130534361910591562) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3440987) (lf 8560199058696801173524) (lf 3440987) (lf 3440987))) (node (node (lf 14966579351) (lf 1144024264971190312) (lf 14966579351) (lf 14966579351)) (node (lf 56630151028807) (lf 138001460477960) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056439) (lf 118757993480200) (lf 2056439) (lf 2056439)) (node (lf 125354794778635) (lf 828750302701420570) (lf 125354794778635) (lf 125354794778635)))) (node (node (node (lf 1138699) (lf 105558753935371) (lf 792723699068698660) (lf 1138699)) (node (lf 6862972516324592599178) (lf 12885426228) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698569875) (lf 137999447015456) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 936830095748923404) (lf 3260675) (lf 3260675))) (node (node (lf 1812127763) (lf 139653278580747) (lf 936856486444302384) (lf 1812127763)) (node (lf 169328347742228) (lf 8265123235300205346880) (lf 169328347742228) (lf 169328347742228)) (node (lf 1144037465621479630) (lf 1130511270421233712) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3309873) (lf 675621312663830548) (lf 3309873) (lf 3309873))) (node (node (lf 8043618171440365453450) (lf 9150566931048665137180) (lf 127557846040680) (lf 8043618171440365453450)) (node (lf 175926223028272) (lf 1117012562409111638) (lf 175926223028272) (lf 175926223028272)) (node (lf 1908841) (lf 765688905285599240) (lf 1908841) (lf 1908841)) (node (lf 3375473) (lf 6493974572352735019030) (lf 3375473) (lf 3375473))) (node (node (lf 10805813393) (lf 125358956036136) (lf 10805813393) (lf 10805813393)) (node (lf 119311039013061) (lf 1130484879725854732) (lf 119311039013061) (lf 119311039013061)) (node (lf 8121147479) (lf 111055640772616) (lf 8121147479) (lf 8121147479)) (node (lf 15301148679) (lf 882806692369694746) (lf 15301148679) (lf 15301148679))))) (node (node (node (node (lf 1204357) (lf 1409031) (lf 792721498568966176) (lf 1204357)) (node (lf 12013838499) (lf 1409076) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301387) (lf 134700106825748) (lf 121510062301387) (lf 121510062301387)) (node (lf 136904835801273) (lf 107764488110088) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 112711552966797) (lf 15302492171) (lf 118759067353126) (lf 112711552966797)) (node (lf 1433647) (lf 136354743648308) (lf 1433647) (lf 1433647)) (node (lf 1558297154224275482) (lf 1103489671851704356) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162383) (lf 828750301761896460) (lf 3162383) (lf 3162383))) (node (node (lf 10537312389) (lf 10469310492) (lf 909834889216999492) (lf 10537312389)) (node (lf 1414164371814563866) (lf 8486484168583169130568) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 141302345490593) (lf 1130511271360757822) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522881) (lf 882786895388786708) (lf 3522881) (lf 3522881))) (node (node (lf 121506840682637) (lf 126455380754472) (lf 121506840682637) (lf 121506840682637)) (node (lf 4765294659) (lf 136354475212896) (lf 4765294659) (lf 4765294659)) (node (lf 7449927727) (lf 1071938082556772360) (lf 7449927727) (lf 7449927727)) (node (lf 3383707) (lf 8191147084731138834454) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409359877) (lf 425991) (lf 101165807747104) (lf 1409359877)) (node (lf 125355869642884) (lf 1116998272247857216) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731147) (lf 1130500273559961622) (lf 7449731147) (lf 7449731147)) (node (lf 1153058959936684220) (lf 14496088072) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1433745) (lf 15301926998) (lf 1044942872669356070) (lf 1433745)) (node (lf 16040583343) (lf 1144026468021420090) (lf 16040583343) (lf 16040583343)) (node (lf 9224371956382669815962) (lf 138001460477990) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244315) (lf 1044912086343532556) (lf 3244315) (lf 3244315))) (node (node (lf 14563942549) (lf 102265050841116) (lf 127557308973160) (lf 14563942549)) (node (lf 12953559197) (lf 1671254) (lf 12953559197) (lf 12953559197)) (node (lf 15504023779) (lf 138002265882694) (lf 15504023779) (lf 15504023779)) (node (lf 3293515) (lf 855765297758978068) (lf 3293515) (lf 3293515))) (node (node (lf 6375596059) (lf 981890277923356712) (lf 6375596059) (lf 6375596059)) (node (lf 125907840344261) (lf 137999044263944) (lf 125907840344261) (lf 125907840344261)) (node (lf 974947) (lf 114359544266760) (lf 974947) (lf 974947)) (node (lf 900805696441352220) (lf 114359276191766) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 1105927) (lf 981886982408585274) (lf 118761215754272) (lf 1105927)) (node (lf 57727649128457) (lf 1117012565899018330) (lf 57727649128457) (lf 57727649128457)) (node (lf 123709085524113) (lf 1130496975293464602) (lf 123709085524113) (lf 123709085524113)) (node (lf 17249067233) (lf 5534689831825006821388) (lf 17249067233) (lf 17249067233))) (node (node (lf 2214731785) (lf 1144034161448697946) (lf 1044936280029069354) (lf 2214731785)) (node (lf 3959857203) (lf 9371981919621785370682) (lf 3959857203) (lf 3959857203)) (node (lf 69825364451407) (lf 138001058709546) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260711) (lf 936856484028383244) (lf 3260711) (lf 3260711))) (node (node (lf 85232590957989897410068490) (lf 85767679016988) (lf 1044949475913433156) (lf 85232590957989897410068490)) (node (lf 140200686117039) (lf 14630469716) (lf 140200686117039) (lf 140200686117039)) (node (lf 61029942616103) (lf 138004682899566) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342687) (lf 999917874464931860) (lf 3342687) (lf 3342687))) (node (node (lf 53328528777233) (lf 1671208) (lf 53328528777233) (lf 53328528777233)) (node (lf 98530627489893313900199942) (lf 16844898312) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056419) (lf 765702099425329160) (lf 2056419) (lf 2056419)) (node (lf 1144000075715018763) (lf 101165404831770) (lf 1144000075715018763) (lf 1144000075715018763)))) (node (node (node (lf 614411) (lf 12886007872) (lf 8781442902787499622436) (lf 614411)) (node (lf 837765199679471754) (lf 13690912820) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1531270608053633044) (lf 1130507970812559392) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3449251) (lf 8781316788803793485836) (lf 3449251) (lf 3449251))) (node (node (lf 14161191059) (lf 1144040758250029158) (lf 118759067533360) (lf 14161191059)) (node (lf 12819259543) (lf 123158187999296) (lf 12819259543) (lf 12819259543)) (node (lf 1144037465621381278) (lf 138002669371440) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3506485) (lf 828747003763834900) (lf 3506485) (lf 3506485))) (node (node (lf 18143888236557) (lf 9371954881531346681884) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389089) (lf 1144040757645852758) (lf 106115691389089) (lf 106115691389089)) (node (lf 66527500754985) (lf 114358604627976) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506545) (lf 936836693489877014) (lf 3506545) (lf 3506545))) (node (node (lf 123705863938193) (lf 1035951066443415592) (lf 123705863938193) (lf 123705863938193)) (node (lf 118761216090308) (lf 1130493675819008012) (lf 118761216090308) (lf 118761216090308)) (node (lf 17114800375) (lf 127550328455176) (lf 17114800375) (lf 17114800375)) (node (lf 1105960) (lf 999900282681540634) (lf 1105960) (lf 1105960)))))) (node (node (node (node (node (lf 548869) (lf 139646432772107) (lf 909811792090808346) (lf 548869)) (node (lf 123708011454609) (lf 139653278580776) (lf 123708011454609) (lf 123708011454609)) (node (lf 1486230763019452426) (lf 1130507969470382092) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2023655) (lf 114360618139656) (lf 2023655) (lf 2023655))) (node (node (lf 1155085) (lf 109960223162440) (lf 936856485638996004) (lf 1155085)) (node (lf 95119232770189) (lf 136353133035572) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104422856248672326) (lf 138002669240352) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211529) (lf 7453160222693544607756) (lf 3211529) (lf 3211529))) (node (node (lf 14161240211) (lf 17046757502) (lf 999917876343980080) (lf 14161240211)) (node (lf 135252279705750) (lf 1035940077903855688) (lf 135252279705750) (lf 135252279705750)) (node (lf 193520556818464) (lf 1130534360165761072) (lf 193520556818464) (lf 193520556818464)) (node (lf 3506491) (lf 828750302298767380) (lf 3506491) (lf 3506491))) (node (node (lf 1279038238836817932) (lf 136349911810076) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557105825) (lf 123159932829786) (lf 106115557105825) (lf 106115557105825)) (node (lf 136904835916005) (lf 81366410756104) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375481) (lf 936838892513165334) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335431) (lf 139649520484363) (lf 118757993529376) (lf 1335431)) (node (lf 1351717) (lf 102266124795962) (lf 1351717) (lf 1351717)) (node (lf 114912724033677) (lf 1103509461987557396) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056411) (lf 122058139484168) (lf 2056411) (lf 2056411))) (node (node (lf 253969) (lf 119852807913483) (lf 111063023042598) (lf 253969)) (node (lf 3154468903) (lf 7379562422871689527354) (lf 3154468903) (lf 3154468903)) (node (lf 122610379350171) (lf 134704134389796) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326223) (lf 738667307253137420) (lf 3326223) (lf 3326223))) (node (node (lf 1252047977422446598) (lf 94568469676060) (lf 1071964475802632260) (lf 1252047977422446598)) (node (lf 105015911211163) (lf 9371954905720602493000) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345441441) (lf 1130525565012131902) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162439) (lf 1044916484390043668) (lf 3162439) (lf 3162439))) (node (node (lf 8117414157133615939732) (lf 119852807651368) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14161584323) (lf 16644866168) (lf 14161584323) (lf 14161584323)) (node (lf 140203773452463) (lf 101165136265224) (lf 140203773452463) (lf 140203773452463)) (node (lf 3539327) (lf 114361558548502) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4630618117) (lf 136347495333899) (lf 882793492593016864) (lf 4630618117)) (node (lf 10847144907794660253702) (lf 11543429204) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14966989007) (lf 1130511268676403222) (lf 14966989007) (lf 14966989007)) (node (lf 1720444884563509310) (lf 118760812396552) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1302663) (lf 139647037456470) (lf 122059750096934) (lf 1302663)) (node (lf 4362477585) (lf 1144016568389894202) (lf 4362477585) (lf 4362477585)) (node (lf 15101304989) (lf 138002265882662) (lf 15101304989) (lf 15101304989)) (node (lf 3440925) (lf 8191147079233580695564) (lf 3440925) (lf 3440925))) (node (node (lf 118759605059732) (lf 9371810766343270563868) (lf 1071978769453793374) (lf 118759605059732)) (node (lf 69823350956091) (lf 1867980) (lf 69823350956091) (lf 69823350956091)) (node (lf 128108474425541) (lf 138003608223814) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490133) (lf 8191237155624174780436) (lf 3490133) (lf 3490133))) (node (node (lf 10805829783) (lf 109956800512040) (lf 10805829783) (lf 10805829783)) (node (lf 918844288368394372) (lf 16441982984) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 679987) (lf 792721498568917000) (lf 679987) (lf 679987)) (node (lf 85767544340491) (lf 999913476552638486) (lf 85767544340491) (lf 85767544340491)))) (node (node (node (lf 1237127) (lf 12482723847) (lf 101166075920420) (lf 1237127)) (node (lf 32438747488291) (lf 139653278957694) (lf 32438747488291) (lf 32438747488291)) (node (lf 1008921229322158224) (lf 137999044624410) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1157564758855778496) (lf 6272559594774731063308) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 14026940557) (lf 1144037459715145824) (lf 101166881488944) (lf 14026940557)) (node (lf 1466515) (lf 109964048269376) (lf 1466515) (lf 1466515)) (node (lf 105785658223678075989245982) (lf 138002669322282) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195179) (lf 1044949472155336716) (lf 3195179) (lf 3195179))) (node (node (lf 120407060603027) (lf 125354795253788) (lf 122060286967878) (lf 120407060603027)) (node (lf 140200551866543) (lf 15435874388) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798886) (lf 1103512766159634536) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3514795) (lf 828747003898052630) (lf 3514795) (lf 3514795))) (node (node (lf 10625756967207516225552) (lf 15301509160) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57729259987013) (lf 16443441160) (lf 57729259987013) (lf 57729259987013)) (node (lf 1728691) (lf 1071946878649925640) (lf 1728691) (lf 1728691)) (node (lf 102263641554984) (lf 1071941381091803162) (lf 102263641554984) (lf 102263641554984))))) (node (node (node (node (lf 548875) (lf 11543830614) (lf 1044953871141371930) (lf 548875)) (node (lf 2885984291) (lf 17046683688) (lf 2885984291) (lf 2885984291)) (node (lf 120410282221763) (lf 138002669076492) (lf 120410282221763) (lf 120410282221763)) (node (lf 25233924214) (lf 96761721257992) (lf 25233924214) (lf 25233924214))) (node (node (lf 1206980094371930122) (lf 13422878792) (lf 1044949473765949476) (lf 1206980094371930122)) (node (lf 103915728511117) (lf 15301525556) (lf 103915728511117) (lf 103915728511117)) (node (lf 16711950553) (lf 134701180567588) (lf 16711950553) (lf 16711950553)) (node (lf 3326217) (lf 8559964867118130970636) (lf 3326217) (lf 3326217))) (node (node (lf 46731190509587) (lf 900805692213231644) (lf 882809992917844030) (lf 46731190509587)) (node (lf 16711688377) (lf 13422461000) (lf 16711688377) (lf 16711688377)) (node (lf 123710025212113) (lf 138002266783818) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277119) (lf 8560009907512451268628) (lf 3277119) (lf 3277119))) (node (node (lf 86322065875085) (lf 109962706092072) (lf 86322065875085) (lf 86322065875085)) (node (lf 7121298999747529801888) (lf 9371981937213971415130) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1117020816129425608) (lf 882786895388639240) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473785) (lf 882787994900414486) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597579) (lf 9060384820) (lf 828759099197227040) (lf 1597579)) (node (lf 125905692565667) (lf 112163072344128) (lf 125905692565667) (lf 125905692565667)) (node (lf 936861435992506508) (lf 1103469879702585366) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056381) (lf 114361960480776) (lf 2056381) (lf 2056381))) (node (node (lf 385055) (lf 136347495596043) (lf 127555697704998) (lf 385055)) (node (lf 7449468967) (lf 9371810782835944980538) (lf 7449468967) (lf 7449468967)) (node (lf 122610245066907) (lf 1103509463061299236) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211543) (lf 101164465307660) (lf 3211543) (lf 3211543))) (node (node (lf 10805764245) (lf 11544002588) (lf 122058139484230) (lf 10805764245)) (node (lf 9224227824150619963546) (lf 136352864600136) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9445746397716005191840) (lf 134704134651972) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293511) (lf 7453277320681902964756) (lf 3293511) (lf 3293511))) (node (node (lf 1302559) (lf 102260219002920) (lf 1302559) (lf 1302559)) (node (lf 1017928978064244931) (lf 139654620758136) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 139654017433774) (lf 114359275798536) (lf 139654017433774) (lf 139654017433774)) (node (lf 13691314187) (lf 1071957876451164182) (lf 13691314187) (lf 13691314187)))) (node (node (node (lf 10000375941) (lf 900822189115768890) (lf 8560172043696106668064) (lf 10000375941)) (node (lf 57727112241189) (lf 136350985551956) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040845519) (lf 138003206029334) (lf 16040845519) (lf 16040845519)) (node (lf 140204310257855) (lf 130855843250184) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1695903) (lf 125358956437594) (lf 1044957166320730150) (lf 1695903)) (node (lf 864788446912544912) (lf 8486484160886587736122) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 69825498701915) (lf 16846094374) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211553) (lf 118759604977676) (lf 3211553) (lf 3211553))) (node (node (lf 50029725442067) (lf 9371846795140289593372) (lf 118760007057470) (lf 50029725442067)) (node (lf 11732696719620923834398) (lf 17047322750) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1099005867797004484) (lf 138003206455370) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3490135) (lf 999880487445512212) (lf 3490135) (lf 3490135))) (node (node (lf 12819095707) (lf 1035937872303685672) (lf 12819095707) (lf 12819095707)) (node (lf 47833655337027) (lf 138000520839176) (lf 47833655337027) (lf 47833655337027)) (node (lf 2007267) (lf 87965628104712) (lf 2007267) (lf 2007267)) (node (lf 85771235803164) (lf 1071975468637208598) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 79791760605864921497911300) (lf 1144016568994218042) (lf 1044925280483065892) (lf 79791760605864921497911300)) (node (lf 102816082665643) (lf 12482723892) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107603027) (lf 1130525562596212762) (lf 6107603027) (lf 6107603027)) (node (lf 3219847) (lf 7231790286609372577804) (lf 3219847) (lf 3219847))) (node (node (lf 1204243) (lf 1867915) (lf 1071957878195994672) (lf 1204243)) (node (lf 169328347856932) (lf 1144019866924777536) (lf 169328347856932) (lf 169328347856932)) (node (lf 140202833862815) (lf 138001058758704) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178801) (lf 675621310516346900) (lf 3178801) (lf 3178801))) (node (node (lf 6862900449933387776138) (lf 1026940572277620764) (lf 999917878088810570) (lf 6862900449933387776138)) (node (lf 9371810785588751483038) (lf 1008926169741606998) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1108016365787996386) (lf 693631310173929480) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3457383) (lf 972862191973908502) (lf 3457383) (lf 3457383))) (node (node (lf 12953329823) (lf 15301525544) (lf 12953329823) (lf 12953329823)) (node (lf 1477237857281687620) (lf 134705744510984) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 2023543) (lf 104457765699592) (lf 2023543) (lf 2023543)) (node (lf 9060401192) (lf 828759098794573850) (lf 9060401192) (lf 9060401192))))) (node (node (node (node (lf 77978150488493595035746308) (lf 15302230027) (lf 828752502127362080) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 123156845822004) (lf 3422871587) (lf 3422871587)) (node (lf 981896882577490058) (lf 1130485979774369812) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136905775456473) (lf 1044931877552914440) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 95118293049477) (lf 13690912779) (lf 101166881308710) (lf 95118293049477)) (node (lf 846773498580123788) (lf 1117012562409111604) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 52232909905995) (lf 1130500274499485732) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260685) (lf 693631313126834188) (lf 3260685) (lf 3260685))) (node (node (lf 10182836931262867980292) (lf 1008892084880736284) (lf 118760007991358) (lf 10182836931262867980292)) (node (lf 34638576050203) (lf 13422477384) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025179297) (lf 138003608961118) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408193) (lf 8191093040436098662420) (lf 3408193) (lf 3408193))) (node (node (lf 88521223348365) (lf 119858310889512) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602264933327044768) (lf 15302656096) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136355080077512) (lf 118757188075528) (lf 136355080077512) (lf 136355080077512)) (node (lf 3219847) (lf 7231916392896497319958) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 119852807651339) (lf 972874287273082912) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 1008911881190768704) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 137998775926806) (lf 1695823) (lf 1695823)) (node (lf 2007261) (lf 118760409694216) (lf 2007261) (lf 2007261))) (node (node (lf 1187979) (lf 119852807929867) (lf 114362363183142) (lf 1187979)) (node (lf 16040468655) (lf 112162668970042) (lf 16040468655) (lf 16040468655)) (node (lf 9224371956933029675162) (lf 138000520839206) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326231) (lf 114358604840972) (lf 3326231) (lf 3326231))) (node (node (lf 14563942551) (lf 10469408796) (lf 1044946176573243466) (lf 14563942551)) (node (lf 12685107373) (lf 126457528238164) (lf 12685107373) (lf 12685107373)) (node (lf 1859683) (lf 1130525565414785092) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 882806691967041556) (lf 3195211) (lf 3195211))) (node (node (lf 6375612447) (lf 1035930175722176552) (lf 6375612447) (lf 6375612447)) (node (lf 1459205866317692932) (lf 137998641561608) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7449944113) (lf 101165404733448) (lf 7449944113) (lf 7449944113)) (node (lf 94568470110236) (lf 972885281718435862) (lf 94568470110236) (lf 94568470110236)))) (node (node (node (lf 13221666949) (lf 102260219002891) (lf 999887084515278880) (lf 13221666949)) (node (lf 26940786647049) (lf 1008926174841929818) (lf 26940786647049) (lf 26940786647049)) (node (lf 123709085556937) (lf 1130491477735243802) (lf 123709085556937) (lf 123709085556937)) (node (lf 9445881521099733975230) (lf 1044957166320730120) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1140957193) (lf 1117012562409111563) (lf 909828291207708714) (lf 1140957193)) (node (lf 105564995960976) (lf 123157785346106) (lf 105564995960976) (lf 105564995960976)) (node (lf 69825498701855) (lf 138004682096678) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162407) (lf 855760899712466956) (lf 3162407) (lf 3162407))) (node (node (lf 85231410240267290920763402) (lf 13691486236) (lf 936859786321412164) (lf 85231410240267290920763402)) (node (lf 12953575599) (lf 139646433149012) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 16846094544) (lf 1892455) (lf 1892455)) (node (lf 3539291) (lf 118761215655956) (lf 3539291) (lf 3539291))) (node (node (lf 14966841503) (lf 119860458373160) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 134703328296968) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023651) (lf 999887084514967560) (lf 2023651) (lf 2023651)) (node (lf 10469212171) (lf 720660607472500762) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 106507) (lf 105562176667712) (lf 936845490522554404) (lf 106507)) (node (lf 783720904639398026) (lf 981894675969933364) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119860928987282) (lf 1130496975696117792) (lf 119860928987282) (lf 119860928987282)) (node (lf 3285391) (lf 972858892767887372) (lf 3285391) (lf 3285391))) (node (node (lf 5570224147) (lf 15435874315) (lf 972885283463266352) (lf 5570224147)) (node (lf 12819308723) (lf 1026940574693539904) (lf 12819308723) (lf 12819308723)) (node (lf 1008928926708908190) (lf 138000521019440) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375413) (lf 936831195797438484) (lf 3375413) (lf 3375413))) (node (node (lf 8043618172539877081226) (lf 9371927859933582409756) (lf 1044957173837004894) (lf 8043618172539877081226)) (node (lf 175926223028256) (lf 15033172054) (lf 175926223028256) (lf 175926223028256)) (node (lf 8121032807) (lf 792710503452475400) (lf 8121032807) (lf 8121032807)) (node (lf 3408241) (lf 7010483406417541988374) (lf 3408241) (lf 3408241))) (node (node (lf 12953329821) (lf 14630469672) (lf 12953329821) (lf 12953329821)) (node (lf 128107132035269) (lf 1130485979237498892) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523800679) (lf 13958955016) (lf 8523800679) (lf 8523800679)) (node (lf 15301926952) (lf 101165405093914) (lf 15301926952) (lf 15301926952))))) (node (node (node (node (lf 1335429) (lf 1409159) (lf 101165807484960) (lf 1335429)) (node (lf 15235063971) (lf 136350985551924) (lf 15235063971) (lf 15235063971)) (node (lf 114912724082829) (lf 1103478675661520916) (lf 114912724082829) (lf 114912724082829)) (node (lf 9445854497302812360888) (lf 12348604424) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6346382602072256233604) (lf 126457528541286) (lf 1044931877552914470) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 139653278580788) (lf 3288719403) (lf 3288719403)) (node (lf 1558297154224209946) (lf 1130511269615927332) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211535) (lf 720652910891106316) (lf 3211535) (lf 3211535))) (node (node (lf 85771907383428) (lf 1144000075715117084) (lf 114362364133444) (lf 85771907383428)) (node (lf 1414162721943142426) (lf 119860189937736) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709890961617) (lf 138001460543550) (lf 123709890961617) (lf 123709890961617)) (node (lf 3547567) (lf 81368558387220) (lf 3547567) (lf 3547567))) (node (node (lf 103914386137229) (lf 1409064) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033730115) (lf 139653010145376) (lf 5033730115) (lf 5033730115)) (node (lf 8523735087) (lf 693636807732150280) (lf 8523735087) (lf 8523735087)) (node (lf 3408255) (lf 8560081966206000955414) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2483101701) (lf 1105972) (lf 114361558630432) (lf 2483101701)) (node (lf 25841275035683) (lf 1035937877001551944) (lf 25841275035683) (lf 25841275035683)) (node (lf 6375989319) (lf 138001058545686) (lf 6375989319) (lf 6375989319)) (node (lf 2089087) (lf 122052099489800) (lf 2089087) (lf 2089087))) (node (node (lf 1695889) (lf 126452897726550) (lf 13959217190) (lf 1695889)) (node (lf 1450033) (lf 102260353433658) (lf 1450033) (lf 1450033)) (node (lf 15101305051) (lf 134703328296998) (lf 15101305051) (lf 15101305051)) (node (lf 3277083) (lf 828755799320117260) (lf 3277083) (lf 3277083))) (node (node (lf 14564139157) (lf 7379562406379015110684) (lf 130855843856494) (lf 14564139157)) (node (lf 12684992669) (lf 125358956970074) (lf 12684992669) (lf 12684992669)) (node (lf 15369789635) (lf 16443375686) (lf 15369789635) (lf 15369789635)) (node (lf 3342667) (lf 8560145015501272629268) (lf 3342667) (lf 3342667))) (node (node (lf 4228112407) (lf 125357210992680) (lf 4228112407) (lf 4228112407)) (node (lf 112713432342661) (lf 134700912082952) (lf 112713432342661) (lf 112713432342661)) (node (lf 974931) (lf 118757590777864) (lf 974931) (lf 974931)) (node (lf 900805692213133323) (lf 118757322702870) (lf 900805692213133323) (lf 900805692213133323)))) (node (node (node (lf 73735) (lf 981886979388424203) (lf 1044949473497514016) (lf 73735)) (node (lf 10920940892388331929636) (lf 125359359361120) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1008921229322191048) (lf 1130500273828397082) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17249067201) (lf 5682263784414951669772) (lf 17249067201) (lf 17249067201))) (node (node (lf 3288473609) (lf 15033491552) (lf 114360618369066) (lf 3288473609)) (node (lf 3557187619) (lf 136351925076026) (lf 3557187619) (lf 3557187619)) (node (lf 69825364451359) (lf 1130507971483648042) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309863) (lf 114358605103116) (lf 3309863) (lf 3309863))) (node (node (lf 87421711769747) (lf 10469670940) (lf 999917877686157380) (lf 87421711769747)) (node (lf 140200686117023) (lf 1117012562409111636) (lf 140200686117023) (lf 140200686117023)) (node (lf 57731273252903) (lf 134705745428584) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375457) (lf 1044953870738718740) (lf 3375457) (lf 3375457))) (node (node (lf 53330676293661) (lf 139651667968040) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217785703672605851654) (lf 134703730999304) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056403) (lf 792723697592205320) (lf 2056403) (lf 2056403)) (node (lf 11543830568) (lf 84667093270554) (lf 11543830568) (lf 11543830568)))) (node (node (node (lf 1155211) (lf 12885426187) (lf 882806693040783396) (lf 1155211)) (node (lf 97318390292645) (lf 119860458373172) (lf 97318390292645) (lf 97318390292645)) (node (lf 186922681532436) (lf 1103489671583268896) (lf 186922681532436) (lf 186922681532436)) (node (lf 3482023) (lf 5903633720499123699724) (lf 3482023) (lf 3482023))) (node (node (lf 10403111059) (lf 16643981319) (lf 1044931877553094704) (lf 10403111059)) (node (lf 16577454231) (lf 15302393920) (lf 16577454231) (lf 16577454231)) (node (lf 1144036915530023070) (lf 134704671359024) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522869) (lf 693635711173345300) (lf 3522869) (lf 3522869))) (node (node (lf 15944730714125) (lf 15302098972) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691323553) (lf 16643981398) (lf 106115691323553) (lf 106115691323553)) (node (lf 8121032777) (lf 118756651139080) (lf 8121032777) (lf 8121032777)) (node (lf 3359091) (lf 972865490508840982) (lf 3359091) (lf 3359091))) (node (node (lf 123708011454621) (lf 15033172008) (lf 123708011454621) (lf 123708011454621)) (node (lf 127557309112516) (lf 137998104838156) (lf 127557309112516) (lf 127557309112516)) (node (lf 16712130791) (lf 130849265991688) (lf 16712130791) (lf 16712130791)) (node (lf 1138728) (lf 855768596293861402) (lf 1138728) (lf 1138728)))))))
set_option maxRecDepth 524288 in
private def p32754 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6a954c06325254a9e0d8817d254b02d404592a38d3a1e54348523b8c522b6a33dc445247519ae21e84411a79001e36b86df0cd619ec342872f000d19ce33992a18d4202d294fc0b50d3a1a8433586730d0a1cac003c00700dd4a763c2872aa5371b7c3ad872ea533018c0328cc4a52f082c13e529585f2345a949c215048548ee03f862724754a462f085d5060d4a3e1d1848307c54a36313862509fd4a2e314807900f6317c66d9289a43a0ae4018827ca45706c40d98c5f245630f2943c44119ed4a161d1849908114a0e040922aa50303bc07a924918b949fe035800302451bc604482c90d261e5c378527d810a49ee22280d2a4f349d405a46778cee02d293bc7850d6149d635892738f0a1a8233bc6770d4549c62418b728deb19ec37a526f837206f46284007800e0f7a936c0df17c949ae3ca86ac845708ac50c525f80c200fc06e923f80d6489605a92250d0948c624181288d7f1dc435f522799de095c5e94d1b8526267a64fc62f0c5618a431280bb01c6489a615cc9f178a0fa46514779985632c466b8779049a2fc23bccc2b1962335c10680630ef218bc31486251a36029c05781af2462323492b8d0705260ae41b7837123a9346e6158cb119ae0834031923f00fe497c3bc86290c4a346c68382b5050633ac03d82a724d649b41b7837b04821b6c3c2924d0d42034c21b80b4a4db1de491f828319d60a9c03d806303ae35946b480b50d4219cc36d922ca4d7346c6839257191a03745f846778cee1acc0914d1b985632c466b820d247e01fc3bc862f0c520afc14982b904fa00c49248c7100f249ac92880e1191a492c68d526b8c520ae491f807f04fa009c92f84371ad2034c0eb8d64a4a30a840319247a47202d2615d23f0ef20a346838bf11856094466b4c2ba47e2fc402f8779051a341c1438ceb053e30ac33586d7245a335a90cc1b9024530ae91f8779051a341c5f880df00be486464685e10baa1a140359247007a30ac09d83068317062c928524780be04bc035803d185548665f88cd7247e1de41468d0704a20a1c6758215053e491c90c51d58592475412052698f2a1b5a91fcc150ef2499492b8c8d01b201dc317862d247e075c0e981cf1aca315463881a902fa03d403092310c4a048c35686af0cd619bc36686bb03ca05642678988a47f1de493282b50c52189491f836ea4cf1e5c35d52658c5e18a414b829b01060ae4930525f8ef218bc3148625016e02ec05e836f059a497c14b92638536498610d827ca4bf039c6ae525d883e357292dc44b09fd1c9e3ca8726a4b31e5c34f400982b21aec35f866f0cee1a7c39d80b50012101292bc1c90c52189415a837f06dd495635f87710e75494e36681e4a47348e435252518c52189c927c08102e549362f085d500ce0c1a925c6290c4a07241be836ea493073c90e524780c6090436b866b0d0a037c9189247000601aa923c06304a2048c12092458d661dc436e5243824601ac920c6ad0f2a1a12354c7970d5148fe1bd8d1aa47b18a411ec083047948ee20f8414a38702148e15239848248de33d86dea46b0ad407282d2a4671b7c05a867b0d4948ae3148627245508f615c8278846b08d400f823ca46306bc3148627036206cc6388c55245f0204915522d842a090290cd21918a948ae07f8176a4530b2405a86ef244b1e5434e4d69887e352a3bcc7790c5617542e68d690622187a6b4c7791ac2187468d47799ad24894535467f8cfe1de2913c39906dd48962ba8343230e18945365223a306182a6b4ca6b1ad217742ea85770ada29a2910c021243f00d4119521d8c52189c90dc08102ed461e2f89186a4330be468d52178afe478a8fdd1fb0e011a063408790a42b024c21a521382a2060a908c5f10c8d483e3c4920d8f321be233ec78b0cfa1c641ba520b88da11ea904c5fb07ae121a903c0d109f9481630092038bd6198c1878620a403471401b46838d061c528ffc50508da1d8c8fec74508f51bee37d83770cfa1c628fdc79d0ded47e636387458f1a1d123a8c7510f3a1b0a8fbc6250bfa19528fac74123e71e743a851f183fe14d23a5c79d0e9547be314832d065e0ba413b51ed8f1a1bea8f5c4c9012607f40d451e984460aec13b51e7867a18f28f2c2b904e91dd63cd879d0ee9478e30591e18a0611a63c5878d0ec5117e22f80bf08d1477e32d861ea3bb11b423c51db803a00cc1e351d9843a086c8e951d7865a474c041821b057209da8eac6d70f2a1bba198c629066e0cc28e9c6290661474605d80bf09ed473e312865f239b0cec31e51cb8e5a47263b886b2a38f03140658036a38b087410f85e8a387112c20c51c1889e034a8dfc0fd08ed46f62628430a377111c8dcc1cb09ed46de2ff8622a36b00cc08f51b3898a10d28d8c0b9018e08228d7c5eb0bfa18828d6c51b2357111c23351a9819a08228d3c6250c522b828d2c0e923470e2416b51a1856e16c28cfc5290a4218f28cec5190a1e18f28cccbe109322fb227cc085074a466227ac4f9019e13d28cdc1cb0a36111c27d51998836111420851978bbe17448cac4c923270cfc31e51918bbe174419e918f899218f28c6c2bb04f1462e262863c88bb03f408381a688ab115422e80d2a31317c42b885730aea16648c3c60d230b19148c1c78723031e743cd517f8bea183a8bec10702e145ee26684710935) (ReplayFast.packedGroup 6 0x17842ea81c503164c0c18552f7a3f624f404092f7038a48740c58031263d4bde49e928323f617842ea9317061618bc0e792cf05720ad414951fb8dd624f41be91fb26324c5c18692f7039e4b3c64882b504a2325a990d21d01f206b298cc93d0dd647ec040837d0c4e18a40e2817303ee4c6497bd2f719354c6692b8c9704a232428fdc93d02ee08cc381d2830bc217540189249061505de040862f0c5a189c314801d00aa01440ba8177038a06b2380c625154a24f4312862915c21bac94185e10baa4c748fd46eb927a020431282270dd64c640e2921d031600c498f8a6c8dd71c0c1be825b04ae24f4314860d0f161e3438c87010dd64c5c1868a6f14ea489e1a383748e0324f40408227038a062c90e8031263e18a41be9283244e28745158701061a28ea381c37d04ae089c49e928301021894314931303b2071490e818b0062489c381931f14da28ac5358701061e28ea98fc62f0c520a6c14c8d1b856609f2381c6250c522a945518a6f1a360c3c53a8379068e1c5c38e87990e3e1c0c3d3831b0b82191a913c5e10baa0c1492b9226a62724f4989931706222a8a989d319127a4c5c188830d06fa18a45818adf0e030d1c38046eb86fa096c12b893d262e0c3498c92830bc21754314860d0dd61e2c16e878d155a1c6498f46eb86fa096c49e9317263218343c5878d0ec61c643c487990e061be41148257061a017c94185e10baa0bc437580dd26264c7e1ba931d86860c2a989c6270c5221fc57c8aad063e0c6c154826b036a1b9c3cb869f0d9e02d40f384dd0a051bae49e92830c5230c41bc80f110fe2ab418f831b26260aa4375531986fa24f498b86250c522b8455292830bc2175498c830aa63711bc23c470185ba47ec18d82570e014c661a181cf23f64b3c12b824d056a32da98bd2830bc217540a1923d06094c562d78c8ca62707040df921106364c3e3cf92f38f321c0a636c05f01ba06cc0f1812324ee1b4262cc0bb05ad306607482d6927b31b449e8c19027e31825fccc59177b039414682ce927b318449e814118d924f69878c5f0c5e18b408581a718c20c3449e8bf9255a31641be8c5b049a2ef249ec6250c5224dc4a28989127a0b741a392f2a61f18bc316810b034e315c630830d06fa18a49878937128a24f41b991fb0496316a987cc61061a0df4162930f14e94c462f884cf242d4c3e0898aeca55b01fc072828d25594c3698087188dc71dec371530b8b5e3152340c6810e8d4c2649e8113158918362f8860ca51731e41288bc0a4574a2c9158cdb250e2f3c969c26b01ba4b4a983c0810c4e18a40bb81730c5e18b4018801d01f208cc14681aca5f74b0465b52e38f3e1d4e3cc87529a37189c54a84db1521313e162837486fb18a497189b906fa270c3128a0f068e07641bb92fb0e2d0df69718c4f1a36318c1be8c609a37313c97181d90c4e27dc3128a0f0ffe18a40e2817303fe27fc2678505099e1d843b287990ece1d4c3d2849d0b7e191a627cc4f02424b8c2f085d506860c141878389141a346c4d653058a0a11a430753018f1a1e2a68dc62913720b743128a0f0be218bc30787890f321be438182ef063e089c1328d1a989f4b8c980813526024b8c0a08c4ea607495c93252e38c5226e43128a0f0c5e18ac9718343068e270c1868392a60330fc9418c608e9f1d3c3b387a4a5c718a44dc862713ee189450789f30bf2136c323879f0f321c0c97152ff8f321d0a97dc7990e064bea97ec2dd05e14bee31492e313714be613e8cdea5ef18943148a2b14da0d1c51d52f58bc2175418552f386361c061ba86838d061c02978c26d0dd21e1436d92efa5264bb62ab85a8a5d717e42698646a5d30b7417752e7810218a413d82790062033490e5283839a4a0a972c0810c4e18a407c818f02e94b8e18d82dd13594b8631282bd25bf11242d7479b8f3a1e6c9084c1b933e306c65d825117a546668cc8bbc89bf054c26f8c6ea5bb11240695281853e0a84659523180c233a46719281038248c296dc43f19894b6615e92d78c4a16ba91ec0f92491306e91e92d725812fe660d92d917ea05ec5fc52d9830205f460c4c1b9836315c0bf8bfaa59f189431492cea47b48f496bc2bd0c4a18a496782bd25a3189406785aea59f0c341b7523da47a189c3148a5b133e28ac12581530c5228ac1a18a1d23f70b748fd523d8542018c91e82f9133e0944967813b17762f2c5db807b042a03c4375c1230d661dc4375826aa59f267c1288779247a4ae45e592d1259d168603186a30dba02d42d08248a5ab09ac969c0b524b21b9a372c7950dc94b462208bdca59f018c3bc82a500f619be05a869f0cde1b9c10a826aa4a3085492852cda57600ec04552cb842a158c12452c98f0a1b6a5e2c24b04a22f12963c6d10d131e1434452b780c6094495b52c185f24a2496086270c4a30dc96381b3038231d4668919b19954a26314807500f201ec62d8cb3039e4a22963cc37257a01843bc92c3054a19da962c06102454b0e2208cc4a4eb018405a927502514b0606f8bc8a57b03bc07a92bca3f70bbc8fd831aa57f1e7438052bda492316a95dc627010a1054605841f1a814ae607080df17812c063128b010b362c1295bc03d00d54ad62f085d524960c1a959ccc70ac634f2958c7970d254abe665867b17fd4ab6028809ea5571e5c3735273a4e6)) (q (ReplayFast.packedGroup 6 0x2d435087850db61a743ca8691019a03043148563186e09f499492f70416090c126932717f930de313862519be33943208499171d30ce06780cd0182017c3138629083200d41cd83a504fa33846598c3119c530b62218b01035e017c03c80b50d461dc4387869f0f2e1b9c01c81d3185930c62b1933e985b01e40d78c05197a1af41354c058c822fde18b8350960300e40e381d317f24d1406686270c52037406f80d718ae31f46448c7917f6321c994867b18ee321418b849915a100e65fc8039268a06bc06680c100be18a46168c3718a201e45809339180a30e413e821b1866093490f8c55055e30c460b80df01ae2fdc61e4c318ac6312260bd2330485301601c80cf019a18949858039186e0a9c5fc8c5126722c049a28c2d00f206bc066805f0c4e18946028c4b09322e4c3208c43256a4b4c6184c0596024d146168079035e033c060805f0c4e1064624839b074a158c623804107d20f7c394872b0f2e1e1433686a1002e02d407980dd182e30c409d8c3e97f317842ea81d7177b07541854b01819a0304314820b042a09f461c403980724be2359c0cd0b5d1ab6157805f01be02d435087850db6090c2ab8b008073033409080390d5a4d1495a8c570d6602ec066825118f64cac63c47818f321e042e446b38d5a00e409080cf019a189495a86b3055e4c52359c05f035e49fc36f875b0d6a1d0a356c039024203342f085d518ea4ad41854039977a00e497c86ad03ae334496d92bd25124d1462d80dd035e033c066805f0c4a1d0c63686b302fa1dc45ff86a3265202d465982ab26852ef697c80390d5a048406780cd0c4a32dc94885af25811ab69a281af19361ab462f8c6106f62fe2356c1af1936037402f807901ea1d0c63686ad0d6605e40be87950ee22fe434286a30dba4cb45de837b18094cb602f824d007e01aa602cc05255a326297cc12125e94a0618b834ca43f033c06692d699271a2437946bd819a0304314820b042a4be201cc37101ba4d140d7805f0d7a2fe462d80790e861ab435987950ee21a4434286a3243e02d401c8c91007e01ac12b8cb719764cb46498bfe8073037405d80c100be4cdc035803900762ffc956809f196e0a1c9405337a68a316c03c80dd058232dc9568bff264f00ec649521fa5b633440eb8cbd06e64c9c65b4bf9a68a06bc05d80cd19362fe416b8c5e97f306bc64d8bf901ba017c03c87430d5a1acc3ca87710d0a1a8c36e837d18062ef401d824d00d5326e06e82510542490a649c17d011130ae67592f719612fe606e81af0176033402f8bf900f21d0c35686b30f2a1dc434286a30dba487c128824d05ae2ef60d780cf019a189464b8215054e02d412492870aae16cc68346bd86e207649a2862f0c5a06a49a48bf900f218bc31681d9268a06a402f81af17f21d0c35687950d0a1acc3b886dd243e093412886b10f0a1af407a8179019a30ac0ac815709322ef464b8d0304ca075c9894bbd819a4ca45de8cad1926075c99b8c9aa43f03740d780cf019a017c312924300d60a8415382af000a00fc64b82452652155c2d98cea97f303749a281af019a2fe492182a1054e317c9948c5c97f34d140668251049a2fe2615c17901ba4d140d7805f0c4e189461587710d661b4c3a1812703ca140427a8c67090631ba615c1d901ba1a2c90f8c2a97f32fe462f521f8dba18bc31681d9268a06a406780c10c4e010490f84150cf6108c698521f807e00140668ca52696094490f534b81ba06bc06780cd00be18949218245055a0abc2ab8d210b661de2615c62f0c5a4d140d481a7019a017c035806d04a209346158ca5243f2ef467c4c2b809e033c0608627082a10642118c2b013a487a9a4c62f0c5a07649a281a902f204840d7805f18b601e407a87430d621e1435e81592692331c33d8ccaa69317842ea849919a2075c185534785520a7c6785345829a05ca9a1c5af19ad4d0602f804107da01b299fc3e907bd49fe06680c10c5248b4120929718ed490e02f927f0eb61b7c1208011000a490a93fc05f0d1a1ad493f533d888635a2939d273048d4cee3b8870e98e731dc97b8c7297ef4ca45fb5339887e312299bc0f5037201ec18b81570e864cd693b86bca4b3005c05a92590cd91bb63ad86ec992f18a464b8cdb24c3020c93052f784364bda999c0d108cd1c963c28724a663086c14b532f856632ca398c7130e614cb614e80e5265232cc1548cbd26570dec16b532980fe18a41418278a64f189421b92c319ae4c9615b85aea6471c443ad86c0a5474a8c05a531f80a20a1c98cc21b04654c5e34f80b4a627336c18b8cf0a60f4c341bc530382f205f49568c04a5ef18a4041827f04f548ae96381e2a3f7017c06b808900da1e2e34486948e8703d40914701862e09a237cc471099a1272375c2b506dd0df60668c58831701ec134417386fa1bac380893d23f64bdc381818b26264c5c1868173245605dc11c85cd0bba153c2f8860f0f121e2c3cc878d0df21d0c38c930306ea0ec4314834714de0bbc2e3847915894a2e12f86e30f1d48ae12e825119a905ce49e92830bc217542ba8173039e0c2a0b9c93d25ee0df438091fb03164c5c98992830102017c317862d0c4e17842ea862902e6487498380f9035a0a1c1858343259e461c14e82bd25f609449458cdb042a48aa981c629155a4ba453a418ba506) (ReplayFast.packedGroup 6 0x48e46634c058d461dc43878c04a5e302fc16b4c4b82a612646aa933d037a01e462580df01ae33e49948c0ca5af331c67c929584a24942602cc051aa94a4605a86a10d461e143b886db0e1e0aac01c86250c52331c6028d2124720dba625c05f0c52020c625523980be48b41288d0f06f633e2602c1bd1809312e13e8cc70416086c1578ca5016a093491c46e98d121ba20a9cc4b02a601e402f8625252a1124948829d056e0aec6818cd119d2085412892f0a5234a4494a4c6181be10e4630529598963562937d29524dd345e1bd8d16a54b155c2d54c4ba54a312c15d82b7053a03440618499037a054c03c86272616105433d841b08320e6c9608cf500be18942d48557262a331496b8cf6a62b017c21f8673198133d606f80d71805330602f872b0db60f7c1f48cc119ea08541288242a58306f403c805f2466336c6718cb319c2035c01d843f04a24b02985c2bb056e0a74068805f19ca33e466392d784a24b5a97cc0df087e157c63052d7842a189497852a598960adc14e80d10186126431386251a9a10641d292ed25494b061f49289a51202d2952c1bd00f2332c67e8d411a62094406f843f193f0fa462f4c6384a2305a628d25719f1312e31292df18950556314808304fa009c0aa4c4b8c4a1a4c510c4991a99099e67c8ce5068618bc315862901d6039c6428395052e28820aac62f0c52020c13c827d01a6086c960415382a20554133815318960af464f8d269897314401c86250c52327c693836f06e231b4644924b1a2d054e0a8815300f2017c6318c4b053a0af45fc86ad01ae00ec952529188924b5a69ec02901a5312e9698c630932099c0aa8151007218943148c4b1a420af41b7837118da32149258d0e98c712643138629062e34f4013802300520324065827d18c5099e1338c9f252a349a64fc625062e33a415d92df1ab1099e0338d3d04ce347c15e92f88d2711342d7426780ce34f424c815502a2054c03c805f0c4e10fc64f929108924b845fc8d2101ae00ec04284190736022c34a86930f0a1e5c338869f002e099c05a52918932019c69e862d0c4e4a44042844d082a10641d28435010e4be415e8bf8a5f3126494892d3889a4b5a64fc625193e112495a8cdf057a16ba64fc067007218b43139291010a113420a92a30832337c1d282bd05f210d406980e5193d4a4669082f91a1d34f624c83172522338c9518d3ca583039c14d52a38c52020c15d827d006a189c2268418a5230c5c24c815102a601e401c805f087e4a4496080eb08924ad46729233010a035c01d80d301160a7495152c1893200e431686271a9a0214226841508320e9421a80e301a60aec6735291887e01e402f86252522112495a8c772466037401d92a7257b0a742d752b588924a7e31282bb0b5d4a4624c862d0c4e18a46a68085089a105420c8035074a10d40439233057609f2944c6a10d1201ba942c52508cd310e3138c431a4d49fe608867b1ab149c660a867b1ab92fe66938d23180e12645fc523399d2300467384990cf6339290fc641172535a63138629192f0c5c56846a78d4e02d2625cc510932312a136c26d080d310e9388c4284d30c5c0ae801104d131ce02f812498df02ec06682d298c71064672426d85520c5c00a826c980b0aa46024c6184ba0fac62fc05f253d315e18b8aac98ab02d435187710e1e0d32624c0b5188f1a8c3b8870f06a130de24192748cd719ac6a584391aa930ce34e80b497f319ec6904a2186e60c5c5104039819e033431285af00711ab621f8d1e807300e40e986ad16032c0415782b119792c0666b82ad1a551ab6580803903a62fe49a281af019a030402f86290d5a335c6388d2b1aca35a403c80b50d421e1436d8c3319d609f4105821b196209341204c33a68a31c403c81af00be35a405a869f0f2e1b9c35ec317042a09a2356cb010072074c5fc93450d5a33446938c6f0d7a33a418b8c330882351a619c6bd19d208549a28c6f00f206bc616c05f016a1a7c3cb86e704d91af69a28c6f00f206bc06780cd0182017c313862904fa00d4105821b083232b46a8824d087a305c2b18d468d5b2c0401c81c703a606bc02f862f0c4e18943158443186e0e5461686ad00f202d435087850e5630cc35e8c75197a331c65b864118911af606686bd188e09441268c968d7b18ac31781d3038e0e5406680c10c4e1894314820b041a1af413e8c970c8231dc6728c4986e6126457d4c47888606bc02f8079248d1ab6315862f0072074c0e3839508864d140d780cd018218943148c5b18c6315c62f8c5d0c8209441b9827d110a082c3564c2d8c5618bc01c81d3038e30dc1ca8443268a06bc03d8c2d18b6318c62b8c5f042a09441b986ac986f05cc2218b010072071c0d7805f00f202d435087850db630b461b8c7518e6093493f4c3788862c040d7805f00f202d435087850e5630b4619869d0f2a1a143488039038e074c9a280cd186e311c62a8641189212646729329264e303262ac079019a337c9949327180d31265808039038e338c9a280cd0c5e18b4313862526524bdc0d4897702fa4cb45fe4c478c5e18b43138625197a331c659864109324ca40d48bff02fa25da61bc443160206bc02f8079016a1a843c2872b185a30cc34f87970e6e00e40e985dd0baa15cc61b9285198d30fe1d18408986f110c0d7805f00f2))) (q (q (ReplayFast.packedGroup 6 0x1b6c158805f19ee300e1288240829f0ac40dd807900be02d401c86270c4a053c65b8bf917fb034427f4bf981061a743ca868500be18a413e821b192200fc12b806a829f020c02f80390c4e1894314856309fe0344223827d19fa082c6314089810601e402f80b50c520acc97b84df04fa082c044869d0f2a1a4403c8c471815022603c805f016a1a7c3cb866d0d3a1e54348814f007e2fe46638bff074602225fcc05f0ac6093460b414f8d3e1e5c336869d0f2a1a4403c805f194a2ff41d1803b0113053c0444bab8072189c3128ce7088e13fa56ec08f02a600e431386251ac23574223851309f52b6e35087850db6335c1a18b0100be30ac126820d04811dce67192b51a81168e21c826687370a8c1568cb682a7189c312803902a5099e67292b51a99054e22784fe811f054c04782671a8e0e6c56d87731a4e49bc6b28cd10556110403c805f042a168c2b18add182d1dce56d807903761dca56dc0d724fd1dce6b28d4708820aac02f80b50d421e1436d8d650556351c02f92cb19a10e6e0a9808f1aca099c6a3844100f233a466882af0ac62b6c1cd8d2703761dca56dc08f19d2099c06f8c050566340a3b9ccd115b6351c3b98c5f15bb09446814adb8c4e351c1f48d3709f235623b9c039056619cc6ac426782a6023c13380dd01be035c6448d031822495c69384df19d20c5c6688d650bba17543148d470e1f15cc377c56315b5137e159932884cf054c0478d651aa210f41338d2719a2054c0478d65073633a403c814d0c4a18a42d18d0304a2283c92884df1371168e01c86250c520ad468b836e873701e401c805f0c4a18a404182b919a209f41b782af0416086c1b88cad049a090436f86d70eb61e5435286ef016a0b240d88d0324ae3222133c153011e359421e80790376017c15880b50d3e1e5c3738cd104ce1af46744267811e054c6b2843d00f206ec02f82b1016a099c2da8d0284cf1a743ca8691011e01e41599329188e30420a7c14f002d023e047826702a6168c387839b01be035c5fc82b518050e6e0a98267011e168c38786b1010a189c0688419074a0e6c14e933d037a01e402f80b50d421e143958773056a337498a856319811dce0a986b100be347c65e8c311a391c3e042862701a210641d2839b053a17542ee8573267a06f403c805f0c4a18a418b870f016a035c95d92710c822b742b192ae8e1f0a740de86250c5230b435187710e1e1a843c2872b267a017c6a58d3b06a20fa426d83dc8b47099c01c8bab0b46037406f80d717f2300c3399257190d168e047815317561ac41558267267a06f403c805f016a1a843c28c9f19ba30e499e8079037a1ac4155805f016a1a943ad87731a1a158c2d14d0d997a330697d8cba98731b6c15580850c4e30e427c844508320e6c2cd8cc099bb331494a8cf6993f054c99e8079037a023c5d586b10556017c05a86a10f0a1b6c13380390ce6327a658c36f06f6343264fcc391a8119ce04286270ce530e6155805f2596332a5d5c15304ce023c0de80790c4a18a418b8bab185b19045704bab9756035c9384bab99ae0854154933d185919ce22280ed1a7a1062047c153011e1ac41338085267a06f403c86270ce62eac068829d05720acc20c8d1f197a33c41d2856301be094464f8d1c975719cc0a9808f0d62099c01c86250c5230145d58b01054a0abc1b78cb706f632ea5d5c627010a18a413e8035082e106422282790baa17742b9933d037a01e402f80b50d3a1e543488c47181e108c04e8cb10b3648ec0a889828d631de46954673811e099c0a9933d037a01e402f8ceb1966337c1578bab180a19cc3584bab82a633ac65982af011e337c13380850c4e034415a8419074a4b02358c6b1246230e417c8cdc90e702d434e87950d220232047c267010a189c43980d1083200d414e862917560acc13d808f01be300e67a867b19f9023e0a9862704ce021420c83a5082a4cf40de807900be189431480b50d3a1e543428d0f0c8232c433d8ae100f2017c05a869d0f2a1a440a8808f259a2ffc601856304a22882658c62d0c4a18a421a809d196218944c44d0f80be335c6a58d071a76094402083e900dd2eae0a98bab19d521ce1338873180b021401c862901aa037c06b923304fa009c069844519fa4ca4607487382a60d0c580862704ce021499e81bd00f2017c3128629016a1a743ca869110e619045d5827904fa00d420c8417088a3014658c15115c1311e01d808c980b017c05a869d0f2a1a44312808f181e02744c44bab8c82054c2ea85dd0ae618946718cb30ac62eaa439c08500f2189c3148ceb04fa00d410d84171962497401f808d1829099e24c8153267a06f403c8267180a33946238d21056a21cc96b4c4782a612646aa8c0519ca099c14e933d037a01e402f8c47016a0374642834318a317842ea8c4b861604d41814c478c820c5c0de8c46980b054c99e8079037a099c14e805f09320acc67c80df198e09446aa92b3144349cc05a42679442054c24c8d55267a06f403c803900be312c67282ab180a099c690929110e7037406f8c511909099e67286250c520c5c320887310de034c0768266980b054c24c8d5518963394155933d037a01e402f80bf180a02d406e80df190a33e416b83891a1d30160a984991aaa312c67282ab0072189431486a10f0a1b6c6028d2106de) (ReplayFast.packedGroup 6 0x1e402f8b01016a1a8c3b88759011e189c312866b19ae32cc35d814f09ce334235dc0d117f119ae1338405160217542ee85730112189c648808902a609a403c805f016a1a7c3cb87370d3a1e5434286271a1e13e461f8d5484d317542ee85730c4e332c6488d5c84cf10140a980790c4a099c63b866b268e09a46058cbc84d301e402f80b50d3e1e5c37386bb011209a2335c40504ce1dca202c1bb0362317c335426784ce10140a99347011e022403c805f016a1a7c3cb86bb0dce300c1348cbc98071a843c286db0892017c312825125dd101604780890c4e18a46658c7b1a45099e047808900f2017c3138c0308924ad46318cdf037602d464c869f07d21e5c67086bb0e6e13e463a840504cd300e04786291996339c69182ad01060aec13e81bb0416300a047c1530112023c4dcccf7196e26e4683408f98420d0c0a98cfd0b3211240474c2182a633dc0a98c21011233f464f8447029d30860a98cf1037601e402f839b016a1a7c3cb86bb02a633c40dd8cfd011201e495a931302ba03cc07a8c2098f7094463d4ca584a23302601c07900be02d435087850db6300a605c215181616a264fc5d50bba15cc313862519e232dc6838d03171f19042b18b8e993301e43128cb304a24bb46564c3d9a06120c61e470f96021c3c3bc4c21987a34040998c2098f70c5c4d94c7788923502567cacf01692b5605a8c3f159f347434f4acb889e11246ac48d397262e1c2698b728ce7189c312862915aa2b2c2698ac88cd706ec0de8d2682a700e40a988d3086e304415a877908823504339866a91a7054c0448acf0c520ad401c862506de0dec92686271a2603b446980d2959f2b3c0a98629056a00e43128cb0989b00e431282b50c520dbc1bd925718f52b3e0a980390c4a0ad4314836f06f6495c56781b118f52b3e56781530ef218a415a80390c4a0dbc1bd8cbb007218940a982b50c520dbc1bd837124ae01e402f82af0ac602d4510869d049a1e5463d8c990d9a4c0c0f14acf807218940a982b50c520dbc1bd84491a251cae153922c82a7054c044872b1822347c3588cbd1373189c2ee85d5193d1cae0a98d23197a022431385dd0baa11246528d1e82a7022401c86270c4a054c21b84ff0e55237631384370c4a00e427d8d410a263512395c72b267a35942208cea8e5710dc60841538e56053c04486270bba1754223844f02a626e464f8cca8e57022401c86270c4a18a43958c11159e33446658cd70c8203b456a88d911ba034c18b932e959f06ec03c805f0e5630445808acf01692b6e0768d16959f022431385dd0baa15cc6758c9115b51cae3958b01194606ec03c805f016a1a8c3b887590112189c2ee85d50c4a15cc5678cd11996335c273c64109ce2e3c1eb855b199e2c841fd8cd4959f06ec03c805f016a1a843c286db01a2031404486270c4a18a46268563159e2e3c18b864119d24a5c1244c4d837601e402f80b515b702243138629192e2b6a395c0d1037601e402f844d089235346ac8ccb1a820ab405a86a10f0a1cac695928f189a31dc6ab4d2b8c4a4a9268ec7970e6d345e04182b301a53436042841499d7189c3128d47243e352a66ec0e501a532b602f80b50d3a1e54342806f000a305a273c64109cd328e04486270c4a18a46a38cc51a96190456a831719c64bdc651824d13f12ffe65e8c910d61137e65984df17fd32963588c9f8ae632462b18b8c9913301c26f8cde98ef17842ea8139060531d60dd808900f2004c1d1815d062e099a047d2d90d61022604786270c4a00e404484fe98bf189c3128c5e98c7189495e4c5f9a46466c63e4c398c4e10660428418986349340694089811e26e4044808f089e1ac422385dd0baa30c467e8ccb0ae6158c1288a08986300e431280d10c52022404784471a460dbc1bd8d128e1f0a941578cb68113023c3138625011203743878d412336320a4dcc4471a811c3e047808901ba035c06f8c2d17f60c5c387808f089626e2387c6270bba17543128629182215cc387919b191a1bbc63a470f8e1e3572616c6270c4a31e48cd8cfc97f7189c3128c15233631dc26f8bfa982b303c26f8ce695c333ac26f8c149373022406b80df0156023c02f86250c52111c0a98d4d19fa303c1d184df19ce0c5c570826d0f2e1ca44dc859b07bd26e63148069137109b6373873704d91c3e2ee85d50c521c3c66546d7810a189c2258419074a189401c84fb082a0c5c132862f0c52304436b867b0a26115c14b8a2318570fa469a46d78552017c6658cfd1a62094402083e900de1a143ca86d724590226313808f0c4a00e492d808f0072189c3128089086e13fa556c373155930463129324980b189c3128039086e13ec21c8c049817017c2ab8c1704a233da602cd4f0a26353256ec0bf01a20b4a044cadd0b32022415480790376017c05a869f0f2e1cdc37383170bba17542b9826d256648ea136c07904d93006313862509fe054e223844f1ab90226047815301112eae0428627089610641d28625007213ec20a8343029a18bc316862b19c6338422083e919d6339c33d92d32336115c60081a9056e31dc1ca817d19b60dcc49f41538c4e189401c925a8113023c0a9866b0111053e01c928c81132b7415881bb011e2eac044814f011e06ec03c8cc50562017c05a80390c4e18945fe80830c5209f410586a10f0a)) (q (ReplayFast.packedGroup 6 0x2fc24fbc03917d926f601c8be8937300e45f0498b80722f7246ec03917b1219e01c8bc890bb00e45e0477980722eea3b9c039176d1d0e01c8bb28e7f197431e4737857a4b72388d22b00d51c3603c80f302f6055a377c42708c5069606f92b68347069431d81a28db70a8c0708373059113660dd80630e850d4628d91ba8253136493a812909ba1ad4359835089b3136c26c8c488d73145c0e584fc8d671d6c38843978db61e14386438f872e18d41c746ad8e261cfa350c153016a18a415a862506f631641b7469d8f2a1ae2091c0f1024519ce07282d68b470c3416b439b8102074436b42c38c52346a0a9c03917a502d60a980b484db04ac08440b5816a24f20aac083231902d635d8c51016a17842ea8bbd0ce600e43508bce816b18ac3178673072a05541cd81bb00f2189c312826d198e33e4642806306e6038416180b51aa2168c27f84370d59168e642862f0c5a30340d485a2816b32146aa81bb00f2189c3128629267a190405a8afb155e1a740a887950d9a078a161ccf9190a0dcc315862f072a18a462b8ce484db19cc313862504da1b9c35082c30d6613fc2238c868d670e6c31386250d6613fc2238cca8d6703841b981bb00f2189c3128c01087a13fc356c063010618a4068844704f20a1c914824b19511a86315862f0ce60e540aa80390c4e18945f88bc123322fb41b9864115f5168e0be89448587189c3128bfd010618bc314926304f109b6315862f0ce60e540aa826d007218a45e58bc1062e2ab2136c39b0c5232dc66d93130b46341c433826d0f2e1b649658cf682ab055416182bb25a1055631786730586020c15d862904f209f410d829b0d42038c013839b037601e40aa80d308924a6437386290576020c13e821b007218945e4926d178a4a9451046a18ce60b0c04182bb0c5209f410d8155073606ec03c86e700722f245e092b9178a018c1b9922885871894161869f819e1aca161c03917c219cc35286a10cd61b9c18b86270c4a466c339839b037601e401c8629179246645f6806308761ab43cb869f0db21c2c05a86ef15560b0c91646ef83760dc494046e780722f3a350c6a50892189c31284ff0d411a8e35180b48d4318ac3178673072a00e4313862917962f3c5e09199062e1a82339c5e10baa0c2c09686728dbf123429a46738ce61aee01c8bd48ce718a43398083056609f401386bb0d4a1b5e07686bd888e034a35dc6b10baa17742b980390c4e18945e48bf117ba46645c78bec8d6301a435246738cd619cc49e80390bba17543148bc917aa2fc418b85730dde2f72339c67301d20adc2f085d523460c0a356c6e700722f2435e8bd48ce701a46358c1100d219ac2278d231a9a2b2c18b862b0c5a14c424c86728d4b00e45f2466b80722f2a26fc2b705ad10560fb839884d30dcc0f14267931a262c1a389a282e709449214039807205ca0a9d28325e9023e0778c3681131c9c34240698892304201cc0390112023c06a80dd01be01a40a98cf518f233f403f89b9057a11249258c3082a701a404780dd189901a6044808f00d2347c06e8c5f188631f409b8d2480d3099c034414f8e3e1c741bc40698112023c06f806901ba053c6168c9f19ed053e04780d71912023c06b84df01ba2fec0348ae1011201a42ee85d50ae6328c2b18627171901a604780df00d211246088cf700d21124608808f01be00e40a78cf1062e023c06f80dd18f230b404486270c5233bc09a8c3d159101a604780d701be035404480390c4e18a467e8d23181e305415b831700fe2174069844f159626cc04780890c5a189c315862900d22ac4339848d0a55023e0448153011e09a420a87790b464b0c128866a882b09a4047843725b109a604486270c5209a464b84148d430dcc5554415811e105499e86b10d42349a20ac08f086e00e43138625082a1ab427f8d26882b105435d86a504d2054c044862f0c4e18943158629062e1b5c8cd839515560dcc64146d78dae18a4313808904d20c5c3528cd104a226ca36bc08f0d4a4b6c1288269062e18a404486271365105635d8269011e10dc044814d007218bc31686270c4a10e421f86d71a4e348427d8c5f2336021433d84f9082a144c22b81a9180e30ac0be89488daf023c21f843902a6022418b86df0dae301236fc2650c5e189c3148d510cf60a5c51446bb84d2348c6a0808f087210fc6a686d71ab11a960a98cf104d233dc0478153087210fc67c86d71a0509a60478153011209a499e85a30d4a1aec22088dd1a8d1aee31786270c4a18ac3588d652336335c1ca8c8d04a20dcc4de46a5811e4cf46ae8d590d43110446e45a3a50e341a134c08f02aa337c671843f0b462eac6744155886e4a7a0a7ccfd19b60aec0aa408f82a60224047814f04d23294335c62713ed09a6312814f057a09a496f8cca89cf03d40dc8c3684d3023c134829f0c4a053c15e807900be094491686df0eb61a9405a81bd159616ba134c08f029e0af497080390c4a18a41b7837100be339c041827d1996082c12882a123a9099e0448d68829f053c662814f080a01e402f82671602023c04486270c4a09445108d4b0b3627e20a7c40500f2017c1338b01016a1a843c286db011e053c1348317197a1ac41288563252509a604486270c522b420a7c5d504ce17742b980890c4e2ffc044826704d217542ee8573080a) (q (ReplayFast.packedGroup 6 0x1dfa8ebd2e30939475607580e31ce9472e01d808aa383126420451bb837203d40ab51b781060ae406951b581e203d472f51af820a486a8d6c66d0d0d1ba6374818aa34708540c5519980b200da8c6c65d0ca545f62a190f78c0e17a21cbc397069d35a632885ae9acb11042ad83de9ac306cc570d279024d1d8e1938ae085b3140c3b0876325fe4c0423f847b07ce16fc30542d185b202f41684d5da3da1c626acc35305c60caa6abc4c9013a06b26aac52f0a6212342314a9d953a16044d44d519aa20e6266ac34319a9354661f85349a8f11b46a34d4f89a6353697585051a971d743d24d47a5d611ec3d0c7450f413516331863c9a8303e40b74d3d81ce11921e6c3130c410f161e28021079934ee07380a29a6f0e941e34d35899e1412251c4db094534c623692ff08f134ae1a3831c9a4f05a40d54d258bc615442a78059074e0f1a382c70523da4bf2681cd0308f5348e0ff83929a430d0c1964d0f8986343a68fd2ff09a6346e3b085029a1f05a425b4d078a8200da24fc4cf093d340e3a387910c1d340603c807d199e11bc8fe875499fb17c43074cf985720dba67bc4c119eb17b431e4cf18a8214fc01b4cef88f6042c0d68ceb83b2142a674c3370c79339e2fa860f03fb4c341bb41ed83fa07b40694ce58226061a671c34306ed338695f86c2863f0b7418f4cdf843609da66dc6570caa0cac15d844f0b59335e03c807703be0612668c6f919a21d5266ac1d907253346980860e999f11bc250472f80c61cbc94e923719974a840068242998f00741194cc5836203d424c80089983130425d4cbd9866078a65bc053014132ce6868419074a46ca658c055047132b61ef8ca9811201ba35ec1cb01d61af2652c06109061e0c8e581249947010c03080d91936048c64fd26b0d21326e0c0808a99330a8c1b9834c992f17b411c4c918082037c12e83ed00dd3156151837318a9323626381ac991301041f483df011201b2643d0fd190b0fa487b4c83856e31f622485ac98f7073407f816e98f312bc5144533817e02f42d7452d8a6618cc296471186e606d43884c77837e4b1263ac16f249e041c25a4c7385a603442314bbb87f62eea636c0ed05a531ae24a84f698c7111c27e4c61856a0dec62c4c5f97960f1a615c38d070e18f224dc46f09352fee1068bfb26590916615824498b303b416b4c5780ce074c0694bd980aa2f643b34c51870618f2626d26b24a5310e1b783391885312628084f6988f0c5c0dd815698870b8c8e94c3f856a075c36b4c2d83ae30b261ec39d07b91cde0e980670e6d30de0f28c3381164ac43674c3197960f2217fc2ff05fa17a2616c2bd238130ae94d83e098431aac34a4c17a58e079260ac2dd06312fb65f68694982300d411c4675a39219d2184c0e30611303e148863c981b1874605c5570b29301e2418124980b1cd49294c038a26119a600d1d904652ffe092933502b12ff6013823297f71a14934824097f30cf40d34bf18ca213f25f6d2c904812fa62a683c897cb0dc46364be183ca2f76280849297b300c408f4bd5a4d62e325e9c69524ee4b125e7c4c504112f2e1d483a70bd12f26035924117192f1632d91ae97831d7428146f181b601143784bbd81d611825ddc61d0b290c268cf846686030c042ed8308976f091c5d9d29b07bd04a60e18128801301f40044bab804246d2378c0770de121ce03b8872971f018c60b4a2180c628822d0c2af0b411e7606c92a68f3301f4630479785424be2003c065000d1e560d9925e8e0301ec380478d80fa30fa3c2c06525951e0e21d928e8eff01dc8fd477b8c52475a091c1b302451dc60d98c728edf06cc64d476d80ee311a3b5c03923311d9e02a823280df017c037406b80be01aa038c05f00e101b602f806c80e7017c039415780f2055a120c0630481023603b808c84d701ec135415980f205620aec07902b90f7e03283de880f01f420343dd80ca0f721f1c06507c50f8603283e082b701e40ad424580c60912124c0630491090e0318242848f018c123412580c20492093c061024d022e03b808a881301f420447658f1a1db23a6c78d0e991b163cc86c48ce31e1433846ab8f0a1aaa39ac795186519a63ca86688e3f1e5439a471d8e3e1c72384c71f0e111bfe38f86fe8d971c7c365475d8ece1d923a3c7670e8d1b263b386c88eb71dec3b747338ef61cca33cc79d0cf11c4e389875c8a771d6c29d47598ee21d62369c7710da519b63cb866c8e471e5c39146d58f2e1b522e4c7830b9119e63bf85c88a771dac29d40178cf2005a33ac675002d19c633880168cdb19b400b46698cd2005a388c0dd00be1c42395c0630e552e3607a806124311c360d8870c95f7020c8f44ae181064792565c5eb23bd2abe2f591b6955b03ac8d64411810a1042051c07f014515462f68550882702142094417810a105a13ec08304f909d6041827484ef020c13b4279810609e213dc08304f5196631286588cab189432a432d8c520cb2329c6250ca5195e3128656896f189c25b44b98c4e12e225dc627097512d631384b4814301fc050409f80fe027a2a7c5ed0a9d15562f685548aa717b42a9461f8bd6187a311c5eb0c4518862f58620866718a4199432f8c520cba195c629065528a6040917c82e302040b8416f810205ba0bac08102e912f631384bc8587020c16149f98072) (ReplayFast.packedGroup 6 0xf9406580b91b320fac6c48f5f1eb6300c7b04d899b320b641f28d8926720fa47a18f17268e3c5278bcf211df709343f94d8987ca36641f48d891df63c847a18f570a2e3c2c06e8be91e2a3c3601f8f03841a093499686870daa08b277dc0670a26146c0a24d89a70e1dcc0338f5d1eb23c9477d8f470a4a148c78680dd1b1a106c6c48f531e0610e41d1936f092a102439c8be90d124cb478b4d8d819602e42314d8981ea06cc06e84271cf22f4e0be8bd28433361c06480b9055a0a846c6932b1b11085e10c82170cf14e7e2b182af25424a741f1801324e936666c58d991b0a05046cb4d999b32019c0ec814526ea144c6ca42d987ca032c05c850105b24e7c9d1c4671b294e7e280939ea7430f9c71a539f85b20f9406580b9273e119c711539f827e0b649cec0cb01720f942338e48a73714f42a85399804a0064264811ea6b34d646fe53978b2e16549c7c53d0aa5491e150805d248d4e2e1ea8242a70701e43ce42d985b24e2c09f9382a7174e2c2ba938f23c218429cacd1d0db14e4e1569242a71f4e3c1f4938b05b20f9425280cb0172009c23390c522b24e44846824d10014e462a68cb0a71f0f9406580b927194e2e16c938307ca032c05c938b027e4e362339162a7170fac16c938307ca032c05c813f2713119c8ba42d987ca032c05c82d927120fac2338f5aa7130f9406580b927110b661f280cb01720b649c4c4671e950b661f283e926723d0c79084a517d23c5412682d8a70f00a400c85ed0792308a9c2d12d07d6450a9c1c3e5019602e49ba846722714e069c083ed07d244c29c0d11b07d644929bfd12b21b30fa488f4be9805200645f447eda0e2436216cc80105b21fb29bec19f013d4dee01280190322047a9a3c54d268d2f4e01d8bd3011530860c08c209faf4dec7eb817f1d3d4dee0c0817b1d2d4de62f886429ac30ab46b05377813a10d29bac3e526e712942495371868e48429b7c0c7004a05c4981921a863311bc23c874123e64afc24e817b0e1a078c1a28318a6db1e2490682eea56b4ad4308536ba6d635c40bf8db4a6d706040bd8d6e9843022c6108118995b00540028cac959717f4565535786724d5a391c06d076e1c8c343536988da48223dec88702261ef29b2d365110d4af60d98734a133180418792bca0d30b141bc4c89873a32226f9cdf320d2095c84c506b9bee41ac12b909a894b0c44252536798b2441a252c4a52282032c06393670cb613f29b3c0cb018e18842fe84fca6c709249228124a67f44bc2b19146894b4d8c30e84a50196031c24884fd267d4d8e18884a526c54d963de811310554d8e06480c700ce0c043008307257a0b8c1b753619782191a9afc59b0c852f065e087a4a6bb0dd49adc71d0f4d4d661258e169aaf0cfc6ab5357898605a40d3535587ae1fba9a9c0c901720b5a9a8c4c30c794d3e94792fca693019c1b2934385c60c2a86ccded212e095c833507184a2093483844a589220c44252933e8fd314f42b844a58196031c27b865b0bfa18942f580b900520064565934908ce44ac25290d907924d0c3f783d70fd14366711912b223e0fa43f444a59c4644ac0338fa7019202e402e8251049a43a484182d705a609fc146833b21b23b3431e82a70076035c25284a7226a3fec21c81b910e54d3670f824d21014d2e70f825121cd4d2606580b908ce42a29a3c019004e08e29a2c5030e961d7a9a1c5870ff54cfe89d9339819602e4233533780ce0d6c18044ab819600a420e84ab082149fe31c927e993306d464c4007800e090a99ac2e3265f0cdc1965329898606b2993c20d264b0abc121531587be02cc12147258e4a1ce2989c6050ca94c2e257921aa6070ce48c752fb8932057297cc1b901ea049297bc3ad0bd14bd605c80b7074a015c01b52ef854e0922976c05707952ffe0dc80f502f62ffa971c0550aa507f60fe86109a8306446a052db889a0eb420952d183da4b426acc3351ab14b660338205028906163a88184a5af18a419a863ca5a7180c32952938be6182a8e6c665239916fe2df85c125254b462638530a50318141ad9280a59b07248db52bb8a7a4aea69bc5510a9e016469b52cb867e027414b52c387720f0401b48fb9bda428c1f490a4900723ec2bd8802a58317fc95ec6630c3d4aee2c4854ea4db031405b808500fe49b295cc67502454ade10283989e0f13242184efd9e0e3bf40be8e6aa53f12fc94f52b58f12483497e52b385e24abe37f87930c1d4a9e03f801b010600b411c8298a52f0cf403f8081252d4a963c4920d25d14a7e042808109d612e294dc5810c154a5e26381ff03514a56237847aa52711ec948c2f1251f1bfc3a45287807601aa940c65f0cad15a62b485e8a4ff325c14c5279818602dc16b5273803600b411c52718a76005a937c3a3235949b62338430a4c7133c24e525f807601b43c5876ca4bb07dc1c9525b80fe020492bc4c703f206a2929c68108f5494603f8081026604dc0d1524d818602dc169524b8c760e622e1c053014516f62de85c3090d088611082230bd148e631a86310c560ba42f4822323a548ce69d833f014148c6031820d0cd10f862b183e0a45b0974857522b81b603846b85229839e0c9c0b7521f8bee191290cc0e923f7072406951e981d2072c06951e585660b4a3cdc79b0f0d30c602c8c30a3bf19fc3c751d98076))))) (q (q (q (ReplayFast.packedGroup 6 0xfa47a24385858e0f941c180cb01724e6423040f581ea2f4a1c1c2d91eae458c6a08067004e39241f49159218a3f149c88483211a09343f742c785b20e0c1638f571c92458c0338027087e143c1f49159218a3f1488193910382120c06f8251211a1ec41069246858f0e0c16c84cb07ca032c05c806700ba009c16380391b12366470a83e907d64e7475683851df23e6c7db8fcd0ece037c1289391233e3e242318f7f007e109c0db83d51d150e161f282d907060b1c6c48d991c2a0fa41f58ead070a26f4884438585b2385424183e507060b1c6c48d9907d20fac756880f070a3cca407c48307ca132c06580b90ece118c407838519093ab626580cb0172019c7918f93217243343b384831d59385686080671f7e0e0c70a90fc9d5b203c2314e1585420b1c12880df05b207049214df98c16483c178400381be0944150873524ea1a14001806a9b130b1c1c182d900ce44b47d490ab21d626f6241838584a21fba163ce251b32365c1c182d90996019c3b38e151c7a36c421f81c1090636245f389bd0aea1ec46fc80671b6238f402e863d070a467c30d865d10ee375446188c7058e0dcc9cf91869b130b6471e80671b62120c6fc83831c2a394c12987ee901f009c9c884270536203a3b3c635027614ba1c2c6650c7a0e1429743838706365c1c18f5721f20f9406480b91e9a0fa49c3933918b24734169438385b21d9c6c4913907064d4a6c4c6390c6a43e426583e50196032405c84670a5e30ac62c47678ece389489c90f907ca032c05c8467225a44e41f2806707d24e748cf81489a83143c724476785b21d9c1c59352903f45541f691688ecf132c1f280cb01721d9c7d5813b17ce14bc2338d3f07d245623b3d0f90c79146624188b88a1f0fac8ba42d987ca03246c48efb1da2207c28c876707d2143c16c8d412272469429a4d4187ca0fa4287939d0a3200e4033863d1d5a052406492ae8fbf4e7406493a72241143e9a4915f0a1e456216cc81f1b123bec768851926fa362477d8ed1103e1d9c1f480671d5a0b648258fb721721dbc6424795842a2e3a16ccd891df63b4440f87671d5a0fac03382d920c643347e6876f22110b666c48efb1da2207c3b3938d1d5a019c01382d91efe3e6c7c9939104a20a847c487df00ce3e4c10680dd018e017419b8d411ede01e40d8932d0d0a49a49c5873485b3362477d8ed1103e3ab401382d9213a40dc9c880dd1e1a41e216ccd891df63b4440f8ead05b2009c06f8795204e4e440d9906d007e095c035868b0da607940f3837321663b8c19b8321251a3f8c0be8eb89dc7031c6a08bc91fc53ab628d813b22811e5640f87671da23624751841b084e1e549d4807d1dc53a8e1f28d8c8f2b0a84128802708364ea47518ee3272210e43ca8eaca753094406f803b22e54e361f283e9273a14649c6539d9f5634ca9c6c0390c794df69be91388ecf3b448b18d891df63b4440f91670a3200e4033850f0a363efc86090551a8603749ce91690c7a4e340138767211600fc860825500d61a1c36a822d841a08b29d2c2a725511d9e1458766a73b207c7688efb1b12459c28d905501ba350c860912d0a1e146401c82d901924e948aa8041273a01ac1288c87274f4abc31e539d80ce3efc28d90550366037486080c927394e9676880671f7e3bec6c4881f22ce146c82a81b301ba430416c80c9004e4e44845932d273b1a2c36981e706e231649c6c76f21f94e261268bfaa6cf009400c811ea2e71db43c5806a8a3b0afc1288df28a33147433280c920ba14649a99102a0bb4d9c8b9451d87ca032c05c806700ba009c06f938907d20fac9c682510a3a457c8b98fcb22ee4e44294846321224184213803f03660f54775451d80ce147428c905d0ede3f129c6d0cb0a3243129c4d0c1271a1dbc9c4538d80ce3efa9c4d1670a3a415240fced1103e39229bec13b0a694dd63cd860ca69300a400c84c5078d207e768881f1c4938de19b816e903f3bec6c48ed11ca2207c71b43d5854208341ea528d817200649be43d590e602341ea86952592090a71bd28d07ca38f471b83e71ca60c449cb52af87063162946d28d004a00640138767192e467419f811e903f36241f28fab1df63b44728928d233a009400c811f067e207a946c0cb018e4a327d5c029003217b41e44ed19df636247688fab0a2604fc713514d819202e416950f9819600a461c86a09f573b447d58d88a08305a4171832c9f5704fc7114f5f8c0a4d22768cefb1b123b441f483b11f56144c7af4fab827e4dfa768c0391df636241f2806700ba00a400c8ed10a26145c28685151f56037409f911f079217b431e937b22563e9c7fd90a907d601e407a913d17d2420c01f820d265a1a149358669079e1dc27fed2af25f93eae09f903e9da33b4409f813d20813d7e09f912e9da30f947af851f0a463b427b0d14d18c243e2768ced1027e448a768c0dd0072019c014801907920f1c2f684270c7a04fc9bd8ffd1f563b4407a81b917a53d7e09f913a9eb3447c28991229df74dd477d4f5387ca124a78ac24d21053bee9ce82d91e2a0f9406580b907d63d4c9c480cb01722fa423390c51df642327a9c3e907ca032c05c846722b13c561f280cb01724dd49c64d899b123c547a54f478f124bfc23f4f17805200641e34f159b123d3c6cc85131e9936661f293389b13) (ReplayFast.packedGroup 6 0x31c05c8025003202842628427083e30dc632817101720064050841f098a262c68585d11a86144c25a4d0b8172006405084c50216019c6b0814498cb262c6328d61201530de05c81790032027c0bd80dd007a031c033805d004a0a24148833702de401c7ec8feb20063f7c7b5839f265a03c45e886868ecf06043b34bd180f60854336480f80861d9e06c808a8d4f031c012818d064205ba10cc2191c750e0e0c08c3685b300640138c0f0465086610c82d91c7a123c720857f1c82160c40042d99c7a15d470f80c90c3a0fc4399878f0c220c344008c5911020b1470742199c3e0c447a98e3c80230f9406580b90022119c1c18e2307060862163ce3b2742393210cc7671b2900461c182c7002208646858525027e361210cc01107060b1c6e485251c45004640785010706004416382d9036e08640a98bd11b16387c70e843f073a388c28f8d830d4e35e46b0819f26cd1a9e34d805d004a01dc06c80470d4e0ab41538e1b1c06022c0bc817d245236da6c1ce1f00ce369c241843f01960324398871307c613942ab85630c7e16c4715421987060b1c10c813f1b213586291863c84330b1c1c182190a3e342a570c0671b5d08660088383058e2b8416c8bb5043218f42918d0b827e36525dac4cb0196031c0338029004a189c3bc8c39243a120c3b588b495c304fc5da421980ce2b8410c813f1b052b861f3813f1b1d0866241843f036e342c6b0805d027e35ac10c807701b22b826b0c019004e0a441194d0b87ca364c09f8d9a984b0e2c62c480f87060b1c6f6813f1b0d0e0e1638383101e429409f8f1e901f3584020838300720b1c16c8d971b3a140428f85250a4638540db880f1e72342c31e936701ba00640138179067e305c119934c901f147c033813f1dea203c612803907163a2a407c0671dea203c06e80c918b205cc7964e8b8ede3cb270acf09027e40f26cecd991b2f0e0c163912b027e3d2a60bcc1700d5364e30e93969b13149499c4d6180220e0c88d82c7027e3d0262ac53d0a9d1dce150879c87070fac1f482d900220b1c1f280cb01721dcc1c1937f08ce428c24181c1087e0174292903b091e03743d889bd11864e7c3088bd3a3be16ea1c1c2d907ca0b1c00883e907061dcc09f93871e3a2f4c2628d97137a3caa5e9d3391e851fc627087130d6d1dce0338fa1027e3bca1f9c52520750e0e1f282c700220fa41c1813f00220f9406580b908c64dfa1c1c0cb0172118c7a1401187ca00a400c83c707060b1c09f8010870b019c0db81c11b4103d638e837480230b641c2843f07060f947d582c70996032406380b900ba1dcc5e984c518aa0704241801107e60fac7ad8f270836109c29285231eaa39ec787863d00fa035c07a80031ac23c1479a8f3f06420e2c16a8d5718e90fce24181c10a0210fc06580c900ba36546c387f11b36106c21385250abe364c6b58d850f060364396929d0eb24a8427282af0c7e16bc6ce401185b20e14163838317a6315424183b10aea187400883f30e661e3c30888c280230b1c1c182d9070a2f4c62a84830382131421f83e51f56365c6c48e15084e108c7908f3100223d4270ac05d1cea3994734841b1ce601f40014d8987ca3eac21f84c518aa070430e8d971b12106c06b80770906070421f83e50b2e16542a685571c2a01740018f1104ae1fba70ac05d1e323cbc789878301124cb26c4cd891e61365e3b98c5098ab13143b9843f07ca3eac06480671dee109c29285231cba3bb431e81b718aa4abc7784c5580ce360c06b803b18aa3bba5e9c38507ca0b640338bd309064ce477b4bd38ee60b641c2843f07060f947d582c700ce2f4c99c8ef71e4207046cb8e750856108c7a88c511e62004603e82a104a2037c923801124e9365e3b983e51f564ce46c48f311b2e31469a9838b871631426cbc0671dee031c01284c9098205040b88f0b01ea3c026c4c0d700763c8462ac05d054221ca5e9c0cb01724e8a3f8c07700fa35ac2118d92870b0e143f88f4a901f3c7c15082ad1e5a3cf41bd93528fe30e0c3b3c13f058d0e161c182c705b20f946cc813f0a3e262c7d585230c7a149401480191e120e141e3450f818e009490d83d5867205c21c2cd9100ce3bd406e81c10a02132c063841b084e3d24738807d087600ec07a8eff070a31d40bc8c36870b364406e80c90172017418a8335066e0c8416a8f3d18aa3cb207ac0dd01e90e0e1f28fab058e0b6406580b900ce00a400c8383070a0f1c21383d51e723e8c76581c108ce387c06b80671f46054c2928523207a18f49bd80f51fed0f561c283e5005200641e3841b0706054c7d582c705b2132c03383d51b16369c71084832672148c31e937b1b6e12e424c88b487ab0b641c283e5058e032c05c806707d60f547d684830a1e119a1eac3d507d60e141f2802900320f1c20d838302a63eac16382d90996019c5f493390a46143c31e848326f63e947c68f671f0a12e424c824d0fe1143e1d8848f1146230c7a3861087ab0e141f282c7019602e403384670a4a050a1c2c2c705b20f94033912b1e76388c7d390a907d60704241913d17d204f4841903f007e093406e806b0d0a49ac093438387ca00a400c83c709921094012811f1e750b1e16383e50052009400c8383098a131c1e3811f07a90e0e1c182c707ca032c05c8461084a0e141eacd971e9a)) (q (ReplayFast.packedGroup 6 0x1464252448587ca032c05c846702320c241f49159218a35041f583e50fda120c242860b0f221d745f4908d049a140c3f947ed80220c2408c83eb0216019c45c8611028a1e440ec86ef8eba142a1f9c31111850e3608988a2861300440858067028a392408c801107ca032c05c830908cd0e1e1bc850b0eba1c6a184c0f1018e02e401280190a02146c72881c1087e120c35386b703f21c4c3e584e1092a05c46df817f093235fc723841f0141086610c881f1c4508fe06580b90ddd086610c80dd01be035c08c83e902a60f9411f90e921ca3b04184902e847f086406e80d702320fa41f280cb017208fc2318467070e109c1f99120870f3a742928ece847f4dfc10c80d71d9a037481f8d1102a608fa1c0c029003210ac1e3423f819202e400c82d703ee0e341c380a1085618f210cc11907d6086411f937f215244f49969347210508fe008821902320fa40a983e50196032405c823f2242342485181a521ca0b4c62c84670a3e473211fc011007a0864035815307ca08fc1a693470fd90d367d580cb019202e462c846308ce0b4c21291cc847f0f9408c83eb019602e411f9137059f106c231423f82320fac10c8011215e0694876932d210a019c7d680f1270a00f403583e500ba01f421c83a3047e1abc6c48123208508fe0338fad215e032405c805d0cda2f4411f90dd0cee09fc0d981bf059e410c1bf9118843304641f58011007a0f9406580b90d0e4ac410c9381270a44f461b852508c2109c0468ed284331a14935868702320044033834d186e207c89c8fa701e231dc88a8bed0432145c353913a843300441f28fab256200f40148019078e031c012842108463b34045817902fe46c47fd838104312fb6008811900ce3e9c07890a90d0a00f41f2913500fa0e8c9188be92105207e61b83e5019602e4942801102161ba603381468d4f0704603434d8d0a49ac08c83e90022019c890911f1f4203c41a685251eb240ec2418770869b04641f48d99223d086696b816e82330d3410c811907ca362489544d186860c021a6d12d0433046426886e921fa1ba41f286a71f560464008821901be207c1a690c104a20a849a38bfb21150d364c583e5019602e400c834d22c61184919919e979f00a400c841b078d207e06f803d2182069434392b1011a3b82184cfab019602e400c8309084e48ca374c14102311b9610682a117da022a36ac1c125891a9e10c801102321a9c0a091628d4f13444c583e500ce05046438d431f7e430407881a50d0a49ac63b914f2672467c3538b8d20151aa68a983ed22c91a661458bfc89a30e249a943ef818e02e42648bce869b458c213881e845b066c31e417387da34b208cc219002205cc81e9023023240cc116914d069a0a3480c824d0fd50d36640898b18a210a4829422d807a3a7c06b822d069a1a54045434d80ce3dec078927718ee41146309052845b3a7c06b80671ef603c481180c9018e02e401281791fae05bc18a83ef208a06fc1568c7724861ad412686b320320d341b882cf04fe08b21f7c025018e05bc18a9229045b40b48118215054e035c0c586ed0d321db208cc01100ce05cc7bd80f1204608640638025034a0a8434286e524d631dc822811902f208b47eb922902de40b418a91a2845b004410c8173207a04640bc810b2046069434286870daa49a41508251007a0f9405c8019013e0284116905907da414c2139046845b408c033822d20320a1c8168145181a4aa208cc0671ef603c481181a50d0a1a1c35492b101be00f41f2805d0232414c1f790470766022c5e88e9f205a4c7c80c923100fa1ebc20f905087df00a400c83c7084e022c74f417387de05cc374821900220f9403390bf1f7a43ec0d282510542458c3d584d097cb4d2c85246e982e60fbc10c801100ce3ef40788be526a513460d980f101ba0174342868b24d61cd4369877103ca1404268937282e70fbc10c801101ba031c05c8067004a00640bc818102f642fc7de8edf201206cc04f816f062a05cc95682832112437c996820d054e1ba20b9c0671f7a42fc87d8173004a0a8415682a721e248a48694c65834a0a849124c378022042c3e2c06702851ea6958808a8b0b031c05c80250032064c71b809e87df0fbc0d98067036e3f04008810b1b32144c0a243ef87ca032c05c83ef08cd14763c581a487df086400880dd007a042c1f280b9003230dc368868900d60fbc2c29233084e1ea43e2809f091e0a3c1488583272e147487f47c5819202e400c80271aae0b4c1198d8e8f53019c0a245858d12262c2c28cc30d9e43022c2c0dd1316042c033932d0b0a0514367c51f1ac1161600c8027192e32821f7c2190022037401e86d10d1201ac36792b10216019c02e8d0b191a31943d48145091e1f143e587d908da17d42c2860b0f1e1e1c399874b07de122c1d980f10ece19b410b8eb29a17086400880dd007a1b4434486cf2562342c0458d829b1f14746f9932d20e92ff600c8bfc9b0b032405c838b059d360e31d8639131603247658eb3034a30947624d0b8192031c05c802502f206047eb8eb302de069419a83371a1530de28082190022037406480c7017200940f281e702f206041b88c371fae05bc632833706423b5c1b98d0b859e3b12632c0c702f200940088219186e3f5c0b884bf030230244c5863d0a463b8261bc17b02f2) (ReplayFast.packedGroup 6 0x1b3493b873508230f4c09243ef807204a410c8141023200441f283ef1ba60b1c0d9861d229a4d4c9cb8371051a35f4021818101b232f21f7c3e5079e0fbc16ac3e5079e050406580b908ce147c2898523091e0b521f7cbef07ce2f5a16ad0f90192031c05c8025071618f416a833f051e0cdc0b7936b0fb21f2c241857f1cad0f3e87c80cb019202e430e8c5908ce165c169851f042317b48e64039825208640a0811900220f9406580b900720fa41e78211092e08fc63f841120620fbc6284411847e408407880cb0172104224bc211079e04641f583e9002200f401c8129043205041f284972056408474c934701ae404c1a6901d04ae45ca24bc211079e04641f48039025208640a083e50196032405c849709c231fc62c84670a3e0e2a270c03907ca3eac78b842518a1125e10883cf025208640a081190022125c27080d701be3a6a270c3e5028203c406580b909c20694342926b0d4e13946018ea489cb069434392b1007a0232270c3eb007a03c402e8e9b207214249a39014892f08441e7811907d200440948219028203c41f280cb017240c4208c1a50d0a49ac3538c03209908461e7812907ca032c05c821107df147c2334211879e04641f583e9002204a410c83e5019602e402e82110a42119c0d980dd007a03c406485010a26148c20883ef0706125c3538c771db63184763449781ba032405c927723921b4434581e7265a0dc416b8ec917d23aa21f7c1b301e20fbc93b86d103ca079c0c0837118b23b0a208c5010366037401c80c90172006411f83ef24ee4724368868b03ca079c996817906e2027c16b8cf3181e41ca1f7c6a718ee3d82108c1b301ba0f3c08c83eb07d2004401e812901e20f9499c85130a46123c10883ef0d4e08fc85d43ef8a02037401c80b9003249dc36881e502f2028404f8427217a32fc6079396842304a4289850103660044078811904223ac485d8181189a1a9a108c1290a2614040d9801101e204641f2805d005200641e3841b07de10445f483831d6a3aec75384390746120c35388c30d5e1adc3088d1d0cda1cc43c48409042608443c184970be61e02208c0f11d7a433c3b38c9f0d4d0fbe03b807d1d690f3e08c83eb07d2004401e8039025208640a083e509c20fbc272850d01ba104428a90c9216e0f3c0358c51268e41aa1e7c3e9216e03c41f280cb018e1a14935871f0d4e1dc478b90c7079e0f4c21184f721861254204451581ba0f941f484e10072017429085190a2a14a462890f48a2b00e499685148a53017429083e507d2138401e803901e21a1493587711e2e0f3c2118c51220241dc03e92308a33017429083e507d213841f580390a3244141468d848a4306cc06e80f1034a094415086850d1249ac934877107ae0f4c6654519836603741f283e909c200e4078805d268e314487a81a504a20a8434286890f564a8493583d30ee110461f483eb0822146476e93471dcd14660c080dd007a017409187a90d5d104606e83eb007a03c402e851908224324284908e8a33037406580c71d6e3aac126932d0d0a49ac93486a70ee231dc77283d71db213f499386511dd1145662890768a1301dc284450d87ca0fa427083eb007a03c402e9049204a417c2868ea100ee035c9a3901b0a130834284932d079e46b2286c50d268e406a286d025007a00e402e820d1e2e108c628905b206a01f41d191ad03491426106824d00ee035c996868524d649a4918812507a202bc12144e58022046410c812907de0fac1f4803d028203c41f2805d005200642729049204a417c1c08be9078e3a8480d842100ee035c996820d24de416a272c11907d604a400880f107ca13941c085090d4e4dca284c0dd007a1abc8e492b10d161d9c0358eb71dce09345f48eaa89cb04a410c811907d20fac8ae84118c3a3d4a1f7c3e902820f9406580c7005200941f784bf098a4d24263850d02e21044824915b200a455c241849917fd0fbe1f283e907d605041f7830d26a600f481a910521ea426c06e8be91e0641da270cfab1a5d0fbe1f583e907ca0fbc15f8251219241ac5f490b687df0fac0a083ef21921dbc82f43ef81be00f4035868507d2050402e83ef268e1eac3f790b720920f4c15092bc87df037c01e806b0d0a49a493580f107ca0fbc7d584e087df0fa485b9049210e0a841f744e181e2037c01e806b0d0a49ac35386872562140401c84e1204a431c0d98c170ece14540bd8eb70c7a16147f044e181be0a843b78bfb20350fbe3b8820d07ae090a184c4770bd104a6008811902160c241f483ef02523504862915925b24d4c88180df04a20a849a38bfb211904a6008810b00ce04a40a244858d0a49a4123412982520fbc28d85210a520c2408c83e900720f9485c915f0fbe26f464241298022042c1f792d90a36076428083e502320c241f580f1043201745e7823f090a070421f84830d4e14243d888770d6e1c4c30884e109ca1e4c38e837706f20d241a380df0251121608c83eb002200f4064917721963bac8b7905d00ee0e8c0d2868524624d1c84843ef8232086424283ef0a13120c1f943ef8232121428c83e506120fa49ce8011007203c410c810b00ce12940a281d90a121da438e8d99218a45643f6888107de314488181a50d0a49ac63b83768fdb43141c4910304a220021f7c02900320fbc1e3451991c6))) (q (q (ReplayFast.packedGroup 6 0x36b4021818108720e8c3b386910d3a1c7c20484950a1e367c07981b10f3a055c153831504fa3692163c1410c7618e40338779007a0fac6cc820f1f923e449a38f87049a3df406e932d0d0a1a1c95882c718a23e62163d26900ce3e4410682a104860f4464d8e890b0a3db403c80f3246102be0048219023200441f282c705b20fa405783190a3e148c03387790c790c660338fab188902be1f583e9007a144c29283e500ce0c6405780a7070606dc7e88fb91f2a0f3c9a38f9d1f1609445fd4383814e019c06380251ef23dcc7c18f81047e0f3c9a381bd038639fc7ba8f711eca3ddc128832102de05e4372431987d60fa401e85130a4a019c1f2805d06323de47b98f831f0208fc1e7843f1cfe3dd403b80d704a20a8491f43238d0a01aa18cc3eb07d2144c1f2806700ba037418c8d8d06463ee47c78fbb1d0a10fc1e785851f2e3da415081a500f24892191c06700ba08fc20d8e8f1d023a3474383cf087e01f46328e828633037401e850107050b6616385130a4a019c0048779023200441f28bb91b4236cc1c286cf06320b646b64319887e019c05c8019047e48cc2c28da9083e367c1ce8dad01e605ec24c840924aa056216cc06700120b1c29285131b660e146d0850100220a2602180d9070509d60648067004e01ec03b80791b4a35b46cf8289064609d2163c06700120b1c6d742d5a4d24d5412142c787ca0464004820f00ce0864008803d07d63f247c881411efa03745f48f031f0d083e0338ae107d23ed2094d2ff0ec2142a043c6432306183a01cc6d90481002609480110432046401c8009041e021a08bc691074648c2043c141058e021c6518dd2810f0b1c1f28fab0762050416a804300ee03c402e80871b8637ac6fa81b3030203643b384390746308434a86910d2e1aac93b86710d3a1c7c39a86d3022e1a9c16f8409053e0c62043c08707ca328c6e38dd124560a8421c82d90382375c289937285b3017403b80f10ced0b1e0a080f107ca032c063805d058e08fc6bd8d711ae601f421c83a303660b646bb80e10542148420884831a3a360420483ef8a2631aa16cc3e51f560b52163c4e107ca3eac0a08dd31afa0e041638c511c250b1e0d98e45087201f46fb80f100ba038416c420f80120f940148019078e0f940048029019630e47d5821908423144004842307ca2f3c01c820f00ee35f2107c00907ca04a45e78039043205046e9800908460f945e780391afa06cc01c801101e2046402e818101b2203c95884111bee0a847094009807204a410c801102320fbc16380091b320504255820f01e21404289849700963a8c0d9841f09ca02ac21f83831b0113962728ca31aed13960d980f101c20e0c6b985091b01125e0d98df11c1a38e415080e1090610fc93a420f81e20f9405c8019177e370c6e382a1041e4ce42898dd7038210fc24192752456107c919420f8052032c61c80b909c9002608c812900720b1c25583ef0432050400880f100ba002410784390746125c6f88dcd1c1a0a840d980e10ced125e078805d0096125c6e18dc71b960a840df8c770cee1abc915866d17a208346e2931f1b81125e02580f100ba06cc24b8e0b1bd631dc15686af0cee19b45e880d9041a38046bb931f1bbd125e0d983e701e20f9402e80e10a1a37f46f7861d06e60a8c24b8bdd03cd143607081b301e2017416cc2a10ced083e1f2805d1ba237d47088e2d036603841508373092e079c2809338801304640948039058e12ac1f782190282004407880c900ba009c0048dd11bea38cc70881b3073a012c07082a10822499c958866d17a208347028de3041e1d8c13a8dbb062a05ec8dd420f850e326c6bd40098432138408c812900720b1c25583ef02820044078805d0746143431a86390c7614542c2800900960b6410786af02462e346da420f80ba19b42948713042a083c6ed47139bd208346ee45298192009c1448276801310e407880cb018e01746f88dcd1c1a36e40d980e1054205ec0048497198a12540f28c491c71145631d814107ca032c05c843308c2144c28a45218366038493a45158c7610cc06380250032009c44d85150a1e0c8425a816f0bc60cfc28cc2330aa51456085936b03461f02286c119043213840948039058e12ac1f78141002210e40788d990a261b3c5f58bbf178e2f34284c1c109060384150927489c3032406392cf016912ae065802900fa12ac61c89b8895712ac270807d07ca032c05c87af083e2f7c272c6cf08cd12ae270807900fa01dc1f280cb01722ec43a18d6f1af612ac6b0846689c301e403b807b0192031c012802709c235bc6ba832304ea0cfc0b744e180f201f405c80190b0a48cc20f8dba88231abc2089316858f046401c83ef1c2604a410c8011058e37dc15081411ba603840d980f1018e00942708c770d6a49dc35986d11932078c18a817902f605bc6de44e19c6a012c1ce81411ba637dc717830d036603c402e87ad092e079c0f185010a1213847038bd1262d0b1e01c83ef0232384c09482190282374c06580c906e60b1c220843f1c9e38bc6b48e4a858f00e41f781191c2604a410c80110282374c1b98df705420384163861d036603c41f2805d1c6a38bc1ce804b09ca125c98b8bd11c0e2f84284c02502f205ec9148dbc89cb0b143d544e18196031c220843f1c9e2fc472544978da2) (ReplayFast.packedGroup 6 0xbac01b4dc1810201fc0d54dbf8a8208926dcc32f065a020c2ed8db89b7b0d541c94ca1994210ca6ddc2b304ed36e632f835523de0cbc3f9c2bb0ca919260b483391b42103c324864d24721fcc8f74afb86562bec2f44db58cbe0d5432b4db3874a104a6d8c5ed0c520ba42a085e89b5f1334634917a9b5b161c31141fb83f60e526d4d35d0c8935d61a98d749b4b03340eb91ee9b4317b46b44d9f829a12826cec6011b092fee5fd82f29b3705a46ccc2e306ca0cb26cbc2e306ca0caa6cac58b062212445574d93949a34044974d8f9306363c5ef420f8c06083a6c7c4d312d1105e1d284169b1b1d343aa4d0b8cb6342a6c4d2eb16e5326e2678c9a9b0b0c442104d838c0e15142f44d818bc617642b94d7fa3a60cb415c82769afb42a41288e229af70b8c1b0832a9a4348440a68d209aef17ac31482e30c0217a244dc89b04ed35d618684209ae711c4523467d8cfa182a6b8d1e10c1935be17183329a370afc68d4d6d8992485244dc541113535a631493029ac301641e44d5d9ce2120c73c4d4da52211fa6a2c2e306a6180418783029a83134c3214d2f88da2fea671c1d919c5341e2aa85510786341a696c75d09a6140a286c339098210340b4850d096e178c2f3877b065a154c15c842304ee06a46968027259934b604981f50351346e0ec83789a1717f4329450d89860ce428643ab87564bda684c3351171340e19a82e306a60cb2680c11317fb16fc5fe4cf3892642aa677c445082533a61b287018c0a195a23ec70108f9332e26991fe998b18a4171917c99870d8c1954cbf8226340265ec3ab020e471c20c4cad8c5233a2652c44508cd328e2ff8572982f02f405f8c16994310642228434993f00cc20c4c9b89a62dc264cc33b1171321e32d877091230024448488f8012223a642d3970aa93206159827c98ff00c4019827d01a2106263cc0cd019e305a638c2b9039e0dba634c7531a35319e0a6831e98cb11640694c5d8bd6198431e4c5ba60e183a62ac1e901a5314626487890f224bfc3ae8cee989b19749694c498c0a1962622c6030ae530de20c83ad074a153a610c2230436154260bc27d006a1062606c57f0c15300e1de92ba97ff073407f817097fb183c389c789241a4bfc3894bfba51e11ea5fbd17b17e347d49054bed81d6119a5f5d36d0c212f462c3853d17a12fa62c38c5497c318746e44bdf8bee4d7a5eec36306092f462ff856c979f166c5b34bbf88de333c8fa8478976b2ed45ce4bb99aba0de25dac4cf17212eb6986860a8fdb11b43f64b8d804208e2595c5cb0c792b860e283948fb311b43ec49bd804e032413e48e3859a0a6a45cc5eb1a8911a623486108f371e6c307489b8436154a443c4d3068e077c6a6481f8226482a407c7470f221832094c11303be04a490547f3819200da3f6c1130fb11f7e1de85528fb317d468143bf877e10d23e0c3c30462154a3d7c59b243d1eb61e184348f57157c0ab47a98aee166c0ab479d861a0c023c6c00910551e1615982d68f07002444347738ae616423b8c5fd0cad1d9e07c811e8ec70714104471388f61c062e382f08dcb13fc62846ab8382329234bc2a917ed0116022808c8d2b0fac9d04681837a4bea1f0c44107c119c615a9218894711c425145ab85521c022d4c4390f19161615587848a1f130c287404380861d9a2c1c4c926ed048e03081228a53035c3b644e180f201f46348c6700f6317462d92a318e217742ea84e08a43189c31481750066493c0678419039e02d227fc0c71316189c0658625176a13fc4fb44118cbe104211bc1d1046d147e0e88c788a3b196c8fb45158ac6001a287c169097114360b484b70bce474a284c07900f60c7a272c44f0576034a270c5630ae623da0c3c187022622a2255cccf1151125e340917e88430b8c181441186b64c4a1e8c031003a08e21e7c0df000d0e162f38306870749040364381889a0aec2d64007995a001a1a6c21525dd0c6632e865685b3015408f42d58bf617d42fc8bac858f2cc42cd8b2c850b181c29e856c848308fc5958581139908fe2c1857f140908de083930a843308341568240841f17a45e581a58a8a00da0abc5f12446190a08cc54d00b208dc2cb82850c321b3c31e842508bd045e2d480d10b5502be0fb833d0cbe0e4a008c5632649002605780090232004403381171f260fac7e683e91f6e4d1c7c4820d07ca1de47e2834d1f360a8412881a505aa1a1208bc0671b6102be0048219015e045c1f280cb0172119c03381411ef9045e0ab80af00ce00243bc8219023200441f2823f007a0fa41f58319058e0b6408b93391f223a2462887670a3a3e6208bc3e50632019c3bc805d0c6613049b78117084a10747c78fbb1d0a3da47d983cf00ee10e43b98f96822f0f94033820f1f223f247448f6d08422fa403b876701e63f0c08b8f8685b30b1c1f282d9070210a410742d987ca032c05c846707ca0fa418c80dd00ce1de406580c700ba083c7c8842318a218f47e18f9900fa10e41d182a1034a1a1438f8735081206d40db84951f623f1c32684fa858f0f9406580b90052006423083c7041d09d626481ac847f002403380af1b3236ba0abc0af001204641f280cb0172055c1f4846715c1055e10c80af0282019c004811900220f9406580c90172017401382c71b46368413a8da91b5e118411f841b1ada)) (q (ReplayFast.packedGroup 6 0x3c4e0048f119112134c4494f0f9216134c4614f0da14a120c8564f0b80ce3c262f285d7060d19e616e86789e0b494c3054f0380ce181c76b85e506153bd61a1879c8d2f06ec34b4dbd8cbe36f2719c09d1c65011606d80448ee3196c3b84e0b8986382a5d9c6010cc20c4477a411987ee046233bc0610ced00462b18bb300213c060d981249dff01ac002824297732ee497e4efb859a0b2c0694ee98cba12fc7744cc186aa0e541668cc08ee317f432982bd0ee13be630185a70ca93bde08992fc9deb123c3104ef380ae0f1a778c40d09693bbe1c88eed856e47a21afc35f06ba034a774c4eb0a6136f619a8dbc9dcf077c2824ee585360a64165827c91c702444714ee380a6015c0d14ee180fe02142194edf8102021425d4c4382560c1a011c3390102020c06080c31886008a76ec5550aa214fc1e34edba4ce1a1a76cc33d03fe323276bc6070ae13b462a0822f0aa13086610827c9d93071490d4ec782ce046c0d54ec5819e343405a4ebba63a19f25bec16504db046c13642d585aa2df260dcc1b0dcd2af616e8eba95132a249748abc9d87020404191d29d8318d40d64eb79d6e452a755c0851d553af60eb832c9d770d1c18d4eb98dce306c05a4eb7a2be19048b04e0b82ce382a75ac2b304f13ace31e932103513ac627e84b89b87086c13d421d8bca08746e14ead839e486a663c031198d3a9e27f81a9035a020475380f9247a015c05a8eab874a00da092c0f102493aa615c827c9d4f00d40188627243649240678c39987202d237dc6fb05dd3a9671290eb04a242aa751c3031d4304e41854c4781e6311c991869682bf057c0d381c702113a7e1a383769d37103c2164e99a0c245441b991069c27384c87a83e921f53a2e2618e8a9d1f445c746d1410c824512745c47502ce3a2c44d84ba9d17130c71784b70826059c8e34e8982c612da743c5d90ae13a163038e7f0bd1239e4738de120e2419a741c307020617a2740c0bd01760dba725ce4b2275052e249814a9cff0b9473f4e3981923832473c8e71c7139fe17380369b8317c46e040878be2021a001c0630005395e0b384ba9c9f0d1c323930f0639392e89f86412229239e12b824b1bd9236647388d9099a231a723ce291c8b43b412890ae9c8302747834e3d8bce0c0a71cd09720e2382271bc4c718b903ee07d80fd0bd131560fa8c549c6b07241b74e079c0e425c12a8e089c6713242194e2f898612d2716c311060538561a3886190c2134c42c4e11a54a1832707c3470f5d383603380c706de0c02705c475096d2df62f98b7c9c0f094c12e8dec9c0b11cc2094d73856e1952205c40b237932ce218840b9966102c8e1474f8a5614d427681ec8a3317e43a7864289d30ce40b4832d06c20d8c274450f8bf2136c23891d70c850f36330848f079913a619c8519041e05a46bf91eb004e034c20684e90a1d0da619c836902c20cb236fc4570dbd1fce2378d7286cf0d9c3f9832a9c07116c22980d2834b150c0d24e0188de348626d8d208e9f1d3c2444dfd88de34863c487870ea64604690849c8f3717c43cd4df782d2340a6fac71f0d2107ee0fd80d29b1b11c46c6849c9be70d0c6f8c5f908e2136c8eb86469bdf196c3b88de309ed09d604c82749bd305340d3420f841e298a6f1c65b0a3a113c3b84ddd826204d40d34d8d9b1a12226ebc44d07561062632c45118c93746085847e9b9713342824dc38a9e01641194afb8c522bea6cdc3391b3537068c2860e99a317d46684d1f889e13da4cbc44b1a191df668f91dc84e7134c5ef420f841e351413946498eba1df2139c20f1b3a09ca30dc2c5132d09ce30d864902d20ce417182728c970c4431146498c3629841078a4506720b8c139814d05d614645268a6d14b6133c32584a50eaa19243a2854f07624c6a30dca45041e0b446d086190c3628ec4cf82c521d536ee2cd90ee9b3b0d946ce4a37806a372a4ccca37058a26626dcc3110c3d369605f84fc99830d546dc489b8896104a390c21b1b7519a63348721076d1eb68f0860e8ef7007c01a83c684e709cc3bd85508c9b17b429e90f6841f083c522464b88de498a324c5410a7e370a286c4c901321eb2175c4c9004202641e18ca084e717942a08d7e841f36842648339041e05a4139850d0c9a0cb419785e70bca0bac04184bb0c9202641e192e30355143619c820f02d209cc32584c909fa0314065840d089e143466083bb077a0f0c2ec85e30bce11d401b91d3184215cc2ca464b81823692286c44705d3103421642738a1a143a107cda1099217b4314827307760ef41e1889b1b8246fc936888f05d2370c32580311842083c2ca4dc184e60ef444783390992370444d827307860eec6e186051b95192e19c82e91b860cac3258dca804702040118dc69b9700c423b8db098d30ba4195489b913609cc1de83c307760ce41718d590a3235d43038c690b2a3082634cdcb1b85226e3338da08a3302040168d7e84e7226c28c8f5f1b42132419c8ca118d201fc04c85db0c9609cc1954c6989923284634807f013236c46e1489b8a32368433384c9194201fc04c8d5904e7226c06482731b8531a619c85e30bce11dc2a981650ef5146601a80210a7e146237cc6f9099a31a26e5c0c904ed15fe2bf8a7a9b8f0cb4197808305d137160408083065d370e19c82e9006e05946bf42e985d2) (q (ReplayFast.packedGroup 6 0x161c2a847b38e5e0f7c007c00f002a2e3a3d8c7af058a4d723d5c4bf09d612da11dc05904751e8e236880f08f50eb62f184b709760eb444d41ef83de1e761ac838e8eb71d6c3d1479b861a07dc1c7475f80b23aaa377c41f1a7919d67038e448c87158c2ae9130879f0a841e7456184de083a0e2c1c5010203ac93d422d838a05ba0cec19d0459156602f92888a3310e41d183dc81e703cc0d8815889af0c3499b44879cb21c5a1f9c49117890f6e69792fc871b037c037431f8bea3ff202ec0f711be019c1ed805d22fe1e1c8c0831f1092134c97580870686166418585e50ae62f7c41d431f81ee0c7c1ed805d071a237c2fa83f3027e05041f088fd061a22c468087db090e4d5c45a87ac890f002444980c9018e0dbc781858911e50f861f0917e87e703dc18f83db00ba0e3406580c709fa237c09f8141090e134c78f83f2890f0e340a0813f11be45fc3c492ff241a03240638067061a22c468091dd0fb60ec424088b526ae0dbc437830b25d217941138f22890347848bf43f38012019c269808707e63e548148dfb07063c921f9c0670ac638fc82b8fc11e9e0e0e06e8123007a0e0a1f0c4d323c10e361c688df22fe1e2497f8f0d22fe1e1c8c08067090d0e3606480670ab2383202ec3db01ee20cc1c6810b00ba231c2f88ffd1aea21621c6c0f707b620cc1c6805d918e21dc67e87930e3a00243d888df0196031c27e806700ba228c6808bfd022204541f9848109ae135428c83771b820dd40f082a524ea4a8494e868900da368c1f08daa8a3321dc033834326863852240c0670f360d0c1a3830b0bce3bd21f9c8c711be33f43c8875d116a140a1c6c0f707b620cc46388df071a478467e438d916a228c5fe838d0f960fcc26181f717f10fce0638067004a0c346ba814303ee05ba1edc3db0902230a1edc31f11be019c28c810b027e0fcc252890b06020d0c1ed43f3863e237c1f98f0e8a330c7c07b88df0a3200242b084a509223c422b0c90b1e1e0c342fc936111020d0c1a38ea105c621aa28cc8df00ce050c0ec84811e1e14622acc2e3060d146648580670a0a1d7c8c0848789a24baa240c31f11be12941f9c4911e250c7e18f86e907e6121c46f831f19fa1e443ae806719d605121f9c487063e032c06384fd07e6237c033805d09a61294728916721963f2c7ae87b3007a03c40a281d9115a12042fc84d30a0a1d843af92ff2302085c8ee92eb073a19d463b4487863e03dc06480b900ce231c0a281d9090e242c252920311060b5c40282c51f36120c87e4487918e237c377917e863f0c7c463810b11be019c458920b0e8e4bfc3c88761090e05240ec87ab0a09121e463917f0622242a18fc10b0196031c27e88df00ce009400c8027023e05e418f84d31ca212948658fcb228204ec004906101ba121c156876f2712441c8488233051a4764775448789a61e6c1edcd4711590c7e0128019023e237c08580cb018e13f407b883311460f6c18f8bfd1e1e0c442618067029206241c284b687b722d418fc4a517fa230a07bc60510c20c7c41284a511be17bc07b88ad07b311b49a2848681ef218441284a5063e15643ce80cb018e13f407b860711f20f6c0338f951782242c42287b311be22b41ec834306920d2c1808141027e40a479281e1022219da1eccd4f1a8e42d40ec810b05f6050a07bc861104a129418f890b108a237c456846d0f6617bc02e860711f20f642b185610c8614643cf87a525fe1e043ae920b01ee0b7c282811525712f0606580c709fa12944858bc111bd218618f8825094a230a412c601063e237c3028f0e8f57019c89684831f511e7646f8881094a17f444184d310ed0c7e2ac831f0f56237c43b84d30c0a220a18fc7ab063e181445a431f904a1eac2ac88df0f3a130c2f7860f0f124bcc906831f1a02228c269860511610c7e265831f0f951e7646f88250f56132c2ac85d9096e053443081df11be132c2f7860f0f124bcc906879d063f134c2ec86050fb6343c18f8e388f3b17643ce831b1de91e762ec879d068e3bd63e58d0f10b121862f788df0c1e1bbe3778790904b1eac46f86051e3a20ca3d5c7ab11bd0c7e2e585d91a1e130c43784b725d205341138825063e0cfc13286e505251eae2f787ac8f3b181446345c986720cb22dec441041a00422acc60510c21eac77a85ef0c0e0c343ce834306a61e6c46388b111fa21bc2368f0d05ba1d043a385c90e961e442de85590c153c5e00488889cb34bcc18d479d80ce1e7271fce3f0ac63962430c60510c103de07b80f108f50c6e16e831a90c31eac77a8f21118e3c9c43082dd0bde019c959810b071a3c5c3e54f2780ce0d4c3ce4f2191be134c77a87ab0bae45fc3c4920d25fe3c8443792e9044e22c48ee83b11e47154c4794f219dea237c8bf878925fe134c45a84cb0f56176468787db1e42482c4584f21822622c2786c0671162482c0858113028607dc3ed47ab8c0a237c41980cb018e13f442484d30f560c3489747ab91be20cc42484d30196031c27e8ef50f56019c7ca8833061a3c323d5c7ab0c0e20ea78fc599010d1eae2b187aa9e3b134c4244ef58c0a3bd278cc0dd03c64b1c0364bc1a196459c5e085ef0c86158c30388f89deb237c300890b1e1e3bd278bc1f7061a050a77acbc10bde019c77a864691b30fa48ae48b591be236426984cf1169) (ReplayFast.packedGroup 6 0x3c7c73c86dd068600c473a86d71cd235ac12885ad0aae4e940ee473b804a00ac00a80d501a6138e2248e7482b303fc72f81bb01de009401580151cfa1ecc06a80d31cea111c2228e711cf239cc32084991cee056439d85a883bb09dc73341599cea111c73c84451ce6126405586bf0eb2056427181dd026e39823d9ce7d01fe397c0dd83431cca018c080803104ee399c10a85ab00f21ad49558f11262d09de13e932f04ed1ad60128e651cea0abc73e801508922b6a359c2e51b02360a124c2af0906158c12444e79cda06fc72e81b5048b04d473041cb8566072a10cc2510719079e15b92dc8027004c35341c7855609aa093c2b70b59005673a8d6b1ce2005473681cf1cbe01e40e48e6101ba075c73c81d31cba46d473281af019a10fc24186a70006139c8e48e69054e1a2c733932d0396398a00ac0151cf639940d780cf0176033415681271cba07340ea81c71cbe39e4730807901ba091473486b304321b340f342199cca018c0d782188d670dc462c4245824e39740e38e6101ba005473d81af019e02ec1b9824503cf079c28085a188ce13661fd8e76848b049c72e81c71cc203740e68e5f00f2075473c8e65055a018c0d786cd04333c7c39a41279cca06bc10c84d9024e397c0e88d5c8433399415681af019e033435a91c90d6648dc10c824d04a2398c7348e6b18da31648d2827f06e23984733834f01ba01ec10a834d0c7e16842ab91a11cf9086673281af019a4e4c10c872b01be398c7338e69039709fc63640159cca3c743d980dd1cc2071c72e81cb1cf207247368e7104aa157c1f584831746005412247b39e3a399412a81af1ce2157c1f587b3055a39b4603924100e53c86110827c9e3b399412a80ab1e3a39e478fc43f1ce13c7673281af03aa075c72e93931cd93c6606f8d6a980f06bc0e981cf03ae39748da8c071cf13c4e06f88769e2311047384f0f87f64a122d1c5a31cd500361cf84068017002c00693628493092492292f885f30be47354f0d9cce3bf613f82d09ddb39d42898e769dd706d415187349d1301ec15492a095b70a841538e6915b6399a3cac4490ca2144c27e464f97964662191c07b0f29091e02c8bf517e606bc0db81b5036606c473c8e6d1cba397c223851300ce020407f84fd09ee193c25782fd238a3a22000c247144249a400083229d9f09446b5484988362122758ce6b027239da744cbcb006d15ae382831a8ad315ac2b44e81867e02440d64e49a2b20fa47244e47918e3bf2703c4c31d11065e0cb8dea9bf7035c92f4deb809e047a6edc0530bda376a6efc057023d376e1d28dfa8027004c1ee4d47849e4214857824d1c51093e6a38255049e37826a3d06704b637b20f8c1f10a5d206e7038e4689f713ec3f180d284a7351c6ed881b04a6351c6ed881b1bbd376e6a3825904b6093c6f5425384a6376a6dcc6011b710c861908e809c870c441804d379a6e0f1211dc3c9006a08ea6ffc01f006a0f226c3c1df24251ffe76791d91c490a1614285810ffd0cbe042808301020cbc199863b0bce12ea477c4c70e7d227e26592808fc70314060808501023ac233ac57507d61aa2142c285120a227c30085750622187c2ba80c3016e01fc041863505ae0a5c33a87e2913f15d484c481b84aa097412d9064900711c424e4285850a3bac4778803176615d484c80c5018616b406080b700fe00ac00d8083113e3bd45fc84c90412047c6c3881a913f031405b8465113e3bb47218dfe9deb49b41de8ee09ddf0b8c7614eed8aba156c85f4e438abe390a775c2851dd50cc6041808105c60cc2775c0c3016e15d416b909910050a164778575050a241406280c30b5e15d46c8c3111595361e03f80811b0e157c7758d909b0f01fc0408d871dd74dac3db4d6f810602041b28d6e9d7b05f40f24eb9818a030427e4dc78106020419b832e9a2f0b5c14a49bd85320a6c4de8d169287251c3d7894283f70cfc0fd473f8c4a1cfa634c3371b8e09c46344dc7806e05b46e3478b8532039405042e1865217a2086c2e1021a0bc2294c78b0a513a865ab811312d53a7609b83049d2b12c48dc4e9381be33ea608c05918220f2272cc5ed0bd6165a0fdcefb03f5022604485189103107c07388809c8b07fc2974e3f841a38f615082429c2b06dc1444e0d811201c26fdc423079537962138cb6922f044c48b4dbd840614d26d9c607061536ae1aa8de3190e147419a865f1b552bee194851f15f536ae7778dbc9b47113c7764d4f83a23af26a3cd4726b237926a3cd4704a2093483d4d47a0de095c84f4d3d85be0bc2697c62f05263ae2378c37305461bc2687c035005a009c00f833918d1220e43b8257110530fe6858c3f0a3933ae2fa84cd23c5324e25f84c702e12fe631d82968e4b0e7c20383b78e4a0eda479cc39074a02d2463cbf9118e23ca63bd2b1008903f607c80fd096d2fe60c088f297830ab41234bb78bb238f25d1c55f055a2eda28ac4410a292e3e08b85ad089e195a502c2bb04f923f629580eb0a5d23ce74e817b1d29231e0bf8fd4916b231c45a8a04918f16042bb8a00916b15ec5d14877807e21da458d1c51961226e0d98f18912712540b8488399260b22440c44508c521de12b806a90df148449e4861874610e41ef4859807601b2424c4451b65209603d80791d25203e2a5823a8fb7198429a47cb8a7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e12881dd1cd10006738800101623ac400740019cca39d40598d6b0022094415080011e32001c1f48e6f1cee0f949c48e63048e398409b8e5d03822ab473c40019cca39d40598011054235ac1288f19000102ce2b1855f031639f2007ce75002239941508d6b04a23c6472e8e6b0206155c0078e7d031609dc21f8e790166023a007cd6b0022399472e8e750542094478c85150882003c1f284831cee39e40acc5132355040e0088e65054235ac1288f19020639f42b1844111ee2882081ce5d1cea004473282a11ad609440c584490abe0fac47b83cf0f321e5c7398e79011e146c1c08e67274a49a43428c911cee39bc1fa841b08c102ce0a08e76802339a40598e7b049239d400884d902b2079a080c159239a119a008ce65016639ec73a82491ce235ac0e38e7304aa39bc1f48e71016639ec1248e75038e39cc12a8e6f073a062c73e8441020235ac02f83df00224a7408181cb05ae39b473082b301ba06f212ac3f7059d072e0598e751cf609246b58bf517e609341688e630516467c2d041c79ce202cc73a818b1cfa110412481011ad60e8c12a80dd1cc20be41ef872925560b5c1598e67042a071a008c441002216f410a8e630396399a17cc3e508ce149473b425580fa02cc73a818b1cfa0abc73884411ad6017c08182d71cd60acc273866f1ccd092606885a283cf2fd45f9838b1cd504060598e651cea062c73e85631ce102ce73280b30abe39c2059cd6b0166399412a87fb1cd602cc08080c9265504062ba8f02816735ac0f38e65049239f41428d6b002a0abc08080d3016639c4220827682030abc6b58437020239c413bc3eb000d04060808d6a84930a1400a80ab1ce9079e12a8e64837b399c0da8e88831735ac0c58e691cf639ac0de8e6504a20a8478c82490aae39c473b83fb0c3a165c0f3800707d239bc2a68e63041a090c934868510ed079e78f8e79011e079a124ce7b1cd62eec73b41e7827239720dece7701d61124787418b9cf611245fa8bf301da0adc26c8159184a39aa0acc463098a119a080c0dd1cc203be73b81411cd502ce6b580dd1cc23c647348e7501aa034415b82b31cfa3994733855d04aa4e9437087311ce202cc1d1839d1ce639bc20d8e770a4a0fd423040b387d63592055c0ed03cd023e7308d6b01de023c7348e71087239cc05580b31cca39ac05c843717ea2fcc9c48e630d321b948ce841d08c903be080801501de0adc36b4101810a39cc21c8e7081df39846b58e69011f1dbc732400b806639c40ac8e5f001610dc21f8439049239e2005ce65001639e473880151cee03bc78c808f1cea39a40688513056e0acc27b8e7d1cce158c1a69395031503be0808e5d1cee002c73c81591cbe009401580ef036606fc7308e6d037a1af473a41bd8a2e02f406886b923720d740b3876281df040472e86b501de19dc0058e7902b2397c019807d1ce6112c0de42499ce606f625884188317056472f8e71092a12c42d48e7282bb112c74a408f804a00ac00a80d501a6111c73a400b9cca023c7348e7102ba39f42b1818b020239740e084830d6a03bc13b800b24e9062e73881011cba03bc1598e6703161a9a0aec08f1cd2040472e81c11ce2120c35a80ef056e1cec93a81591cbe00cc018807b00fa399c0ae8e72811f023c6b5400f8ac63b3c007408f9e32040472e81c11ce2120c0ac8e5f0d6a00cc0188251001e158c73e808f00f601f47338e7305760576226827d02da1062047c1011cba1ad40e0808f1ce1003e397800f07c505660ac815d1cfa00940158015056e06f406981dd81da39d20dec15d09c639f20acce6902b23c6473281bd02023974012802b002a10dc06991d51ad61dbc73041599e32057473e8e65020239740dc8e7101de00cc06882bd057639b4733831702b21ecc0de415d82ba39a478c81dc82bb0be40688e711cca040472e81b901de005415982b51cce39b410a83170492161473c8e770db2499c73a83ef02b907760ee8e7085f339c42208e650ac6040472e81b900f21ad4077867704ef39c40808e5d01de0094015801501aa034c73a8447088a39e43558e72848b111c28984f683bb11040dec1011cba01e40dc80ef0d6a19da0c5d2450699056636086ed042a16aa080ce710202062c73e8e6502b20aec73382b71cd23b3c39541598202062c73e8e6500c603fc72f82bd1cda0aec7338317056e39a478c815901a201e435a80ef00661b6496492670f664a820c5c18b1cca018c07f8e5f02b201e435a8f11262e39ac6b580dd0489062e07f8e5f020206f473482b51cda0acc73383171cca085435a92ab031506f67328ecf1e223c640ac80ff1cbe01e435a8e710ac628820acc10101a202f407f8e5f0d6a009401580a7037a06c40dd8e791cc239b461686711cfa35ac7348e6504a239c428a83e51dda119c73a410398c239aa080c10105f239b2080c0ff1cbe040407780310686056436e86bf0206113c22686811cf1040e36e86bf02b21cec07f8e5f06863994081810100622fd45f982770aae15a47388e7b0b6607740dd86b501de00cc18b83230f67057421c8495083239ca2d9c2551ad509de0ac80ff1cbe040436e933b068600c413b85b31cce18fc34b46819ce61a0418b81dc8eb3106420984c1096d1b76080815901fe397c0dd80790d6a3994031873b0d4600ac0128015086e) (ReplayFast.packedGroup 6 0x17b450e8a950982473a0deca910bea0d742d084370b4a2a840de92930f124bfc3a98a8b08da3c148ee804b150a0f94548801115322a6c39282e922f62a521aec35d056e2a140088a990cbe2a4435c84cb099a195c54a85cb09821b068e78a1c8d73004454c8a910bea4c140ec86dc8b4316842d646a98cbe0cd466044e78cbe139a322ca8b0efa2a422dac21b14091146267936085d3130460183bd0b5a114417445a19536300c542459f8b164b02240ca910b3e2a8c00884811531167e2cf8a7b152216d43d2875d0b4116d65528011153209cc6ca8aa08b4300442818a988b3f00445488a99154a485c551852d0b3e34b43d2459f954a004454c827325d6168455083430bfe3612296c01115320c4c29687a504e62a849608587153514b60088d2d1531118619e84608a4f15d42c389ad15420b145ef859b0eea16ea291c30f1b5500460088bb315450fc60fc84c7091e1f6a1dac5f9068e489c9ad864687371994263833d1aa2072a087c4c50e7d004650e810f00222a942758a95152211c42fa865d0c4a132c380860b0f121d4c24e8a9b150a17b42628cad232a29bc0a8893680231c0400841db898e47c2008c10f09964dd41a181db14de0d1c53a8665076a07fc008833d03fe131c087883f0db22874542862705960274659839b03510ed635c86d883b7043c26581570b362a849ba83430c1a18a417181db15362874326851f265d076e1718339065a05a40ed8a9484c311bc94a849d042f042c6f441db82062a42087ca851536191432e8aa50cc22a8c2f8866514ea043c6018aa1037a166c4d682c517a64a6a087ca1d0c8a19745528661154617c453d857f1516043c60689370f121e3c3c992ff0cfe1c740ed85230a4e160c6ab83b11ba1043e3228661154615fc53d865d154a17c4606878f0f2619fc38e810f03b7191432e8aa50cc22a8c2f8866514ea18d431986310c5626b41628c5b0b76489c1ba81d90b3229bc1a186410a5a3a341718e9906560acc612410f94f619143308aa30cba2a942f88c0d0f121d4c97f857f143a2a6c3328a750c6618ac41f88430a46149c548846d23ba1e8c1d883b50766043c21a842d0136100c372867703b605ec2508a951d36085c1f486a9201212cc2ca8e7f0c99085e53d86611546197455285f1181a1e3c33f87330dc61e1c2bf86330c5620f442083f107a61b042cf85b524b2085c13089ac8dcb414c1f48dd28db31b64372472f8e022a8a395c4c71c8919163228a908de315fc0de8c0315351b761ca833b1439191654286d9107e210c3228a75040a0c3429886dd03961ae437246dd86b20d5c70146458dba2a9436c85f917662a8c378878723021e4c38e8a1d0c8a0d1c5378cad0bda2a6a322c6dd154a1914388c5b506e91bc636e8aa50bf22a1436c87110a56115c3784711891a1bc66068a7a8dbb1b6436e86f1091e2a8a380c58113591bc6940860514ea195c3298343057a0db4548883f108645fc3c9871d06ee07642988e0315091b062bf85bb0dca1b0453a46dd8dba4a0453a46e59536084450e46dd8e021b64295852f11fa20fc42186e10dba342c55146dd908620fc36c88fd0a5e14ac37086530bde4b4c36e81bd17591b8622480b08dbb1b64671852e8db3131454246d788da2a42360c2c513591ae649b86290c4e148449e8a6f02a22a52205c09508151ad62c3909888ff044c23f41838226060a355c59b17511a66260840f077610ca340c44908cd19de0db81b526e919be5778113128d170e14d8295066e28122dec07b25a916ce2928bbc8b57015c1e445678b361ebc3ad8566829f0b140a744e789ce195a2d1c35509ce36d22b7c0b30add16865488a7514de0d1c975458587f6117a2bcc46d0bea3c1226ac4d51ae115a630184ed0b4a194a287c3bd0aa9139e32f83930722368c32a417582de05d40e884b4801b10f400644e3806200d43bd8d070791136633292d688c30c3492e44178c06195a1f7c2570e210f3e1f483ce87bf10ec8e043d580aa01440d543cf995214621c5c0b701820822027c04f01410e065da8ba0869b28042bc89cc8647160494d82c525150be609682e317b90b3e19f81a6850710d421883a508310a062fa8b7284ef0f541954255888a107c686424988ae46ca123c3350725090e2cd850e83cf0b8c8d741dd8bb2179c18241cb8cca0cf469141c79ca239543208e30837b15dc550418b81da46aa0aec113269e11fa081c4711a4103d63c982c501e903be08d8d5681cb075c27e409f81ce027a059c5e50bae0c0a058c2bd23f5023e2118416802b06043784011867a0e52005c6331d81001e20f8d3b004233ba000c001000b039414191e48007108c2e140019cca39ac7588e5d1ad603bc00080d5000e398c01f8003055a39b41508e6906f60a9c73380050016005416882811792397c19392292652486a003c003055a39b41508e6906f60a9c7864005800635ac73282a1055a0a9c1268e691cda399c7318e6b06f63bf2001c0031ce23ac472e8001088210fc73a91d51cfa023c73c40039cca001c7588e5d000202c400181b323aa3982001c0111cd2001c7588e5d000203546b5805f0e6a4a8491f80030d0a4b24002807304860f5c73840b19d62397400080d51ad602b49214011800e3ac472e800101aa35ac0748e610366490a003c001000e35aa007c51702b9)) (q (ReplayFast.packedGroup 6 0x123c0cb40258672410200cc0290fee009c00c8025005208e427f8311019202e416b859104a500a628784970c0a032427f80cb111e03dc24685b100521fec40287ef0f52166c53a40298052125c30289068053143c24b85ef10fa4a6c3c9871d0f1248341628025111e03dc24680c901720b5c17d85db09fe019c00c8029244e20ec432906903b2051408582f5044e206499783370ece063c14d450f911e009424b80f7091a181427f8311100223e4485802989fe21f406480b9058a0b5c0144497892e00941888900892f1ff4447850f0aea13fc43e80670afa20ec16284970be61e243c9871d20d20dd40ec83430616179490682f10dd2042c1fc81448dd30bbc11385528be7182c2fa88be8afb004443e87fd058a15f43c9871d0f1248342f9850f0aea223c0339069092e19f40ec82ef05e20d0c113810b061605142f283f90aa5143e44786e90df6089c28787ea8df70094188880109fe1fec2f9888f0df6123420083bd0fd51bee3f2805d1ebe183c95287e68dd30094188890100ce1ba41a1830b05b617940088551044e0bbc37f87930afa13fc06480b9117e17d43078789241a0bbc16b822704a51ba643e84ff0dd220ec2be87930e3a0dd4162887c8dd321f4162887d06ea1c5c906887d019202e42c082d71c2e427c24b824d05dd13fe447860709fe16243f444ff804a13fc188887d11e21fdc2c082c50cfa17d445e44ff8686223c781858911d5125e03382db0b823aea127c33f013a0a6a053c0a700d9031e24b91dc8053032c064863f0b3616c48854025804a21f401484ff114617d403380c70286042c417805d1ffa3d7c42a40c783b220bc07b824e805320ac012c029004a031c42244ff901a13462468196818f009403380c703b2050c419810b0fb1031e03383010686009443e8ce710650096406887d00ce009408584ff01ee050c0ec80c7049f019c180830706860b6c1bb86fb03fa1c64113824f260245fc3f740c790fa00a4406802509fe237c033810b0286076426884cb00ba031c05c82091186133446a84c306020e147af8343096e0a0c43544d180ce1414268876889ff042c24686e8832f019c27f40258052203444583e500ce00940a48147101e065c0bc87fe89ff13fc0a4488b97fa230c246805d07b63d7c43544d18e3a13441bb482b805222b2406c80d0f8a042c01488910f1a2ff43c1480d80ce0c041a181d910fa00a4448800919ce222227fc1f9101d00a603383851e1635dc71c8bc50922019c1c28f0b1aee38e4004865b0bd613fc06580291056213c5d988df094a22243c184cd07b6132c44587bd101a38bc8ca841294eb019c8b584831f9d29be6ba8c7a8b470cd41aa8dc50b45236672688d922c925f62cb85708f2b0ae43ca447f92da259426d897c85e711fc08982f28e170cdc19546978b36283a0adc1bb0d2e0c5c385926702b528063138a009443197477c4a018bd211d623a8473006d0ba617481e28dc3316406888588a57197418c852f0dc214aa4e6c2d91bbe154a4d6c051047109ae10a82a704d5251e0798edb00d514b6241852c84ef09dc199493d88ea0422272c08309c924de05d80cf08cd23f626784cd1631190e8a48643215d21de43b81a291c7068c0d684c31d5901ae01e80dd00d5210e1f4884290ef4ca4378485981da119a355c6ab175d210e61e80411c19210604e8ca0907f18142758318890f0dac77c4283829a121a04ac0950c760a0a2bec5f30afa182a41ec5892735121e2438376904b0af41b7480f8032009408f81468fe3476c6ef47db81ae4a1a3d9d34f2529036e06d88728f474c2400842a9855a0aa484a4799a5b612d23cbc17b1d3d0bce94782f28f2b176c2e985e10bce3c820bac17509751dd65da8b9481b306c406c46e181d61b823b7c1d70f291d8e2fc8d408db300c436c475b867a238a39dc5e31d0d1b0631486c08e670944916472f81da1a02395c6650e551c969328c1a843f087c407470181ae2162377c4450ddd03ce0bd80f283df0c340f74023805e008a16ac60905a915a632e85688df301dc41246f1839a48ba338d21d01f218bc290862d09fe02040198c390ce206b415a8cdc8dcb039c6f241198436046236fc2e71d051b7619d8ee48db3007474546d78376311a360c62f1d4d008e00d80228d73130474d42d58be20b52322c4c50dbd16862598cbc8aff2c4c59084d3163514b63f8812481c7038c65b448180aa480206cc0d91d7911a60e791b6870b17641c244379c92458a0dec4c508ae0ef42164011837a076400841bd88d214b2008ca8b143a1b5c21b8aa300222a645458481037a18443c492ff14ea11a429681df126e11ec0858d57150911a6240843708d22a8a296c0110a162a62293c46d18a10e1e0ef838689031cbc21bc4371536196c55280111532149c55085f71522134c240452780222a6432d8aa517d20ec43224437886e2a12291c4d326c110de54d84370bd6148c8ca8a1c8a4706f453a8011153218942ea8627154a0c4454a861f099e149a21bc1bd14ea004454c893703be26b41628386837b004454c8a91037a2a94269843715462a143788d70886f2a440de852d154906f654281bd154617ac41f88430d8213242608937152a10dc2918a6e886f2a440088a9906bb054437c42e98da249dc09141bd88222a440088a99037a15fc5428a9b19d6) (ReplayFast.packedGroup 6 0x2f762f283ae89ff12fc27f4bd38b0e4b025e4cdd917c237525e3c627098633d25dec4ef0c0a12fc5de84eb00ba1344226841309fe00cc0b74bbd86ca20fa5ddc60500b9019e2778569101a1e3403380d2975b45f40d287e6957b059c01b4797957a1e5c97e4ba3925e044c5264ba18a6e154a24bd2952636042c24b4b9b810601fc14c4b95891a0ef422b83fc96e718242ca4b2189d6313258dc3bb0d712c662a68582962b355c589c24f0032072a588c59522852bee1fd859695df0a64640829a95b7160c3d48e40940f0fa471447f7a53e1fda271c02d09c5076e33281da81ef130c07b46d980661b62360c62d0d8113be32e84ee8f2b14fc5034325864a1e52161c62f05360b0c14c4aa580be48fa1e7c041079d0fbe01f83ee89c7007c2714aa381c23baa441c0df1105145615785148fd7371c3f54aa18042026c02b8ca0953b026402d442f88ce10ba24bc3b1092d2a6e31a82928fef13ac2b4865d189a169c3fb4a9984e20892074c60301d12a560b2803683a707540e986568f330cfc3cc4695897e1a52548c1131a991e66127829b012e3b7234ac5d70f3119d633a86951c752a2e71183eb22552a162f6810e94f704f409f839294eb470c32941e783ce0c2a3ccc5e309d61e6402e4a21867e33d2503c3bb0a9d28068ee8994849317b41de810f05220922103c7c5040e0cec1ca49f585de00424f8c05100aa06b24f2c33b042507c60f884ed015d26d6302830a8b9304ac08d85c8935b131c33291e68aef11d425a40498b0201242bb40b181620c2a2bbc577141124f605e8cb6922f02f40688464809301242ba853d1dad1a062998680921f1f942a7490b861a0d64483c12d060124064878d01138d08762f2821c8e9f15541dd874e843b08742a848f9899a2e6a3bec77d13e1082605f80cf04111fe66808b1089df18141b684ef0cad00963fc802491e312fc31e48eb83d60e4a46fc91713c9235605d8da49187014c0d648bf8d421c923cfcd310f3d22f60a08137060d22461b580d2911f13f40e884ba91130a4c4d68296907704743c2482f83ae034a3fccce326ad1fd6940844f082100a618680288407080c05841f1891a19740f88455105d03a625f80e8848f0d4c12340498b0227bc0248581111e18244f387ed153915be30382b5056e15ba295c2e7188501263048049116902be32e852a8093012430482850b0209040578a0709cb203427240af815e01243048241061a12341cd40af8b0227bc4df858113ce16043fa917f015e26d41a182e30672009470089f489cb1974263848d09ca07c422a47f5868e02ba024c049112117260b3893c83f7113c0fd431f8b4e1694069421386b620ea024c5c90c122a742c089ef0b0226d416e87f90fea15dc8bf831f0f12483497489e7009245fc3c492ff0bea11b408891dd0f020e8410992708b93160444485c906a622f468145c9911216044df8581117e172450348bf86720d946cc88bd804a05344fa8cd113dd17261718581015e33f41a18789004a17243a989f5029a27bc64d8802815f33f43c9871d015e3702456c09b0869209634f882491470d64069488b88da044c5fd48899112222a448c58113f5223e2c08918911716044f348898c12160454e8d011231129626484a490fb15fc26784db162921ae19f8865813a13240d4472b8cca4ada1cdc1ff252e0e6c39544978992125a42ac22104f5213e5ff830a908b0d5419a86052502104457d8d5883e313bc0f84185830a128241dc605061a139a419cb8f0ca920be6de80d28a5714ac329482b8c0606942f44819817a46a2013c0270355203e0858804901b0dac51048059aae346c127480182aa08f432c41cb867e072a3ffc7f703da034c0738c8c8a1f0d5432f8db51a3e1952272c4c70a1d002600484e48ffb00245004475801211d22d1c0090b4514ae004852a8903002424047fb801236aa234c00908d10e6e004839a89cf002427344e38012138a3fbc00925a1069600481a48fdf002493e464f8012193a3afc0090ebd02ae00480aa8163002405841fb801207ea3f5c00918d11f9e0048e848fcb002467844fb801213ea3ecc009187d1f160048efa86bf00241af41c5801207123dec00918a91ea60048eaa8f1b00247014785801239fa3c1c00918c91d3e0048d068df7002496141ed801207b235ec0090d791ba60048c2c81a7002406944558012115201bc009006d17ce19b8d988bdf077c834457d867238da287c0090cba1d3a27fc4eb0f56381425c44d782260f6a268cc7509711296004809d1aae160c71981c503550dd61ba8265057e4b2a15cc27d140a0ae432a4497867e027471981ab0806367a0f7c0cd01760b4c0f741cb813a0a620cbc33b073103de19c8d2681d30024275929f0a560172057c5b706e9019e1018ee880bb13ac8c6402986b602ba013cec903590066074878480130064014830f003200a43318067004e129426580f700ba00243108c8706aa12443c687831112213c1ed810b0f7a07dc0a140cb8cca08141c940b9a25a42ac2b19144805302e444880cb017200641028009111245fc3c4920d00521f149b3810b0f1a072c97e8353109d032e05c801900ce065c249800922fe1e0c3c4846d25fe11ec08580cb0289065e05c8f16819707dc9b240c984962f1a05cc0b90032135c02e40b989a200a61868018804f))) (q (q (ReplayFast.packedGroup 6 0x3902376c5d5165509d608e8274863700d45c64217a5fa085c18d467984360ae2135c6ed04d516fe4978713149915de269896286f700644a9837b150115860898b528a8b1e243c9920d25e61c743cb44a5867e1292112c5450449081e05b82068a6b211468145238bf2148a297c33b0662084a1e0c3351dde084a1dcc019168d0dee6808b3485af3bdc59a42cf99aa34d20afc2bd072902460408085097100a619e8b808033006429e8a450aa60ec4014883d009217b40af8091067e19e459c40918ef6181c577805318c21e2c149809109be15ca136c33f178d091e19c8d9681c71ea42bb401986f62914014815f01c600642a985410bca0cfc62686050a6a09b43f2811b025614ac185836b1d520a4c62d82d6803300641e083b90052057c522837b067e038c62687850c0a091c2a087e502560c2c1b58ea905320a4c04882d6848f00641e083b900522914024861101c631343c283b10c0a18943c492ff0bda17a4235824681c7057c1bd8a4501c600a430486670a5e154c62685dd144209b62a985410bae17942f1833f0a6a1f94095826d06160654754829882bf29141bd852f0aa6178c19882e30a6a2df43f240198c1232141bd8a4502be038c01485ed0c121dec00c833f0b2a1cac3cc8c810531006619f86050c4a0b8c1b28d971796317c2b08ef3012e20cc14d8019001500268e8800882bf1824071802900920dec3338a45067e2f1c308878925fe057c1d88c8482bf2ce498d8b4081c70dec26380e30c4a19745108a4481c70dec2638029059e29142978c4d0aa615042eb85e50bc60cfc29a87e5023604ac0af80e28a6b025c08e805a8a5f0ec402485bf0c210b3e297837b0052008c52284c703f2042429a85530fca0474167453585c60f0437d87e51531042619c82e302ca046c095845d021114be3048c8506f6131c3048a45067e07e429785951db914be08e88c2859f0ce416781ad02ca025c3f242bb8a5e14d213bc60505c60d9498989b5106604ac15d8276927b18141b284208cf318443c492ff23ba29f46808950882b11b433c40e386163aa437582928053038c41e802885ab0cf41868414859b14fc2a941e78de2079a014c2cd00520124522893d06a630ac1d882d50c1616fe3c492ff0b7d30ae18685530bae150429586dd00fe319249ec30d059a24f401482d50092182c3c492ff076216fe59c91dd16790b36071883d0b7e0b325a5c65f14df4a043fa8c4709ed0fe66368d02859b038c166883d0822181432f830d171e030c05983030a56154c17286fa859b0b3418680e301660fe2166c0e3107a0c340248117167200445a582cd022645143d7c59b131116fe1ad834300920b54305878723022d2c3d78b4e87f3154c1fc855086f7012417ccb39002207ce16681718226255a0a5c0b506f6054a071c60901c605c464281f300920be418681f702950be608582cd967216fc00842c3a5fe091e23c8b3883e70cf42f681ff135a23c4360808f811e1a820b8ca45067629bc29e855301c60b3465b82990596181c2f686090fe21dec8ed827d058607cc681830d05f2052c0b88247185507ce18681f298e703ec4e64c6d97fe0c02537c0e30c12291419d82cb0e56165414c8551184217942eb83531a0629bc185493d8166154a071c5ed01c614f449e833d148a0a4c14d8553012e3186303877b078e0e9c6628b73940a15ca49ec0e30a7a17b4522833b05260a6c2a980530ef60f1c49e83a719892c461ad879c844b0b94112472b8b2a32140298edc81c70c3430480e309260124588417580b600da071c0e316e61552071c0e3067a12a2071c66502ea0c3407144a9861a1caa0bac3b1009205d4254879d06b629b20bad1db0bda182447884bf066a165476e85511a4a00840ba479d840a0c341c744a98c1a1e2497f8c6083d707ac3ce424785c612a468140e386760a6c071839883e7199426c8d03048e07cc6494c6986b618142734c658a821f9404b86dc8e27044c2dfc5bf0e26182a294c5290fb5213e427932e927b1b7449e827c98c32ce498d8a4291e319944784c5b81223a048d28296947b31642598e40934328f44d04c558f0610d2628c7e50ff93136041807f016e030c68b4c478c0a03341b6883291230db444843ad8a261e341b5831882eb0eb40ba816f019e104a621c91718b120ae312882a947b0b1451e4c3f87763212110c62504420ae25dec46f08da258a296c1c10a592106264884080cf4a7c0338bbc8c93140c32485ba985b0eac2194c258612154a60dc7710b5907c624681f0981b055411e8654980f493c0e781d10cad13462798e0686132f2c184444d889a13423d0c7a125292b7656e914a841308245f64bdd994a10ca5e7cbcf16d92ed62f38bdc9703189c9a8478b8f160a4a593c6610c4123c631388f095bb38c41f4914e91e72e742698b7e8eeb1aac8a34381976a0e043ba84cd17011bce3168627016a23cc379442f80fe021405b80c5085d23f656e885890fb00cc1e4455d89920f122adc55b0aba157c899455ba14a156c858477d93fa27a43be8a0a8477153411d44a9895217a2379c4351a190b2606f82a105921bcc34492c91dfd1c8613f87208aff21f42bf88fd164d236617e81428ceb19d446c47258e4a0e42297c4470a5d2fee0768c7295172a2c89e4bf5a25643647114bf388be10da5f0c4832265) (ReplayFast.packedGroup 6 0x9c35292ad0cf602d4437866b0dce21744dc92e1036203844fc843d13aa219a006c62d0a9a3b84013852109c2189c06680bb019e06bc0428033194230e420c92ad03ae315c0e4842d25c22374373885d0ef227dc4dc89f90e1e00340708061267a2b3a042c62d0a9a3b8467380850d4a17742ef867b075d0216066854d0c5e18b40138297086a01a44fc874313162374437866b00ca110402382ab270621748d28152804f17b419f809d010a009c6ab886501f203bc6b4919504da2d4c7568703019a033c379827d0b7903be0138d57067e219407c8081010a027407781cb259608c41178ce715b60df434c8c591af6486a077c0ef0c56009c6ab833f10ca03e4040809d0bda040467383bb0d3238cc1d5832918f246ba080c0271aae0cfc43280f901020214127810505d61f942a983bb006e09c40804105849e0acc19f802710ca03bc31580850bda05a451e8f2081df18ac0138d57067e219407c80810bda17642eb87c101de1d3c2a98613077a0eec3f3859482030df490d40ef81de009c6ab833f10ca03e4040809d19ce0eec34c8e33020231e490d4101804e355c19f886501f2020467387950c26027434c822f01de175c3e085db0bb202142f6826f02c233e404c866710561652077c5d70f82176c0138d57067e219407c8081010a02740e592cb045e339c1be8adb0d323164649921a804f021404e84c9067e07a4013850d0b063c1c66a83bb020206ac589822f19ce05940b380ef18fe034460c92ca8203009c2c183bb0992335408d8100804f07e40a38085004e118401381f9028e3b440828c4c828f132477a4105804e11a45ee81e9010a0274264833f0bda046c0d580ff02ca041c0b3810515de1bac42084f9016a152c8c785e908b218540a34469804e11a422cc1f909923bd4042809d067e04ec0d58b1319ce11640b3816510820ef45f686e101a230849654469804e11a40fc84c91dea027419f8c4d023606ac0b380ff1082051c1de849288d302140fc84c91dea009c230cb1308b30274264833f0a9a339c7638840804f07d40f481f9010a0274264833f0bda00cc3ca83bb0d3238cc3f7844508c2463c22c8667004e09bc123402783f2199c0198027025e04ec1b5830088c318a4013813b02a51166042858d17da2c645894101810a339c589408583ee0212077c6fb0d322af2042c693010a0cfc43280ef0a9a160c7198445013a132408083130b1a326433184610e49040604e8693010a355c19f886501f2339c34c8231045e03bc2a68e330b0611142f6810108b211a448587c488d30cfc43292cb08d21e6a080ce33067e21942d08d5701f2160c222859508c24b2c3598101120e305a359c62918f24872230c7c510b2073c33284608d2703bc04284c90bda473c04e833f0396093c159869303ee355c43280f90f3e1f942a983bd07761b0401b8c990d661652077c0ef010b021405b80c5252e390471983bd08cd03be0fb80ee86eb089c38e880e85070a0c08592fd0dee483495f871706ea3052141c4c9013a0cfc6ab81ab03b20a0a04cc78301322b6a5f0c41b07892c2e06e8c0494ef451c5f08fae92932c2c53b81131291343e01d80d707be37d4045482f888e20ba50fc49509e924c64988a1e9a1b27c41194ae198de2b8261fc609187e0062670cce119c9272e19e85ed0c4a197c8c747638ec6272a683c5ff1b5933e6137827105d61e3456d481f903e2c5a678c227190927262ff89c8938f271c51c4cef8ad213bc40680d299d71c7437f87090f2d339e118822f006d1b5607886d4876b134c1da4ce380ca01f421c92a099bb01640298aee920f18a4777890684f3083c13c4cd580fe02142184cd19c42330671384991b6d32f61078dc2994b32941f383ed1b9d32de3328cb38bda462a009d26b0e4e120c21f80129953107431e4a33932a0b145194ca5a08e0fac6e64c9f81a24bc264dc3ab19dd21f600e887c99270ad43854c91856a1472593c601164d320602f80651c3d1cbe39787d898db03b46b645b1889216c2634c63324951dd608b84f507021dd2632d0a5087e42b24eac0630429273e27a8117058e15fc8a346eb99f21bac14b49c98b0e187a4e3c2c5133516f662c92ca844b09c411242a7868602d210ac215054e16f23b1c9d5139e271c4e4859b0ec503be3ca80ef1899318619f809d16a5306e60d8d0a98b718ec14884328aef133c2bb4c4d9da200dc118874e988f007c118809b0db930ae31384c11931159e2fb856697bb17ac312865b23292f1e089929523f2361a35cc40f0d712e362698b7d8a06352c5ef4b5389923aca54fd2050cc62df41c9498193022d4c54f4b7d826e390a5b2c3bb07861e125a9c11316c91ae623986b90982318c25a4b3585a209042cb907a949f261c0898b6a87f30d4c1fc4931949e044c4984b2b867631a254ccbdd08bd23ae3fa84f725010d6619e835911d51e7e19e81f704e91d8e3cf876294fb0b8c19b836706ca20ca04fc051013d23ce4798bae92a701fc040833d099206aa483c2e31759230e30387851d4521161388d0e875b13bc30283ac8bc317842e991948f33006c01783c91dc10efe1b689068133132404c83be8f17050409f8d568e5738a42948ed288b311646b644f189e23bc237dcc9f243507ee32f833d06aa0da41b38db503f6195234fc31b09011a4e34f80ab0d26)) (q (ReplayFast.packedGroup 6 0x3c6c03090a30096013c0db800f214e015c671868900da37b2045cded00c2428c02790a501520a7400790a7087632242ab8c7d04c9018602781b700263c6c030808b1f1a075c780927723921b4434580d7053a02a40f183711bda028403540d7809e022c7c681d700263c6c078800f214e10ec0db807d00ae49d2045c08b07ca018400790a7009e10ec0db807d197237b402f80dd01ae3f740e680d9215e42ac07990a5092a0e8c5ff86f101fe2c2c6718501099a4a741f185570b2a18646b4845e81ff0204046829d01a6112485882b10556059c85040f3a14a035c7ee81d901e6003c8538ded01ba017c027843b036e01f456a40f381fe07340408013011a0a74069844921620a9415882ab212e428484a8c59064e48a419e800510ed03661f590a481af37b406e80131e36017c030800f214e013c21d81b700fa12644a380f30d7e1a7435186cd053a078c1b880a18582316484b408b80c237b400790a7009e10ec0db80131e3600f406e806d0d0a1a2c393871f0da6079485283a30a321334204406180263c6c0bc81810dca3aba027d0ab215242b4027808d02b1015e06e8dec809f01841f2800f214e429421c806500fa004c78d808d214642a422383fb1bda42bc06e8c8926820a142ad8685035e1cd414e80d303a207547ee8f8d02f606ca023c88f09e9003e0238eaf001e407c0098f1b0302015c851804b1bda23ec3bf4047808e107c8544047a152003c80f80472155003e855808d001e3abc8548445083e013a044c4950831003e02b88fb0026015c78d800f1fba05fc6f690a300961dfa007c0772156004c78d81371f1a03c400790ad038242a40e2829d214a3194241927501ae37b2038c6a709061adc3988c3c80af42a4855844507ea015a030c3f52151015e20d80470b66407a027c52508c9011e6f6844500263c6c04680dd008e1a2c369804f02f2060475780a10042104a027c445011a1194280851303ca06dc856404781ba004c78d803d088a023403683e508c500ee0708268802742ac854804f214a011c01d85250a26407c8568013214604cc2478f8d0906022c3f84013808e149480f8513215a37b406e90a507d2010403680130d09013e2468046807700ec757819f008e013c854403ba15200ec7ee8191008e013e65c8cbb0d9e42aa01dc04f203e37b401d80d7008e05e42808c3301b1013e0bc81891fba05845ea8ded01ae1a448e5404780ae0f94854826b21460184027817900e2107c75780470efe37b2038d0a9053e0182027c06121520234038841f009d01c66f6805707ca37ec7574061839242a402b806107f642aa030cf8d214e42ac13590a300ae0f946f690a508720184044851910863abc396881b1a8e47240c792ac80c342a402b90a5087237b4857806100fa09ac85183e5090642b4038817902fa06ce2238041214a0a14030808d01ba06cc44d934119121a142ad869d0e6a1dbc14e90a101a60d140e891bb1fb901c68548057214a10e413590a31bda0104857807d07ca01c4342872710c2155c2ad876f214204f480f8aa31906425a038cded00e21c0440d8d47255a3aba135d0a900ae0fd4855418f831e09aa02bd0ab00ae05f609e901e80af37b406e80572146010485288fb073a1c8a02bd0ab214a05f4854841b214e0e8c2138eaf084a04cc7c68ded09260b1c02b8cb919760c5c8568483162e0fac85786190c7a047c0bc81911a1e3f7218bd0a9011a46aa0bec45f2151022e6f684271d5e106c853808907d642bc21c83a30116302c1f1408b9bda035c01d80570e524ac4045817902fa1d9c7ee42c790fa0c5c85283b1197232ec85584931bda0b1c07d85470a9642bc5658d4707d61d8a163c6170bfa42bc1f582c7022e42c218bccb9197614f407d85ff19e50a7e046844508c909f6223846484d74be47ee408981121c02132c59d2161087e939869e83af120c85241c9826642aa0b0c12f1f1904663448700811b42a406a8cb9197603b407380eb212e3abc80f8ded00ee00ec02f816121620234789806d0fb6419c1f281c90e663a9485288fb0eda153408c92b1212a2f8414f90a708724c5a0e4d0ab035f06dc0da90ad0ede4282009c01302663e320b0cded01ce3abc01d80d502c223ec036808d8d0e4ac46f680e71d5e00ec06a808c82cf0c9c84a4161a156429422080ed212e0a946f6805f01ce3abc03b80d502c24c5c958876c82c303ac80f80ed017632e465d81b7036a06c40d990ad21423f747c68513048a235425384af05fe04cc1b28c7b1d02087c473899e828f30a4613863c82374884663847680d3161c03441058bda463a080c1ab04ca319a07cc2dd0c224ad45f583750f2503be23a8e57006d036e3008e2c819f08bc1188c50811f07546314085849e16d496540698c0217ac3138be90a7a2d9439d85e8801b1774006854f00d2021445f80b4801b18a4013800d011e08bc13f854d050e3aa45028b0113164a6446e886f0dce1d0c4fc8441008e101406d408f8c5e17742a9806905361a84042c41b0d4901a621386a4801b17743178627001a0a642a9808f05250036317862d0bba1754013854d1dc200340428297086610d4034844501da27e44c580d310de19ac15a88670ae61aec2b18317247502162a686270c4a009c04286a50cf6466c46e886f0cd626e44fb839f07be219c135873c810b) (q (ReplayFast.packedGroup 6 0xadc64841cb8fb20df405541c99e2a388a0e3c58d159503de5b080f7124907069748ad6836706cc0e0835d171506ce0e081b307c22e9c4438aff1856298a0e0c3e109a62e342818761241a07040088ef725d2089c3e58b66838348340088ef716d506ce0e088870365071624892048383134c2818761241a0b5c54041b3838205e457486b5036507061f084d30a061d849068a871dee2cea0d9c1b309a62e342818761241a2a0c77b8b3683672e344aa41af8f2a0c6a0d5c30f02a5067e1b589b4825f32940974047889e011a01dc1b5007506761d383c88177199405d41778c52342208cc5cd0a4218bc316862b0e0634341468eb3039e189c0bb823902323b120cdc5ed1849038e2f68c5081230244071419984a20b220c8c059047502ee05d8206831f0c348a1418d8626123c1cd40fd862603f20c4c027165106064e28b2913a626944c78027120105f619c8ec3152a35fa0bdcb330ff2253a0b3c71316c1058e1878b2a82c3161c6dc40a1a5fe1d4c050414f8b0e364209ec65b0bfa29f207ec66324b903a62f691ce80e3147c17040678f2a3132030cf3b0c3a3d5a02ec11316c1002e005806700b9002e005805d09d6197420b85690c064a7c038806105ee2362030c05d253e1fdc07483ad00c201743fb800b1642169c275865d082e15a4301929f0c4e13fc64d81cf0c721ffa030c05d09d61fdc59085a7253e197420b84bf0972073c00586030ad201c40698e810f1a2912005c05d09d603a425f800b096a04fc0998384801701740a7853d097e13ac07e89cd00ba03a409e8ee910921234440814f0bda01842b486030c4e058464d845b0015058625f814f0cba189c2f685e70f56064431e414f80c2017459085a70c064a7c277814f0f1a115434a897c829f13ac32e805d082e15a4590929f04063ba2030c05d091e03a202ec605029e3ba402e844900c216b402e415b97de05666a483e91a71053e41f8bbb09d6197467484ef253e12fc0fc844d040504be82c904f07d23762092c4c51959048e171884e82330a2c0068cf4820317dc6d440ff8ab6190a07bc1df1461026e19b829b1536026c138803681e7078428540d78bda130426c8d031ab20d4c0b6816b04de035c06cc7eb07761ae206bc0210786026c3e08c4d18aa14f42ca40c7804e0b8c27440a986764a9c10940a796c601240538b790152004200bc04b074219b400b86690a761abc1eb80c68153298c08587ed015225fa063c6d5091502a602485f50c160cfc04e85271aae07e45cb40a797fa15e454740a188de125a046c0490c210216264833f013a04040e5405b8092016a035cadd038e3adc1f491670c8245aa02dcdc10c1a1e4c38e871080af271c532805b046a0b4430887930e3a28e41bc80570b2243b4884813f02723cd47cf8e1702464724345825300d5015e2ab808500b6299430887891492266c1158a19102a205c529805717fa08a42fa846d05da04443c083a124e102164e3805b046a0b4459a907b20f20fec83b405b8092299202bca65018e294a005c05709923b84219840f001613cc25880d3034618141b5805b026204743c289b480b720ec181400b8992015c770800b096e06a42ec86350cae194c15e836d01a5002e70584c90866103c21a805b00ae3b84313816902c612cc069860500c201b44008a990c6218d4005848106d6196418f8275006e1e146df8ea30b22100202dc05709923b8419f8027013a38cc432816902c612c44de80d313e208e410d92cb056e0ad462440578992076402d808500ae0cfc04e8e33096606ac097813b070902162648ee10ba2189c32d819d0f7a10cc256877080e301840f6405780ae01c202dc60509923b8426880d300ae189c02d86310c6a196c0468027013a38cc2c18b1307a2087c07b81ab09620dac32c80ab0109023602b81d900e329ac4cf8a3b009218440a7879280b7015c26884c91dc2034c0308627092a05e403886390672066419f819b031a01b42198435099621542078aad06d618fc02d808b86220fca02dc2d103b20234181830105b61e1409b805b0802089c2ba808b21c643440ad8fee811b0b440ec813502820c2c20082db0f0a15d402d822701163fc486a8f330dae43ca045c9a10c221e243c8920d0eba0bbc2828a1680e3189c0698105170217ac2e9836b1df2164445a8d19026a26d2036c36b0cad0186275805d057a0c6202bc1f70cbe1324770805700c24644278833d00da1324770833d0cbe1bb4636865f05a60d7c6b9406d86b60e52030c65f0396093c71985830eb6465c15984d10fdd015e4e5833d0cbe132411a809d1c66465c2f086ed081a13440fd87c50cf20a5a027c04f00ae396c12b909280af097412c8de6809f443470c825b20f9004e2cd8a08801f013c80f800f026e42aa007cf8d214a003c85380131e3637b401e806100da015c28c406d80263c6c7c680f1001e429c85283a308720f94854806d215a1a9c3578d1d080d01b60278aad203d01860368ded1f1a4294027901f090642b4855806107ca2ab48544061a1524294027901f001e429c1a88061092a109c2d48eaf02321ce2036c0131e3637b401e8f8d01e2003c85390a5074610e4027901f214623ec03890ad21520d4424a83b70b510186027901f0a2e023413e40578e5a1cc48e4868f014e0492027d0a900c2429447d808b0026) (ReplayFast.packedGroup 6 0x34044f1408b81162c7a0aac61b146903f62c885950a9a0ff206bc5910fbe165205ec4c10c7901e63ef801880ef197c32a831f0b2901d6300864a80e336d428783351a9d000e04e8ed88003000400188ed121233f43c480771141000e001878925e601d447685ed00061e24362807110420cdc03c873f11c2335c3eb8027114102961718d97048e0ccc31a851f082d01f629e85a7188901ee910841880e30004038808c80f31d4c03c88d10982228203cc07900fa12aa03bc8a900fa01e43a98ccf11a24bcc3628077002201d467280c70fad01c6038887e80eb01ec008407180221e2447685ed0ea64bcc2848071017a0cd4410807511c223c405240758c7e1d4c000860900ea01e403e849f1142035c46840bda5e601ee284886880e3469c43485ed00ea0cd41718d591a060d4c484865f082218149408367171e14f441081fb00e1000e046800182aa00043f08259000206144098cd70d921c6c2f740018022000c0c2890300f602f400081870446044c65f80fd10bd088e4538b6110ea09943a88cd6800701ec0c28903017a000c03c807d0fa21f1c66787570e1214243dc81878cb600220c2cbb3120501ee05e800300f201f403b807b11b61f744598ccf0eae1b2c134407b830a01ec12c80bd16c2232c03c807d00ee333c3ab86cb19ca004203dc0bd00f6029603c807d11a2128c460407b91da1d5c38489030cc2000c052800100f201ec43f8d2b10d20cdc65988a0830b000c3eb8001017a01e403e8077030e236c44281df030a11c44644187817a01e403e818719ae1b0c8f9849f11a1061e05e800100f201f403b882910f6127c3ab86cb030d02f600880bd04a600044428279044623a466b86c711661d14089920b1191088e11e80bd10e20cdc4818003014a088a129c23d1206002c1298d9d15ad094e13c823d000209ac426885719ae044c363874504a509ae481865b0bd609aa13cc23d017a240c2f580030fba1ee432d826b866e32b412dcd99094e33a211ec23d04b3000c3eb423d847a01e403b825b0016004412c8b6084b702f403c80771166096c38386c904d33394425425b817a096a11ec0bd047a240c03c807b19ae1b0c95f8509063a0d0c4258cd70d961da464384cb1dcd08f6001800100f201dc11e87ba84b33384284423d9052142438386c9030f339443a40bd800202f4001807900ee01ec3eb886910fe34ac38386c9030e004205ec0bd1141088e25f8c5c82ab000443f40bd800221fc48184c10006029419b8c5d017a1f5c47081df19ae1b2c3b48506817b13044818003014a0cdc62e88e109a62302001c90300022ecc00140078c5217a419683ab020e11da001c00304d6083a001c007000609f413580bd062201e403e807b1ff2435c6389113068e209a05ec26b1011000e13e8003099609ac05e400784d6202a001c07b0006001c18890da817b01e403d880b1012209c72785f91021001e13e826b104e204c26988108007000c13585eb25ce0964259860110a9000e135828502aa09ac142827d00f201dc13c8cbd04f602f41118ca311ee0a2c11e8003053a158c0038e90847b08f475a807920023f9c7f98fdb102609a412584d3100d0a7603c80030ac63f82001c27b044608f403c80771d2e3ffc00186410aa623d2145d0111fca158c806428580f201ec37c86ef1fd909f613e826b00f201ec14283111fd10a1632d85fd181909f632d85fd04d6303413e865b0c4a17ac0c981950c7909f603b807b06223afa135c8a1004e23b2134c87911920d1c42d425b8a12212a12ccc7918fe486a000c001120602b62479204814b1484270400180ea096412d800104d221b419a821304b2096c000890d118a096c12c800104d601f403c88d7115e333c3a987610eae1b2c1b880a5015a01dc2fc8bf71b9636344238ce505d109a603e807904b2096c00088d7115e333c3ab870904d109ae12c825b0002235c26688c484d3142442340fd8e0a1422000c07500f201dc18980fd106e229c00087fb10be142438386c919ca233444c89cb0fa1000690288a7116e0c4c33185eb00ee01ec46d84f509a634b444c87070f4a1424975885f06860cd46b4839114f61f4408980011e5103f690284910626198c2f5807900ee09943ab86cb0e1209a4284826b01fa229467288971ad21f3207ec0750626198c902849104ca1d5c384850904d61fec19a87530ec201e407e88b3059e37c207ec4cd08e201d41898663240a124413287570e12142413587fb066a1b2c3aa874d00f201f403b8bbf19ca0ec413e88f724121efc44a8df301f909f62f58be90faa35a444e426984ca1d543a68835105a20c4266936904d220e2135c2650eaa1d3442b885b10a213349b4886304d3272447b426580f201f4667917b1149096e12c88e5119622ec238807900fa128400887570e1214246a28ad684b3240c6a28259101230ac42942598cc617ac4548029002201e403b85090e0e1b2467287c318561ed2129d20b10b5015e3048056849f0d5c45141e583ca004211dd331053508ae17a801084530e0c629421fa1ce44441b9903c840f21141074203974e2d340138a6a83c711fc26981e282eb02f4999400584e200140ba41ed930a044c5b4405d80ba25e2004c605066e36641b28d9719d20744004865483cb4bf456b41e3899a25da0f0c0c31065075e1628a3a839b))))) (q (q (q (ReplayFast.packedGroup 6 0x254074410f811a1e249068019044e28749748a2480ef002c30480770926300c186835b08220c0409b87f5024e0e3a03bc10f0aea01dc1ad86110f124834186860501660c0c03c82db044e27d204ac63b0cbe181441980c3042501de087865f0bda00a4304809506aa0cbc96b86050cae13cc253807704021aa204ac609012a165209ac60900121652087c049031d040e2df801081ef182400480d681e3078c23f857712d5029601092210f2a3b7203ec5fb082901ae0e08010807706d4151803b0da609a2004c00900d6131400380110c0e0aac31485ed0a7a0b8c2f4807d146e029419c81f908ba34340cd40a58022001c02480a50e2624ba052c007149901f60638d9280d7001c0088607055635d431485ed0a7a0b8c2f4808d0f261c743c4920d009200641138a2f05ea042c59c87132442331c23b8025124500260038a450c0e0aac0038d750516004431485ed0a7a0b8c2f4846b011a1e4c38e878925fe00241b2807d014a083c66f8553076211e41608a3101ee41a2004c6290bda14f42f4846b0c12199c6b4920d0c1200241d88c85044e2e8c17a4009a5fe11e45238b6107c22942003c6070a7a0a1415583310bda0b8c00487fd066e18a42f4846b0516004404687930e3a1e2497f8049026a009c0038cb7021e040c0b3812306860d8c1b080f114521e3403591d307624c7c8d9416793121c4c5b64103804e0b8c31485ed0bd211ac04687930e3a1e2497f80490aa6066c1d88107266a0d0c03580f108f22db2078d37509b62d743898941189e2452035c47902ce2572004c22f0449001e30484930c52009c01c82e3066e02340248007001201ac078810302ce25744b185771bf9059e3898b548207059c4b240f192d634045ab406b89ea18a401380390bda0b8c2f4846b062a02343c3874b0f121d4c02485f500d62e4c081848922823d7424e80f1037205341869335258a19bc1a186af03fa499c3864103899a040a035c4f5004e012403584d30207059c0f1406b8bea18a42f682e30bd202343c391810c8e4de41a18599265e041c184806a801313d43048493162e15fc0bd8f5d02062522003c027066e18a42f682e30bd20d946cc8009000e041c5148633061224dc216413585160b0c58486070a7a0a1415583310bda0b8c00c822f0ffa18a41458c5f066e04d41b281231d4623bc5f941358022006498f86070a7a0a1415585ed05c618a41458c5f066e012430481f3058e10847518db3026a04c42b98437191a1a02163c60705c618a462f832724ae124c5f941f383e62ce2161c6070a7a0aac17185ed0c520a141458c5f066e35646cb870b1af60d0c1618c9f161246242b992df1c26277c1628aea85870cdc6bd8d970c0e0a9e2d78572842f483497e810b09924bcc19e8cb71db207fc21182a7042d0aae008829f012a009c155808d0f124834974853d044e154c1d892ff149a477452a42c19402264a155c095053e009c515429f802202343c4920d0032089c14ed2e915750256008808d0f12483402480950032089c9748ab70e2624e204ac011053a22ac14f82ab158a025452682b3898a00341084095812a02345768789241a1e4c38e92f30f2e2db2155c29f011a0a743c9871d16c20aac4d78abf0bde17d41f087ad1552227c56342ab811a0a7414f8b610f261c7415582b18bde27aa155c29d149a0a74455829f16c20aac5b681b316a90aae4f28aec853f257c14ec53d0526089c2a983c307620a2c61f8011011a1e2497f80490e260a7204ac00b0ad22a14277880d19de0d043c68094853b14f42f6847923ba11ac5de87cf0c4e1f9a149c011011a1e2490692e90f460bd2145c5890a7a153c1d8801100f202343c4920d044e0bbc2e38c0305850a1611887c1003109ae0ff833d135a069c3818d0c807317b4639401784d600e2000c001002d0a060008b0a84fb0004552427b8002496213cc0010ab109ae000866c84d3000435140e5889e19440724265a24a281c89842598b2207142c942538b1a0ef42a785d70c45088e0e781d1190d081e05587d883df2ecc0b181ef11d5059616289a681332d64680896e810b2e4c52d8165013202141038223066e00640c2860506ca365c1718009050e18cc49e81ad861604c409a81ac8447081c0138184840f004410380270115081e0088019044e081c3078789241a4ba455c42078bea2cf2045c9731a022d72042c08b00220a0410380850302089c1408222847b182c3c4920d25d208f2111c0490c161e2490692e915a1060632e85ed0c4a01e400c85e50bae14fc0de8dd714e90216558818105ba160494d8df90f12042c90692f305de089c00c80851291081e2f6833711de06163028365024502665c98a5b02ca06140088b290132081c59f8acd15ee2d645b884d7044625ba103c8cf0cba0cdc59f810f098a174c2e5836703e10266594818500222bdc59f8b7104a60cdc467917f0f221d7412c83651b2e0b8c2f9820704de026212ccb8312de077c2854253959a2d64680896f167e088e02480f8830b061419d88cf042506162978011030a088c49d802715710616008852f163e094c11392e90dfe1e4c12c89d71396061212cc5810c21094e32f85ed067620f403c85e30bae088414982cb06b620ca11ec93b0447340456041fb810a1a0c40241659726022c5c8409986d2059404c4185922a) (ReplayFast.packedGroup 6 0x862036c02d0b7233b2016c06d005a17b42f5859717de024469f8091005a011c2f685eb07d6036e2cb8d5a812300b402386370bda18e431885eb1cb202bc1e28427012201b468c8d5f0926144c2928501027e358c6458e15028d02be0578158819f010401f8c9c817b056c057c0af02e62f6a057c3e707d62f5a048cc1318120fac5d8406d805a17b42f58240805b01b400d8083005a01fc93f924c80db01b405e8d1080db02bc31c80910c6202f41c9806d0bda173c2e585eb01da0fec3b98737029102f61868091817a000404840bd817a17ac03685ed0b22327c2e785cb054d02f615b85cb0b9e01b42f685eb0ee502be0578c19056a172c2e98c4a815f0dfc1c485cb0ba63a7468a406d8bda17ac0368ba6814f15c445a406d87ca18dc31c8631009234640368141027e04e46458bef0452051a048c5eb0bda2e9a036c0491abd01a62f588b480cb1904533404780ca2ecc594806d00d228fc0328311008e01b40348b0d0122273c032806d16462c7453c888d03de061c5728ab3178e1ecc583894b021607ea048c0650622011c0368069163a2c3453c8b23111a024456581ef030e15345728ab3077e37bc5e387b306d62c1c4a5810b09490246034804700ca0c444e7406980ca18042c387e8808f01940238b290cb605840238b2900ca196c034826d13a201b45918a79161a026c09e894b15ca2acc08981df058a2ee2034c065008e2ca432d806d0622272451f404780ca0c440328b29014e2fa43e585870a7a272402c86330fc601a43bd91db1a4a34dc5e880470121029e596806d9612019459480af0022029c4a68a410676198c03685eb001a0acc05e8b25163e2c3c26781130f422f7a057c0a700da0194008894d15ce01ec55a82e313a21ec41a180da814f29040c48b0880db01b459840a18c5215f4107406d80da0284516806d014201942ab813d154e29c45948aed162e0f6c089893f004e2b8a050c06513a215ec16280a10e2e1ddc62783430a3a16642dd40a194822c240328557027a00440328bdd241a253455a8ef7161d01b603285fd0aae01b419e830f06b6026c0b3406d80ca155c036809b8cb617f40b1835b03c101b604d863b0c7e01b204dca1100ca05dc0328005162e288c26b892080f7383c67587a680db0194187860116620d6c0b34065965e29040088b29161202343c492ff004e253440f8b0e80af133c2814005949a22ac0b1400180ca0004002800b9a020042000c08d0f261c74000807715da00141588b60800b002c008895f001601242df800b0c0a17b404687870f12015c036836505c635bc49e85f300f61c2c1388123061605b409880cf01c60dec01083c3000a026a03dc33719b501b69068bfd00da089c0cd85370f46260c03e896880db4ba43d14065801625fc0088d0100ee02343c9871d00022d8457685ef13cd015e00481b88017015c00580270032089c0468789241a01946cd806680cb015c00580270032089c0468789241a019c1b280570016009c00c833f0c0a091c1718369000e24f414382770c6606b202bcb4700ee002c02b8d9b011a1e245b180a11715015e0248b4700222b6407c8afe8017298c000820f011a1e24008810f241a28ac9748227001229a4526878714aa03dc29b807c800318140328001067e496c02b84e500da174c27784c70cba002c0f8848d04ee0dac0cf8d1503ce3772036c06500021894263865d2325015e0328001067e012431284c70cba28843048b2900ae165c47784c70c4a19745108b291abe1e2c1e2815a80af131c1f286250cba288402b8d19232a0f1413240578c4a131c32e8a210b2d0006032865d001602343c48753000233a419c8d990996053431280571486041452c40578fe61272000c01100ae02343c3874b0f124bfc90680650cba002c087806d1456293440e92fd022211bc0fc8645001229545208a6902f617d403e92090a720002036c00b14b5015e03b805680cb029c03d865d00ee0194312806d19660d0467484cb001202343c3874b009202bc06e8a1114364da4509407b8cba181403b80650c4a01b4659834106ca063c005818100f606f206ec713125a249c9b48920815f019452640a7814e01b60328a4480cf0a740084065824e19740058605180e13bc02486090372001c17c81c10b2a3b44033865d057218242ca800b08a630dc036851b048a418c8b4900f21c2394c8b880650362037421c8215219901b6329806d0b59019e26284ef0cba335403382e70256067c0c284ed015e22f429841c1801609240c041b9814e2d1a0c2c65d001616b4069840b0ca5057e262879908ae3352093c00b03090256902830f06b604dc180407780ee0254093833b0cbe18141ad8411000e057c4194077812a049c03b80e90a224a020cdc6090032035e06b855080ef025403b865f001229ba0bdca5b26362932093c095148a066c09380f781ee1542093c0950a7a1fd41ad8411024e05ea0cdc2270782025452289cb0525063e32b844f0ca902ee14683b8812b025405d817b80ee2d2a04ac0bb0129049e093879c81770d6c53180bb0182279205dc6030cbe1954531833b254e0c7c301865f0caa169420b8077017613da0b3c65f07224934273415f856e057a054cbcb1859025620887f5024e2c4203bc0770152298c03bc077066a0d54197821280ef01dc1ad8009021e)) (q (ReplayFast.packedGroup 6 0x296c002802716810016002803f1766010452e403f8082001401f8661172100fe0208005007e00f40328b42807f01040328ad300822a5c4ba803f25fa1bf45ba874724162d7a032cbb3000901064b9800b16b900160328005008229cc4a08aab15da044c1ed8af080830104034893502ca0e1a034c065008201b449d806f12c601a41da406f80ca01040368b9300de00044ba406f80ca0104036808517262454162896f029e1f4c00289710622258c1eb90e7039644aa036c1df070e142c1628761241a26cc77b89e280832e0c008806515ae25b40368b8505ba2dbc5b0815d07620102036c557000a2bd4008896d00ca2b5c0378b93029e01b45c4406f85ba01ec2a28b85011a2e243e58be9044e0ec41798b6080cb01944b94069858a2452032c069170e01940378b9314b601cc1a18b910c02048a039c1df06ee1c548c08d8880df18141b2806f0246295a037c06500d225cc0ef8b910c0a0d940028c870996141c3b4871d06f2048c0aa4069800a2be2032c005170e2be404687910eba142c0ef8972800b01940028a14807b00540924005800a0c341fc4005807a01a41598a7f000a2e4401e82b306f6089c03b8b930be2012411e406980d22a4a01ec03d170d01b65c28009170501a60028099172100f601e8065800a022c5c8403d800a2e4403b803d172500160088bb31a8a0014032896d15ae135c5b74065976642642ba830f00d201945c940698fea4a04208835b2372132c2cc838f057e1922032cbb31a8a00140328761241a01a45be806d12e21ad44b7406da5fe48340898ef724162b22034c63f01e2134c77b8ac880cb2ecc31f88d30a0500160028b60808b18142d140418226482c4458741044e2e8403e403f82262d7a01ec3e1151900161898b5916a22f4c5ad8005171a2e4a016c2ad072e2f0200ac015005a17b42f580410aae00fc032803d179a336465a8e93274a49a4342807307ca08fc2cb8d04807b17ac032803f0082155c00a802d0bda18e401e82351112082c0228e93199238f4934868500e60f9411f80da80cb0054032802d002a33ea01fc015005a33ec01f801500cb01141288cc8808b00545f1403f807e4c7c00a821b192e016431b84350bda276201fc015005a33ec01ec01517c6005466480410bd60114032803f0aae17b471f92690d0a086411f803c80cb00546534045808a01945e18251191d019612b80c8808b00b45e68c95049a32d2020c0150bda17ac2c888b51ab500f600a85ed0bd60f9406d4015808201141f2806507f62fbc01e83f500da00b46828caf00d21a14393825701be352400a806f0ede359c28a8cd280df0fec6a483f51a720e741f28d63087e0f742418c5302723462032c045007a17b42f58d5f195601942c8406984ae0e32022c047007a17b42f580450b2e32bc057802d1a0a095c2f683c5084e14a460940458bda17ac2cb8bee802b011400a8bef07f6396200ac045002a173c2e5806907f615c2034c069008a396468c802d1a0a34a4151814119160dcc4414069808a00f42f685eb15f632ba022c03d1956011400a806587ca155c0168d5f17ce33fc6a183f7007e095c06f8d3300de0e74342872724d233341069314808b17b42f585971abd005602280911a52357c2928c8b17de00f4657803f1a92005405340458c62172c0228657007a019422f891707ca16c4048806880cb00f401685ed0c7217ac032829b084e02c4023858f02b502c631885cb008a195c08b803d0bda17ac1f2859100d300b45f78d05195e34a46b18d6701be095c01f82a30386110c13c40658c62172c02286570bda17ac08b85910c62172c32b85ed1a52359c0328d62808b00f431b85ed0b9618e431885eb088e011405b80c1018620cc27d815f24b60dec4824045899600f4016806900da024469c8bef1a0a32bc69480df04ae0a8c0588aad0a360f9403786850d0e1a24393871f2562011460986ef1aa6352467183cf10c216a40df81bb0bf63632058c09117de00f46578d2900d201b464580a7805a341412b80df015e01bc34686f50db502462f685eb0b2101b60678bd7009a2f0a034c5ed0bd601a41fb858e80d300f40168bef1a0a32bc6948d4901be095c01f8015155a1af428d83e5122e01bc213868718ee304a00acbef007e00b46828257054618dc2f686390c62322c0da80690872354c6ed83a50836304c9768015028d01a65f7802d1a0a037c13e403d81ee00f2020c5750bda173c2e585eb014d00f601e85750b9e172c2b8803d0bda01a201ec0bd07ca01b431b86390c6203e401e8401027e051c020813918a501061c18141191500f605e85ed0bd60fec2c8803d024217b4939806d008204840a280eb0b9e172c2e98573089202c2020c5ed07a208d4939802d0c6e173c2e585d30c7218c465882d9027615cc11d821b2596112407384651aaa1ba4185403d8bd617b403685910aae08d41e89273005a18dc2e785cb0c7218c401e8cb105b204c409d8573186a08ec10d92cb187630bc224819901ce11946aa83730dd2310201ec5eb0bda16442ab80bd07ca00f46118041005a307c0488c1c807b17ac2f685910aae02f41fd83e5007a00b4666809119fd03e605e8bef07f62f9a05ec0471cb202f207bc059005a17b431c82350636325c1e58427047501b62f685eb00da34642cb83fb1a29024612882a1090a) (q (ReplayFast.packedGroup 6 0x29345368cc708de17c403c853700ae1e0400882dd15ad0036000800b000e06e4027800500be016c05d800d14da042c0338227003201e417589530fc9019e04687890f221d74906805700d5017e003800b0372083c6ac8353004e1e6c13f801880b7011c0008005001602343c4920d0372016c113806b262229b40138a8880b718240468789037200646428027076201a2027c0070002002c0dc8009009e29b4046878723022984534827314a9013e6fb80ba804b009c00c822700cd00365268bfd0021001e000800b000e2c1457e83e115e5001e3048011004a00040058667011a1e4c38e81b90046313c1a1804f00b6003402f897b173e151456b8337000e0b8c9978cf717320534002824316ed017e005808d0f261c740119069000206e4012804f0f0e46040ef8989000e363a02dc9570bde2d12027c6090cce01241368027000a2d3c5a284cf1ae1009600581b9004a29140088a3b009e300c534805b1456083c6c9405b811a1e1c8c08e0e809f2934304801100162ff40888115147602343c8875d14c203cc4118a45004a1e2497f81b90092008c023804f044e32141d88b6502f611e4313846b0c9a165408185c90e9d013e0248a6109aa17c497f920d05de171c16f847901ea0ecc1a4834b04f6018c1914025800229b2005c001004a29b40278025037200040138b6d00162622027c001169e009602d8a450372182402f802518060ef422b83ff091a03f2012c05f098a06e4027800500b60094024860d0f124bfc3048047244200242ca8a4d26360ec4650809f0ce9017e02d81b9009e0124306878925fe18240438c85076205ea027c05b004a06e428080010092182424a84bf00be0dec02780a5190a0f0c00481170b2a138c2a8821d0bc6175c76f80e302563c2405e8109027e45e205ec04900221c4c5e740a580be021e01281b9172a0dea02fc05b0372017c09a8b951489017e24a805b004a06e428080010092002408b8bd9021200445e78713009e291202dc025009218343c4920d0372017c159805a80bf06e4011800100921834003878f0cfe017c5768bcf058a16ea02fc1b9004a001c024801100be1c4c4a2405f80220094024860d0f1e19fc0008023058a34044c187af0b75016e00c8227167208ac0b88010804b06e40118087014a000c00c833f044e131c0bc80490c1a1e4c38e878f0dc61e243a992ff241a1404033822b02162ba4162805b20d20d240128b3904c60d2c0ec805f000a137413040a5948a021e04381790372009c02784c7009218343c480230c12029405e8a2b0022384410b8cf0814b0014024860d0f261c743c391810f121d4c97f80a503ae293451d837926e20764515833904c102960528641009218343c7867f03ae16ea052c0490be2075c33e8a3a810f05e40dc8027009e001400081bd1806100c04384db14a9021e024860d0f121d4c043849b179d013e0dc8b950372182405284bf009218343c3874b0002008c0048595022e154410e85e31dbe1d3c2e4812b1e120c3416880110232013c06e8bce814b06e42808495009218343c3874b0002008c30482270012165408b80a517b204245e78011018e046406ec64101b90466024860d0f0e460407a8942818f14040118205061a031a07ac04901ea1832084c15722f245248b68f63087e04e42968fd2814b089c052810880bf017c1404109809200447088a2a818f18343c786e3190238a489891492086110409d86770501008e0118001141d008e4f589dd0016280c01180271239029626181690149008e01183e11329008e011891d001627aa011ca0313fe008c001899e8047008c01389dc8177009c14f402380462642052c33907aa3002011c9ff011a1e243a980010232008c19c82e3018e029460183bd037a115c2868109198e02ec48741098aa60b342a0817c8177100c00282e30c52488408d8c0104664c642a4814d1b620cac667811705f6033c8e189e1179e29da052c00913fe18242ca80a5008e000408c80c71b420b8c19c80230c52131c0fc810904ea1d3c23b93190fca01bc19580bb05f62a2a08cc98d1346099c02d40bb85c6365c6ac8d7b19861e3433340298052001204ec4b50009024631582d50232189c002833d03ee051404e80bb01221dac12a86a481770cf408c81f7028a0274001928325ca189c3128091028627dc18980bb07010516316862915de1c0c0d441198c5a0cf40fb81190c560b5208cc28d023206a20a0d297049d024631389970295000e0ff8665098e0cf40c6814100062d2418684a906b202ec0484141898e08441868152827b044c2b5407b898a01ea09dc2a5055e097a054d123223a12647fa4015802a02a2098c01504d5049600a8ca882470054618410f802a2d4a014c0150051041600a88f081f7005411040f9802a0eaa07bc015175903c600a89ac81bf005429a40db802a473a067c01505fd032600a84808187005479040c1802a35a205ec01509b102c600a864e815f005445840a7802a465204cc0150dbd024600a8eb28117005407d4085802a331203ec015195901ee00a91cc80ef00546074073802a18f2037c0150bd101b62b78c5880d34bfc0bd403d89820012001c015098e07fc332833b007a000c8ca809d10d623c4550870304722bba032cbf5008d010600a830f0cc60d640fb8c60807f161489540059716) (ReplayFast.packedGroup 6 0x50c03283c707520e9c06740db81a2010401480a301b61dec36e40db8052034402080030127117c0324029802e198c19e8393073248d40498017067a198c1cc8c6f008203445fd8393056a0b4c00b80d10082476c3bd86c10cc60cf41c98d4506b6238c97a80f10052235404380488127005c19e8663073201040688bfb00c9010600b8663067a0e4c1cc82b500820b4c6378093021d00a600b866300510106020801681b302b400b40d7899a17ec05283d881a3071400b40cda132005a054c72f002d01b603680a8817b46ac03240bb807a01c2009c0130d2e282a036ccd1018e01b205ace252242031c89640b3814a44aa03ac0cd240d014e23d928f03c900d601e80da804b31ac0c78a1e803f0f143cc85ff10fa00d403a8621003e0cfc6ef802500a615cc2f28f09117a31ec050ce4712fd01d643e80350c6a007e00f8024806b17fc30f856d0c6a007c0d2402587920e9c1e286011bfe150c0428b73004a21f43d48c11194601d464c8311014218640398035051e02ae4738a0281432f14310853309be2a6a03ac6b11a5d01b68978ff7093244a201acbb3074a10c449b80430b0e150c01780350622328c05588e70b86266a021c3111766426456580431c5244c406380b500da1b8408b80ff10361df2036c311008638a489880b5018e44945d9845f084e426403a80a1210a01b487682570e5502860d78d6080eb18043f440438622010c05a83112255010e5d983112132010c70f807501a211248998c590b6e439a03ac45f0166446c2138ecb10b2439c12e852880872ecc6dc845f06222b2c49b8c630c6601d405d80bd1c3a389c213841b1af2388405080d916f6035c24185a91b4e1ab409981370d36362c0218dc881b3157c00740d796f6136c47c40a188be106c71089372132054c30085710bc6179429e8543013a048c2d5887d1982021c4498b15014102d689e80bd1c4500c60188f368147351400b407ba21e031c88840799d9a3fec0bf8f3a801b4884006404981ae44d2018cd8b018e3ce2000c0a3015a01e4000807b00620042000c049015a000203cc049015a028c03c807b0001028e2ea83cd002d01260858665098e3b640ff833d252e000c0d380d90a62039c02480f125ce19ec90e80b5003a028c3c682b5026234ba06cc10b002e036428983f081b307fc263833d034e074433282bb01b20e5433880f081b33b640ed80e70cca131c0ff82bb0281035e89d84991ff5032e2238c6a808f0f4c02340c787d2011a05ec3eb008d02ee1f3804681670fb402340a587ae011a04dc49508ed023624a924e810f125490d4005896e001203ec4b9000901c625d800480d712f4002406989660012033c4ad0009017e207800480bb12c4002405b88e6001200fc01f19b9015e35a809a809f0e9c2d5404d849638fa024c1cf15c100ee1868a9e8067044c66540318226021a015c05d0021009631d842b18220a62011d03d0c3a415200cc12f008d005e024803b000a0064035802b004600c40278033004a199c260801700fa0d1c02b4031804a013c01d8005097e019c02d805705c600cc00b8343266a1c2c0b5826f0f1a2c6c3f583c31159005e0388069003201ac015802300be00c48f687450eca0044052810d08fa0bc417a8d3d076217142e08227009a15549c78575016602342b385650f620404150839d002d016e008802b00460064035807100d2029467587492416016a01dc0490176015c034804f00660044237803b017a47f4018c01900d61c6401840bd80760cdc1718343065a053402d802b0046136c5f888028063313c01840bb817601c40158023003201ac1a3804f0506004205dc0690056008c00c806b068e054409e80108003000449840b380022ea2052c001149d023600086aa810f000459d407980022562038c001130d01ae0008b0280d300045b540678002241202fc00111fd016e0008b7e80af000456f402380022eba00cc001009200640118b9c8033000401280188047000402782b3174d00664c3802315be00ac00c8bae809f00045a640238002340c0a6835305c6008c0028049067600ac5d7830d01962dfc47987750bf2181c18281211b19008e0008ba70002008c5a6403b8002009c52740238092008c0158d0302d60d4c19d8105061a036405987c080470004024833b00562b7c0128987020a008a018c001141900ae000802500622c0c0158adf01be00040198031160603a40158adf0c0a0cd401d865f05c6096c038402b800200aa019c001174d00c6000801100620d941718049265e0534012898700762e740ef8b6b03061b2438d803280930004535403b800200c4012812714d500ce2f78a0c8063000456f802b802200945b58a4f07b62dfa012c0010405008e0008baf173a00660d98b7e801b0eec166400b8c520b8c037400981c200ea003c56112cd00060dc8009000200340038d5906a606e4011830d01660c040058721071e04dc752400b8c12035c1bd4001803200040058b6116da0f845aa40198372001c0468789001a00440248713241a255c5fe87a325d2089c6c9833b188e2e6c004819b0fca0c340958f08801b001c1868007001606e4000800d004a017c00c40258066007401580310986382c36c80ef0896009c27e8c6f03d50066006808d0f1248340dc802500b60014000800b011a1e443ae87890372)))) (q (q (ReplayFast.packedGroup 6 0x154018823102a6014400e800700fa022403a81b5001a29b402680b516f604246dd400d8512003476a40b589a64cfc534407d8002028c0148da101ae108404d803d00e62a64071807c816700040518593002d02b60148385019101e63c2830680d70004051806480930124035401191ce27744ff89eb13e601e4008886b02522472048d0e7018e4392006c00d173d01ee2c980cc8067077c019407580f6386a004c0c721ca448c21f800880a7369c7138e091c3e0dcc241802a801b166c5cc4001801a0002020c45f0031000606e8075012203f4056804100a618d405990eb003224dc22f8c63016a45042138ea5141e0004608829a816701d40568053022901d605991412272037446a80751d72318c41781d5060102ce06e84cb0172044c0888115003202cc07882b502163a3c5d2411581ea0062088c0b916f6037475281108227037408b4111941e134c4fe40b981ba045c05c40018212134c00040eda21e43941b9903a80870c1c18082e301d900fe5d5803f0b5500060008998802f010c00b401f803e005a087c0011049043611180168217094c00b4109800228ca083c00124f1041600082088207000464f410197ba005a07fcc1b002d03f6683801681eb000437040f39392005a078c001188503be000881881db000471a40e980020e2a071c0010641037e721801681bb2f1400b40db9bc6005a06ccd0b002d035e6bb801681a3321c00b40cd9596005a059c00118b102b65578016814b00041a040a38922005a04bc48f002d025632d8016812317fc00b408d800226fa044c00106dd01e600089c280c3161c00b40538b16005a026c00105a1010631080168077186400b4005800a244201cc311002d00d60458dea8057000457940298c02005a00cc0170032124489c4019803200a400b80430b0e30440324029802e010c2c9854d00c9006604880188047000457982c5167a2ddc013838712d100664f9801700321f2c89c848f004602cc4fe40238002008c05989ab138227a4094891b004e276a011c00105a243a451980b313390066841801921d2388c78982570d0a49a40118557009a003a011c593069a44f200cc0191d9a024400080172272123c33981cd00ea0ad415b8e4b141d006671180910a5100365938016800f005c00c85750c3a008c5e480c720750016000801715da2ecc5b089eb058a0e1a001cbb3002d000600b830f002e001c0568005000200345b0846d1a8a014a000c005000e000401a800313d22e344f64003802e001c0148d45000200d4001801100562e3448d8ef7136d00ae48f8ef7137500a637e875d000e00d428184d3141d001600b8007038a000c008891313c2044c6a2800513624bf437e8747005211ea003c017038a351400290990c0200ac0038003240a018468981331e1200e2014c0110b8e2a441d880288057005c0568001006a000c008808d067601045bd81ed005617e42699361068600ea020c01700f202b4001897b002e001c0e2808d00f23514002833b000200d400186631a2633d401d8343008202244b080d7007a256a020c041171a114401e895080f3005c0e292052132185c0858007000635140028d13012a152404c890b02de01e46be92ad21d1025600280918392003a046c017002235140488113011902460018925002e00d40568b61148e29440d98a26811b005c0568001006a000c496892712522e344994007800209640664001802e167c05180050002005c9608bd30b3e000c0308bab0b560192000c0170022028c5e98035000600044c08007011a044c5b081b31585023600b800317a625fa003c0070021022601a80031d420042006c0010006237c0084005800a267c006800582a6005c90280050a4a03ac0018aad08ce117c49b84451932109401e808d00d9003600b9205000a14940758003155a119c22f88fd088a239c663809f045a206c0c8843300da00f2002c017015a005c22f8005084a49b421389370006180484c81ab193200342a38b6500de0224083816e801b000c43e816f00190226001800d0a8e00e403ece47125d0036001887d1bbe391c4954005802e001447e833b012206ac45c4005802e00145e980350cc6065c1c7834314ce297c2918a52800b005c3008017012201f449b845f006a000c331861f0b2610cc54c844501da065c0068089012a154c2f18f0918f6318c0024095802e000c331819717b2331c018816f118e24ba048c93708be000c20e803d18d202340c5806c80fb24dc22f800308521bbc07391ab18ea015e036807c808b420483f80c71bc100fe2a38038806b00d45318095002d00d600b8057006a01145154035806a295402b8016806b005c04b8bd3006a015c00884d7149500d600b92050122025c0e3835d1766029401a803f007a3bd44cf912b126e081c5f2403f802e2b2c5d9803e806b005c0e380a50122025c1ae8035002e2b2c5d9803f2409025e04b800312fd025e00b8003012e1f240b18924812f005c5e980031306005c5658091012e071c5d98003240a035c052912b0b0a00d44974097800625a2048c0170122025619d8663012a0d6c1c94091802e2ecc530400383ee000a020c5f70bf22dea001c04101a2036422f80170082000c0688029078a153484c402981a20192001c01701a20104014800308be0cf433180910726036c04b80730342) (ReplayFast.packedGroup 5 0x1940028003012a00a40ba8832800f000400280db0006025431f80290aae03cc243800f176e0efc49e830101f6018c069813701aa0194003807501520aa40da8017005600b41a7800d2676387c0238268802f000403a8007043e0dcc07680c71c11002e22480d8800b001404b8000801300a404c40058002002c00480a3002e018400e8a0f000a26a44f78919011a00cc4fd401d801200740778020803b002c00080a3002e018400e8dc9000e304400c901701ea095c817401d80160004051801700c200ec004815300520074007852b00c6006407a845f126e318c4738e091c4e08d460882d901c20a840db8e1d1b16387c025843f10e635e42148076803b002c00080a3002e018400080a300320036007825101ea239c60880908013002c01480010146005c01d8061003a0034004804300d616ac0278543010a043c2b9404388be05d449b80c101110026000801d001a04cc00580a3002e01840bc8153005207740578c810086001c0328075008a24dc07a8c6300a600241f790e68087000405180170016018401d8153006100760008137003a037a018c3c5014e298a013c065155a117c3f784c9013a021c02b401d80160004051801700c2009c1e2801c804f07a400080a3002e00ec0608089004705d400c400d8002028c01180930046050c006800105fa4944095812d0016028c00b80610076054c6ab80c1046a022454e82bd1b0203da011c0010016028c00b8061004d00360a1812b025a002c00080a3002e018401d8023034600c4771855d078a108c0ce80710182109c00640318002028c035845f0dde023c26480568047000405180170076054c0118195032601ca011c00b0002028c00b80610046009e1e28d5714c5008e00e800102864944095812d0146005c030803b0992355c0608235010e2a74219805f1185007600080a30125003650f800c802700a418383250601002e00080a30016006422f81750b62007400991331c5600040518023018e109c89340238a523b5200ec001014603d4473400d809231ec04384c90139002e00080a3002e02cc2a4854d0076054c014806508be24dc0ba842f18c60264010800b026600341718da101ae0074673809f00f900760a9802901f2016c449806c801b02cc00080a3002e15340a9854900ca24dc0ba800b026600c40108007005202642d8845f085e00740448ea300ea0b943c281b504662ed402f802708061bbc449800d1c8e36bc0118912801700a41c2830100160222010c0290042000200ec001014600a402c806b02ea0074010c13700850076059800101460164010806b02ea003c2d8893718c6005c2c285490076)) (q (ReplayFast.packedGroup 4 0x3a472387b6801700bc00d83c7000f000c00380b7018a119c00c4007800a001c1b6800300ca003400580bf001e032c07f400f801e019400580e701d602fc0068005000602a422f800706ca00f407f80150866001404a862500520004092805f00ba02940d1811d026601e200ac03d000a0dac1b28625005210cc14a80670185003e032800b01ce003a005c065000e00140018891017a002a007c007001a005c00280cd00f61524001806508be00a41b5852b06ca0054930800e802b00a4002852b0c4a00049108015026602b200bc029000a0dac295806506ca0db40018001026e04140fa8385004d00560028365012a18940a180cf013600f40398433014a01a40d1400f800a03342a480030152117c31280290f82339c0808bf9023e005408288d8801b001400180650152117c003836b06ca000404a80f3001a04cc09b800f046a49840808c7b002e0a440504017812a189414b842900e5003e002800300ca02a404a80f301550036002809501e6000c032845f001a003c5318013800a3c24001845f0c4a00a408081050026050c01a8294801f001404a80f30c4a08d462d8073002610a45fc400d800a3c2404a80f30006019422f8625005211145f681430116003411a810105b1003603280030dde001404a80f300260a545314007800e) (q (ReplayFast.packedGroup 3 0x1bc01b8137046e36fc0088c0c8027004c22480188027001404a800d01e6000c01185ac801b002c0028003001a003e0548018801b02ac00280950052003c0e9800d000e21f46ff83c50016000c31280b10ebe179c17e80bb004a0342007c301002a001c0028385001e0e94608800d0016000c0248a630152004a007c00f001a001c00185ab0eb201245f68142802b001c007800500060d941b6807b078a0394635803d003e298a007c00702063044055400d800e0014086887d001a24f40b7400d800a189404a8031000d002e003801b005e0f24005807f010602040038005019a000c31280291dea041c2648bf9007e) (ReplayFast.packedGroup 1 0xe400080a3000a002c001800f000a004c06c893d0006000400380cd0016003404a86250a8e00242a6802900822d941e183bb060e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32754 : (runProg 6 (evenMask 217) (s32754,get4 s32754 0) p32754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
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
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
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
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h44 h46 h54 h56 h64 h68 h76 h83 h84 h90 h91 h99 h106 h107 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s32754 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4182 u84 84),Z7369,(R u1 Z4 1)⟩,⟨(R u76 Z801 76),(R (R Z5178 u50 50) u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1868 u68 68) u99 99),Z6056,(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6818 u68 68),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4462,(R (R Z7524 u28 28) u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1104,(R (R (R Z5367 u38 38) u50 50) u90 90),Z1104,Z1104⟩,⟨Z2204,(R Z6322 u99 99),Z2204,Z2204⟩,⟨Z3337,(R Z6904 u83 83),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4714 u53 53) u117 117),(R Z7718 u40 40),(R u65 Z427 65)⟩,⟨(R u91 (R Z1388 u83 83) 91),(R (R Z5643 u53 53) u117 117),(R u91 (R Z1388 u83 83) 91),(R u91 (R Z1388 u83 83) 91)⟩,⟨Z2454,(R Z6520 u44 44),Z2454,Z2454⟩,⟨Z3589,(R Z7063 u40 40),Z3589,Z3589⟩⟩,⟨⟨Z663,(R Z5046 u50 50),Z663,Z663⟩,⟨Z1642,(R Z5816 u107 107),Z1642,Z1642⟩,⟨(R u56 Z2684 56),(R Z6728 u68 68),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3835,Z7199,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4239 u22 22) u53 53) u117 117),(R Z7415 u83 83),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z5222 u22 22),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1955,Z6128,Z1955,Z1955⟩,⟨Z3120,(R (R Z6842 u28 28) u68 68),Z3120,Z3120⟩⟩,⟨⟨Z295,(R (R (R Z4539 u38 38) u53 53) u117 117),(R (R Z7588 u28 28) u83 83),Z295⟩,⟨(R u7 Z1135 7),(R (R (R Z5408 u53 53) u90 90) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6374 u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3385,(R Z6941 u40 40),Z3385,Z3385⟩⟩,⟨⟨Z493,(R Z4925 u22 22),(R (R Z7744 u28 28) u44 44),Z493⟩,⟨Z1476,Z5686,Z1476,Z1476⟩,⟨Z2495,Z6580,Z2495,Z2495⟩,⟨Z3632,(R (R Z7102 u40 40) u83 83),Z3632,Z3632⟩⟩,⟨⟨Z696,(R (R Z5071 u22 22) u84 84),Z696,Z696⟩,⟨(R u1 Z1669 1),Z5852,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2842,(R Z6749 u68 68),Z2842,Z2842⟩,⟨Z3883,(R Z7249 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4299 u53 53) u90 90) u117 117),(R Z7450 u28 28),(R u1 Z39 1)⟩,⟨(R Z938 u27 27),(R (R (R Z5254 u22 22) u53 53) u117 117),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1996 7),Z6198,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3231,(R (R Z6867 u68 68) u99 99),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4607 u53 53) u107 107) u117 117),(R (R (R Z7614 u44 44) u83 83) u99 99),(R u71 Z324 71)⟩,⟨Z1187,(R Z5543 u106 106),Z1187,Z1187⟩,⟨(R u126 Z2382 126),(R Z6420 u83 83),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3447,(R Z6982 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z591 76),Z4983,(R (R Z7763 u28 28) u44 44),(R u76 Z591 76)⟩,⟨(R Z1547 u90 90),(R (R (R Z5728 u38 38) u53 53) u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2542 121),(R (R Z6636 u40 40) u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3707,(R Z7145 u99 99),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z723 7),(R Z5122 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1754,(R Z5972 u68 68),Z1754,Z1754⟩,⟨(R u57 Z2941 57),(R Z6779 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4078 u38 38),(R Z7275 u99 99),(R Z4078 u38 38),(R Z4078 u38 38)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4394,(R Z7483 u44 44),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z995 u28 28),(R (R (R Z5294 u22 22) u53 53) u117 117),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2078,(R Z6256 u28 28),Z2078,Z2078⟩,⟨(R u126 Z3302 126),Z6886,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4659 u53 53) u117 117),(R Z7683 u44 44),(R u7 Z342 7)⟩,⟨(R u57 Z1245 57),(R (R Z5583 u53 53) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2423,Z6464,Z2423,Z2423⟩,⟨Z3506,(R (R Z7018 u44 44) u99 99),Z3506,Z3506⟩⟩,⟨⟨Z628,(R Z5020 u106 106),(R Z7814 u44 44),Z628⟩,⟨(R u91 Z1590 91),(R (R (R Z5770 u53 53) u106 106) u117 117),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2629,(R Z6700 u44 44),Z2629,Z2629⟩,⟨Z3759,Z7170,Z3759,Z3759⟩⟩,⟨⟨Z778,(R (R (R Z5148 u84 84) u106 106) u107 107),Z778,Z778⟩,⟨Z1790,(R Z6008 u68 68),Z1790,Z1790⟩,⟨(R u121 Z2960 121),(R (R Z6796 u28 28) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4123 u22 22) u84 84),(R (R Z7327 u40 40) u83 83),(R (R Z4123 u22 22) u84 84),(R (R Z4123 u22 22) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4199 u22 22),(R (R Z7378 u40 40) u99 99),(R u1 Z11 1)⟩,⟨Z808,(R (R (R Z5183 u53 53) u84 84) u117 117),Z808,Z808⟩,⟨(R Z1897 u53 53),(R Z6074 u99 99),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3071,(R (R Z6829 u28 28) u68 68),Z3071,Z3071⟩⟩,⟨⟨(R Z268 u22 22),(R Z4478 u107 107),(R (R Z7547 u40 40) u99 99),(R Z268 u22 22)⟩,⟨Z1110,(R (R Z5372 u38 38) u90 90),Z1110,Z1110⟩,⟨(R Z2212 u44 44),Z6340,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3353,(R Z6912 u40 40),Z3353,Z3353⟩⟩,⟨⟨Z436,(R (R Z4719 u53 53) u117 117),(R Z7728 u44 44),Z436⟩,⟨(R u91 (R Z1392 u83 83) 91),(R (R (R Z5659 u38 38) u53 53) u117 117),(R u91 (R Z1392 u83 83) 91),(R u91 (R Z1392 u83 83) 91)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),(R Z6538 u28 28),(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3596,(R Z7075 u99 99),Z3596,Z3596⟩⟩,⟨⟨Z679,(R (R Z5053 u53 53) u117 117),Z679,Z679⟩,⟨Z1649,Z5821,Z1649,Z1649⟩,⟨Z2695,(R Z6737 u68 68),Z2695,Z2695⟩,⟨Z3859,(R Z7211 u44 44),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4263 u90 90),(R Z7420 u83 83),(R u65 Z27 65)⟩,⟨Z866,(R Z5227 u22 22),Z866,Z866⟩,⟨Z1965,Z6164,Z1965,Z1965⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6846 u28 28) u68 68),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4575 u53 53) u106 106) u117 117),(R (R (R Z7592 u28 28) u40 40) u83 83),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R Z5511 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2328,(R Z6384 u40 40),Z2328,Z2328⟩,⟨Z3413,Z6948,Z3413,Z3413⟩⟩,⟨⟨(R Z519 u27 27),(R Z4930 u22 22),(R (R Z7748 u28 28) u99 99),(R Z519 u27 27)⟩,⟨Z1490,(R (R (R Z5694 u50 50) u53 53) u117 117),Z1490,Z1490⟩,⟨Z2500,Z6594,Z2500,Z2500⟩,⟨Z3644,Z7115,Z3644,Z3644⟩⟩,⟨⟨Z702,(R (R (R Z5082 u50 50) u84 84) u90 90),Z702,Z702⟩,⟨(R u65 Z1695 65),(R (R Z5864 u53 53) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z6756 u68 68),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,⟨Z3899,(R (R Z7253 u28 28) u44 44),Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4310 u90 90),(R Z7463 u40 40),(R u1 Z43 1)⟩,⟨(R Z943 u27 27),(R (R (R Z5271 u22 22) u50 50) u106 106),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u71 Z2013 71),(R Z6208 u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3243,(R (R (R Z6874 u40 40) u44 44) u68 68),Z3243,Z3243⟩⟩,⟨⟨(R u71 Z328 71),(R Z4619 u107 107),(R (R Z7625 u40 40) u83 83),(R u71 Z328 71)⟩,⟨(R Z1203 u22 22),(R Z5551 u107 107),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u126 Z2394 126),(R (R Z6430 u40 40) u83 83),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3456,Z6990,Z3456,Z3456⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4994,(R Z7768 u28 28),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1562,(R (R Z5741 u38 38) u50 50),Z1562,Z1562⟩,⟨Z2590,(R Z6646 u99 99),Z2590,Z2590⟩,⟨Z3715,(R Z7152 u99 99),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5129 u84 84) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1762 u106 106),(R (R Z5980 u68 68) u83 83),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6783 u28 28) u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4084 u106 106),(R Z7285 u40 40),(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4407 u53 53) u117 117),(R (R Z7494 u83 83) u99 99),Z160⟩,⟨(R Z1044 u22 22),(R (R (R Z5303 u22 22) u53 53) u117 117),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2082 u120 120),Z6272,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3317,Z6890,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z368 71),Z4671,(R (R Z7692 u28 28) u40 40),(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2429,Z6484,Z2429,Z2429⟩,⟨Z3521,(R Z7030 u40 40),Z3521,Z3521⟩⟩,⟨⟨Z635,(R (R (R Z5025 u53 53) u107 107) u117 117),(R (R Z7828 u44 44) u99 99),Z635⟩,⟨Z1595,(R Z5782 u106 106),Z1595,Z1595⟩,⟨Z2640,Z6712,Z2640,Z2640⟩,⟨Z3764,Z7180,Z3764,Z3764⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5152 u84 84) u106 106),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1822,(R (R Z6016 u44 44) u68 68),Z1822,Z1822⟩,⟨(R u121 Z2964 121),(R (R Z6806 u68 68) u83 83),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4142 u84 84),(R Z7333 u28 28),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4219 u22 22) u107 107),Z7396,(R u1 Z15 1)⟩,⟨(R u1 Z819 1),(R (R Z5196 u22 22) u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1919,Z6092,Z1919,Z1919⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6833 u68 68),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z287,Z4506,(R Z7561 u44 44),Z287⟩,⟨Z1119,(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),Z1119,Z1119⟩,⟨(R u76 Z2288 76),(R Z6352 u83 83),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3372,(R Z6919 u83 83),Z3372,Z3372⟩⟩,⟨⟨Z450,(R (R Z4911 u84 84) u106 106),(R (R Z7734 u28 28) u99 99),Z450⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z5671 u106 106),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2484,(R (R Z6550 u28 28) u40 40),Z2484,Z2484⟩,⟨Z3611,(R Z7082 u83 83),Z3611,Z3611⟩⟩,⟨⟨Z684,(R (R (R Z5062 u22 22) u38 38) u84 84),Z684,Z684⟩,⟨Z1654,(R (R Z5833 u53 53) u117 117),Z1654,Z1654⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6741 u68 68) u99 99),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3863,(R (R Z7222 u40 40) u83 83),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4275 u90 90) u106 106),Z7436,(R u65 Z31 65)⟩,⟨Z909,(R (R Z5237 u22 22) u106 106),Z909,Z909⟩,⟨(R Z1974 u118 118),Z6176,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 Z3200 126),(R (R Z6852 u44 44) u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4586 u106 106),(R (R Z7596 u28 28) u83 83),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),Z5524,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2336,Z6400,Z2336,Z2336⟩,⟨Z3425,(R Z6963 u83 83),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z575 76),(R Z4935 u22 22),(R (R Z7752 u28 28) u99 99),(R u76 Z575 76)⟩,⟨Z1498,(R (R Z5704 u53 53) u117 117),Z1498,Z1498⟩,⟨Z2504,(R Z6612 u40 40),Z2504,Z2504⟩,⟨Z3651,(R Z7123 u40 40),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5106 u84 84) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R Z5954 u68 68),Z1712,Z1712⟩,⟨(R Z2876 u120 120),(R (R Z6760 u44 44) u68 68),(R Z2876 u120 120),(R Z2876 u120 120)⟩,⟨(R Z3939 u107 107),(R Z7260 u40 40),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4375,(R Z7468 u99 99),(R u65 Z67 65)⟩,⟨Z976,(R (R Z5276 u22 22) u106 106),Z976,Z976⟩,⟨Z2057,Z6224,Z2057,Z2057⟩,⟨Z3257,(R (R Z6878 u44 44) u68 68),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4635 u53 53) u117 117),(R Z7633 u28 28),(R u71 Z332 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5562 u53 53) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2406,(R Z6440 u83 83),Z2406,Z2406⟩,⟨Z3471,(R Z6998 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z609,(R (R Z5003 u38 38) u107 107),(R Z7791 u44 44),Z609⟩,⟨(R Z1579 u27 27),(R (R Z5753 u106 106) u107 107),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2608 u118 118),Z6664,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3733,(R Z7158 u40 40),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5134 u53 53) u84 84) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1768,(R (R Z5990 u28 28) u68 68),Z1768,Z1768⟩,⟨(R u121 Z2952 121),(R Z6787 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4091,Z7290,Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4419,(R Z7512 u28 28),(R Z165 u12 12)⟩,⟨Z1054,(R Z5340 u90 90),Z1054,Z1054⟩,⟨(R u57 Z2095 57),Z6292,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3321,(R Z6894 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z389 1),(R Z4686 u50 50),(R Z7698 u99 99),(R u1 Z389 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5617 u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2441,Z6500,Z2441,Z2441⟩,⟨Z3546,Z7042,Z3546,Z3546⟩⟩,⟨⟨Z647,Z5031,(R Z7838 u44 44),Z647⟩,⟨Z1606,(R (R Z5790 u50 50) u107 107),Z1606,Z1606⟩,⟨(R (R Z2663 u83 83) u99 99),(R Z6716 u68 68),(R (R Z2663 u83 83) u99 99),(R (R Z2663 u83 83) u99 99)⟩,⟨Z3823,Z7188,Z3823,Z3823⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5160 u84 84) u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6028 u68 68),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u57 Z3019 57),(R (R Z6810 u68 68) u83 83),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4158 u84 84),(R Z7349 u44 44),(R Z4158 u84 84),(R Z4158 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4234 u22 22),(R Z7404 u99 99),(R u65 Z19 65)⟩,⟨(R u1 Z827 1),(R (R (R Z5202 u22 22) u50 50) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1923 u117 117),Z6108,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3114,(R Z6838 u68 68),Z3114,Z3114⟩⟩,⟨⟨Z291,(R Z4523 u38 38),(R (R Z7581 u83 83) u99 99),Z291⟩,⟨(R Z1127 u118 118),(R (R (R Z5399 u53 53) u90 90) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2310,(R Z6364 u28 28),Z2310,Z2310⟩,⟨Z3378,(R Z6933 u83 83),Z3378,Z3378⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4915 u50 50) u84 84),(R Z7739 u28 28),(R Z462 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5679 u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2488,(R Z6562 u28 28),Z2488,Z2488⟩,⟨Z3616,(R Z7096 u83 83),Z3616,Z3616⟩⟩,⟨⟨Z690,(R (R Z5066 u22 22) u84 84),Z690,Z690⟩,⟨Z1658,(R (R Z5843 u53 53) u117 117),Z1658,Z1658⟩,⟨Z2825,(R Z6745 u68 68),Z2825,Z2825⟩,⟨Z3875,(R Z7243 u40 40),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4291 u50 50) u90 90),Z7442,Z35⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5241 u22 22) u50 50),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6188,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3206 126),(R Z6860 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4594 u107 107),(R (R Z7608 u44 44) u83 83),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R Z5534 u38 38),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2345,(R (R Z6410 u28 28) u83 83),Z2345,Z2345⟩,⟨Z3441,(R (R Z6967 u44 44) u83 83),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z582 76),(R Z4968 u38 38),(R (R (R Z7759 u28 28) u40 40) u44 44),(R u76 Z582 76)⟩,⟨(R u126 Z1536 126),(R (R (R (R Z5713 u38 38) u53 53) u106 106) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2522 57),Z6622,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3665,(R (R Z7130 u28 28) u99 99),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5111 u53 53) u84 84) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,(R Z5962 u68 68),Z1741,Z1741⟩,⟨(R u56 (R u54 Z2891 54) 56),(R Z6771 u68 68),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,⟨Z4067,Z7269,Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4386 u107 107),(R Z7472 u99 99),(R u65 Z71 65)⟩,⟨Z983,(R (R Z5286 u22 22) u50 50),Z983,Z983⟩,⟨Z2069,Z6240,Z2069,Z2069⟩,⟨Z3263,(R Z6882 u68 68),Z3263,Z3263⟩⟩,⟨⟨(R u7 Z336 7),Z4646,(R (R Z7647 u28 28) u40 40),(R u7 Z336 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5573 u50 50) u53 53) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2412,Z6450,Z2412,Z2412⟩,⟨Z3500,(R Z7004 u40 40),Z3500,Z3500⟩⟩,⟨⟨Z621,(R Z5010 u38 38),(R (R Z7808 u40 40) u44 44),Z621⟩,⟨(R u91 Z1585 91),(R (R Z5762 u50 50) u106 106),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2616,(R Z6680 u40 40),Z2616,Z2616⟩,⟨Z3754,(R Z7164 u40 40),Z3754,Z3754⟩⟩,⟨⟨Z758,(R (R (R Z5142 u38 38) u50 50) u84 84),Z758,Z758⟩,⟨Z1779,(R Z6000 u68 68),Z1779,Z1779⟩,⟨(R u121 Z2956 121),(R Z6791 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4114,(R Z7313 u99 99),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4435 u107 107),(R Z7518 u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1073 u117 117),(R Z5358 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6308,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3325,Z6898,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z418 65),Z4702,Z7709,(R u65 Z418 65)⟩,⟨(R u91 Z1373 91),(R (R Z5628 u53 53) u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2450 u107 107),Z6512,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3564,(R Z7049 u44 44),Z3564,Z3564⟩⟩,⟨⟨Z652,Z5037,(R Z7851 u44 44),Z652⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2672 56),(R (R Z6721 u28 28) u68 68),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3829,Z7194,Z3829,Z3829⟩⟩,⟨⟨(R u76 Z797 76),(R Z5171 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1858,Z6040,Z1858,Z1858⟩,⟨(R u57 Z3030 57),(R (R (R Z6814 u44 44) u68 68) u83 83),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R Z4167 u50 50) u84 84),(R Z7356 u28 28),(R (R Z4167 u50 50) u84 84),(R (R Z4167 u50 50) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4184 u84 84),(R Z7370 u99 99),(R u1 Z5 1)⟩,⟨(R u76 Z802 76),(R (R (R (R Z5179 u50 50) u53 53) u84 84) u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1871,Z6060,Z1871,Z1871⟩,⟨(R u121 Z3055 121),(R (R Z6819 u28 28) u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4466,(R (R Z7526 u28 28) u40 40),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R (R Z5368 u38 38) u90 90),Z1105,Z1105⟩,⟨Z2207,(R Z6324 u99 99),Z2207,Z2207⟩,⟨Z3341,Z6906,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4715 u53 53) u117 117),(R (R Z7723 u40 40) u44 44),(R u65 Z428 65)⟩,⟨(R u91 (R Z1389 u83 83) 91),(R (R Z5648 u53 53) u117 117),(R u91 (R Z1389 u83 83) 91),(R u91 (R Z1389 u83 83) 91)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z6524,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3591,Z7065,Z3591,Z3591⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5047 u53 53) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1643,(R Z5817 u50 50),Z1643,Z1643⟩,⟨(R u56 Z2685 56),(R Z6731 u68 68),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3840,Z7200,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4240 u22 22) u53 53) u117 117),(R (R Z7416 u83 83) u99 99),(R u65 Z24 65)⟩,⟨(R u65 Z856 65),(R Z5223 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,Z6138,Z1957,Z1957⟩,⟨Z3121,(R (R (R Z6843 u28 28) u40 40) u68 68),Z3121,Z3121⟩⟩,⟨⟨Z296,(R (R Z4554 u106 106) u107 107),(R (R Z7589 u28 28) u83 83),Z296⟩,⟨(R u7 Z1137 7),(R (R (R Z5413 u53 53) u90 90) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2321 u61 61),(R Z6376 u99 99),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3386,(R Z6942 u44 44),Z3386,Z3386⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z4926 u22 22) u38 38),(R Z7745 u28 28),(R (R Z514 u12 12) u27 27)⟩,⟨Z1481,Z5688,Z1481,Z1481⟩,⟨Z2497,(R Z6584 u40 40),Z2497,Z2497⟩,⟨Z3633,(R (R Z7103 u44 44) u83 83),Z3633,Z3633⟩⟩,⟨⟨Z699,(R (R Z5072 u22 22) u84 84),Z699,Z699⟩,⟨(R u1 Z1672 1),(R Z5855 u50 50),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2851 u53 53),(R (R Z6751 u68 68) u83 83),(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨Z3884,(R (R Z7250 u28 28) u99 99),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4300 u53 53) u90 90) u117 117),(R Z7451 u28 28),(R u1 Z40 1)⟩,⟨Z940,(R (R Z5260 u22 22) u38 38),Z940,Z940⟩,⟨(R u7 Z1997 7),Z6200,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6868 u68 68) u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4614 u107 107),(R (R Z7618 u40 40) u83 83),(R u71 Z325 71)⟩,⟨Z1199,(R (R Z5545 u50 50) u106 106),Z1199,Z1199⟩,⟨(R u126 Z2384 126),(R (R Z6422 u83 83) u99 99),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3451,Z6984,Z3451,Z3451⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4986,(R (R Z7764 u28 28) u44 44),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1553,(R Z5730 u38 38),Z1553,Z1553⟩,⟨(R u121 Z2547 121),(R (R Z6638 u44 44) u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3708,(R Z7147 u40 40),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5123 u53 53) u84 84) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,(R Z5974 u68 68),Z1757,Z1757⟩,⟨(R u57 Z2945 57),(R (R Z6780 u68 68) u83 83),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4079 u38 38),(R Z7278 u40 40),(R Z4079 u38 38),(R Z4079 u38 38)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4399 u50 50),(R Z7484 u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z996 u28 28),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z2079 u120 120),Z6260,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3303 126),Z6887,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4666,(R Z7688 u28 28),(R u71 Z362 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5587 u38 38),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2425,(R Z6468 u99 99),Z2425,Z2425⟩,⟨Z3512,(R Z7023 u44 44),Z3512,Z3512⟩⟩,⟨⟨Z629,(R Z5021 u107 107),(R (R (R Z7823 u40 40) u44 44) u99 99),Z629⟩,⟨(R u91 Z1591 91),(R (R (R (R Z5775 u50 50) u53 53) u106 106) u117 117),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2632,Z6702,Z2632,Z2632⟩,⟨Z3760,Z7172,Z3760,Z3760⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5149 u84 84) u106 106),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1791,(R (R Z6010 u40 40) u68 68),Z1791,Z1791⟩,⟨(R u121 Z2961 121),(R Z6800 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4124 u22 22) u84 84),(R (R Z7328 u44 44) u83 83),(R (R Z4124 u22 22) u84 84),(R (R Z4124 u22 22) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4203 u22 22),(R (R Z7379 u44 44) u99 99),(R u1 Z12 1)⟩,⟨Z811,(R Z5186 u84 84),Z811,Z811⟩,⟨Z1898,(R Z6076 u99 99),Z1898,Z1898⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6830 u68 68),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z269 u38 38),Z4482,(R (R Z7548 u44 44) u99 99),(R Z269 u38 38)⟩,⟨Z1113,(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117),Z1113,Z1113⟩,⟨(R Z2213 u44 44),Z6342,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3355,(R Z6913 u44 44),Z3355,Z3355⟩⟩,⟨⟨Z440,Z4730,(R Z7729 u44 44),Z440⟩,⟨(R u91 (R Z1393 u83 83) 91),(R Z5664 u106 106),(R u91 (R Z1393 u83 83) 91),(R u91 (R Z1393 u83 83) 91)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R Z6542 u28 28) u99 99),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3608,(R Z7077 u40 40),Z3608,Z3608⟩⟩,⟨⟨Z680,(R (R Z5059 u22 22) u84 84),Z680,Z680⟩,⟨Z1650,(R (R (R Z5824 u50 50) u53 53) u117 117),Z1650,Z1650⟩,⟨Z2700,(R (R Z6738 u28 28) u68 68),Z2700,Z2700⟩,⟨Z3860,Z7212,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4266 u90 90),(R Z7421 u83 83),(R u65 Z28 65)⟩,⟨Z878,(R (R (R Z5231 u22 22) u53 53) u117 117),Z878,Z878⟩,⟨Z1968,Z6168,Z1968,Z1968⟩,⟨(R u126 Z3195 126),(R (R Z6847 u28 28) u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4576 u53 53) u106 106) u117 117),(R (R (R Z7593 u28 28) u44 44) u83 83),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),Z5513,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2330,(R Z6386 u44 44),Z2330,Z2330⟩,⟨Z3415,(R Z6954 u40 40),Z3415,Z3415⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R Z4931 u22 22) u50 50),(R (R (R Z7749 u28 28) u40 40) u99 99),(R u91 (R u76 Z522 76) 91)⟩,⟨Z1495,(R Z5696 u50 50),Z1495,Z1495⟩,⟨Z2501,Z6600,Z2501,Z2501⟩,⟨Z3645,Z7120,Z3645,Z3645⟩⟩,⟨⟨Z703,(R (R Z5083 u84 84) u90 90),Z703,Z703⟩,⟨(R u65 Z1703 65),(R (R Z5865 u53 53) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2873 u117 117) u120 120),(R (R Z6757 u68 68) u99 99),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,⟨(R Z3903 u84 84),(R Z7254 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4311 u90 90),(R Z7464 u44 44),(R u1 Z44 1)⟩,⟨Z971,(R (R Z5272 u22 22) u106 106),Z971,Z971⟩,⟨(R u71 Z2018 71),Z6212,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3244,(R (R Z6875 u40 40) u68 68),Z3244,Z3244⟩⟩,⟨⟨(R u71 Z329 71),Z4623,(R (R Z7627 u44 44) u83 83),(R u71 Z329 71)⟩,⟨Z1210,Z5559,Z1210,Z1210⟩,⟨Z2401,(R (R Z6432 u40 40) u83 83),Z2401,Z2401⟩,⟨Z3458,(R (R Z6994 u28 28) u99 99),Z3458,Z3458⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4997,(R Z7772 u44 44),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1563,(R (R (R Z5743 u38 38) u53 53) u117 117),Z1563,Z1563⟩,⟨Z2596,(R Z6652 u99 99),Z2596,Z2596⟩,⟨Z3716,(R (R Z7153 u40 40) u99 99),Z3716,Z3716⟩⟩,⟨⟨(R u71 Z740 71),(R Z5131 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1763 u106 106),(R Z5984 u68 68),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 Z2949 121),(R Z6784 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4086 u107 107),(R Z7287 u44 44),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4414,(R (R Z7496 u40 40) u83 83),(R Z162 u12 12)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R (R Z5308 u22 22) u53 53) u117 117),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2083,(R Z6276 u40 40),Z2083,Z2083⟩,⟨Z3318,(R Z6891 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4678 u50 50) u53 53) u117 117),(R (R Z7693 u28 28) u44 44),(R u71 Z369 71)⟩,⟨(R u121 Z1280 121),(R Z5607 u38 38),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2430,Z6492,Z2430,Z2430⟩,⟨Z3522,(R Z7031 u44 44),Z3522,Z3522⟩⟩,⟨⟨Z641,(R Z5028 u107 107),(R (R Z7829 u44 44) u99 99),Z641⟩,⟨(R u91 Z1597 91),(R (R (R Z5784 u53 53) u106 106) u117 117),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2644,(R Z6713 u68 68),Z2644,Z2644⟩,⟨Z3773,(R Z7181 u99 99),Z3773,Z3773⟩⟩,⟨⟨Z787,(R (R (R (R Z5153 u53 53) u84 84) u106 106) u117 117),Z787,Z787⟩,⟨Z1828,(R Z6018 u68 68),Z1828,Z1828⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6807 u68 68) u83 83),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4146 u38 38) u84 84),(R Z7336 u99 99),(R (R Z4146 u38 38) u84 84),(R (R Z4146 u38 38) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4227 u22 22),(R Z7398 u83 83),(R u1 Z16 1)⟩,⟨(R u1 Z821 1),(R (R (R Z5199 u22 22) u90 90) u107 107),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1920 u117 117),Z6094,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3102,(R (R Z6834 u40 40) u68 68),Z3102,Z3102⟩⟩,⟨⟨Z288,Z4510,Z7566,Z288⟩,⟨(R Z1124 u118 118),(R (R Z5391 u50 50) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6356,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3373,Z6920,Z3373,Z3373⟩⟩,⟨⟨Z459,(R (R Z4912 u84 84) u107 107),(R Z7735 u28 28),Z459⟩,⟨(R u76 Z1439 76),(R Z5672 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2485,(R (R Z6552 u28 28) u40 40),Z2485,Z2485⟩,⟨Z3613,Z7084,Z3613,Z3613⟩⟩,⟨⟨Z686,(R (R (R Z5063 u22 22) u84 84) u106 106),Z686,Z686⟩,⟨Z1655,(R (R Z5834 u53 53) u117 117),Z1655,Z1655⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6742 u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3864,(R (R Z7223 u44 44) u83 83),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4278 u90 90) u107 107),(R Z7437 u99 99),(R u65 Z32 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5238 u22 22) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1975 u118 118),Z6180,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 Z3202 126),(R Z6857 u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4587 u106 106),(R (R Z7601 u44 44) u83 83),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),Z5527,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2339,(R Z6404 u83 83),Z2339,Z2339⟩,⟨Z3427,(R (R Z6964 u83 83) u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z576 76),(R Z4936 u22 22),(R (R Z7753 u28 28) u99 99),(R u76 Z576 76)⟩,⟨Z1499,Z5707,Z1499,Z1499⟩,⟨Z2505,(R Z6614 u44 44),Z2505,Z2505⟩,⟨Z3656,(R Z7124 u44 44),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z710 7),(R Z5107 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1714,(R Z5956 u68 68),Z1714,Z1714⟩,⟨(R Z2877 u117 117),(R Z6761 u68 68),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3967,Z7266,Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4379 u38 38),(R (R Z7469 u40 40) u99 99),(R u65 Z68 65)⟩,⟨Z977,(R (R (R Z5279 u22 22) u50 50) u107 107),Z977,Z977⟩,⟨Z2058,Z6226,Z2058,Z2058⟩,⟨Z3258,(R (R Z6879 u44 44) u68 68),Z3258,Z3258⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4636 u53 53) u117 117),(R Z7636 u99 99),(R u71 Z333 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5564,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2407,(R Z6442 u83 83),Z2407,Z2407⟩,⟨Z3472,(R Z6999 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z615,(R (R Z5006 u38 38) u50 50),(R (R Z7798 u40 40) u99 99),Z615⟩,⟨(R u91 Z1580 91),(R (R (R Z5755 u50 50) u106 106) u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2611 u118 118),Z6666,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3735,Z7160,Z3735,Z3735⟩⟩,⟨⟨(R u71 Z748 71),(R Z5136 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1770,(R (R Z5992 u28 28) u68 68),Z1770,Z1770⟩,⟨(R u121 Z2953 121),(R (R Z6788 u40 40) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4092,Z7292,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4420,Z7514,(R Z166 u12 12)⟩,⟨Z1060,(R Z5344 u90 90),Z1060,Z1060⟩,⟨(R u121 Z2126 121),Z6296,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,Z6895,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z392 1),(R Z4690 u50 50),(R Z7701 u44 44),(R u1 Z392 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5621 u53 53) u107 107) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2443,Z6502,Z2443,Z2443⟩,⟨Z3547,Z7045,Z3547,Z3547⟩⟩,⟨⟨Z649,(R (R Z5032 u53 53) u117 117),(R (R Z7843 u40 40) u44 44),Z649⟩,⟨Z1614,(R (R (R Z5792 u53 53) u107 107) u117 117),Z1614,Z1614⟩,⟨(R (R Z2665 u83 83) u99 99),(R (R Z6718 u68 68) u83 83),(R (R Z2665 u83 83) u99 99),(R (R Z2665 u83 83) u99 99)⟩,⟨Z3824,(R Z7189 u83 83),Z3824,Z3824⟩⟩,⟨⟨Z794,(R (R (R (R Z5161 u53 53) u84 84) u107 107) u117 117),Z794,Z794⟩,⟨(R (R Z1844 u40 40) u44 44),Z6030,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u57 Z3020 57),(R (R (R Z6811 u68 68) u83 83) u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4162 u84 84),Z7352,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4236 u22 22),(R Z7406 u40 40),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R (R Z5203 u22 22) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1951,Z6112,Z1951,Z1951⟩,⟨Z3115,(R (R Z6839 u28 28) u68 68),Z3115,Z3115⟩⟩,⟨⟨Z292,(R (R Z4530 u38 38) u50 50),(R (R Z7583 u40 40) u83 83),Z292⟩,⟨(R Z1128 u118 118),(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6368,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3380,Z6935,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z467 76),(R Z4916 u84 84),(R (R Z7741 u28 28) u99 99),(R u76 Z467 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5680,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2489,(R Z6568 u28 28),Z2489,Z2489⟩,⟨Z3618,(R (R Z7097 u28 28) u83 83),Z3618,Z3618⟩⟩,⟨⟨Z692,(R (R (R Z5067 u22 22) u50 50) u84 84),Z692,Z692⟩,⟨Z1659,Z5846,Z1659,Z1659⟩,⟨(R u56 Z2830 56),(R Z6746 u68 68),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3880,(R Z7244 u44 44),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4294 u90 90),(R Z7445 u28 28),(R u1 Z36 1)⟩,⟨(R Z915 u90 90),(R (R (R Z5243 u22 22) u53 53) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1992 7),Z6190,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3209 126),(R (R (R Z6864 u40 40) u68 68) u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4595 u107 107),(R Z7609 u83 83),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5538 u38 38) u53 53) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2346,(R (R Z6412 u28 28) u83 83),Z2346,Z2346⟩,⟨Z3443,(R Z6968 u83 83),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z584 76),Z4971,(R (R Z7760 u28 28) u40 40),(R u76 Z584 76)⟩,⟨(R u126 Z1541 126),(R (R Z5715 u38 38) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2530 u50 50) u53 53),Z6628,(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,⟨Z3666,(R (R Z7132 u28 28) u40 40),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z719 7),(R Z5114 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,(R Z5964 u68 68),Z1744,Z1744⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R Z6773 u68 68),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,⟨Z4071,Z7270,Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4387 u107 107),(R Z7474 u40 40),(R Z87 u68 68)⟩,⟨Z986,(R (R (R Z5288 u22 22) u53 53) u117 117),Z986,Z986⟩,⟨Z2071,(R Z6244 u83 83),Z2071,Z2071⟩,⟨(R u126 Z3291 126),(R Z6883 u68 68),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4647,(R Z7649 u28 28),(R u7 Z337 7)⟩,⟨Z1235,(R (R Z5577 u53 53) u117 117),Z1235,Z1235⟩,⟨Z2413,Z6452,Z2413,Z2413⟩,⟨Z3501,Z7006,Z3501,Z3501⟩⟩,⟨⟨Z623,(R Z5011 u38 38),(R Z7809 u40 40),Z623⟩,⟨(R u91 Z1586 91),(R Z5763 u106 106),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2619,(R Z6682 u40 40),Z2619,Z2619⟩,⟨Z3756,(R Z7165 u40 40),Z3756,Z3756⟩⟩,⟨⟨Z772,(R (R Z5143 u38 38) u84 84),Z772,Z772⟩,⟨Z1782,(R (R Z6002 u68 68) u99 99),Z1782,Z1782⟩,⟨(R u121 Z2957 121),(R (R Z6793 u68 68) u83 83),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4118,Z7319,Z4118,Z4118⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4439,Z7520,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1074 u117 117),(R (R (R Z5359 u53 53) u90 90) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6312 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3326,Z6899,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z421 65),Z4704,(R (R Z7713 u40 40) u99 99),(R u65 Z421 65)⟩,⟨(R u91 Z1374 91),Z5631,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2451,(R Z6514 u40 40),Z2451,Z2451⟩,⟨Z3566,Z7050,Z3566,Z3566⟩⟩,⟨⟨Z653,(R (R Z5038 u53 53) u117 117),Z653,Z653⟩,⟨Z1637,(R (R (R Z5807 u53 53) u107 107) u117 117),Z1637,Z1637⟩,⟨(R u56 Z2673 56),(R Z6725 u68 68),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3830,(R Z7195 u99 99),Z3830,Z3830⟩⟩,⟨⟨Z798,(R (R Z5172 u50 50) u84 84),Z798,Z798⟩,⟨Z1861,Z6044,Z1861,Z1861⟩,⟨(R u57 Z3032 57),(R (R Z6815 u68 68) u83 83),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4170 u84 84),(R (R Z7357 u28 28) u40 40),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4186 u84 84),(R Z7372 u40 40),(R u1 Z6 1)⟩,⟨(R u76 Z803 76),(R (R Z5181 u50 50) u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1893 u38 38),(R Z6064 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z6823 u68 68),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4467,(R Z7529 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1107,(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117),Z1107,Z1107⟩,⟨Z2209,Z6328,Z2209,Z2209⟩,⟨Z3351,Z6909,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4716 u53 53) u117 117),(R Z7725 u40 40),(R u65 Z430 65)⟩,⟨(R u91 Z1390 91),(R (R Z5649 u53 53) u117 117),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6526,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3593,Z7066,Z3593,Z3593⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5050,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1644,Z5818,Z1644,Z1644⟩,⟨Z2686,(R Z6733 u68 68),Z2686,Z2686⟩,⟨Z3854,(R Z7205 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4250 u22 22),(R (R Z7418 u40 40) u83 83),(R u65 Z25 65)⟩,⟨(R Z859 u83 83),(R (R Z5224 u22 22) u38 38),(R Z859 u83 83),(R Z859 u83 83)⟩,⟨Z1961,(R Z6142 u99 99),Z1961,Z1961⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R (R Z6844 u28 28) u44 44) u68 68),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4555 u106 106) u107 107),(R (R (R Z7590 u28 28) u83 83) u99 99),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5414 u53 53) u90 90) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2323,Z6380,Z2323,Z2323⟩,⟨Z3388,Z6943,Z3388,Z3388⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4927 u22 22) u106 106),(R Z7746 u28 28),(R Z515 u12 12)⟩,⟨Z1484,(R (R Z5689 u53 53) u117 117),Z1484,Z1484⟩,⟨Z2498,(R Z6588 u44 44),Z2498,Z2498⟩,⟨Z3635,(R Z7104 u83 83),Z3635,Z3635⟩⟩,⟨⟨Z700,(R (R Z5076 u84 84) u90 90),Z700,Z700⟩,⟨(R u65 Z1692 65),(R Z5856 u50 50),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2868,(R Z6752 u68 68),Z2868,Z2868⟩,⟨Z3885,(R Z7251 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4306 u90 90),(R Z7454 u99 99),(R u1 Z41 1)⟩,⟨(R Z941 u27 27),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u71 Z2007 71),Z6202,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6869 u40 40) u68 68),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4615 u107 107),(R (R (R Z7623 u40 40) u44 44) u83 83),(R u71 Z326 71)⟩,⟨(R u56 Z1200 56),(R (R (R Z5547 u53 53) u106 106) u117 117),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u126 Z2388 126),(R (R Z6424 u83 83) u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3452,(R Z6985 u99 99),Z3452,Z3452⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R Z4987 u53 53) u117 117),(R (R Z7765 u28 28) u44 44),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1555,(R (R (R Z5734 u38 38) u53 53) u117 117),Z1555,Z1555⟩,⟨(R u121 Z2548 121),(R (R Z6640 u44 44) u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3710,(R Z7148 u44 44),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5127 u38 38) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1759 u106 106),(R Z5976 u68 68),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u57 Z2946 57),(R Z6781 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4082 u106 106),(R (R Z7283 u40 40) u44 44),(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4402,(R Z7490 u83 83),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z5301 u22 22) u50 50),Z1023,Z1023⟩,⟨(R Z2080 u120 120),(R Z6266 u99 99),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3306 126),(R Z6888 u83 83),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4667,(R Z7689 u28 28),(R u71 Z363 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5593,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2426,Z6472,Z2426,Z2426⟩,⟨Z3517,(R Z7028 u40 40),Z3517,Z3517⟩⟩,⟨⟨Z631,(R Z5022 u107 107),(R (R Z7825 u40 40) u99 99),Z631⟩,⟨(R u91 Z1592 91),(R (R Z5778 u50 50) u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2634,Z6708,Z2634,Z2634⟩,⟨Z3762,Z7173,Z3762,Z3762⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5150 u84 84) u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1818,(R (R Z6012 u40 40) u68 68),Z1818,Z1818⟩,⟨(R u121 Z2962 121),(R Z6804 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4126 u84 84) u90 90),(R Z7329 u83 83),(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4206 u22 22),(R Z7380 u99 99),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5188 u53 53) u84 84) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1899,Z6080,Z1899,Z1899⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6831 u68 68),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4496,(R (R Z7557 u40 40) u44 44),(R (R Z270 u22 22) u38 38)⟩,⟨Z1114,(R (R Z5382 u90 90) u107 107),Z1114,Z1114⟩,⟨(R u76 Z2286 76),Z6348,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3357,Z6914,Z3357,Z3357⟩⟩,⟨⟨Z446,Z4731,Z7732,Z446⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z5667 u106 106),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2481,(R (R Z6544 u28 28) u99 99),Z2481,Z2481⟩,⟨Z3609,Z7079,Z3609,Z3609⟩⟩,⟨⟨Z681,(R (R Z5060 u22 22) u84 84),Z681,Z681⟩,⟨Z1652,(R (R Z5828 u53 53) u117 117),Z1652,Z1652⟩,⟨Z2706,(R Z6739 u68 68),Z2706,Z2706⟩,⟨Z3861,(R (R Z7217 u28 28) u83 83),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4267 u90 90),(R Z7427 u99 99),(R u65 Z29 65)⟩,⟨(R (R Z887 u22 22) u50 50),(R Z5235 u22 22),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R Z1971 u118 118),Z6172,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 Z3198 126),(R Z6850 u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4582 u106 106),(R (R Z7594 u28 28) u83 83),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),(R (R Z5517 u53 53) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2332,Z6392,Z2332,Z2332⟩,⟨Z3422,(R Z6955 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z4932 u22 22),(R (R (R Z7750 u28 28) u44 44) u99 99),(R u91 (R u76 Z525 76) 91)⟩,⟨Z1496,(R (R Z5698 u53 53) u117 117),Z1496,Z1496⟩,⟨Z2502,(R Z6602 u99 99),Z2502,Z2502⟩,⟨Z3647,(R Z7121 u99 99),Z3647,Z3647⟩⟩,⟨⟨Z704,(R (R (R (R Z5084 u53 53) u84 84) u90 90) u117 117),Z704,Z704⟩,⟨(R u65 Z1704 65),Z5868,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6758 u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3923,(R Z7255 u28 28),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4371,Z7465,(R u1 Z45 1)⟩,⟨Z973,(R (R (R (R Z5273 u22 22) u53 53) u106 106) u117 117),Z973,Z973⟩,⟨(R u71 Z2019 71),(R Z6216 u40 40),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3247,(R (R Z6876 u40 40) u68 68),Z3247,Z3247⟩⟩,⟨⟨(R u71 Z330 71),(R Z4627 u50 50),(R (R Z7628 u44 44) u83 83),(R u71 Z330 71)⟩,⟨Z1222,(R Z5560 u50 50),Z1222,Z1222⟩,⟨Z2402,(R (R Z6434 u44 44) u83 83),Z2402,Z2402⟩,⟨Z3469,(R (R Z6996 u28 28) u40 40),Z3469,Z3469⟩⟩,⟨⟨Z599,(R (R Z4998 u53 53) u117 117),Z7773,Z599⟩,⟨(R Z1574 u27 27),(R (R (R Z5748 u38 38) u53 53) u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2602,(R Z6656 u40 40),Z2602,Z2602⟩,⟨Z3719,(R (R Z7154 u44 44) u99 99),Z3719,Z3719⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5132 u50 50) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1764 u106 106),(R Z5986 u68 68),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 Z2950 121),(R Z6785 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4087 u107 107),(R Z7288 u44 44),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4415,(R (R Z7497 u44 44) u83 83),(R Z163 u12 12)⟩,⟨(R Z1049 u53 53),(R (R (R Z5309 u22 22) u53 53) u117 117),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u57 Z2086 57),(R Z6280 u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3319,Z6892,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4679 u50 50) u53 53) u117 117),(R Z7695 u28 28),(R u71 Z370 71)⟩,⟨Z1296,(R (R (R Z5613 u53 53) u106 106) u117 117),Z1296,Z1296⟩,⟨Z2435,(R Z6494 u28 28),Z2435,Z2435⟩,⟨Z3524,Z7038,Z3524,Z3524⟩⟩,⟨⟨Z644,Z5029,(R Z7832 u99 99),Z644⟩,⟨(R u91 Z1598 91),(R (R (R Z5785 u53 53) u106 106) u117 117),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2660 u99 99),(R Z6714 u68 68),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3787,(R Z7183 u40 40),Z3787,Z3787⟩⟩,⟨⟨Z788,(R (R Z5156 u84 84) u106 106),Z788,Z788⟩,⟨Z1834,(R Z6020 u68 68),Z1834,Z1834⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R (R Z6808 u28 28) u68 68) u83 83),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4150 u84 84) u106 106),(R Z7338 u40 40),(R (R Z4150 u84 84) u106 106),(R (R Z4150 u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4229 u22 22) u50 50),Z7400,(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R (R Z5200 u22 22) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1921 u117 117),Z6100,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3103,(R (R Z6835 u44 44) u68 68),Z3103,Z3103⟩⟩,⟨⟨Z289,Z4511,(R (R Z7568 u28 28) u83 83),Z289⟩,⟨(R Z1125 u118 118),(R (R (R Z5393 u53 53) u90 90) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2295,Z6358,Z2295,Z2295⟩,⟨Z3375,(R Z6922 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z460,(R Z4913 u84 84),(R (R Z7736 u28 28) u40 40),Z460⟩,⟨Z1447,(R Z5673 u107 107),Z1447,Z1447⟩,⟨Z2486,(R (R Z6554 u28 28) u44 44),Z2486,Z2486⟩,⟨Z3614,(R Z7090 u40 40),Z3614,Z3614⟩⟩,⟨⟨Z687,(R (R (R Z5064 u22 22) u84 84) u107 107),Z687,Z687⟩,⟨Z1656,Z5837,Z1656,Z1656⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6743 u40 40) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3866,(R Z7224 u83 83),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4279 u90 90) u107 107),(R Z7439 u40 40),(R u65 Z33 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5239 u22 22),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1976 u118 118),(R Z6182 u83 83),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 Z3203 126),(R (R Z6858 u40 40) u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4590 u107 107),(R Z7602 u83 83),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R (R Z5528 u53 53) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2342,(R Z6406 u83 83),Z2342,Z2342⟩,⟨Z3428,(R Z6965 u83 83),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z578 76),(R Z4944 u90 90),(R (R Z7754 u28 28) u40 40),(R u76 Z578 76)⟩,⟨(R u126 Z1530 126),(R (R (R Z5711 u38 38) u50 50) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2506,(R Z6616 u44 44),Z2506,Z2506⟩,⟨Z3661,Z7126,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5109 u50 50) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1727,(R Z5958 u68 68),Z1727,Z1727⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z6764 u68 68),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,⟨(R Z4055 u22 22),(R Z7267 u40 40),(R Z4055 u22 22),(R Z4055 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4382 u106 106),(R (R Z7470 u44 44) u99 99),(R u65 Z69 65)⟩,⟨Z980,(R (R (R (R Z5281 u22 22) u53 53) u107 107) u117 117),Z980,Z980⟩,⟨Z2061,Z6232,Z2061,Z2061⟩,⟨Z3259,(R (R Z6880 u44 44) u68 68),Z3259,Z3259⟩⟩,⟨⟨Z334,Z4642,(R Z7639 u44 44),Z334⟩,⟨(R Z1232 u120 120),Z5565,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2409,(R Z6444 u83 83),Z2409,Z2409⟩,⟨Z3489,(R Z7000 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z618,(R Z5007 u38 38),(R (R Z7799 u44 44) u99 99),Z618⟩,⟨Z1583,(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),Z1583,Z1583⟩,⟨(R Z2612 u118 118),Z6672,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3737,Z7161,Z3737,Z3737⟩⟩,⟨⟨(R u71 Z749 71),(R Z5137 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1771,(R Z5996 u68 68),Z1771,Z1771⟩,⟨(R u121 Z2954 121),(R (R Z6789 u44 44) u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4099 u50 50),(R Z7297 u28 28),(R Z4099 u50 50),(R Z4099 u50 50)⟩⟩⟩,⟨⟨⟨Z194,(R Z4431 u106 106),(R Z7515 u99 99),Z194⟩,⟨Z1070,(R (R (R Z5348 u53 53) u90 90) u117 117),Z1070,Z1070⟩,⟨(R u121 Z2128 121),(R Z6300 u83 83),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,(R Z6896 u40 40),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z398 1),(R Z4691 u50 50),(R Z7707 u40 40),(R u1 Z398 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5625,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2448 u107 107),Z6504,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3550,(R Z7046 u99 99),Z3550,Z3550⟩⟩,⟨⟨Z650,Z5034,(R (R Z7844 u40 40) u44 44),Z650⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5794 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2666,(R Z6719 u68 68),Z2666,Z2666⟩,⟨Z3826,Z7191,Z3826,Z3826⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5166 u50 50) u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1855,Z6032,Z1855,Z1855⟩,⟨(R u57 Z3021 57),(R (R Z6812 u68 68) u83 83),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4165 u50 50) u84 84),(R Z7354 u28 28),(R (R Z4165 u50 50) u84 84),(R (R Z4165 u50 50) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4237 u22 22) u53 53) u117 117),(R Z7412 u83 83),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1952,(R Z6118 u83 83),Z1952,Z1952⟩,⟨Z3117,(R (R Z6840 u28 28) u68 68),Z3117,Z3117⟩⟩,⟨⟨Z293,(R (R Z4531 u38 38) u50 50),(R (R Z7584 u44 44) u83 83),Z293⟩,⟨Z1129,(R (R Z5406 u50 50) u90 90),Z1129,Z1129⟩,⟨(R (R Z2318 u46 46) u61 61),Z6370,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3382,(R Z6936 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z4917 u53 53) u84 84) u117 117),(R Z7742 u28 28),(R u76 Z477 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5682,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2490,Z6572,Z2490,Z2490⟩,⟨Z3619,(R Z7099 u83 83),Z3619,Z3619⟩⟩,⟨⟨Z693,(R (R Z5068 u22 22) u84 84),Z693,Z693⟩,⟨(R u1 Z1663 1),(R (R Z5848 u53 53) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2832 56),(R Z6747 u68 68),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3881,Z7245,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4297 u53 53) u90 90) u117 117),(R (R Z7446 u28 28) u99 99),(R u1 Z37 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5245 u22 22),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z6192,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R (R Z6865 u44 44) u68 68) u99 99),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4598 u50 50) u107 107),(R Z7610 u83 83),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R Z5541 u38 38),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2347,(R Z6416 u83 83),Z2347,Z2347⟩,⟨Z3445,(R Z6969 u83 83),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4975 u53 53) u117 117),(R (R Z7761 u28 28) u40 40),(R u76 Z585 76)⟩,⟨(R u126 Z1542 126),(R (R (R (R Z5721 u38 38) u53 53) u107 107) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2535 121),(R Z6632 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3668,(R Z7138 u99 99),Z3668,Z3668⟩⟩,⟨⟨(R u7 Z720 7),(R Z5119 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1750,(R Z5968 u68 68),Z1750,Z1750⟩,⟨(R u57 Z2939 57),(R (R Z6774 u40 40) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4074,(R (R Z7273 u40 40) u99 99),Z4074,Z4074⟩⟩⟩,⟨⟨⟨Z88,Z4390,(R (R Z7479 u40 40) u44 44),Z88⟩,⟨Z989,(R Z5290 u22 22),Z989,Z989⟩,⟨Z2074,Z6248,Z2074,Z2074⟩,⟨(R u126 Z3293 126),Z6884,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4648,(R Z7650 u28 28),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),Z5580,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2415,(R Z6456 u28 28),Z2415,Z2415⟩,⟨Z3503,(R Z7011 u40 40),Z3503,Z3503⟩⟩,⟨⟨Z625,(R (R Z5012 u106 106) u107 107),(R Z7810 u40 40),Z625⟩,⟨Z1588,(R (R (R Z5764 u53 53) u106 106) u117 117),Z1588,Z1588⟩,⟨Z2620,(R Z6688 u40 40),Z2620,Z2620⟩,⟨Z3757,(R Z7167 u44 44),Z3757,Z3757⟩⟩,⟨⟨Z773,(R (R (R (R Z5144 u38 38) u53 53) u84 84) u117 117),Z773,Z773⟩,⟨Z1787,(R (R Z6004 u68 68) u99 99),Z1787,Z1787⟩,⟨(R u121 Z2958 121),(R Z6794 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4119,(R (R Z7322 u28 28) u83 83),Z4119,Z4119⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4454 u53 53) u117 117),Z7521,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1075 u117 117),(R (R (R Z5364 u38 38) u90 90) u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6316,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3333,Z6900,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z422 65),Z4706,(R (R Z7714 u44 44) u99 99),(R u65 Z422 65)⟩,⟨(R u91 Z1379 91),(R (R Z5634 u53 53) u117 117),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2452 u107 107),(R Z6516 u40 40),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3569,(R Z7058 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z654,Z5041,Z654,Z654⟩,⟨Z1638,(R Z5810 u107 107),Z1638,Z1638⟩,⟨Z2675,(R (R Z6726 u40 40) u68 68),Z2675,Z2675⟩,⟨Z3831,(R Z7197 u40 40),Z3831,Z3831⟩⟩,⟨⟨Z799,(R Z5173 u84 84),Z799,Z799⟩,⟨(R (R Z1866 u68 68) u99 99),Z6048,(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨(R u121 Z3045 121),(R (R Z6816 u68 68) u83 83),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R (R (R Z4174 u53 53) u84 84) u117 117),(R Z7359 u28 28),(R (R (R Z4174 u53 53) u84 84) u117 117),(R (R (R Z4174 u53 53) u84 84) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4187 u84 84),(R Z7377 u99 99),(R u1 Z7 1)⟩,⟨Z804,(R (R Z5182 u50 50) u84 84),Z804,Z804⟩,⟨(R (R Z1894 u38 38) u53 53),Z6068,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R Z6824 u40 40) u68 68),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z247,(R Z4474 u106 106),(R Z7541 u40 40),Z247⟩,⟨Z1108,(R (R Z5371 u38 38) u90 90),Z1108,Z1108⟩,⟨(R Z2210 u44 44),(R Z6332 u40 40),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3352,Z6911,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4718 u53 53) u117 117),(R Z7727 u44 44),(R u65 Z431 65)⟩,⟨(R u91 (R Z1391 u83 83) 91),(R Z5658 u38 38),(R u91 (R Z1391 u83 83) 91),(R u91 (R Z1391 u83 83) 91)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6532,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3595,(R Z7072 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5052 u53 53) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1646,(R (R Z5819 u53 53) u117 117),Z1646,Z1646⟩,⟨Z2694,(R (R Z6735 u68 68) u83 83),Z2694,Z2694⟩,⟨Z3858,(R Z7210 u40 40),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4251 u22 22),(R (R Z7419 u44 44) u83 83),(R u65 Z26 65)⟩,⟨Z864,(R (R Z5225 u22 22) u106 106),Z864,Z864⟩,⟨Z1963,Z6162,Z1963,Z1963⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6845 u28 28) u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4559 u106 106),(R (R Z7591 u28 28) u83 83),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),Z5509,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2325,(R Z6382 u40 40),Z2325,Z2325⟩,⟨Z3390,(R Z6946 u83 83),Z3390,Z3390⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z4928 u22 22) u107 107),(R Z7747 u28 28),(R (R Z518 u12 12) u27 27)⟩,⟨Z1487,Z5692,Z1487,Z1487⟩,⟨Z2499,Z6592,Z2499,Z2499⟩,⟨Z3642,(R Z7105 u83 83),Z3642,Z3642⟩⟩,⟨⟨Z701,(R (R Z5080 u84 84) u90 90),Z701,Z701⟩,⟨(R u65 Z1694 65),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2869,(R (R Z6754 u28 28) u68 68),Z2869,Z2869⟩,⟨Z3886,(R (R Z7252 u28 28) u40 40),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4307 u90 90),(R Z7461 u99 99),(R u1 Z42 1)⟩,⟨(R Z942 u27 27),(R (R (R Z5268 u22 22) u106 106) u107 107),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u71 Z2012 71),Z6204,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6870 u44 44) u68 68),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4618 u107 107),(R (R Z7624 u40 40) u83 83),(R u71 Z327 71)⟩,⟨(R u56 Z1202 56),(R Z5550 u106 106),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u126 Z2390 126),(R Z6428 u83 83),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3454,Z6989,Z3454,Z3454⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4990,(R Z7767 u28 28),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1557,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),Z1557,Z1557⟩,⟨Z2589,(R Z6644 u99 99),Z2589,Z2589⟩,⟨Z3713,Z7149,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5128 u84 84) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1760 u106 106),(R (R Z5978 u68 68) u83 83),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 Z2947 57),(R Z6782 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4083 u106 106),(R Z7284 u40 40),(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4405 u53 53) u117 117),(R (R Z7491 u28 28) u83 83),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1034,(R (R Z5302 u22 22) u50 50),Z1034,Z1034⟩,⟨(R Z2081 u120 120),(R Z6268 u99 99),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3315 u120 120),Z6889,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4670,(R (R Z7690 u28 28) u99 99),(R u71 Z364 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5594 u53 53) u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2427,(R Z6476 u40 40),Z2427,Z2427⟩,⟨Z3519,(R Z7029 u40 40),Z3519,Z3519⟩⟩,⟨⟨Z632,(R (R Z5023 u50 50) u107 107),(R (R Z7827 u44 44) u99 99),Z632⟩,⟨Z1594,(R (R (R Z5779 u53 53) u106 106) u117 117),Z1594,Z1594⟩,⟨Z2635,Z6710,Z2635,Z2635⟩,⟨Z3763,(R Z7178 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5151 u50 50) u84 84) u106 106),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1821,(R (R Z6014 u44 44) u68 68),Z1821,Z1821⟩,⟨(R u121 Z2963 121),(R Z6805 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4134 u84 84),(R Z7331 u83 83),(R Z4134 u84 84),(R Z4134 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4218 u22 22) u107 107),(R Z7393 u44 44),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5189 u53 53) u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1902,(R Z6084 u40 40),Z1902,Z1902⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z6832 u68 68) u99 99),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4498 u53 53) u117 117),(R Z7559 u40 40),(R (R Z271 u22 22) u38 38)⟩,⟨Z1116,(R (R (R Z5384 u50 50) u90 90) u107 107),Z1116,Z1116⟩,⟨(R u76 Z2287 76),(R Z6350 u83 83),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3359,Z6915,Z3359,Z3359⟩⟩,⟨⟨Z447,(R Z4909 u84 84),(R Z7733 u28 28),Z447⟩,⟨(R u91 Z1427 91),(R (R (R Z5668 u53 53) u106 106) u117 117),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2482,(R Z6548 u28 28),Z2482,Z2482⟩,⟨Z3610,Z7080,Z3610,Z3610⟩⟩,⟨⟨Z683,(R (R Z5061 u22 22) u84 84),Z683,Z683⟩,⟨Z1653,Z5831,Z1653,Z1653⟩,⟨(R Z2713 u120 120),(R Z6740 u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3862,(R Z7219 u83 83),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4274 u90 90) u106 106),(R Z7434 u28 28),(R u65 Z30 65)⟩,⟨Z897,(R (R Z5236 u22 22) u38 38),Z897,Z897⟩,⟨(R Z1973 u118 118),Z6174,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 Z3199 126),(R (R Z6851 u40 40) u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4583 u106 106),(R (R Z7595 u28 28) u83 83),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),Z5520,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2334,Z6394,Z2334,Z2334⟩,⟨Z3424,(R (R Z6961 u28 28) u83 83),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R Z4933 u22 22) u53 53) u117 117),(R (R Z7751 u28 28) u99 99),(R u76 Z573 76)⟩,⟨Z1497,(R (R Z5703 u53 53) u117 117),Z1497,Z1497⟩,⟨Z2503,(R Z6610 u40 40),Z2503,Z2503⟩,⟨Z3649,Z7122,Z3649,Z3649⟩⟩,⟨⟨Z705,(R (R Z5105 u84 84) u106 106),Z705,Z705⟩,⟨(R Z1706 u99 99),(R (R Z5871 u53 53) u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2875 u117 117) u120 120),(R (R Z6759 u40 40) u68 68),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,⟨(R Z3931 u38 38),(R Z7256 u28 28),(R Z3931 u38 38),(R Z3931 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4374,Z7466,(R u65 Z66 65)⟩,⟨Z974,(R (R Z5275 u22 22) u106 106),Z974,Z974⟩,⟨(R u71 Z2023 71),(R Z6220 u44 44),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3256,(R (R Z6877 u40 40) u68 68),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z331 71),(R Z4628 u50 50),(R Z7630 u83 83),(R u71 Z331 71)⟩,⟨(R Z1229 u84 84),Z5561,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2404,(R (R Z6436 u44 44) u83 83),Z2404,Z2404⟩,⟨Z3470,(R (R Z6997 u28 28) u44 44),Z3470,Z3470⟩⟩,⟨⟨Z606,Z5001,(R (R Z7778 u44 44) u99 99),Z606⟩,⟨(R Z1578 u27 27),(R (R (R Z5749 u38 38) u53 53) u117 117),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2607 u118 118),(R Z6660 u44 44),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3722,(R Z7155 u99 99),Z3722,Z3722⟩⟩,⟨⟨(R u71 Z745 71),(R Z5133 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1767,(R Z5988 u68 68),Z1767,Z1767⟩,⟨(R u121 Z2951 121),(R (R Z6786 u68 68) u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4088 u107 107),(R Z7289 u44 44),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨Z164,Z4418,(R Z7499 u83 83),Z164⟩,⟨Z1051,(R (R (R Z5336 u53 53) u90 90) u117 117),Z1051,Z1051⟩,⟨(R u57 Z2089 57),Z6284,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3320,Z6893,Z3320,Z3320⟩⟩,⟨⟨Z387,(R (R (R Z4680 u50 50) u53 53) u117 117),(R Z7696 u28 28),Z387⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5616 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2437,(R Z6496 u28 28),Z2437,Z2437⟩,⟨Z3545,(R Z7040 u83 83),Z3545,Z3545⟩⟩,⟨⟨Z646,(R Z5030 u50 50),(R Z7837 u44 44),Z646⟩,⟨Z1603,(R Z5789 u107 107),Z1603,Z1603⟩,⟨(R Z2661 u83 83),(R Z6715 u68 68),(R Z2661 u83 83),(R Z2661 u83 83)⟩,⟨Z3789,(R Z7184 u44 44),Z3789,Z3789⟩⟩,⟨⟨(R u76 Z790 76),(R (R (R Z5159 u50 50) u84 84) u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z6022 u68 68),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z3018,(R (R Z6809 u68 68) u83 83),Z3018,Z3018⟩,⟨(R (R Z4154 u84 84) u107 107),(R Z7343 u28 28),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4231 u22 22) u50 50),(R Z7401 u28 28),(R u1 Z18 1)⟩,⟨(R u1 Z825 1),(R (R Z5201 u22 22) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1922 u117 117),Z6104,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3105,(R Z6837 u68 68),Z3105,Z3105⟩⟩,⟨⟨Z290,(R (R Z4519 u38 38) u107 107),(R (R Z7578 u28 28) u83 83),Z290⟩,⟨(R Z1126 u118 118),(R Z5395 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2306,Z6360,Z2306,Z2306⟩,⟨Z3376,(R Z6925 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R Z461 u12 12),(R Z4914 u84 84),(R (R Z7737 u28 28) u44 44),(R Z461 u12 12)⟩,⟨Z1461,(R (R (R Z5676 u53 53) u107 107) u117 117),Z1461,Z1461⟩,⟨Z2487,(R Z6560 u28 28),Z2487,Z2487⟩,⟨Z3615,Z7092,Z3615,Z3615⟩⟩,⟨⟨Z689,(R (R Z5065 u22 22) u84 84),Z689,Z689⟩,⟨Z1657,(R (R (R Z5839 u50 50) u53 53) u117 117),Z1657,Z1657⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6744 u44 44) u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3868,Z7240,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4283 u90 90),(R Z7440 u44 44),(R u65 Z34 65)⟩,⟨(R Z913 u84 84),(R Z5240 u22 22),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1977,(R Z6184 u83 83),Z1977,Z1977⟩,⟨(R u126 Z3205 126),(R (R Z6859 u44 44) u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4591 u107 107),(R (R Z7607 u40 40) u83 83),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R (R Z5532 u38 38) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2344,(R Z6408 u83 83),Z2344,Z2344⟩,⟨Z3430,(R (R Z6966 u40 40) u83 83),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z4948 u53 53) u90 90) u117 117),(R Z7757 u28 28),(R u76 Z579 76)⟩,⟨(R u126 Z1535 126),(R (R Z5712 u38 38) u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2507,Z6620,Z2507,Z2507⟩,⟨Z3663,(R Z7129 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z714 7),(R Z5110 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z5960 u68 68),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u56 Z2885 56),(R (R Z6769 u28 28) u68 68),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨(R Z4056 u22 22),(R Z7268 u44 44),(R Z4056 u22 22),(R Z4056 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4383 u106 106),(R Z7471 u99 99),(R u65 Z70 65)⟩,⟨Z982,(R Z5285 u22 22),Z982,Z982⟩,⟨Z2067,Z6236,Z2067,Z2067⟩,⟨Z3260,(R Z6881 u68 68),Z3260,Z3260⟩⟩,⟨⟨(R u7 Z335 7),Z4643,(R Z7646 u28 28),(R u7 Z335 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5568 u53 53) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2411,(R Z6448 u83 83),Z2411,Z2411⟩,⟨Z3498,(R Z7002 u99 99),Z3498,Z3498⟩⟩,⟨⟨Z620,(R (R (R Z5008 u38 38) u53 53) u117 117),(R Z7803 u40 40),Z620⟩,⟨(R u91 Z1584 91),(R (R Z5760 u106 106) u107 107),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2613,(R (R Z6676 u40 40) u44 44),Z2613,Z2613⟩,⟨Z3741,(R (R Z7163 u40 40) u44 44),Z3741,Z3741⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5140 u38 38) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,(R Z5998 u68 68),Z1773,Z1773⟩,⟨(R u121 Z2955 121),(R Z6790 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4107 u53 53) u117 117),(R Z7300 u99 99),(R (R Z4107 u53 53) u117 117),(R (R Z4107 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4434 u107 107),(R Z7517 u40 40),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5355 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6304,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3324,(R Z6897 u44 44),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4695 u53 53) u117 117),(R Z7708 u44 44),(R u1 Z402 1)⟩,⟨(R u91 Z1368 91),(R Z5626 u50 50),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2449 u107 107),(R Z6508 u99 99),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3563,(R Z7048 u40 40),Z3563,Z3563⟩⟩,⟨⟨Z651,Z5035,(R Z7849 u44 44),Z651⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5798 u53 53) u107 107) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2671 56),(R Z6720 u68 68),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3827,Z7193,Z3827,Z3827⟩⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5168 u53 53) u84 84) u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1856,Z6036,Z1856,Z1856⟩,⟨(R u57 Z3029 57),(R (R (R Z6813 u40 40) u68 68) u83 83),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4166 u50 50) u84 84),(R (R Z7355 u28 28) u99 99),(R (R Z4166 u50 50) u84 84),(R (R Z4166 u50 50) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4238 u22 22) u53 53) u117 117),(R (R Z7413 u28 28) u83 83),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R (R Z5206 u22 22) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1954,Z6126,Z1954,Z1954⟩,⟨Z3119,(R (R (R Z6841 u28 28) u68 68) u99 99),Z3119,Z3119⟩⟩,⟨⟨Z294,(R Z4536 u38 38),(R Z7586 u83 83),Z294⟩,⟨(R u7 Z1132 7),(R (R Z5407 u50 50) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6372,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3384,(R Z6939 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4920 u84 84),(R (R Z7743 u28 28) u40 40),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5683 u53 53) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2491,(R Z6576 u99 99),Z2491,Z2491⟩,⟨Z3620,(R (R Z7100 u83 83) u99 99),Z3620,Z3620⟩⟩,⟨⟨Z695,(R (R (R (R Z5069 u22 22) u53 53) u84 84) u117 117),Z695,Z695⟩,⟨(R u1 Z1666 1),(R (R Z5849 u53 53) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2834 56),(R Z6748 u68 68),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3882,Z7246,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4298 u53 53) u90 90) u117 117),(R (R Z7448 u28 28) u40 40),(R u1 Z38 1)⟩,⟨Z918,(R Z5253 u22 22),Z918,Z918⟩,⟨(R u7 Z1995 7),(R Z6196 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3211,(R (R Z6866 u68 68) u99 99),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z322 71),(R Z4602 u107 107),(R (R (R Z7613 u40 40) u83 83) u99 99),(R u71 Z322 71)⟩,⟨Z1182,(R (R Z5542 u106 106) u107 107),Z1182,Z1182⟩,⟨(R u126 Z2377 126),(R Z6418 u83 83),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3446,(R Z6972 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z588 76),Z4979,(R (R Z7762 u28 28) u40 40),(R u76 Z588 76)⟩,⟨(R u126 Z1546 126),(R (R Z5726 u38 38) u50 50),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2541 121),(R (R Z6634 u40 40) u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3670,Z7143,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5121 u50 50) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1751,(R Z5970 u68 68),Z1751,Z1751⟩,⟨(R u57 Z2940 57),(R (R Z6775 u44 44) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4075,(R (R Z7274 u44 44) u99 99),Z4075,Z4075⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4391,(R Z7481 u40 40),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z992 u28 28),(R (R Z5292 u22 22) u50 50),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2077 u120 120),Z6252,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3294 126),Z6885,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4658 u53 53) u117 117),(R (R Z7668 u40 40) u99 99),(R u7 Z340 7)⟩,⟨(R u57 Z1244 57),(R (R Z5582 u53 53) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2417,Z6460,Z2417,Z2417⟩,⟨Z3505,(R (R Z7017 u40 40) u99 99),Z3505,Z3505⟩⟩,⟨⟨Z626,(R (R (R Z5017 u53 53) u106 106) u117 117),(R Z7812 u44 44),Z626⟩,⟨Z1589,(R Z5766 u106 106),Z1589,Z1589⟩,⟨Z2623,(R Z6694 u44 44),Z2623,Z2623⟩,⟨Z3758,(R Z7168 u44 44),Z3758,Z3758⟩⟩,⟨⟨Z774,(R (R Z5147 u38 38) u84 84),Z774,Z774⟩,⟨Z1788,(R Z6006 u68 68),Z1788,Z1788⟩,⟨(R u121 Z2959 121),(R Z6795 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4122 u22 22) u84 84),(R (R Z7325 u83 83) u99 99),(R (R Z4122 u22 22) u84 84),(R (R Z4122 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4455 u53 53) u117 117),(R Z7523 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R (R Z5365 u38 38) u90 90),Z1103,Z1103⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6318,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3335,Z6902,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4713 u53 53) u117 117),(R Z7716 u99 99),(R u65 Z424 65)⟩,⟨(R u91 Z1386 91),(R (R (R Z5639 u50 50) u53 53) u117 117),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2453 u107 107),(R Z6518 u44 44),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3570,(R Z7061 u99 99),Z3570,Z3570⟩⟩,⟨⟨Z657,(R (R (R Z5043 u50 50) u53 53) u117 117),Z657,Z657⟩,⟨Z1640,(R (R (R Z5812 u53 53) u107 107) u117 117),Z1640,Z1640⟩,⟨(R u56 Z2683 56),(R (R Z6727 u44 44) u68 68),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3833,(R Z7198 u44 44),Z3833,Z3833⟩⟩,⟨⟨Z800,(R (R (R Z5174 u53 53) u84 84) u117 117),Z800,Z800⟩,⟨(R (R Z1867 u68 68) u99 99),(R Z6052 u83 83),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R u121 Z3046 121),(R (R Z6817 u68 68) u83 83),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R (R Z4176 u53 53) u84 84) u117 117),(R Z7363 u99 99),(R (R (R Z4176 u53 53) u84 84) u117 117),(R (R (R Z4176 u53 53) u84 84) u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32754 ok32754)
