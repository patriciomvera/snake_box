import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s14168 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 127555698196516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 101717107957927) (lf 3490077) (lf 6443040820)) (node (lf 1433735) (lf 56630687948871) (lf 3424615) (lf 1053947873035206720)) (node (lf 51129505521677) (lf 12765696388745191374922) (lf 918834384642424843) (lf 828750301493461000)) (node (lf 1035927981061849222) (lf 15906726059) (lf 85767678918684) (lf 1044949472692011028))) (node (node (node (lf 10000343173) (lf 1044949473899970598) (lf 10000343173) (lf 10000343173)) (lf 103366643761306) (lf 3424565) (lf 128649974775860)) (node (lf 7674638256168252833928) (lf 129207314768067) (lf 3375485) (lf 126450683084872)) (node (lf 4228112411) (lf 193520556802080) (lf 1035933476472012864) (lf 828759097586614280)) (node (lf 3288686629) (lf 3014736) (lf 125351036878888) (lf 1044928582104989718))) (node (node (node (lf 1630343) (lf 1044949476047454278) (lf 1630343) (lf 1630343)) (lf 106115490054320) (lf 3506497) (lf 981884780768084022)) (node (lf 10537312389) (lf 130305886822541) (lf 85767678558219) (lf 738671711003901972)) (node (lf 88521290514576) (lf 8634112179769926238370) (lf 9060483158) (lf 6272568601973985820684)) (node (lf 1433771) (lf 958517) (lf 5771952168) (lf 765696603209416730))) (node (node (lf 1155085) (lf 15235375299) (lf 3440987) (lf 1026922976333529146)) (node (lf 153933775536136) (lf 14027423888) (lf 102258474123275) (lf 127557308424272)) (node (lf 3557105701) (lf 1892455) (lf 1026906483658653724) (lf 936849886958714892)) (node (lf 3959857203) (lf 3514795) (lf 100062001020980) (lf 891813892027105312)))) (node (node (node (node (lf 1597573) (lf 828755801064947750) (lf 1597573) (lf 1597573)) (lf 101167352135830) (lf 3408169) (lf 981896874993221684)) (node (lf 1140957193) (lf 126457193447558) (lf 3539307) (lf 981896874993221704)) (node (lf 10478164982626875768844) (lf 14698569883) (lf 1026920777309929483) (lf 6272631650169745866760)) (node (lf 26940786663433) (lf 15772442795) (lf 1035913683047874588) (lf 7674566193072293806102))) (node (node (node (lf 11074117765) (lf 891813893100847152) (lf 11074117765) (lf 11074117765)) (lf 12953559197) (lf 3359031) (lf 837769592691966006)) (node (lf 10403094675) (lf 1679437) (lf 3473789) (lf 981896875395989580)) (node (lf 1319071) (lf 1859683) (lf 9060401224) (lf 936849886690279432)) (node (lf 164929965735972) (lf 958547) (lf 100061329932328) (lf 7453367393773962166294))) (node (node (lf 79174032212100) (lf 869298094524989600) (lf 3227975) (lf 8043645209526441345082)) (node (lf 5838921751) (lf 1062962225558880396) (lf 3489988619) (lf 909811795379175450)) (node (lf 2617548835) (lf 13134604253569890156580) (lf 119853210615819) (lf 7674521151578461880332)) (node (lf 401449) (lf 1908921) (lf 126450682888232) (lf 828752502127362080))) (node (node (lf 702640716170477700) (lf 11953832472922519257092) (lf 3408225) (lf 105558888218688)) (node (lf 102815008792731) (lf 1794259) (lf 112155286732811) (lf 6493884492663606050824)) (node (lf 11074289796) (lf 15638257863) (lf 85768349843484) (lf 828747003763834900)) (node (lf 12282388627) (lf 3244303) (lf 981886979388424244) (lf 1044942876427452448)))) (node (node (node (node (lf 1597587) (lf 882806693175001126) (lf 1597587) (lf 1597587)) (lf 12886417590) (lf 3375405) (lf 6443155508)) (node (lf 11879456909) (lf 40136939708425) (lf 3441009) (lf 1053954470104891464)) (node (lf 103914386186381) (lf 6241869901) (lf 981886979388424203) (lf 6494001586253917896712)) (node (lf 1333091880732491784) (lf 15906726117) (lf 981870486714236956) (lf 828752501456273430))) (node (node (node (lf 13221798021) (lf 1044949474571059248) (lf 13221798021) (lf 13221798021)) (lf 1581121) (lf 3506491) (lf 981884780365283382)) (node (lf 12013723795) (lf 44535388872717) (lf 85764591550475) (lf 1026940568519573594)) (node (lf 1318945) (lf 15504023779) (lf 125353386082376) (lf 7674728314962298044424)) (node (lf 164929965686796) (lf 1007699) (lf 102261024309288) (lf 1044949472826228758))) (node (node (lf 106507) (lf 13356277955) (lf 3457357) (lf 102261024423994)) (node (lf 100066162565254) (lf 5302214727) (lf 4832165895) (lf 936836691275677728)) (node (lf 12013838499) (lf 125909316706469) (lf 126452897726560) (lf 828750301761896460)) (node (lf 105564995960976) (lf 1007675) (lf 119852807929896) (lf 7453250305681208459296))) (node (node (lf 81605370723245044590002182) (lf 15369609413) (lf 3514795) (lf 1035933474257174592)) (node (lf 6862900449933387776138) (lf 14698569875) (lf 9328918580) (lf 828743704423596040)) (node (lf 125355399856260) (lf 127008828350631) (lf 819740898920677404) (lf 6272631656766815633428)) (node (lf 1387172460461703204) (lf 3227927) (lf 105558888153140) (lf 6494001601647080685604)))) (node (node (node (node (lf 1409359877) (lf 127555698212902) (lf 1409359877) (lf 1409359877)) (lf 103916399648939) (lf 3506477) (lf 1035947767908483124)) (node (lf 14026940553) (lf 99739700883462732043010058) (lf 3539313) (lf 119853210615880)) (node (lf 846764701413228692) (lf 6241755165) (lf 105562444988480) (lf 7674593206973476683784)) (node (lf 837765199679471754) (lf 1925351) (lf 105557411659816) (lf 1044926383081701398))) (node (node (node (lf 581639) (lf 127556637884486) (lf 581639) (lf 581639)) (lf 175926222913568) (lf 3375425) (lf 8043699250522946633782)) (node (lf 7748434236364146507923) (lf 130306155323595) (lf 864776894657298443) (lf 720652914045222924)) (node (lf 4362346513) (lf 15772475619) (lf 112156629106699) (lf 1044949471886704648)) (node (lf 4228243495) (lf 1859763) (lf 105559559241768) (lf 7453223280784909303834))) (node (node (lf 1155211) (lf 13624729795) (lf 3408215) (lf 918836585008037946)) (node (lf 2214764553) (lf 6510223437) (lf 9060401192) (lf 101166881873968)) (node (lf 15235080355) (lf 1062977070778040484) (lf 864776894657396764) (lf 7453250294686092181516)) (node (lf 105564995960976) (lf 1933500) (lf 125351037239336) (lf 7305703374689027883040))) (node (node (lf 1433745) (lf 1026932878448541828) (lf 3424613) (lf 918839883542921280)) (node (lf 18143888236565) (lf 14094467220) (lf 128652189450292) (lf 7305586267904576503816)) (node (lf 88858040197222780681601030) (lf 1925227) (lf 864776896133988380) (lf 7453250299084138692628)) (node (lf 1499191) (lf 3195163) (lf 1053947873035026484) (lf 828759099465662500))))) (node (node (node (node (node (lf 1106053) (lf 1044942876695887908) (lf 1106053) (lf 1106053)) (lf 101717107957911) (lf 3522845) (lf 125351037042740)) (node (lf 1433759) (lf 98530627489893313900199942) (lf 3359083) (lf 981890278326222912)) (node (lf 10478164982626875818004) (lf 12765696388745191309338) (lf 981884780365135883) (lf 7674566185375712411656)) (node (lf 1035927981531652230) (lf 130307900334283) (lf 981870486714122268) (lf 6272586621870053474326))) (node (node (node (lf 11074084997) (lf 1044931881982099498) (lf 11074084997) (lf 11074084997)) (lf 102816283967642) (lf 3473717) (lf 1053967664244621364)) (node (lf 1543675923) (lf 981896882577490058) (lf 3391869) (lf 128649974775880)) (node (lf 4228112407) (lf 1585320401323032608) (lf 1053947873035026443) (lf 1044931879700398088)) (node (lf 3288686605) (lf 3014704) (lf 128649974415400) (lf 828759098526138390))) (node (node (lf 1122313) (lf 106115490054304) (lf 3522881) (lf 1035927976699232310)) (node (lf 85771907383428) (lf 1062963875027697860) (lf 981870486713761803) (lf 738672810515529750)) (node (lf 105563922088092) (lf 1876069) (lf 6443155467) (lf 6493929530858903093260)) (node (lf 1433767) (lf 7986798679) (lf 119852807815208) (lf 7453250302382673575962))) (node (node (lf 5167620109) (lf 8338874188302428700867) (lf 3473755) (lf 1035930175722487866)) (node (lf 1269787) (lf 1712272) (lf 105557411659787) (lf 127557308473424)) (node (lf 6778331173) (lf 1612353544697692198) (lf 85766739230748) (lf 828744804740546580)) (node (lf 3959873587) (lf 3227913) (lf 1026920777309929524) (lf 909828290536620064)))) (node (node (node (node (lf 1335431) (lf 828759099599880230) (lf 1335431) (lf 1335431)) (lf 101167352037526) (lf 3424553) (lf 112156629106740)) (node (lf 5435957257) (lf 15436669062) (lf 3285391) (lf 112156629106760)) (node (lf 88521223397525) (lf 14698504347) (lf 102259413696519) (lf 6493992579054663139336)) (node (lf 26940786647049) (lf 15772246187) (lf 1053928081825792028) (lf 1044923084546768918))) (node (node (node (lf 13221601413) (lf 936849889374634032) (lf 13221601413) (lf 13221601413)) (lf 35738356244535) (lf 3359035) (lf 864791188845625398)) (node (lf 12013707411) (lf 44535388921925) (lf 3506557) (lf 8486484170782192386124)) (node (lf 10671579287) (lf 6913040483) (lf 9060483144) (lf 127555697967112)) (node (lf 1351106279309082636) (lf 958515) (lf 981884780365135912) (lf 7674728322658879438870))) (node (node (lf 9195012228) (lf 4765294659) (lf 3424585) (lf 864793389479493690)) (node (lf 84023517546408279781031942) (lf 1062963875027648652) (lf 100064618266664) (lf 936833393143447578)) (node (lf 2886000675) (lf 1603345245796859940) (lf 1026940568519524363) (lf 6272586616372495335436)) (node (lf 532529) (lf 1900728) (lf 128649974579240) (lf 1044925284241145888))) (node (node (lf 918813498284261508) (lf 97926681079912863791333380) (lf 3440993) (lf 981890277923422272)) (node (lf 120407060603027) (lf 1728707) (lf 5771788299) (lf 7231754255613330292744)) (node (lf 15302172834) (lf 15638257831) (lf 1026906483658752028) (lf 828750302298767380)) (node (lf 12550824099) (lf 3260687) (lf 102261024309300) (lf 1044943975939096608)))) (node (node (node (node (lf 1597603) (lf 891813892429758502) (lf 1597603) (lf 1597603)) (lf 1531963) (lf 3391789) (lf 128649974693940)) (node (lf 14026940557) (lf 44535120453641) (lf 3457393) (lf 6443155528)) (node (lf 88521223348365) (lf 6241869853) (lf 1026922976333217803) (lf 828753600028393480)) (node (lf 1400875) (lf 15906726093) (lf 981870487116922908) (lf 7674584207470803320854))) (node (node (node (lf 73735) (lf 891820490707484740) (lf 73735) (lf 73735)) (lf 35738356162593) (lf 3522875) (lf 100062001168438)) (node (lf 14161207443) (lf 12249052440094493458444) (lf 85765396856843) (lf 1035947767908532314)) (node (lf 4362346525) (lf 15772459235) (lf 126452897726536) (lf 1044942874816839688)) (node (lf 4228259887) (lf 1007667) (lf 105557948629032) (lf 6272613645666841002010))) (node (node (lf 221195) (lf 13624713411) (lf 3490125) (lf 1026922976333332538)) (node (lf 2214780949) (lf 1712209) (lf 9060286504) (lf 127554355683364)) (node (lf 15235063971) (lf 130307766132933) (lf 128649974775819) (lf 1044923083875680268)) (node (lf 12886352046) (lf 1007709) (lf 6443155496) (lf 1044928582776078368))) (node (node (lf 1187979) (lf 13758931077) (lf 3539297) (lf 1053947873035092032)) (node (lf 8043492070650799079562) (lf 1728709) (lf 125351036878859) (lf 7674512142180183867400)) (node (lf 15302172804) (lf 1044962122311188646) (lf 8043600157037493141532) (lf 6493992585651732906004)) (node (lf 1387172460461703188) (lf 3408153) (lf 981890277923356724) (lf 828753601907441700)))) (node (node (node (node (lf 4630618117) (lf 7305793449980110340134) (lf 4630618117) (lf 4630618117)) (lf 102816351084699) (lf 3522861) (lf 1053962166686400564)) (node (lf 11879587985) (lf 99740291179273090748661770) (lf 3252619) (lf 1035947767908483144)) (node (lf 846764701413228684) (lf 1794207) (lf 105562176667712) (lf 1044926382142177288)) (node (lf 1053937981793255562) (lf 1925295) (lf 4832264232) (lf 6494019608349008805910))) (node (node (node (lf 1122439) (lf 127557308973136) (lf 1122439) (lf 1122439)) (lf 106115557171361) (lf 3408193) (lf 918834385984782390)) (node (lf 1220629) (lf 112713566560397) (lf 85770967253020) (lf 720652914447876108)) (node (lf 6510092321) (lf 15504007363) (lf 1026932871938015243) (lf 828743704692031500)) (node (lf 11879702695) (lf 1728691) (lf 1026926274868150312) (lf 828753601236353050))) (node (node (lf 1269899) (lf 14161600707) (lf 3424599) (lf 102261024538682)) (node (lf 153933775552532) (lf 6510223433) (lf 9060483112) (lf 936845487368699952)) (node (lf 12013887651) (lf 1044961022799544484) (lf 85766739132444) (lf 1044928581433901068)) (node (lf 12886352016) (lf 3195139) (lf 128649974775848) (lf 1044931881311010848))) (node (node (lf 1302667) (lf 1630279) (lf 3457381) (lf 981890277923536960)) (node (lf 18143888236557) (lf 1540295949585891398) (lf 837769590141796363) (lf 7674521149379438624776)) (node (lf 88859811120685952352403462) (lf 1630370142498865194) (lf 8043645193033766928412) (lf 891813891221798932)) (node (lf 34638307581975) (lf 3375389) (lf 112155286896692) (lf 1044931881579446308))))) (node (node (node (node (node (lf 1204357) (lf 1044943976207532068) (lf 1204357) (lf 1204357)) (lf 101717107859607) (lf 3227943) (lf 126450682888244)) (node (lf 783713206245867654) (lf 98531217785703672605851654) (lf 3391851) (lf 8412697187890150195264)) (node (lf 10478164982626875817996) (lf 104576584816600607743361050) (lf 100064618610742) (lf 1044923083607244808)) (node (lf 26940786663461) (lf 130307900137643) (lf 85768350007324) (lf 828747003898052630))) (node (node (node (lf 13221568645) (lf 101166881423408) (lf 13221568645) (lf 13221568645)) (lf 12953559227) (lf 3506485) (lf 1053968763756265524)) (node (lf 1812111379) (lf 1053954476615417994) (lf 3416479) (lf 1053968763756265544)) (node (lf 10805829787) (lf 193520556703776) (lf 112159246352456) (lf 882806691161735176)) (node (lf 2885984269) (lf 24696717360) (lf 864791188308672552) (lf 891813891356016662))) (node (node (lf 4899282953) (lf 106115489988768) (lf 3547567) (lf 864793387868880954)) (node (lf 1237015) (lf 936861435992506508) (lf 85768349646859) (lf 127553416159254)) (node (lf 105563922088080) (lf 1603345245797105732) (lf 125351037157387) (lf 7231799293808627335180)) (node (lf 1450033) (lf 7986798647) (lf 6443040808) (lf 7453277323980437848090))) (node (node (lf 81000833945388945089052676) (lf 1613893) (lf 3539291) (lf 1053944574500405306)) (node (lf 85231410240267290920763402) (lf 1728595) (lf 9060286516) (lf 6051162634893771505672)) (node (lf 55528894308389) (lf 128108608643271) (lf 918820090991247388) (lf 7674521155976508391444)) (node (lf 12550856883) (lf 3244301) (lf 1053942375476805684) (lf 936849888300892192)))) (node (node (node (node (lf 1204363) (lf 1044931881713664038) (lf 1204363) (lf 1204363)) (lf 100617260679318) (lf 3457321) (lf 1053954470104891444)) (node (lf 9731940489) (lf 126457193447558) (lf 3375473) (lf 1026932871938015304)) (node (lf 88521223397517) (lf 120410617757850) (lf 102259413696523) (lf 828752500516749320)) (node (lf 1333091880732508196) (lf 129207851638955) (lf 8043699236229295472668) (lf 6272631657866327261206))) (node (node (node (lf 11074183301) (lf 127555698294832) (lf 11074183301) (lf 11074183301)) (lf 34638576148511) (lf 3440955) (lf 918834384642572342)) (node (lf 14161191059) (lf 44535388921869) (lf 3539325) (lf 1035940071327137868)) (node (lf 1302683) (lf 7181475939) (lf 6443040779) (lf 127552476135432)) (node (lf 164929965735948) (lf 1007735) (lf 100062001020968) (lf 1044943975268007958))) (node (node (lf 9664798854) (lf 5033730115) (lf 3244363) (lf 918836583665827898)) (node (lf 86871553228934) (lf 5436465227) (lf 105562176487464) (lf 738678308073668640)) (node (lf 11208532131) (lf 128108474425541) (lf 1053962166686400523) (lf 828747003226963980)) (node (lf 4362477609) (lf 1007723) (lf 981896874993221672) (lf 828753601639006240))) (node (node (lf 918820095555379338) (lf 13758931139) (lf 3473761) (lf 105559559307328)) (node (lf 120409073885339) (lf 1728659) (lf 119852807651339) (lf 7453115184498247565320)) (node (lf 125355399856260) (lf 15504007367) (lf 1053928081825628188) (lf 7674566191972782178324)) (node (lf 12550824083) (lf 3293455) (lf 1053944574500094004) (lf 1044946174962384928)))) (node (node (node (node (lf 7158066364012550996100) (lf 909828290939273254) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 34638576050203) (lf 3440941) (lf 119853210615860)) (node (lf 10805715081) (lf 44535120437257) (lf 3482023) (lf 126450683002952)) (node (lf 103914654638221) (lf 6510321741) (lf 1053944574500093963) (lf 7231871349203642138632)) (node (lf 7181131819) (lf 15906676941) (lf 8412697168098940895260) (lf 1044925283570057238))) (node (node (node (lf 188423) (lf 936856486981271620) (lf 188423) (lf 188423)) (lf 175926223028272) (lf 3277119) (lf 1035927976699035702)) (node (lf 12013756563) (lf 12249052438445024641036) (lf 819740897712504843) (lf 8634103167064992415834)) (node (lf 6509830173) (lf 15369789635) (lf 112155958018059) (lf 1044943974328483848)) (node (lf 3154468903) (lf 811059) (lf 105558888153128) (lf 828750302701420570))) (node (node (lf 352267) (lf 14161584323) (lf 3539277) (lf 1035930175722291258)) (node (lf 1543675913) (lf 53331750395977) (lf 4832165899) (lf 127554489901094)) (node (lf 11476983971) (lf 128108474179749) (lf 1053967664244621323) (lf 1044925282898968588)) (node (lf 11879694480) (lf 208915397509212) (lf 119853210615848) (lf 828759099197227040))) (node (node (lf 1187975) (lf 125907840311429) (lf 3375461) (lf 918839882871832640)) (node (lf 8043618172539877081226) (lf 1728661) (lf 128651921014836) (lf 1044916486537379848)) (node (lf 1368103) (lf 15638257893) (lf 837755297430192156) (lf 828753600833699860)) (node (lf 11363716796102272647188) (lf 3490073) (lf 105559559241780) (lf 1044926384021225508)))) (node (node (node (node (lf 2483200005) (lf 7674728331454972461094) (lf 2483200005) (lf 2483200005)) (lf 103366643826858) (lf 3375413) (lf 125351037239348)) (node (lf 14027071633) (lf 129206375243971) (lf 3449251) (lf 1053962166686400584)) (node (lf 846763051944411276) (lf 1786014) (lf 105559559241739) (lf 6494019600652427411464)) (node (lf 1053944579064422538) (lf 1892527) (lf 119852807651368) (lf 7453250300183650320406))) (node (node (node (lf 1237127) (lf 1044943978355015748) (lf 1237127) (lf 1237127)) (lf 106115557105825) (lf 3440961) (lf 981884780365398070)) (node (lf 3557007381) (lf 130305886871693) (lf 85766739034123) (lf 909804098797781004)) (node (lf 106113677910173) (lf 15772442819) (lf 1053954470104891403) (lf 1044916486805815308)) (node (lf 1450159) (lf 15168323762) (lf 1035933474257109032) (lf 7453232287984164061210))) (node (node (lf 1400971) (lf 15235342531) (lf 3359067) (lf 8412697184591615311930)) (node (lf 153933104447496) (lf 53331750363153) (lf 6442778635) (lf 127555160940592)) (node (lf 15235113123) (lf 1062975421309026468) (lf 981870486713860124) (lf 828759097855049740)) (node (lf 1466419) (lf 3318163) (lf 100060390408244) (lf 101165807681568))) (node (node (lf 1433739) (lf 47833655337027) (lf 3539301) (lf 105559559422016)) (node (lf 15944730714125) (lf 1540295949585891350) (lf 864791193073483830) (lf 1044917586049024008)) (node (lf 819750800901554310) (lf 1630370142498668586) (lf 864776896805077020) (lf 936849887495585812)) (node (lf 11437512784544503578646) (lf 3440925) (lf 5771952180) (lf 891813892295540772))))) (node (node (node (node (node (lf 1335429) (lf 1044949473765752868) (lf 1335429) (lf 1335429)) (lf 101167352135846) (lf 3309863) (lf 128649974579252)) (node (lf 1187857) (lf 13356253318) (lf 3457387) (lf 8486484164185122619456)) (node (lf 10478164980977407000588) (lf 14698569931) (lf 100062001020939) (lf 6125057697579801018376)) (node (lf 22542605918217) (lf 15772442827) (lf 1026906483658915868) (lf 828750302432985110))) (node (node (node (lf 10000375941) (lf 882806693846089776) (lf 10000375941) (lf 10000375941)) (lf 12685107357) (lf 3522869) (lf 837769591081353270)) (node (lf 10134659219) (lf 1053962173196812426) (lf 3441021) (lf 981896874993303628)) (node (lf 10805829783) (lf 1585320401323032608) (lf 112155286896651) (lf 891813890416492552)) (node (lf 3288637453) (lf 24696717360) (lf 100060390408232) (lf 936849887629803542))) (node (node (lf 79791760605864921497911300) (lf 106115221553312) (lf 3227973) (lf 864793388808405050)) (node (lf 5838725143) (lf 1062963875027697804) (lf 1053928081825431563) (lf 765696607303057434)) (node (lf 105563922071696) (lf 1603345245797105700) (lf 128649974693899) (lf 7453160222693544607756)) (node (lf 4362477609) (lf 7986667575) (lf 125351037042728) (lf 909811792090742810))) (node (node (lf 112710479126669) (lf 55530505183301) (lf 3375457) (lf 918839882200711232)) (node (lf 87421711769747) (lf 6107619411) (lf 4832264203) (lf 6272523563778688778248)) (node (lf 6778429477) (lf 128108608643239) (lf 981870486713958428) (lf 1044917586854330388)) (node (lf 12282388643) (lf 3211535) (lf 102259413696564) (lf 127555698163744)))) (node (node (node (node (lf 1335443) (lf 101166210334758) (lf 1335443) (lf 1335443)) (lf 12953526455) (lf 3522857) (lf 119852807929908)) (node (lf 10805715085) (lf 44535120453701) (lf 3408241) (lf 1035940071326974024)) (node (lf 86322065875085) (lf 6510321755) (lf 102260353220619) (lf 1044925282630533128)) (node (lf 1333091880732508168) (lf 1062978719843958954) (lf 918820092333621276) (lf 6493992586751244533782))) (node (node (node (lf 13221666949) (lf 1044943977012838448) (lf 13221666949) (lf 13221666949)) (lf 11732412989545260630046) (lf 3473723) (lf 100061330079798)) (node (lf 10403111059) (lf 42336231399437) (lf 3383707) (lf 119853210615894)) (node (lf 1302679) (lf 7181492323) (lf 9328918600) (lf 7453367386077380771848)) (node (lf 164929563033612) (lf 1007715) (lf 102259413696552) (lf 7674755344256643710998))) (node (node (lf 1138699) (lf 5033746499) (lf 3342667) (lf 102260353335354)) (node (lf 100065692762246) (lf 5436465223) (lf 105557411561483) (lf 792721503602212896)) (node (lf 11476967587) (lf 128108474425509) (lf 125351037239307) (lf 7453178237092054122508)) (node (lf 4362477585) (lf 1007707) (lf 112156629106728) (lf 1044926383752790048))) (node (node (lf 918820095354028164) (lf 15369543875) (lf 3490145) (lf 1026926274868215872)) (node (lf 120409073868947) (lf 14698569923) (lf 119856096297012) (lf 7674476113383164837896)) (node (lf 125355399856260) (lf 15504007335) (lf 7084369465202851627036) (lf 1044923084412551188)) (node (lf 837769598262853778) (lf 3326223) (lf 105557948629044) (lf 1044949473497317408)))) (node (node (node (node (lf 872488965) (lf 936849888703545382) (lf 872488965) (lf 872488965)) (lf 11585104749883086422042) (lf 3457325) (lf 1026940568519524404)) (node (lf 11879456905) (lf 1477224663142154248) (lf 3506545) (lf 128649974693960)) (node (lf 720662262378037388) (lf 6510321693) (lf 105562176553024) (lf 7305658325498614562824)) (node (lf 129205167022243) (lf 130307833233612) (lf 1026906483659112476) (lf 828753600967917590))) (node (node (node (lf 319495) (lf 936857586492899398) (lf 319495) (lf 319495)) (lf 175926223028256) (lf 3350935) (lf 1053942375476953142)) (node (lf 14161240211) (lf 114912724082885) (lf 837755296490422283) (lf 693631316683603980)) (node (lf 53330676293661) (lf 15369789603) (lf 981896874993221643) (lf 7674755336560062316552)) (node (lf 4228243499) (lf 1859795) (lf 981890277923356712) (lf 7453205266386399789082))) (node (node (lf 614411) (lf 15235326147) (lf 3359063) (lf 1053944574500208698)) (node (lf 2214780937) (lf 5436448841) (lf 9328721960) (lf 936842188833816618)) (node (lf 12013854883) (lf 1062977070778040516) (lf 85765396955164) (lf 828753600296828940)) (node (lf 105564995960976) (lf 1941693) (lf 1026940568519524392) (lf 7231916398394055458848))) (node (node (lf 1302673) (lf 15369543813) (lf 3391845) (lf 8043699256020504772672)) (node (lf 1286173) (lf 1613973) (lf 128649974415371) (lf 828744803935240200)) (node (lf 56628540153895) (lf 15638249700) (lf 864776895194464284) (lf 6494019607249497178132)) (node (lf 1387172460461588500) (lf 3522841) (lf 1026926274868150324) (lf 1044928583044513828)))) (node (node (node (node (lf 9463472261) (lf 7674737338654227218470) (lf 9463472261) (lf 9463472261)) (lf 103366643826842) (lf 3391797) (lf 126450683084852)) (node (lf 14027202705) (lf 129207314784459) (lf 3219847) (lf 125351037239368)) (node (lf 846764701413179532) (lf 193520556802128) (lf 1026926274868150283) (lf 1044928581165465608)) (node (lf 1053944578863022218) (lf 15705358510) (lf 6442876968) (lf 7674611229068567592982))) (node (node (node (lf 1368199) (lf 1044949475913236548) (lf 1368199) (lf 1368199)) (lf 106115288670369) (lf 3473729) (lf 100062001283126)) (node (lf 10537312403) (lf 130306155323589) (lf 85771235688476) (lf 675621316220600340)) (node (lf 106113677893777) (lf 15772442787) (lf 119852807929867) (lf 6051207673089068548108)) (node (lf 11745452199) (lf 958565) (lf 112155286896680) (lf 6494019610548032061466))) (node (node (lf 1663115) (lf 14161633475) (lf 3391835) (lf 8486484160886587736122)) (node (lf 153933775552520) (lf 1712332) (lf 126452897726504) (lf 15570264126)) (node (lf 1351717) (lf 1062977070777794724) (lf 85768349745180) (lf 1044931879968833548)) (node (lf 3691421747) (lf 3482023) (lf 981884780365135924) (lf 882806692772347936))) (node (node (lf 1302663) (lf 56630687899719) (lf 3359079) (lf 1026926274868330560)) (node (lf 18143888187405) (lf 1794139) (lf 100064618414134) (lf 6493974564656153624584)) (node (lf 1035923583015338118) (lf 13355992207350703931434) (lf 918820090991411228) (lf 1044943975133790228)) (node (lf 11437512780695877238806) (lf 3473693) (lf 119852807815220) (lf 936849888569327652))))))
set_option maxRecDepth 524288 in
private def p14168 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x75441544cb89b2032426549178312061c3fc491589fe05dc2994913808200fc233c33106e5115e22b8466922301d4171490f807e00f41054439800e05f211bc439046d04ae09580cc921b0094025490b83121f3a07ac30901e924260ab817c836b089c1ec417b836a05ea483c38704c3098415249058042012a481c3b503e924061eb811b0232009c03548cb9196215a47fc29f059123f6015806e91e307141d14825878223c23d5c47109211e8e3d1880b03f620923a2c7ab0e920aac3a247ab855a0abc3d548d791ae0c823b4c76b0ed203ec39d48fb868e23e623d842291ef077c05e81f291eb077c0f948f380b2016c08e48f187ea1212477c32d068d23b6475807b063907f61e381fc91d7017c02d889c91d312a41ef83a091cf0f4422242c785c60b1a472c1e1084101f603e807303a9238e1ef84a891c306fc0aa817e82bb00ac035415b82b605741de48df829a05fa46ec02703b5236e04d88d98252021246bc46f0955235619d83bc83b7024403541d383b601e40e948d390c610f2468c1e50439233e195834688eb11fc23a48cd815203c2465c1c110b5232625483df074d231e0ef842703e1231617482f8918703b408e48c185d209c417c48bf8942120c1be48bd880212aa45dc469063d22e606082f8866f0cdc19a8014916f014402a88b5839606b2459c417085d22c622a841b035d22be24384a8915b10ac1fd48ab844a0f62454c1e1042d229e0a7819a8567015c02882b286f7015c02a837a85670b64159437b865a0dea452c059011e0212145c3090515213e04b8025109d228e0548125021603c242bc39110ad228604f81d4910f0cfc443489f85fe0c7244ec2e90619076604d81d886830d041de425d840606de12e825b0779039602a81b701c908f611e83d89137049c0664899805a0dfc44bc00f018522561c9838e91270e4c4264891800a213a447c33306ad22360de81d48507092c141485786660e3a11ac1f1083e10ec11a44af84a20a1a256c01304f112960a98170850b092c14244a387260f6212bc3d5088608da12ac25704aa0ef224ec021109d125622984aa814f029c0664481805a215a1bfc02d02d1011e019804686fb0f341be437b879a0dfa1a4c3cd06f50c0e1e7830282f30efc1a44037806e05e2142c03905090a6e02b829a850700e4141417b806e05ea14cc05705310196028806483eb0f040fa41f3878207ca0fbc3c103ed07c61e081f0860b0f3c182421787a2085a1a5c3bf06950d161df8344868f0efc1a34479893a120222dc49d08b5112e24e844a881712742054471893a11e2222c4a50945104e2528412888711142214433888a10ca213c445084d106e222841a881f11142074403888a100a1fbc44507ed11be238846e88a711c4229440188e21002243c495090d114624a845088f7125423d4483895e120a23fc4af08fd0f5625683d4895712ac1ea44a389460f52254c4a907a9129e25383d4890b0f04242486180ba218242fc05d10bd2166016885890b7017442d484b813a0b8a151c05f054501be02c806e80d70164035417d807e05f2152c05f0549060601f818082ff00fc0bf4183807e060a0ccc05d0331066e02e819a90930174424419f80ba067a423c05d1095013601d804c80db016403640cd807a0332145c05b108d03ce02d80f281e3016c078425980820a2a024c259050d008e0118048911700940a34889872a0f62443c33d002922162118417892a105a441c39502d9113e09380d1807a0342034c05900d1007e00f808d109d10de0948140851b010414643eb886e113a0cec05d033901c61f580709103126422284430471122e04d8140886b08cc2bb43e980e20fa41f1804687df0fbc03843e780ee020c0ea43db891610d20ecc08303b10006000807107ce0f6a43fc0a70935033e01e80ce893700f409780cc888f126c22343f9829e05a2072c21500e20fe4072487d838e08e243dc09103a121e6138835c881b108c24a840c90ef00f405380ce88bf129422f449f86ea0d621f6c3ed00e1124e1e081e103e512160f081f0880f023c20344058046012a1f8c49b08090f8e24d83e2819700d403883f1019510ae257842a8893126c22443f187e2126c1f4440780b2044c24943f987f20f9e24f83e6854f017c15343dd87ba101a0b9c4a5090905ae0b5800702e5124e013806887bf0f7c24942898082094414448538012004c0b444a189420f5207ac05b01e90566429842a82af055c0ac83bc90eb0c5c09a832090e7019c165441f894a107a438c3c304fe0bea434c3d5064621a4251486f82a60052436c14f005205b2435c13b046d10e621c8429895e10a2434c4a508d1214e257841c884307cc1fac3d510a610820fec0c903f90f861f083f488bb12bc22e4457895e115a433c21f044207ac0cd486587fa218e24e842090c305740e0819a839f0f1c06482fc8273073c09c823890bf06fc0cd42c3872a09c4161485d87260a7c161485b829e0662025c03b0095216605580c290af030c007816e90ab01dc18e436586ca0ef2429c49d094d054e0a8815307790a1e020828690a304a418e4147812a213a0a1c14700ee050a024c03b012e0122427c03b0091213611483d890970e040cec1c1033921260aa819888ef129423b4847816e03ca422c1cb074d0c0618783cf05ce0c02421c1cb0351) (ReplayFast.packedGroup 6 0x55410e4557821e0be22aac5550ad20c4c30a4555861e0c5c2b345538aa619e418886828aa70c3c18a86768aa315ec187857c8a8305842ec453d91f607da29dc53b0c160c642b4453b862a0c5c2b2453785d214ce0188531805a0be2291c1e50779148609d88688a3f059c28ac1df03e1144e46383d489ef08940404257826e095a279c1e511a913a645682b4899b09cc45c4441888208e222fc45f1175120e241848c898f0dd42334495917a0422127c375049d12261e4870088c7218c0fb445d810605120acc8a902b2121222ac1250109114e09b810288a30f441e685ec81cb0484072441987721482095c2d3099902be057812a8713089410f4385825a03d21bec12d05150c161c48860837f06fc42442bd861e0c5429b42b3870a0af4159806b00120a9215ac05300aa22a2159c0790336004c152409183820212036c1ab00da114c228845508060df4029805701220c0c2a682b3098e0ad4236848905520f04029805105b20c8c2548131060a1adc48080930d950ace0298051017a041a048c37d0912118c22882b280db06ac24a83cf09d206ac24a845d0832122415483d700ae014418583050d7a01b40478091048913a61c8805100aa152c0b388b108a50c161be848901da0c14159449583560f0424a81ab08a712241be82b28833114c45b837d0832122222ec05300ae015436483850d8d114e1be84890a460e4422e84198832114c159430588aa114420d830485670acc15a445d80a20154172851e88230f041e884a8860b0f0425483d10a2a0e4402880550a260b960b381ae856b122402b805100aa154c1c8854f02ce06bc20a84110832218c22e8453056a099417282f9017607da172c05300ae0b9417483050a9113260a6817c86fb0f341e0837c89130f0402b805509120e441ca853d079a22fa244c489078214ec1c98555079a0df6457837c891301540288167035e1054431841b078207c41d983d4869705941a342678262071412441ab8356072426441ab8992122427b8391072606ac27984e9082a058c238834b04ce139a0d5c05100aa0e442798163035514ae20981ac8913014402a837d0912106c0d6437d80ae01541be452982c6233a292c1bb0305148643082228a370ccc1c8835882f707041c5839e8297052c0bd44cd8526133228bc7ab074503d605b80f48a0b04b4466415582aa217a0b6c03102d913fe04a804c89fb13f40b081630ad513f62b081670aad1396015806889b7025c02644d980960024143444188de1102269c1cb0471133641e82951081045608a83d889770d5c14cc3b705f1093e198835683a323e41a5416f8e6e0abc377408183ca087a03fc9190e3501d620f81f680830a4441a403d849e0a62001c07f00ea00ec040800300820f2401e814503a20a4c147872505ee05ba0e8c3c9123500fe2658726807b01041e4803f007a082c03f800300ea051402083c9007e00f448884ff0f9a1e1c0fd87dc808301fc0018075028a00fc02081d10976035c06a851709ca134c0b081f7083e10ec48582388977010403f800300ea0514488803d0f15074603f800300ea051426d804100062442020c07f000601d40a28081008200fc01e84cd09b6074426c80c909fa12ec26fc3730772083226cc03d00761bf2266c041007a0a4c3d680d70fd512ee03f8075028a010426684bb09b2137c438827f0fd512ee03f8075028a011426d813b03a212ec2a844db80761c1225dc041007612ea266c0410076133428d8521008a12ee13f873482df00f401d89248007000c1e4890f00060f2404084db02de0a4c14a8041007a1e9441980d505ee1dea0b7c0030792020429584ff0a520324282816f0a6212ec11483d90a660b64292453389ca00f444181670f2112ee295807f00ea00f40a084bb026a1e1a282c03f007a1e5a26dc00309b613fc282852889b7000c1e4808105b6136a282c0c9079200f401d86f689b714142a0803d0076032437b44cb85260a54419416f922a24c426d40038006002e10783ca8007020401e803b0a660f2c3cc82930dfa132c01e8799052600ec37e828f0e6600fc38d800300162084489816f0e1e0bdc0c286f50e46034c11f8704904300ec3cc803f052624a438d4799808200ec39a8041007a011448e87ac8a6713fc01e8821007e1e64272803d0006002c26981770a66244c298816f02ca1e52498c2db09a508d60ef8234922b0dd448a892985b624a2497c165125924561ba8914925b233c495c8f903e109a61258268925314140bb8550924b1dac49286f1007a00ec493c0d30ded249601e876b00761c023b5c76b01ae03643b1476b8ed603543c346f38df6034c3794923828a08a40a0487189b604ec266445788ae21c248cc1850e45220e001800b110513f6282813b09f92446295813b0a2d1d9606b80d90ec907462a0813b0a35020648c83c9007a020410781d11222132c3d8491d841e132a0e8c91907920204107807505c60742410c0c90a51074601d8003001624740b789130e7200fc02284ff0a6605dc410408180ea248c171808100ea00fc492882103120744418492580761ce2491c07f00ea051426d84cd027624443f74921844a091248fc46f0649247601f803b0e7220840c388069237010401e803b0f4a1c9c06b87e09233020403a803f007a00ec17187a7102e1ca448784cb0312)) (q (ReplayFast.packedGroup 6 0x25ce06480da83eb07840fa49718f9a1e5c06b871292df0d4c1bb496d817a22a24a0c3930369246e18a88c985b22322481c137110123d60bb880a8f1f0e443c744a782ca129a46cc2250481129e1e084a6868f059c1a347a982ce11dc20f891a81eb047c08b822701e907460f081d08f370ccc44a83950f1e23fc0a7802912811cc61b5895c81e304b4078472f8e620ab4397478d8e8a1ea2030c0610e7e1e340d3879a836f06dc14347538ca204ec32243f3832a2082157c753055e1fa206dc0bd01b60fcc47a453d82ca14f23adc2d907410d1e23b841f12060d1a210c0bd08411d5600880090185069602f88d8834306943af875503421d6a4a5c7a70efa035439447ab825a0c7235dc3bb04111ae60578208892b1ae435d8494868b0cac1d087ab06890fd61fa857c867f005419f8197112b0a7c44a494180d201e4049885d033522861c985ec8fef08a412241a58fee208c0d287fa8fef069c0d187f6850b0b3c14782848f1f0ccc1ae473d837a228204fc09f0e7902de1c5819e816b02d405b837186e20ef21b7c36f07791da60aa82228e7b06f4042473b8e7a0f2439d4283851e0a0a1f4c07705c50b36257828704b7096c17c429b81160fa2126c2cd049a0a6a3a1c0b1128100ee01d809701090ade15b86b6811302243b4473f8e7e06940d087428e7f1cfc0d1878e8ee7200440c81870e5505a60b4816a8abf258c03f45598abe04ec09a85588abf16e4099855e8b7702d407845998b32059c2dd444182761104190470b85260a3c3994349862a0d22374c2d9064d0b261ca82c880b3016402d896a859309c416446e7834a068c3b94257862e095a372c6e70e161b940d086e88e17068c0d2870a8e3b017402d8709844a0882373c6e70e12069c38e4927802600440f7429984e20a6443c45518aa20c5c1898682901b017402f88568f6b05d41b145418b3e058c30e43b582ce15020f8c3b503e11d460ca8216831b10340c6447f844a1d421e2c1df078a05dc33b836308fe10723a8c94b124d1be60b188ee895b14141864357800e12b20c5c33103130e54138835682bb045407ec2c102b901fe01a807f0e1d00d601a8189030e1fea01ac7f503162032019c033006a00e437c40f987ae046a044c08901fa03e23a6c39506bd022607f80f8808f022402340f98ea203e43a640fd81fa1ed22f1c16302c2178a0bfc15702fd02b605680c292d708a408d496982b60662079c2ff01e51d9e06b876692cb00144b24967825e03423a5c05500a61d2a4b2c01104f10956009801104a9258e04c82e2893f0cc424f46ef8dde049c08c496181a2033c03b889092bf0a7c186495d8386060a4adc31711ad09861db82610619219e113822100ba06d41c98866824b049407843e980660fa20c0c15703012566148883e92af0354069870492ab0a641ae4879872a21e247fc39311fd254e1df88d692a30efc222494f813a02124a6c243129709044a4c1bd11b5249e11282428593016402f82c88ed70cd4137835688bb01e422e41a9832a06a2378c76b0e02249c378445f861e117a4a3c26f05d60be2151c03106ad097e0a7819e82d30ee40a8816881cf097c15140b981ce046409380b8928b0a941864939927a0ef2290c3150a41245e49c870d122e1fca0c6c1610319250e0b08484928302cc1de493d83ce250249cc93d127125060f48014927f070c0bf4935926a1bba49ec18b030a1c4a416c72b105a24ee0c488189273202c48b872084ab07bc12a40ad815602b41de493783d2081a49ac129023124ce16b88c880eb01d42474235845608d2498c2db05b21a2215cc2b907b107460e881f0925719a4064862a8f231c343c880d70f9123e60b188f8843f089c074821e83bb0774210492981da087a238c26d05f105e6238886303ee07c405d83b502f20be222cc1f308b20bf2492c1c9008a064247cc1cd0a2e23ba231c21107950d2616c886882f309940bc432d865a0d220d7c463035d14560b2851511f223ba48ec167125623ba253c4a710c611c448dc1f1076a0d1a48cc2db027624560e5888191020e9a489c3f708e524460e5890f888a123c1d1490b812a047a1f9c41f07e50cbe1978901878a05dc1b148fb861e235a44ec0ed113923560e1890882d30d5c0188168919b0f7c21f48bb8166033a230c8bb063d0c062308300918f072c0e485b6917f07241d148bd8396232245dc46f092d22e603588b780560472173c2e7039d22c60e583a2891b11fc24648af83921712456c1cb039216e2454c1df0841220e09d823880d7046408e808f00d521c619883bc90c30724464485f839206a2163c05900be01cc1634849819a082a363c2d905b617ea2f6c2270d8e089c18e807b0bd920ce05f82f88a430b642904821865e0d223ccc05b00ba08820f5c1eb03da005235ec22100ba1af23bdc2bd00d910861e084208e6f0b6c42246ef8232047404781448d970a9c16446c98592024c17146c791d603b435e45ed825a17b235ec8670382088235bc2530549117e22f83008cf304fc122467782c207c230ac28706e517b6041886682a7054c0b4446388c610522bec1610a2915ee21d82388ad70c5c2b54459883e1162230c45b08c1144e0b385128ad704d408143fd87fa100c43183d5076607d22b2c3c107fa100c43183d5076607ca229c31708a5038602280e08ac3) (q (ReplayFast.packedGroup 6 0x19140f08519004a209418783150cd6199c17484cd01d62474339438d846e0e341e243d3888a11a21c6c1cb02ce05ac0e9838d0ff50bee0ca8821090622c2075c95f053e0e4c07582fb071d0f160128237077e180409d83490bf6072c269843b088a0cfc17484cd094a166c0e981630a821fea1d8c6a1125e17121d7c0250c0214842fd43ad82ce134c0bc843c871b072c0b385408703059c0e842378cde180c34f813b0ca6134c21d841f1286171a115c22b027608dc0fe4345827623ea19fc601061e17fa19bc601062a17ea190c0af0ddd0c7e49381b686170094300856300bb04d44a9400380060172183c00308a909e6001846e84eb000c23f4261800625320d2c0030349027e001809e84a7000c49c422380060cda110c003129d0866001894883e7000c49e41eb800607aa0ebc00311b5073e00188a4810b000c042419787022342077c393053e1b2442e40c7841e18cc062c6010b8a145435140a191de0c1c23e406f80de23f4014878e80e306f443d401580060e440da880d0666128c00a879a80d70e041104015912a09d40cb8219002900960e7807105d201ac00280c706360e6c066802503ca148c106833902fd00960018071039e0c6c174822305f201ac063839b11d600ac0778085018a050c012827305be075c0e280a083af03140e7822300e20ba417c806b005603bc1e981d703e617bc220860083e703141118071039e01ac17482f904ee09cc01580ef000a0c6c06680bd0d7e07cc49541d787a615dc220858481df089c461406b80d6031e1e681cf044603140388325018e02f42c5822701da24d2035c003039e0ba411188eb00e201ac199894703d60ef2035c071039e0ba4475822305f20e6413280c507a603bc009826d04a601ac18680af01c6050c0b6826104f20bf40eb8167017a19bc34f856508a5075e0eb860285fb158c0b3858684f31b0436680d30d85075e30081d70bf509860628143039e0ba411182f911fa19c42c48605017a0c2a077c00304f2257c077833e8447073c05d80c507a60bdc1308143044600b401380c70f1e23fc18585ef0aee19b4337866700c604d417e430b87a607cc2b185fb00c604cc24a41f387a60ecc0f9841f08d2161434f868b00c604cc17ec16707f9088e0e7826100e202ec17481ed077a030c077830d018e0e3411140c7818a0f4c1e683b30ce61a8c063832483db07b406142618006073c05d88eb05d201c41e683b1075a089c076889d017e03042d1808104c20ef40f582a10d2e0c9422c863684c323ac13082fb8006221a0ebc2d90689073e1e783cd0d3a0e6434d839b0d3203143358071063a01dc09481cf03ae087c0e586cf026e160a0e7c3cf00e207940e7422f89a6233445841cf8c62170c1d781cd091a2402062c0c500060f3c1e6869d00e21c741d7847f0732083c2ff869b0b860f1431840c580e20894184831b018a04e41cc820f030203440e782210616215c1bb816b0dbe1b1436986d503f6178c2d341cf87020f6209cc0030dcd031618d800300e21c7423f820f079a1a5c31b80d101920f24362407187a2194406283d100e219141e686570272128c11481350ae904e61e8831f0c9903161e8864f0ca201c432283cd0cae0f4c1d883ad075e0e6432a832108d6116c23c81cf05fa189c062820f0f6a082a063c62103e501c61e8865104621d4c32783d1079a195c285850d07a60ec41d68321088211ac239845b08860bec17e81cf10d6031c0d9822f07320f6c32a8139050201c2385c74301991bae39786ea8dd30a4440e44598192077c22c41f188ee107c0f8834a805f00bc45b421b877a086c4b446e7844a1e644a6412b82561ce44ac88408c870ee41dd88d506e50e3e1c781c112d104ae095870b0e6915061e487f883ff05d40ff44bb872a09c425d448d891a0e8a19ac33510a609bc1ae43b5876a150222ac05b08a90c1e20d81a885e3014402b874e81cf0c1c07342af855e1fb200ac3bd05e20bbc00a40918e8a1e343a382b10f5d017602e80908c7f18cc321827f0c7d19e6112821c8c4b126c1064383876e0e0c18646238dce1cea206c40d03210ff61e083fd0211188620f84688bd30f3c1e885e888d311a409d83208c3702f42ba46138ede255c3c5460d803e2434303c963059517e62bb813b0b09179616d82d70d51168e4a085ec85a308a433c403d85a200f2141c2cf0505011e00b80468adb0e4444744f980a21d2a12dc25104b513d618587aa88df00b4437446d8056094c15d827888af07041c588a6807f00fc41b4451862a1ba2192c621064a17e409d860705b62452192c6130c4213d427c83250762114423f820f0bca115c0e7860d08b611ac4558875114215b2192c3250c1a115e310831f85b20c5418f83a988da0f7c3ad43258c420ea418783170c3615b430382db0b46125c23783250c0e188416d861309ea13e409887f712f20c6c04f85e512ce25da1d4c621075211a418f82db0c0d0ea630986210c4611141ca83a907b208a4138856d049e181c43a84570c4925f616d88e886130eec18483888b470e9c0e485a28d7b089435e44c9838613224bdc7ef07921f924bcc621027604d42fc856d041e254611482428c472544311497781921e9c1e487b083fb078c0fe497585d214dc252473f86ea002a035c22701da01aa030c0610e7e1d0204dc09b0289) (ReplayFast.packedGroup 6 0x79c2134313814e0c82157c1e5055e13da060c75505f900be060802f05f10a9649b884884c70eec103425185d6098a034c06904a10a760f3800f02ae1892128c25106261052136c3430549098e136829d04c511c617b811e88df0f9c123446d8582155a128c06904a10c4e187831288d7058415541b1839206c2230c22711a102060f28080817f0edc05f82f8832f065c462445b926e126c105434185ae1b1c3004249868209220cbc755032d1166470821c88ab04ac02e4453921a0f5c228c01f0c0d0f161e2872c88830e6c04241e383c61d42014c8c100510cb63e5879501ae1c3a132c26506590ea61d48450887b0b6c16b858e884f126c10443fd8eca1bca1b1c6230ee10cae195836280c3018406a86e487ab0ff41ea86f485df1bfc3ec82910fad0a8607682ef05420c3220ac3170d510d2e1a58700882301142e641bb837624221fec61301b21d9a1edc2db05ae173a1eac9570df90f1637e81fb0e350ec638988130526205a1d7c1c103310eb63fe82930ffd0d2e1a587e4871b0d5401f43819052209c148872084c70964131435186a20e021c4c079010605021c0c7190e2a0a3c38b435186a20a54149881a86a31ba440f404185b60d4201fc03f07020104394438189960a3c392435188c20e9a1a5c2950fbd0b8604e82e0837b06f41cf43479226038218cc4890e0908de13b80c11189024e1648271046d00a6014829880d30c5418883190b2500a61388395128e1b2c014806901260a9c16140ef90fa071c0b080ee86270c4c188858e86830f5c4aa432d8d620c4c2cb41018202158a194c2e912890c2e43e81f701b20642111c04d003e241448540bf818202fc1114307853221e406080bf0592088a152c1630b31033e09982a48173033c06880b101710946128858c85e3014c17842fd85d611c2157c20f0d710576047815c85570f4441242a5827615a20cbc2a5032d099618783170b290946187858e846f0edc4198222842b05842e041fd86a207420fac029005a047a0eec33108ce094430a41db825e08320eac27105bd074617983bc838b1014486835e833f1aec0bf419785d212b20bdc1670b3905e617483bc82071e9c06b872881030204057820c82030c5c30040ef820206c2075c6a3062a1a42071c651062a193206dc0c70b8103160ad819e80cf0654196405d80ba036c18b806701c6075430081df02ce24b435083990189036e03380e300ba07542b1806b0b0a0c3c2c182fd0a3e0ba40bc8423082a11ec2ad85150696217c2c5832903262252063c13512e50176033817b01c603ac0cb80ef0206078c1df81f9004a07144b3805d0c021a4c06380bd11ee03243b184230a0a105c06d878501f6085417240c78c02031c1cc83b0838b009425083d50852109c0fe88f70bf9065e0bd80e301d603bc012805d027218041e280c6820700940cb85e681df00944b6860281d7019c2c38563004a129c2ad40e382f6019c07181d502de083c09c80eb062e180405e8347091e22bc1d140eb81d601ac2b18585061e0bf42c181e103a2247413280ef0b15038e0bd806703b60efc11b80e3041e04e418583bf004a0f54254842707be0e8c0e282470262254c32880bd02ce07d2071c0250c66177409a80bd07aa100c08180e30556189c0ee8388855702f401288e4846f009425f85630b0a15c410782750aea235c208813107be23c412341db80ce00942c3869f0c0604d41e0895a83ab161c18b869e832f186c454417b80ce05ec33785770cda04d418b81da82f7065c11b802502f604cc0ea83130d320ba41d68600846f019c0cb85850bf2076c187858305d20eb42b141db804a254a0eac3bf004a111421d813309a5065e03385870d3e0c5c11b860282f704dc18b895282df15c418b863281d715d418b865080d701ac18c83170d1501ae2c283150afd00ae01581da80cf03ac033822907b2168c00187f7037a0e5c0ea806b00ee03b418e4003827e04f4428800301da1c220a3c13f027a02461ce808480cf03ac048814705ee05bc033896b09ea0b1439e87f680cf03ac048806702de08a40cb416f828e03ac04880c105ea129417b8229027e101c42588ed058a08640d28261073a0f240bd81a0828f0244075822907b2051c08f811905820e1417c414781d604f40a382e90639051e075822911e60864075822911e604fc04883d905f20b0408e8265099a051c252826107920c1c0e1807f0b8e166c1c085ae812303ac11482ab048603ac155838d12d602bc16f834105ee08a405d83d90792241427a839707320ebc048816f01ae0aba1d7c68d0bf616fc347832b0a790e361a082ab01820e3407542ab81d604f409f822907b223b4042839b072d05be375816f05560ac4376434181d608a41a083af07a70e1408c43af81d60d04174813d06390d0611482f90682047c015838d83b61fda1a0c2f912ca0d5c11488f3027e0e3408e830704c20e74107839b04aa07bc1a0438d827a11b4086830d0639065e446824481d703ac0cb866f043e18ac33685a30cce0c541df80250a2617ba10fc22703ca087c494831c832f03ac2d181b5044e0e5c0cb838d077e00941d783d30a4218b409d851f11a6134a1e9c633078b059c0ef892d07321a821c6c0eb0b460b7c012869f0d1a072c18a82d9117a074c36d4237878200941e940eb846e0e342f7866d02ce)))) (q (q (ReplayFast.packedGroup 6 0x17ac32885b1008a196c0588663011a09fc10780e504b21c9a072c4db121a101448284ff049102e62d881cd0ca202c432d80450172196416b83a70922102c225818f052e05d413d827f098e198a05cc6510b6201140e680b1072a09c405c845101871c841e48722817308c40e940b18bd6198432881670f52102449285b0815705940e6819103e21022046c6630c52196c046865b0c5203244b383cb033e19443d2827f0cc6120c1cc86610cca14542d840a58d2219340d485fa813b1fac3f482910e09026618082e6812f0eec1768206811b09fc0fc408b85460d62043c877117602e2032c18904e20b2405f4027804e02a408780c2808f05dc00b404387820fd201cc3c1084d00861d986768037123c45f401985fe0a9a00bc019102e005c17140198036007c02187cd002e00640a081270f2e006c38980d5008d00660108813059e00e400d82d300861f3400b80f7022604343ba87bb014a019438983b101aa00643cb8127028a022c04380d104c60be2045c121101d021e389808b00a6021c11e880f101603940d98809053620b448b835510d9021e00b80fc80cb007c00d40218036007c00d80430f9a0084023c4070ee9008638980471022010c3e680d50f2e049c010889b002203441318295051a21c402e40478036010c3e684070eea03543cb812700420344131828906ca206200dc087008e1e5c00d80651021021e00d83a8808f010c3e68127054a034200dc01700360a5402687128037006c00b888c80371d5c4058047088e021c40587570036011e158844d034e068c3f98809029e115c0e0819b102a0de4126401b90161c4c158801b07c6011c134819f1025021e00b804c8087005c0218713010e1e5c069849d0ee9021e0218713002e224424d4043808604c2010c0b11135005e04e808701561f3400b8077011a1d5c04b80fb01fe1eec3ba85bb004207b204bc0971016021c00b80ab0f9a0ee403b880f048e08cc2bc870b08b61e5c064856e810f039c40880ab0f9a0fac04c8817010e027404b808d10161d5c07c82b110e6203c12382330ccd021e04e8097011a202c043875681cf02ac0738713012e0234405875702a22414043811682a302ac3e680e70e2602343ab8151012e0fac40587cd101e091c21a415181fe058a073c043013b0274055c07700f2073c3ab80950e2601cc0eb880b002e0ee41dd870b0f2e03543ba88550156069c0d187f31012054413c885903320a841164087802e0ee41dd80790346086c40440658e2603540b1401787de1d5c00b8097074a202a00bc3ef0eae06dc40983eb00f201cc38981310f9a075c073881906fa005c1568810802f057c3e68099102e005c1f5824b00ca0f94224844705060a1413583c3065611d4467406580e601e40eb880b002e021c03281a301ee20240a188d910b50df640581a70fe50ab61aa805c81cf0aa41f787570132205c156881501ce241c1de413182620df21f7c08d011e0df63e6837d0e25011e49d804687d720640cf8099102e0ec4409828f0753243440843a5834e10143f9437d92e2036443f8774813b01dc389837d0f99026604c8713013a1f3403b837d81b225c4053877482c70bdc3ba40a18392058c050430b82d6074c3fd41c782c2071c24784910932107c205844306150d8e16d845e85cb21a411983a483c706540f188b305c9042618b80bd11ee04d408441b18afa05842118417036107e60fc80c9079209641b1844f10ee25843f5877f01b21cd21b1c3c90f590c9e0e585f4864304d418b832680c30184190836286df001c44b4085827e021218fc229111108561988375099218520c9c3910bd90556107847e81df17f40778669032618bc0aa831f042a193a18fc5c10503250c23d8422842b0894140419382aa1a542e0818d839205dc0c6857c81df170418f81930782009410a84271162123c24c8413083e110c2be848501de18bc32784610b010c7e10a884308360c6e24c88b08503079422c808082ab01741ba85fd05020cc41cc831b03ca06dc438837302aa1da4230837c86370e6434b864f0b8206a60e481a8850317041ba82810cd217f40b0862f0afa108c20b885f0326072419883990d2e06a432786790c860a1c257885306b50a061188462835305840d488851285070e0e1817f06de0dac100864284db0ed409d825f84da16640b085f6845b17b412f4187830e0614393884f105107ee18f82868127024c43c419f86d2096201bc037079500f60e587d4806f17142e083a900ba0dd42e482590fc20a0401b81bd091900de12c87e10fba0e6c01b831d025e1e1c0cf895d0b4e07ec3e6403780ba0ccc2df84d109ae135417f831b053e005444a80850fc616bc46588e1010e00f43e487cd089a0fac0a481b907e20fbc1168036891b091c24644a18392072c2da4439809a012c03c843883b3076404d44958b5a03242e9448d845e16ca245c76d0e0603543c4448984e21d32241c375079508261048242887b10f42c2420b869a082a23fc22904c111f6174847c88df2144237447d8a6e054a23dc3df117d109e47188be82e30d3405f414d829a24fa07ac0f505f105b60b8816d0a6110561e085a0841709dc179826f04a5042643281088413122c120417b82c605ea103c20711be082404180cc833f067c10543218e76188c0d3877684b71d5412d41e7801e) (q (ReplayFast.packedGroup 6 0x2ac0b280928133002c1cc83768127192446380e48107079c49f845a80e303bc038866b006e1a640418631063a083c237408380ba17fc01280c70b060c7c3448315008501c62ff806d806e071c458405785b604ec4404055806e212c09540538452020c07489210232046c43388dc80a30b64474404f87ae0b04238402f812600bc0278051017a138a028c04f01261474017805300a20c5c08383ff082e024c02784cf00a201540e481ac809f00bc09981cb0af6014402a852a805f00bc04984b9098a014402a84bd116a106c24c8736805f024c02b802f0b4601b42a482bd009d01b602b85a300da0c3c027406d8a720c44027c06d036900be02b80ed0bda0a84113804f07b20e0c174802f02f1015e038805700a6015404c84f9018a1ecc047845d0349031602a80530f82014c02a81d30f7e08cc0e484ce81330e2c0ce407189ea015e04c805300ae015406287c30f8e06fc1d788470f7a053c08a80710f721edc3e281850466133a062c09900ae0154088810f021a04b41ec88470ef21f4418980d30f39026602b805100aa1d64178819d070a211c182838e812703e4062810502120c3c036830f00ae014c181805308ca100c2198093056a026428781b50981026602b809902aa13ec0da84b482ab0abc42684b68213015c275836309cd041629f84ed00a601540828511056a0564216842f0862057c43184870802124c04980bb098608a408484a3053215341bd854a82130af4036884c820b13b41578503018e130c42685a30ef503e60298055003603e4157817681f3141c26e801b00a206c2062c175018a06ac42684b3062e014c0288055026a04141fd8401085604242708217075603e2084c1ab115503160628155062e01b4084818705d222ac27d800b041e116c14e836b127d061e062815500a6061a084c15500a204220aac05102aa12dc15784b5036212c20aac2b503c210b4431867709610316027822902aa0f64036831505d2259c0c7831f0b46128c062819300a601540cc84fb0a12059c0ac419980a6014406485450a1e078c2a3419380a6014402a878308da1d020c7c05700a2015428085350a4e0b7c16d80c90f5e1d24159879e830f13a404941758036061c262805100aa05d405e81ae830f006c027822902aa0f64283854312ce14b4064818707220e4c2a7897505be14e40b382d70f25061e02980550bda05de046815902eb058426e402f805e07aa0b9c2671235058e1fe848a82a3222c4a5414d876a04d427e414580f20b8a0a0c2db064104c61f389208243077c05c4113857e0b7a03ac075117d03fe12d828681fb0efc20a40f987a212aa073c1770c75036e3e587cf030a1f6a06ac0450ba902861cf892100f2000c0a04097819e127a01dc3310075024e05e856a806f024c2d985c5012e16bc077803709ae01740aa884d063e0b7c2d38967072216fc16c80c90b96067405040938b36171401b802500ba03542e1823708fa036c18a80930b7d036e04b85af0b8a166c1e088e708d103561e08344812f00dc02e8193036900de01b85c50ab6025c09c85af0b36078418b80250841025e01b859b0ab6171410780da806f156c02e80970b6600dc0a180d50792122206ac5c5026e0c5c01285bf05be0b643688257088a123c17240378b8a156c2d98137028600da04bc55b02be166c04b85c501aa036e06d85a681ab083c2d980bd026607dc20f843b01ce08e204bc0d500ba0f2c2418355069e025c1de885905f103562ad859b0b4e03bc06385c4819f214c10a402381aa1ec200dc0cf0c3e006c01183330c3a167c0e485170a51008e3008023019e187c308827f064e096407c83c903a620ba07cc1d31051008e2cf86010036008c07f83b50a360f2400d802301fe0ed43c7851b09e203e4105873081f3005c00d802301fe0ed4067878f0512187c07c81868047033c30f816b10a60a340a681130e7a008c07e801702ee17841c6800a81fb044c011873d019e006c0b58853051a0e4430f820f0bc205dc07e835506a1044e0e480cf0c3e044c10785e1080a05dc02287108227033c0b58853051a072430f811311ea1782089c00b06aa10141c040ff839204843fd811301fe1cc2090c0cf00361cf40a2813100160ddc3c78289109e0482098c73d019e187c00d85e10a4a05dc09887f5109e1e3c1bb4145819e187c10785e10a4a136c0bb80450e0d04c6067801b0ee60ddc1c8835d051204861d6870c82270724067861f0fe205dc2f080ff841e1fe2067c399003502860ca879e80770dd40ee835a803700ec2f680cf0bea089400d859f03920c941e683a3091e11dc37c861d11120dd4300860b05be14ec16b86e1126500ee00d80cf0bea167c0e4832509e202340ca80a10c3a0dd4241873f033a0e7441183e7047e00ec3e9871f12ce035c3d0401b8b3e0c9430f80ff011a0fcc0b9801a81ff167c30f80cf0bea0c9415785e1065e11e424888be819f03fc067861e81ff0c942cf88f90c3a0dd411881d30392062c30582df0c020b5c41840cf864a0bec067808c81fb01140e2871a81f708a416882450252024207cc27f0c21033e2f680cf045d02060f285610101039e0e585b281cb103424240b983920584206867681630f243be408d8172192c2d886510162196c022808d06620dd439f81890c52196416f80c905ae1ce44b087b0811b) (ReplayFast.packedGroup 6 0xec00d40218082009416a805705520b7c00180210452011c043822302c60bdc02e872907921ce202ec0d706960f243f7405780820aa416f80210452011c04380250f4e0f2407c403b808e19040ef80250076175201fc03f004901060108229008e021c02b85a30c721aa435382df019224c411180410df5015e02b8021063e224c04986170cba175c0d486b480af011c31c860903be173402080b8808f009401080130452002c107805706c2011c44482df109a088c1a98259007d015e01080130016083c1578229008e22241ba86ab0c32197c1e083d1022a1aca023c013055e009404986170cba175c0f0803a8083104401240138026011c02085b7004a0114343867b04fe096446380ec8027010434180410b6e009402280470d0e19ec13f825905b6004a023c04101261a1401285b706ea17cc0c582df0bca154c34186e3020d010601280e50082072c03880570ba901060388161039601140c8840f063500e60e9816b0a820c2a017c2d70049008601780410042164c082822e80430104038802f004201a40498265028603041ca827103960a1c09d81d30c1a0bba010c047004204dc03882db005e0c8c2398443118e08e2010c41f0ace15740108038808f01c416d848f10890106038802f00821a0a017c02f006f083c22d8099015500be0128037005e009402385df0ae604d405e85ab068e0502023c0c9004a011c2b3859d026a011406f83f708e60502023c02503be031c2ae803b808a02e201bc0250c1e18f4357859111ee04d405e842507c203842e8402f8036164c32080bd11ee032421283e101aa0372012c025005e00ec01b80ab0ce100be01b803b005e017439f849f06ea0cc4127851900621dac1798252806f011c01b81cd110610fc1ef83a2808f00ec29780250d4200bc02e824f093e010e13b826f03e607f201dc05d005e025c0778043004a00bc33886350d4200ec11581b50ca9010e02180ef005e213401d404380ba00bc04b403b804a181431a86a1018e1622012c03b004a010c01b8047007217ba023c037039a010c01d802503a6244436c83c90db9010e02e8361005e2134055896700860f24023848900ab226425d404780ba00bc0e2800307aa0bdc1b7837f06bd010e1b080ab12ba00dc01d8139008e1774235862680770d84017803b07b208a401b8101031a02ac0b7403b80ba00bc1ec803b0bde040411385e705f60c94199833f08fa21e419b403b806e00bc1ec806d050219141138577062e19b2017c02f014201741ca802f007617bc0e58379008617b402a801b1206158a021c05d072a0e4401d802f033a17bc2f383250bf606540e5810c805f00ec02e839100fa19cc021802f0c89010e01d807d00ba0e44040862b00d60094021408187ae020203ec3c1004a072c487806b80ba0e541c8806b01d617b401780e28087010c01b403b806e029403e80fb00ba0e4431b818d03be15f4352841d085203bc06780c9078e07fc01d40fb814a02860508324814b03ec109837900ba06741ca8037014a00bc0ca81c9021b009416f801b066e0d0436b88c881f70de403e803700ba0e5400180fb021a248409881bd0d7a0c7414581bb08fa00ea086c6270bce19342ba8063036103ee1ca837900fa00942f680e30c4e010c2f3407d87ae083c03e40a18722017202ac6c7003501461e08050805f06a401b4013906e258c393400380260abc09c823f025200bc18e800306120e2407f8909044a0f6409c83c90142119c1cb401389fe0154009802f11da0e7c09480791246098202ac013025200bc11f820f073e259c0e0838900aa0bdc0ae80fb00c10156009820f12ba0f2411f82590252015403f80fb88fa0c72048c3db006d004e1ce8091013205f40098909070a00bc0948329063902661b5800a81230244107845a812304a401782e111da024410c80fb01320f240fd837308ce043204cc12911da024404a802f0796120c1b4805d007e095404c410d8676026642a8329032e2594092402f873200bc0948099055e1c741cd813912ba08642208221079202544b3816b00fe017412c805507b60bdc3c0802380461ce204cc02f01320e6c09481cf005e23b44ae82190882025408683c912ce05ac03f825900aa0d5c17b83af00c10436017808b86ee0f2a017c80d06660e4401782750792146c04583f9021900be094880d04320e6c0e78391066600bc385885108fa0ba41ae896905ee018203ec24100fa098208ac173069104460168152805f1014486835c800300bc000410f805e0fb2065c02f019504361128169043904264448376820f0f0416d8860820b04d4099868281db03b426d80e881db0f2441740e987921cd2055c20f0105024e04980e900e2006c16d83bf015604e42f4897d0aaa08a4277826081570d0c03883c90b3a05ec0b58045015503a604985f300e2039648c801a8127024c074834301ca03b404985d10baa259c08280c90b55041603882db020a1e9a076c09300e203b44b383c90b5617542e880c905b61ec4082c3e9063903e62f282df0f6103b6049820f01d316dc03885d5118e015a049c1650686024c038804501da03a40b587ff12c61c32074c3c901d103b603882db02421902074c16b0157201c4b1870e812701c402280ab068603943418093043e01062a888c700810396005820f06ee03161b5845a8127))) (q (ReplayFast.packedGroup 6 0xdc2047c39506ed000600088ac810f0004136408580021282039c00108b9019600081d880c300042ac405f8002097a02ec0010b490166000814280af00041084055800216e201bc0010b7900c600081d2805702c43c0401580020052012c3d705950046000805e801b0094006894b0022012417b80c68023000401587e5001a00944a5814305ea042c04b8012801b000401587e5024e0094066844f001e003400880b303d20ef40a1845d01360a1c0e7809902e205b4052402b804a1ca406c810310fe1df2012c4ff120a012c026877d000a01dc06680a0803b01741e48063063202043ef400b8002074c1e48826800f24344828038800725ec08183c90e72035c3d840018002001c005890d0792083c17b82f3073a259c484802b00060dcc182801d121a0f5409481cf00c1000e25780068003001c005890d0792083c17b89670002212c1ea4001800e0bcc005802b041e06044b3890d07920bdc001802507aa0e240948000805700c40a94025800e002c1078967121a0f2417b801d847e0f52000c00b041e03440038289121a0f2417b82f300fe0f540e7806102b6066c28d80250001002e003800b000623f413883cb003a0dda005c00b003b015c1e5400b800e002c00181d510960ddc0b587e7029a2002005c00705e60f2c02b8377069a09bc13b83bd001623b40f9400b800e24341e5805706ee0d5413882f705e6060400e89170016173c01780a4803b001c48683cb00ae0ddc1a6896f05ee0f9c11e8084801701c441d8967016205440504007800e033c005800700ae0f2412c8037007e259c42586f08017001c02b83c900061d54146800b007e1cf4123400b800e015c0018755051a0f24425803e800f002c001801d120a012c4b1804d09b613fc26c84050072001c03c817d05f20edc1ad83cf00aa03f4015814d11f60ed202ac0db029a00ae4018807012a201200ec00300160f2c00e82250476016407f82df00aa01740b5814d0055014e36482de803b000c00e80ff009d0076425801d0e7a2482015c08f0e1d0076005805900060fa416f82b9113e011c01c8013015201ca001c229003a00ac00582230006014c1f4805983f6013e0198035806a20fa019c0330e66025439a40359082020439c40038006016401a809f0fed00d601a8229044600ac005801d005211540fd83990bd900d64268059005600741148391017e0d6c2f681f502a60bd41e940038452088c015801d027e23b40a3800304b20b8c0328454806701d403e883c805708a402b802b02120b7a015c22904460f2402b801d04b200fa00ec22907b20bdc17982290182002c00e802b066222241c881dd013a22e42f683bd02ae02d40f7402b803a08a417b88f30056051c027402b803a030400582f3072e0ce41de84af0c850076089802b0452091400e88890005007600e82f30182002c0c0802b0452021c0108035004900ae06982f7045208fc0154025851202e401180710929007606982f30182002c14482290446021c17b800111120e4400181bd0fed0006019818101d203540ad871b0dea1bf41e287390e5a05b4051863f059e048c0dc870f0126032c00e8149004a000206ac03301d21c6c37a86fd078a1ce4396871f014618fc16781230372024c08780cb07ba01bc0a540d381820f2a04cc0991071030602b896e8057047c027802a81731eb403e87b0811f2014040880280bf042c0a1405b80b6017a039c0f10025015e02b873d0792212c12340578792033c02b8369007d015e02b8073086e12bc11482f706ea0f240678057109a023c08e80af02d6252c05c80c10e1902e603883b4811f0b0400140578792254404782f700e60dd406783c909ca12bc0b58057015e022427e80b8811f033c1e4819f007d021638586f080e7033c1e4808505ee00fc07f822900e5021603b80cf0792034c04280570e1603340688367126d02161e480cf01a6023c1e4807307ae08f4179822500f225a41ba8021019e0354030407380ee01e40398209010a090a06ac077006e0342069c2cd007d033e1e484ff09b6091a04cc0990e55008e3d882f70f02008c069888b0fdd031e41a8729010220da02fc05f0025021609e8084818301f43fe40bd808a1c3205cc7fd0e1a01f43ff40ab8fde1fac03e8704814b1d8441581a70ffd02863d380d30fc90276198864303a1026603e883a812f04a444f402584fa009204ac28f0049024e16e802481030a44012407d8526009203ac29500490116022802480e30b6c012406f84fe0092009c30d002501b614f801280d70cf41284053827a014a02ac39500aa0d7a034c01f009a241404a806780ee03d2031c3c90fc1017604e802480a3006c028808c80af0bdc48686f080a3059c2428423090e019a023c2e9002500e64628012805300941bb82590255005600a867f0be216d40b284a10071005601486750be20f0400a8681004a0b5c33e83cd062a23a2014c5f1002a16d40238029017616d40b08074808f0e5434081b50352191a00ac5f10cfa015c1e080510af2011c18b82ab0c8e005400983cf084e16d2028c391036a17c4028805782c216d2028c647090a108c1ef88bf0b69011e02385790be219d41c881b50c8e0f4433e831500a1011e07b867500de018c0e984a10eba0f243af4041872a0cd201dc0a7019a0bb417c40218a661292009c0130042) (q (ReplayFast.packedGroup 5 0x1dc44f40038002004c0078005002a00240248259050e097417584f3113e004409480910005004616182fd0176004403885db00a2176200ac00f07d2227a009c00105ee243400783c9113e04a409783d4801f00040078005008e001c1e480150072005c12c804901fe0a1c1b68013043e009c451885306b600041e4832d0032000c162809080330b4c1d08497010e247c1da4017801a00cc01a84df028a0e7a00ac001008e001c1e482f7095e003426f839f00e60f52007c001000a011c00383c9040a02bc101812f002618941de803b014e012400786b7083209c415b816d016e0aec00a80ab022e018200ac0650341001600b839307320b1c12c806b000a0bcc139800d03e6094c0ed820d113e0e1c0578012800b005c1cc80150946114c01483e9113e001200bc01901220b7c00a8017073200a200bc001079213fc00b80610fdd0066000809105be00541e489650936008a00ac001079215b428d880d008500360e180008017015c000400980020f2402740018796000406280828003259c000400585be0e4c0368052800300240068095012e002c00d800d0b5a025402a80050b4602341da8001046900360048005002e120c005816b076a02f2005c071001a1cf4005884b027600f2005c00b00ba01c4006873d008a258c0e487208017001400a800b0192011437b8017921a01a2005c009012a01c404b800d12c6212c37882f50042017c3c8400980120b7c006801912ba005a004c0050012002c00f83cb0116023c018895d122e00941aa801d001900960188001122e1c841aa8075104d007e00d85ad00aa022c2d1808d000208d40af8306801700241e5808b12ba023c01880410016245c1aa801d051a00fa00ec3e905c6014c03c839f113e01b2005c00b12ba00c404287a30b51002e01883cb0116002412c801d00de00dc061807d010200340ea800a803b0f2c3d2872700e2003442580d700c50066017809500e2039c3564009920a007c486800509fe019c0264005800a006402c802500f2060c12c809905ee002401f801d0e7a018448b882d005a0d3c056402580320164378875505ee0a3404d401980b2027424180050de2002600280590eaa0bdc2408287007e007439e891700c1001602c801f120a0134486804b12c6001c03b800500120034079808900560b1401284a30031027621c809906de0bdc0be807901fe026e171803e81330164378409786620dd40c440378392072c01b409581220b7c006402b80e210f2008c00d00ae00ac48283c905ee0bd401a8049036e080c04a80130022000a04ac00d00ae00ac48283c905ee00d40db8203113e04a400140938402) (ReplayFast.packedGroup 2 0x1600040048005121a000c1e482f3095e00340034009800a0bcc010804300f6227c02d4005800a0fa4004889f0071002600081450e7a000c1e482f5001204442af4009800205fc049800c800b000400280030792002414381b70402214c003c03100fd001600280068007003c0018005809a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14168 : (runProg 6 (evenMask 217) (s14168,get4 s14168 0) p14168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h12 h22 h28 h30 h52 h56 h64 h76 h84 h86 h90 h95 h106 h107 h108 h110 h120 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u124 (R u108 (R u106 Z2280 106) 108) 124)
  have u100 := (R u124 (R u108 (R u106 Z2282 106) 108) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u54 := (R u62 (R u56 (R u22 Z2787 22) 56) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u103 := (R u119 (R u111 (R u71 Z2023 71) 111) 119)
  have u47 := (R u111 Z2401 111)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s14168 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7529 u28 28) u52 52),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1369,Z3456,(R (R (R Z5356 u90 90) u100 100) u112 112)⟩,⟨(R u71 Z328 71),Z1782,Z3787,(R Z5621 u107 107)⟩,⟨Z667,(R Z2316 u47 47),Z4327,(R Z6783 u28 28)⟩,⟨(R Z967 u84 84),(R u119 Z2749 119),(R (R Z4993 u100 100) u107 107),(R Z7165 u52 52)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7625 u52 52),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1497 u95 95) u125 125),Z3566,(R (R Z5399 u90 90) u112 112)⟩,⟨Z386,Z1914,Z3873,(R (R Z5688 u100 100) u112 112)⟩,⟨(R u7 Z719 7),(R (R (R Z2477 u44 44) u47 47) u64 64),Z4450,(R Z6829 u28 28)⟩,⟨(R u22 Z1077 22),(R (R u56 (R (R (R Z2899 u52 52) u54 54) u55 55) 56) u64 64),(R (R Z5082 u84 84) u90 90),(R Z7236 u52 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z7825 u52 52),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1654 u95 95) u128 128),Z3618,(R Z5481 u112 112)⟩,⟨(R u106 Z484 106),Z1969,(R Z4087 u107 107),Z6115⟩,⟨(R (R Z806 u76 76) u112 112),Z2556,(R (R Z4594 u107 107) u112 112),Z6905⟩,⟨(R u119 (R u71 Z1171 71) 119),(R u62 (R u57 Z2972 57) 62),(R (R (R Z5129 u84 84) u100 100) u107 107),(R Z7334 u95 95)⟩⟩,⟨⟨Z247,(R u65 Z1704 65),Z3737,(R Z5566 u112 112)⟩,⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R Z2080 u103 103) u112 112) u120 120),(R Z4259 u90 90),(R Z6681 u52 52)⟩,⟨(R u22 Z875 22),Z2613,(R Z4915 u84 84),(R Z6996 u28 28)⟩,⟨(R u57 Z1242 57),Z3337,(R (R Z5320 u90 90) u112 112),(R Z7446 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7568 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1390 u95 95) u123 123),Z3509,(R Z5365 u90 90)⟩,⟨(R u7 Z335 7),(R (R Z1815 u100 100) u107 107),Z3809,(R Z5655 u100 100)⟩,⟨(R Z678 u30 30),(R u111 Z2334 111),Z4347,Z6794⟩,⟨Z976,(R u119 Z2758 119),(R Z4997 u100 100),Z7197⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7690 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u126 Z1542 126),Z3572,(R Z5424 u112 112)⟩,⟨(R u65 Z418 65),Z1924,Z3877,(R Z5725 u112 112)⟩,⟨(R u111 (R u71 Z740 71) 111),Z2507,(R (R Z4478 u100 100) u107 107),(R Z6843 u28 28)⟩,⟨(R (R (R u22 Z1098 22) u30 30) u54 54),(R u57 Z2936 57),(R (R Z5093 u84 84) u107 107),Z7266⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z1658 u128 128),Z3645,Z5513⟩,⟨(R u12 Z503 12),(R Z1975 u110 110),(R (R Z4127 u84 84) u90 90),Z6271⟩,⟨(R u1 Z814 1),(R Z2585 u54 54),(R Z4623 u112 112),Z6912⟩,⟨(R u56 (R u22 Z1195 22) 56),(R u124 (R u108 Z3117 108) 124),(R (R Z5133 u84 84) u100 100),(R Z7401 u28 28)⟩⟩,⟨⟨(R Z294 u86 86),(R Z1734 u42 42),Z3759,(R (R Z5589 u100 100) u107 107)⟩,⟨Z628,(R u121 (R u106 Z2115 106) 121),(R Z4271 u90 90),Z6720⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R u119 Z2645 119),(R (R Z4945 u90 90) u112 112),(R Z7058 u28 28)⟩,⟨(R u121 Z1277 121),Z3385,(R Z5332 u90 90),(R Z7466 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7589 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),Z3527,(R (R (R Z5383 u90 90) u107 107) u112 112)⟩,⟨(R u71 Z363 71),Z1822,Z3828,(R Z5659 u100 100)⟩,⟨Z686,(R u62 Z2356 62),Z4391,Z6807⟩,⟨(R (R Z996 u28 28) u52 52),(R u126 Z2803 126),(R Z5021 u107 107),(R Z7205 u28 28)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7725 u52 52),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1606,Z3595,(R Z5446 u100 100)⟩,⟨(R u65 Z427 65),Z1937,(R Z4051 u84 84),(R Z5817 u112 112)⟩,⟨Z758,(R u121 Z2535 121),(R Z4490 u100 100),Z6858⟩,⟨(R (R (R u22 Z1102 22) u30 30) u54 54),(R u57 Z2943 57),(R (R Z5108 u84 84) u112 112),(R Z7285 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u65 Z1689 65),Z3675,(R (R Z5525 u100 100) u112 112)⟩,⟨(R (R Z544 u76 76) u107 107),(R u7 Z1990 7),(R (R Z4141 u84 84) u100 100),Z6329⟩,⟨(R u65 Z845 65),Z2596,(R Z4654 u112 112),(R Z6936 u28 28)⟩,⟨(R (R Z1229 u84 84) u86 86),(R u62 (R u57 Z3131 57) 62),(R (R Z5157 u84 84) u107 107),Z7428⟩⟩,⟨⟨(R u7 Z317 7),(R u106 Z1755 106),Z3763,(R Z5593 u100 100)⟩,⟨Z646,(R u121 Z2128 121),(R (R Z4288 u90 90) u112 112),(R Z6738 u28 28)⟩,⟨(R (R Z915 u86 86) u90 90),Z2655,(R Z4954 u100 100),Z7083⟩,⟨(R (R Z1310 u28 28) u30 30),Z3425,(R (R Z5343 u90 90) u107 107),Z7490⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z7595 u28 28) u52 52),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1478,Z3533,(R Z5392 u90 90)⟩,⟨(R u71 Z367 71),Z1893,Z3832,(R (R Z5680 u100 100) u112 112)⟩,⟨(R Z701 u110 110),(R u62 Z2368 62),(R Z4424 u100 100),Z6813⟩,⟨(R Z1070 u86 86),(R u127 (R u119 Z2862 119) 127),(R (R Z5075 u84 84) u90 90),(R Z7225 u52 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z7752 u28 28) u52 52),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3614,Z5456⟩,⟨Z436,Z1953,Z4071,Z6041⟩,⟨(R u12 Z775 12),(R u121 Z2544 121),(R Z4527 u112 112),(R Z6876 u52 52)⟩,⟨(R u7 Z1146 7),(R u121 Z2962 121),(R (R Z5120 u84 84) u112 112),Z7314⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u65 Z1698 65),Z3718,(R Z5535 u112 112)⟩,⟨(R u12 Z557 12),(R u56 Z2044 56),(R (R Z4154 u84 84) u107 107),(R Z6493 u28 28)⟩,⟨(R u65 Z853 65),(R Z2608 u122 122),(R Z4908 u84 84),Z6976⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R Z5172 u84 84) u112 112),Z7437⟩⟩,⟨⟨(R u71 Z321 71),(R Z1761 u100 100),Z3778,(R Z5601 u112 112)⟩,⟨Z653,(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z4300 u90 90),Z6757⟩,⟨Z938,Z2719,(R Z4982 u107 107),Z7112⟩,⟨Z1341,Z3443,(R Z5348 u90 90),(R Z7512 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7544 u52 52),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1370,Z3458,(R (R Z5357 u90 90) u100 100)⟩,⟨(R u71 Z330 71),Z1787,Z3801,(R Z5625 u112 112)⟩,⟨(R Z675 u30 30),(R Z2319 u47 47),Z4339,Z6788⟩,⟨(R Z968 u84 84),Z2751,(R Z4994 u100 100),Z7176⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7641 u52 52),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1499 u95 95) u125 125),Z3568,(R Z5404 u90 90)⟩,⟨(R u1 Z389 1),(R Z1919 u103 103),Z3874,(R (R Z5689 u100 100) u112 112)⟩,⟨(R u7 Z722 7),(R (R Z2478 u47 47) u64 64),Z4455,(R Z6837 u52 52)⟩,⟨(R u22 Z1079 22),(R (R u56 (R (R (R Z2900 u52 52) u54 54) u55 55) 56) u64 64),(R (R Z5084 u84 84) u90 90),(R Z7238 u28 28)⟩⟩,⟨⟨Z141,(R (R Z1655 u95 95) u128 128),Z3619,(R Z5489 u112 112)⟩,⟨(R (R Z487 u76 76) u90 90),(R Z1971 u110 110),Z4091,Z6179⟩,⟨(R (R Z807 u76 76) u112 112),Z2560,(R (R Z4595 u107 107) u112 112),Z6906⟩,⟨(R u119 (R u71 Z1174 71) 119),(R u57 Z3032 57),(R (R Z5130 u84 84) u100 100),Z7337⟩⟩,⟨⟨(R u22 Z267 22),Z1706,Z3738,(R Z5567 u112 112)⟩,⟨Z599,(R (R (R (R Z2081 u100 100) u103 103) u112 112) u120 120),(R Z4263 u90 90),(R Z6683 u52 52)⟩,⟨(R u22 Z877 22),(R (R Z2635 u52 52) u55 55),(R (R Z4940 u90 90) u100 100),(R Z7043 u28 28)⟩,⟨(R u57 Z1248 57),Z3353,(R Z5321 u90 90),(R Z7447 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7578 u28 28),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1392 u95 95) u123 123),Z3510,(R (R Z5366 u90 90) u112 112)⟩,⟨(R u7 Z341 7),(R (R (R Z1816 u100 100) u103 103) u107 107),Z3823,(R (R Z5656 u100 100) u112 112)⟩,⟨Z679,(R u111 Z2336 111),(R Z4373 u100 100),Z6795⟩,⟨Z982,(R u119 Z2761 119),(R Z4998 u100 100),(R Z7200 u52 52)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7692 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1554,Z3589,(R Z5431 u100 100)⟩,⟨(R u65 Z421 65),Z1925,Z3878,Z5727⟩,⟨(R u71 Z742 71),(R u57 Z2509 57),(R (R Z4486 u100 100) u112 112),(R (R Z6846 u28 28) u52 52)⟩,⟨(R (R u22 Z1099 22) u54 54),(R u57 Z2937 57),(R Z5094 u84 84),Z7267⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R u1 Z1663 1),Z3654,(R Z5514 u112 112)⟩,⟨Z519,(R Z1976 u110 110),(R Z4130 u84 84),Z6275⟩,⟨(R u1 Z823 1),(R (R Z2586 u52 52) u54 54),Z4627,Z6920⟩,⟨(R u56 (R u22 Z1197 22) 56),(R (R u124 (R (R Z3119 u122 122) u123 123) 124) u128 128),(R (R Z5134 u84 84) u100 100),(R Z7409 u52 52)⟩⟩,⟨⟨(R Z296 u86 86),Z1735,Z3760,(R Z5590 u100 100)⟩,⟨Z632,(R u121 (R u106 Z2117 106) 121),(R (R Z4279 u90 90) u107 107),Z6723⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R u119 Z2646 119),(R Z4946 u90 90),(R Z7072 u28 28)⟩,⟨(R u121 Z1279 121),Z3386,(R (R Z5333 u90 90) u112 112),(R Z7472 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7590 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1447,Z3528,(R (R Z5386 u90 90) u107 107)⟩,⟨(R u71 Z364 71),Z1825,Z3829,(R (R (R Z5673 u100 100) u107 107) u112 112)⟩,⟨Z689,(R u62 Z2358 62),Z4399,(R Z6808 u28 28)⟩,⟨Z1023,(R u126 Z2806 126),(R Z5029 u112 112),Z7210⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7741 u28 28),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1614,Z3596,(R (R Z5447 u100 100) u112 112)⟩,⟨(R u65 Z428 65),(R Z1948 u54 54),(R Z4059 u90 90),(R Z5818 u112 112)⟩,⟨(R u12 Z770 12),(R u121 Z2538 121),(R Z4494 u100 100),(R Z6861 u52 52)⟩,⟨(R u7 Z1137 7),(R u57 Z2944 57),(R (R Z5115 u84 84) u100 100),Z7295⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u65 Z1692 65),Z3677,(R Z5526 u100 100)⟩,⟨(R u12 Z547 12),Z2030,(R (R Z4142 u84 84) u100 100),(R Z6395 u52 52)⟩,⟨(R u65 Z847 65),Z2598,(R Z4659 u112 112),(R Z6944 u52 52)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R u62 Z3182 62),(R (R (R Z5158 u84 84) u107 107) u112 112),(R Z7432 u52 52)⟩⟩,⟨⟨(R u71 Z318 71),(R u106 Z1756 106),Z3764,(R Z5594 u100 100)⟩,⟨Z647,(R u108 (R u106 Z2164 106) 108),(R Z4291 u90 90),Z6743⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z2663 u123 123),Z4958,Z7084⟩,⟨(R (R Z1311 u28 28) u30 30),Z3433,(R Z5344 u90 90),(R Z7491 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z7605,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1490,Z3534,(R Z5393 u90 90)⟩,⟨(R u71 Z368 71),Z1894,Z3854,(R Z5682 u100 100)⟩,⟨(R Z702 u110 110),(R u127 (R u111 Z2443 111) 127),(R Z4434 u107 107),(R Z6816 u52 52)⟩,⟨(R Z1072 u86 86),(R u127 (R u119 Z2866 119) 127),(R (R (R Z5076 u84 84) u90 90) u100 100),Z7227⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z7761 u28 28) u52 52),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1644,Z3615,(R Z5457 u112 112)⟩,⟨Z440,Z1957,(R Z4074 u100 100),Z6043⟩,⟨(R u12 Z777 12),(R u121 Z2547 121),Z4531,(R Z6891 u28 28)⟩,⟨(R u71 Z1161 71),(R u121 Z2963 121),(R Z5121 u84 84),(R Z7322 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u65 Z1700 65),Z3719,(R (R Z5552 u107 107) u112 112)⟩,⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R u56 Z2047 56),(R (R Z4162 u84 84) u112 112),Z6513⟩,⟨(R u65 Z854 65),(R Z2610 u122 122),(R (R Z4909 u84 84) u100 100),(R Z6980 u52 52)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),Z3319,(R (R Z5174 u84 84) u112 112),(R Z7442 u52 52)⟩⟩,⟨⟨(R u71 Z324 71),Z1765,Z3780,(R Z5617 u107 107)⟩,⟨Z654,(R (R Z2210 u44 44) u47 47),Z4315,Z6759⟩,⟨Z943,(R (R Z2741 u54 54) u55 55),Z4983,(R Z7130 u28 28)⟩,⟨Z1358,Z3451,(R (R Z5352 u90 90) u100 100),(R Z7520 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7550 u52 52),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1375,Z3501,(R (R Z5358 u90 90) u100 100)⟩,⟨(R (R u71 Z333 71) u103 103),Z1788,Z3803,Z5626⟩,⟨(R Z676 u30 30),Z2320,(R Z4342 u112 112),(R Z6791 u52 52)⟩,⟨Z971,Z2755,(R (R Z4995 u100 100) u112 112),(R Z7178 u28 28)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7688 u28 28) u95 95),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u126 Z1530 126),Z3569,(R Z5408 u90 90)⟩,⟨(R u1 Z392 1),(R Z1920 u103 103),Z3875,(R Z5698 u100 100)⟩,⟨(R u71 Z733 71),(R (R (R Z2479 u44 44) u47 47) u64 64),(R Z4470 u100 100),(R Z6840 u28 28)⟩,⟨(R u22 Z1082 22),(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),(R Z5089 u84 84),(R Z7250 u28 28)⟩⟩,⟨⟨(R u12 Z161 12),(R (R Z1656 u95 95) u128 128),Z3620,(R Z5509 u100 100)⟩,⟨Z493,(R Z1972 u110 110),(R Z4095 u112 112),(R Z6227 u52 52)⟩,⟨(R (R Z809 u76 76) u112 112),(R (R Z2581 u52 52) u54 54),(R Z4599 u107 107),Z6909⟩,⟨Z1182,(R u57 Z3033 57),(R (R (R Z5131 u84 84) u100 100) u112 112),Z7347⟩⟩,⟨⟨Z269,Z1712,Z3741,(R Z5568 u112 112)⟩,⟨Z620,Z2083,(R (R Z4266 u90 90) u100 100),Z6717⟩,⟨Z879,Z2642,(R Z4941 u90 90),Z7048⟩,⟨(R u121 Z1274 121),Z3375,(R Z5323 u90 90),(R Z7448 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7586 u52 52),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1393 u95 95) u123 123),Z3512,(R Z5369 u90 90)⟩,⟨(R u71 Z361 71),(R (R Z1817 u103 103) u107 107),Z3826,(R Z5657 u100 100)⟩,⟨Z680,(R (R Z2346 u110 110) u125 125),(R Z4375 u100 100),(R Z6796 u28 28)⟩,⟨(R (R Z992 u28 28) u52 52),Z2764,Z5004,Z7203⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7695 u28 28) u52 52),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1565,Z3593,(R Z5443 u100 100)⟩,⟨(R u65 Z422 65),Z1928,Z3879,(R Z5733 u112 112)⟩,⟨(R u111 (R u71 Z746 71) 111),(R u57 Z2512 57),(R (R Z4487 u100 100) u112 112),(R (R Z6854 u52 52) u95 95)⟩,⟨(R (R (R u22 Z1100 22) u30 30) u54 54),(R u57 Z2938 57),(R (R Z5095 u84 84) u112 112),(R Z7276 u52 52)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R u1 Z1666 1),Z3665,(R Z5521 u100 100)⟩,⟨(R (R Z541 u76 76) u107 107),(R u7 Z1981 7),(R Z4138 u84 84),Z6295⟩,⟨(R u65 Z840 65),Z2589,Z4635,(R Z6922 u28 28)⟩,⟨(R u56 Z1200 56),(R u62 (R u57 Z3129 57) 62),(R Z5140 u84 84),(R Z7413 u28 28)⟩⟩,⟨⟨(R Z297 u86 86),(R u106 Z1743 106),Z3761,(R (R Z5591 u100 100) u112 112)⟩,⟨Z635,(R u121 (R u106 Z2119 106) 121),(R Z4283 u90 90),Z6725⟩,⟨(R (R Z913 u84 84) u86 86),(R u119 Z2651 119),(R Z4948 u90 90),Z7077⟩,⟨(R u121 Z1280 121),Z3388,(R Z5336 u90 90),(R Z7477 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7591 u28 28),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1461,Z3530,(R (R Z5390 u90 90) u112 112)⟩,⟨(R u71 Z365 71),Z1831,Z3830,(R (R Z5675 u100 100) u107 107)⟩,⟨Z692,(R u62 Z2362 62),Z4407,Z6810⟩,⟨(R u22 Z1032 22),(R u126 Z2815 126),Z5030,(R Z7213 u52 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z7743 u28 28),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3610,(R Z5449 u100 100)⟩,⟨(R u65 Z430 65),(R Z1949 u54 54),Z4063,Z5824⟩,⟨(R u12 Z771 12),(R u121 Z2541 121),(R Z4519 u107 107),(R Z6867 u52 52)⟩,⟨(R u7 Z1141 7),(R u57 Z2946 57),(R (R Z5118 u84 84) u107 107),(R Z7297 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u65 Z1694 65),Z3679,(R Z5527 u100 100)⟩,⟨(R u12 Z548 12),Z2041,(R (R Z4143 u84 84) u100 100),(R Z6443 u52 52)⟩,⟨(R u65 Z849 65),Z2602,Z4679,(R Z6957 u52 52)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R Z5165 u84 84) u112 112),(R Z7434 u28 28)⟩⟩,⟨⟨(R u71 Z319 71),Z1757,Z3775,(R Z5599 u107 107)⟩,⟨Z651,(R u108 (R u106 Z2166 106) 108),(R Z4298 u90 90),(R Z6746 u52 52)⟩,⟨Z917,(R u124 Z2694 124),(R Z4967 u100 100),(R Z7097 u28 28)⟩,⟨(R Z1312 u28 28),Z3437,(R (R Z5345 u90 90) u112 112),(R Z7499 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z7607,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1495 u95 95) u125 125),Z3563,(R (R Z5397 u90 90) u112 112)⟩,⟨(R u71 Z369 71),Z1903,Z3861,(R Z5683 u100 100)⟩,⟨(R Z703 u110 110),(R (R u111 (R (R Z2449 u103 103) u107 107) 111) u112 112),(R Z4443 u112 112),Z6818⟩,⟨(R Z1073 u86 86),(R u127 (R u119 Z2869 119) 127),(R (R Z5080 u84 84) u90 90),Z7232⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z7801 u52 52),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1646,Z3616,(R Z5473 u107 107)⟩,⟨(R u12 Z452 12),Z1960,(R Z4075 u100 100),Z6079⟩,⟨Z787,(R u121 Z2550 121),Z4539,(R Z6899 u52 52)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z5122 u84 84),Z7326⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u65 Z1701 65),Z3733,Z5560⟩,⟨(R (R (R u12 Z570 12) u28 28) u44 44),Z2048,(R (R Z4163 u84 84) u112 112),(R Z6525 u52 52)⟩,⟨(R u65 Z856 65),(R Z2611 u122 122),(R Z4913 u84 84),(R Z6982 u28 28)⟩,⟨Z1235,Z3326,(R (R Z5315 u90 90) u100 100),(R (R Z7444 u28 28) u95 95)⟩⟩,⟨⟨(R u71 Z325 71),Z1767,Z3783,(R (R Z5618 u107 107) u112 112)⟩,⟨Z657,(R (R Z2212 u44 44) u47 47),Z4318,(R Z6762 u52 52)⟩,⟨(R Z964 u84 84),(R (R Z2743 u54 54) u55 55),(R Z4984 u112 112),(R Z7132 u28 28)⟩,⟨(R Z1364 u28 28),Z3454,(R (R (R Z5354 u90 90) u100 100) u107 107),(R Z7524 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z7559 u52 52),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1389 u95 95) u123 123),Z3505,(R (R Z5359 u90 90) u100 100)⟩,⟨Z334,(R (R (R Z1813 u100 100) u103 103) u107 107),Z3806,Z5627⟩,⟨(R Z677 u30 30),(R u111 Z2332 111),(R Z4343 u112 112),Z6793⟩,⟨Z973,(R u119 Z2757 119),(R Z4996 u100 100),(R Z7192 u28 28)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7689 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u126 Z1536 126),Z3570,(R Z5419 u100 100)⟩,⟨(R u65 Z415 65),(R Z1923 u103 103),Z3876,(R Z5717 u107 107)⟩,⟨(R u71 Z736 71),(R (R Z2480 u44 44) u64 64),(R Z4471 u100 100),(R Z6841 u28 28)⟩,⟨(R u22 Z1088 22),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R Z5090 u84 84) u100 100),(R Z7252 u28 28)⟩⟩,⟨⟨Z164,(R (R Z1657 u95 95) u128 128),Z3635,(R Z5512 u107 107)⟩,⟨(R u12 Z500 12),(R Z1974 u110 110),Z4107,Z6247⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z2582 u52 52) u54 54),(R Z4607 u107 107),Z6911⟩,⟨(R u22 Z1193 22),(R u57 Z3034 57),(R (R Z5132 u84 84) u100 100),(R Z7364 u95 95)⟩⟩,⟨⟨Z288,Z1724,Z3758,(R Z5587 u100 100)⟩,⟨Z626,(R u57 Z2095 57),(R (R Z4267 u90 90) u100 100),Z6719⟩,⟨(R u22 Z882 22),Z2643,(R Z4944 u90 90),(R Z7051 u52 52)⟩,⟨(R u121 Z1276 121),Z3384,(R (R Z5328 u90 90) u100 100),(R (R Z7451 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7588 u28 28) u95 95),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u124 Z1427 124),Z3515,(R (R Z5382 u90 90) u107 107)⟩,⟨(R u71 Z362 71),Z1819,Z3827,(R Z5658 u100 100)⟩,⟨Z683,(R u62 Z2351 62),(R Z4387 u107 107),(R Z6804 u52 52)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z2770 u125 125),(R Z5005 u112 112),Z7204⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7716 u52 52),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1579 u63 63),Z3594,(R (R Z5445 u100 100) u107 107)⟩,⟨(R u65 Z424 65),Z1931,Z3881,(R (R Z5789 u107 107) u112 112)⟩,⟨(R u111 (R u71 Z749 71) 111),(R u57 Z2518 57),(R (R Z4488 u100 100) u112 112),Z6857⟩,⟨(R (R (R u22 Z1101 22) u30 30) u54 54),(R u57 Z2942 57),(R (R Z5103 u84 84) u100 100),Z7278⟩⟩,⟨⟨Z194,(R u1 Z1672 1),Z3670,(R (R Z5523 u100 100) u107 107)⟩,⟨(R (R Z543 u76 76) u107 107),(R u7 Z1984 7),(R Z4139 u84 84),Z6307⟩,⟨(R u65 Z843 65),Z2590,(R Z4651 u112 112),Z6926⟩,⟨(R u56 Z1202 56),(R u62 (R u57 Z3130 57) 62),(R (R Z5141 u84 84) u112 112),(R Z7421 u52 52)⟩⟩,⟨⟨(R Z298 u86 86),(R u106 Z1746 106),Z3762,(R Z5592 u100 100)⟩,⟨Z644,(R u121 Z2126 121),(R Z4284 u90 90),Z6726⟩,⟨(R (R Z914 u84 84) u90 90),(R u119 Z2652 119),Z4953,(R Z7080 u52 52)⟩,⟨(R Z1282 u90 90),Z3390,(R (R Z5340 u90 90) u100 100),(R Z7481 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7592 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1472 u30 30),Z3531,(R Z5391 u90 90)⟩,⟨(R u71 Z366 71),(R (R Z1843 u44 44) u52 52),Z3831,(R (R Z5676 u100 100) u107 107)⟩,⟨(R Z700 u110 110),(R u62 Z2364 62),(R Z4422 u100 100),Z6811⟩,⟨Z1067,(R (R Z2821 u86 86) u120 120),(R Z5036 u112 112),(R Z7217 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z7749 u28 28),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3613,(R Z5450 u100 100)⟩,⟨(R u65 Z431 65),Z1951,Z4067,Z6039⟩,⟨Z774,(R u121 Z2542 121),Z4523,Z6869⟩,⟨(R u7 Z1143 7),(R u121 Z2961 121),(R Z5119 u84 84),Z7301⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u65 Z1695 65),Z3716,(R Z5528 u100 100)⟩,⟨(R u12 Z551 12),(R u56 Z2042 56),(R (R Z4144 u84 84) u100 100),Z6473⟩,⟨(R u65 Z851 65),(R Z2607 u122 122),(R (R Z4905 u84 84) u90 90),(R Z6961 u28 28)⟩,⟨(R (R Z1232 u86 86) u120 120),(R u126 Z3208 126),(R Z5166 u84 84),Z7436⟩⟩,⟨⟨(R u71 Z320 71),(R u106 Z1758 106),Z3776,Z5600⟩,⟨Z652,(R u108 (R u106 Z2177 106) 108),(R Z4299 u90 90),(R Z6754 u28 28)⟩,⟨Z926,(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z4979 u100 100),Z7107⟩,⟨(R (R Z1314 u28 28) u30 30),Z3439,(R Z5346 u90 90),(R Z7510 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z7613,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1496 u95 95) u125 125),Z3564,(R (R Z5398 u90 90) u112 112)⟩,⟨(R u71 Z370 71),Z1905,Z3868,(R (R Z5687 u100 100) u112 112)⟩,⟨(R Z704 u110 110),(R (R (R Z2475 u44 44) u47 47) u64 64),Z4447,(R Z6827 u52 52)⟩,⟨(R Z1074 u86 86),(R (R u119 (R Z2874 u103 103) 119) u120 120),(R (R (R Z5081 u84 84) u90 90) u112 112),Z7233⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z7810 u52 52),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1649,Z3617,(R (R Z5474 u107 107) u112 112)⟩,⟨(R u106 Z473 106),Z1962,(R Z4076 u100 100),Z6103⟩,⟨Z798,(R u121 Z2551 121),(R Z4591 u107 107),Z6903⟩,⟨(R u71 Z1167 71),(R u62 (R u57 Z2970 57) 62),(R (R Z5127 u84 84) u100 100),Z7332⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u65 Z1703 65),Z3735,Z5561⟩,⟨(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R (R Z2077 u100 100) u103 103) u112 112) u120 120),(R Z4170 u84 84),(R (R Z6595 u52 52) u95 95)⟩,⟨Z864,(R Z2612 u122 122),(R (R Z4914 u84 84) u112 112),(R Z6990 u52 52)⟩,⟨(R u57 Z1239 57),Z3335,(R Z5319 u90 90),(R Z7445 u28 28)⟩⟩,⟨⟨(R u71 Z327 71),Z1773,Z3784,(R Z5619 u107 107)⟩,⟨Z663,Z2295,(R Z4322 u100 100),Z6782⟩,⟨(R Z966 u84 84),(R Z2744 u54 54),(R Z4991 u100 100),(R Z7156 u52 52)⟩,⟨(R Z1365 u28 28),Z3455,(R (R Z5355 u90 90) u100 100),(R Z7526 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14168 ok14168)
