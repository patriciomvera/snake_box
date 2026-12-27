import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s24982 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053928081825529884) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 138001460477960) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933972369429) (lf 792724797103849504) (lf 48933972369429) (lf 48933972369429)) (lf 3391773)) (node (node (lf 1663115) (lf 116556286296104) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 1130500273559961622) (lf 16040452263) (lf 16040452263)) (lf 139653010899150) (lf 3318163)) (node (node (lf 1220629) (lf 1053942375477067830) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 1130514568285077542) (lf 1564735) (lf 1564735)) (lf 16040943823) (lf 954848892238331932)) (node (node (lf 990895282651873428) (lf 1053947873974894656) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1777863) (lf 693636807732150280) (lf 1777863) (lf 1777863)) (lf 893021) (lf 116553870016536))) (node (node (node (lf 1138823) (lf 864776897073512476) (lf 1138823) (lf 1138823)) (node (lf 10994736874783114616842) (lf 137998104789004) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 53332287348821) (lf 972878685722574886) (lf 53332287348821) (lf 53332287348821)) (lf 3195179)) (node (node (lf 647199) (lf 128649974825000) (lf 647199) (lf 647199)) (node (lf 12953460881) (lf 1130507970409906202) (lf 12953460881) (lf 12953460881)) (lf 7181492323) (lf 3285391)) (node (node (lf 47830836387863) (lf 12885737536) (lf 47830836387863) (lf 47830836387863)) (node (lf 864796144030826654) (lf 1103489672657010736) (lf 864796144030826654) (lf 864796144030826654)) (lf 974931) (lf 11543863340)) (node (node (lf 1564831) (lf 1008926169741606998) (lf 1564831) (lf 1564831)) (node (lf 1053962173398212746) (lf 118759604551688) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1720444884832141374) (lf 100063611633688))) (node (node (node (lf 2483134469) (lf 1144000075715608604) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511147) (lf 1103464382010146836) (lf 103915728511147) (lf 103915728511147)) (lf 12765696388745191374922) (lf 3162431)) (node (node (lf 1695919) (lf 139649520484396) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 138002668584992) (lf 34638307581975) (lf 34638307581975)) (lf 61030076801099) (lf 3187075)) (node (node (lf 48929945346057) (lf 14630551642) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115490054320) (lf 134704671424600) (lf 106115490054320) (lf 106115490054320)) (lf 2023603) (lf 819207)) (node (node (lf 6644129827) (lf 1008926171352268890) (lf 6644129827) (lf 6644129827)) (node (lf 7449747535) (lf 828753600296828940) (lf 7449747535) (lf 7449747535)) (lf 3514795) (lf 116554004594712))) (node (node (node (lf 1368199) (lf 14227767336) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 1103486372243030036) (lf 4228259887) (lf 4228259887)) (lf 761941) (lf 3195211)) (node (node (lf 114361021636748) (lf 119858981978166) (lf 114361021636748) (lf 114361021636748)) (node (lf 135801968320663) (lf 1130512369127571492) (lf 135801968320663) (lf 135801968320663)) (lf 893035) (lf 85770966892568)) (node (node (lf 711654513434574986) (lf 15704457322) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 6778560579) (lf 1130534361507938372) (lf 6778560579) (lf 6778560579)) (lf 7986798679) (lf 9060532310)) (node (node (lf 6778298373) (lf 134700509380616) (lf 6778298373) (lf 6778298373)) (node (lf 1712335) (lf 828753600833699860) (lf 1712335) (lf 1712335)) (lf 3293455) (lf 119853479051288)))) (node (node (node (node (lf 155659) (lf 100066027552796) (lf 155659) (lf 155659)) (node (lf 100067236438150) (lf 134703730999304) (lf 100067236438150) (lf 100067236438150)) (node (lf 12544200349672429731860) (lf 118759604551712) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3211553)) (node (node (lf 95118293082253) (lf 6845808680) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416622121) (lf 1130507970141470742) (lf 35737416622121) (lf 35737416622121)) (lf 139653010800798) (lf 3514795)) (node (node (lf 5704491029) (lf 1008906378800791606) (lf 5704491029) (lf 5704491029)) (node (lf 69823350956063) (lf 1103478677137915946) (lf 69823350956063) (lf 69823350956063)) (lf 140203773485231) (lf 100059182333963)) (node (node (lf 1302559) (lf 116555078352980) (lf 1302559) (lf 1302559)) (node (lf 1777873) (lf 891795194289242120) (lf 1777873) (lf 1777873)) (lf 2056381) (lf 139646432772120))) (node (node (node (lf 1204363) (lf 8265096193911231774748) (lf 1204363) (lf 1204363)) (node (lf 783720904639398026) (lf 1103475376589717516) (lf 783720904639398026) (lf 783720904639398026)) (lf 53332287348761) (lf 3326251)) (node (node (lf 1187975) (lf 819749696892747820) (lf 1187975) (lf 1187975)) (node (lf 417827) (lf 1130517866014703642) (lf 417827) (lf 417827)) (lf 1603340847750594628) (lf 3359091)) (node (node (lf 84023517546408279781031942) (lf 14227783764) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9371810785588483047582) (lf 1103496269726875696) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1007667) (lf 12214951990)) (node (node (lf 35736342700049) (lf 119854821228630) (lf 35736342700049) (lf 35736342700049)) (node (lf 7315529803) (lf 6051198665889813790732) (lf 7315529803) (lf 7315529803)) (lf 3162371) (lf 14630469656))) (node (node (node (lf 10000375941) (lf 1008900880973791272) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511141) (lf 134700106776596) (lf 103915728511141) (lf 103915728511141)) (lf 14698569931) (lf 3350935)) (node (node (lf 2214731789) (lf 954857687056285740) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578646) (lf 1103473179177041956) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 109412288176133265261609034) (lf 3416479)) (node (node (lf 48930482233353) (lf 139652607492186) (lf 48930482233353) (lf 48930482233353)) (node (lf 5570601027) (lf 138004682702958) (lf 5570601027) (lf 5570601027)) (lf 1859795) (lf 835595)) (node (node (lf 15235063971) (lf 123153356193888) (lf 15235063971) (lf 15235063971)) (node (lf 14027448523) (lf 7674521155976508391444) (lf 14027448523) (lf 14027448523)) (lf 3227913) (lf 116555078336536))) (node (node (node (lf 79790579942186610048679940) (lf 835624) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449468971) (lf 1130514567077117972) (lf 7449468971) (lf 7449468971)) (lf 14832853205) (lf 3391829)) (node (node (lf 5570207763) (lf 139650191573046) (lf 5570207763) (lf 5570207763)) (node (lf 9076626847213796245654) (lf 1130534359360454692) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 892973) (lf 196615)) (node (node (lf 981871590588432522) (lf 8043735284817523802176) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1630279) (lf 1130517869235929162) (lf 1630279) (lf 1630279)) (lf 206716307161176) (lf 123154362843232)) (node (node (lf 94569074278532) (lf 134701180551176) (lf 94569074278532) (lf 94569074278532)) (node (lf 1728595) (lf 792716001010778134) (lf 1728595) (lf 1728595)) (lf 3277077) (lf 123153356161048)))) (node (node (node (node (lf 548883) (lf 8633895967397272535068) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 134704670638088) (lf 26940786663433) (lf 26940786663433)) (node (lf 9003002018649834406036) (lf 7674638258362913259556) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3162407)) (node (node (lf 774698310208405636) (lf 1053962166686400552) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11215908654132681342992) (lf 1130534358420930582) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 53332287299617) (lf 3457381)) (node (node (lf 85771907383428) (lf 1053942375477182518) (lf 85771907383428) (lf 85771907383428)) (node (lf 11732696719070564040734) (lf 1130507971483648042) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 1958065) (lf 116553870016523)) (node (node (lf 2080595991) (lf 981901273710936148) (lf 2080595991) (lf 2080595991)) (node (lf 7181295691) (lf 91262015504392) (lf 7181295691) (lf 7181295691)) (lf 1941725) (lf 94564711235608))) (node (node (node (lf 1597603) (lf 85768618557468) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 134702523580428) (lf 1417261) (lf 1417261)) (lf 66526426865689) (lf 3309873)) (node (node (lf 1302667) (lf 116559775957036) (lf 1302667) (lf 1302667)) (node (lf 3422855189) (lf 137999849668640) (lf 3422855189) (lf 3422855189)) (lf 65428391780423) (lf 3252619)) (node (node (lf 100065692762246) (lf 14228062292) (lf 100065692762246) (lf 100065692762246)) (node (lf 175926223028272) (lf 134702926594110) (lf 175926223028272) (lf 175926223028272)) (lf 13651140118577370775602) (lf 100064618659894)) (node (node (lf 87046201075363972919820304) (lf 1144037459110920278) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033730061) (lf 828743704692031500) (lf 5033730061) (lf 5033730061)) (lf 3227907) (lf 15704342552))) (node (node (node (lf 13221666949) (lf 1144008871808172072) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 1103473178103300116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1810525) (lf 3547567)) (node (node (lf 3288473609) (lf 1008900881242652716) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 1103478676735262756) (lf 105015777091751) (lf 105015777091751)) (lf 131407411765419) (lf 3539325)) (node (node (lf 50029725442067) (lf 139653010145376) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624713411) (lf 1130517868430622782) (lf 13624713411) (lf 13624713411)) (lf 2007253) (lf 1106040)) (node (node (lf 12013887651) (lf 1144042956669141092) (lf 12013887651) (lf 12013887651)) (node (lf 13893198023) (lf 6125057704176870785044) (lf 13893198023) (lf 13893198023)) (lf 3178765) (lf 119852807929880))) (node (node (node (lf 1138699) (lf 954868679756480552) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 1130534358286712852) (lf 11879702699) (lf 11879702699)) (lf 14832803997) (lf 3359063)) (node (node (lf 12013707411) (lf 8043735279319965663286) (lf 12013707411) (lf 12013707411)) (node (lf 12886417590) (lf 1130500274633703462) (lf 12886417590) (lf 12886417590)) (lf 1957999) (lf 116557561364504)) (node (node (lf 18143888187405) (lf 105559827857472) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 1103500669920936016) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2056315) (lf 10469212184)) (node (node (lf 1368103) (lf 134701583253512) (lf 1368103) (lf 1368103)) (node (lf 5839151171) (lf 828753600967917590) (lf 5839151171) (lf 5839151171)) (lf 3277079) (lf 8053899288)))) (node (node (node (node (lf 1138821) (lf 10469802012) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1103463281961631756) (lf 1400875) (lf 1400875)) (node (lf 47834326425623) (lf 882806693175001126) (lf 47834326425623) (lf 47834326425623)) (lf 3309863)) (node (node (lf 385041) (lf 123153356161064) (lf 385041) (lf 385041)) (node (lf 12953460911) (lf 1130496975293464602) (lf 12953460911) (lf 12953460911)) (lf 123709823844560) (lf 3359083)) (node (node (lf 954848892909928580) (lf 116561118134336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200686117039) (lf 1130517867088445482) (lf 140200686117039) (lf 140200686117039)) (lf 1712305) (lf 6845431819)) (node (node (lf 12819095707) (lf 116555078467668) (lf 12819095707) (lf 12819095707)) (node (lf 58829979607107) (lf 101166075904008) (lf 58829979607107) (lf 58829979607107)) (lf 2089087) (lf 100061329932312))) (node (node (node (lf 1409359877) (lf 1008892085149630492) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 1130512367516958732) (lf 26941055082509) (lf 26941055082509)) (lf 15034163412) (lf 3473717)) (node (node (lf 1433735) (lf 11543543852) (lf 1433735) (lf 1433735)) (node (lf 20669825044) (lf 16845832224) (lf 20669825044) (lf 20669825044)) (lf 1925227) (lf 3449251)) (node (node (lf 13745439023113) (lf 835670) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115557171377) (lf 134703731900490) (lf 106115557171377) (lf 106115557171377)) (lf 2007219) (lf 14228185172)) (node (node (lf 2885984291) (lf 128649974825046) (lf 2885984291) (lf 2885984291)) (node (lf 7315431437) (lf 7453151215494289850380) (lf 7315431437) (lf 7315431437)) (lf 3293443) (lf 105558888153112))) (node (node (node (lf 188423) (lf 1008906378532012072) (lf 188423) (lf 188423)) (node (lf 8707709976289488437388) (lf 1103478675661520916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6241869853) (lf 3260743)) (node (node (lf 5436219409) (lf 94566053871660) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669479) (lf 1103486373316771876) (lf 135802102669479) (lf 135802102669479)) (lf 9224435015574619766954) (lf 3441023)) (node (node (lf 10404368998033204142090) (lf 17046683748) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 14161600707) (lf 1130512371275055172) (lf 14161600707) (lf 14161600707)) (lf 8121147479) (lf 981901276328181844)) (node (node (lf 3020234789) (lf 134700106678280) (lf 3020234789) (lf 3020234789)) (node (lf 16040714439) (lf 7305649324896429572116) (lf 16040714439) (lf 16040714439)) (lf 3162383) (lf 128649974693912))) (node (node (node (lf 614411) (lf 116554004594728) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 1130493676490096662) (lf 11745452199) (lf 11745452199)) (lf 17114603727) (lf 3359067)) (node (node (lf 14161207443) (lf 981884780365398070) (lf 14161207443) (lf 14161207443)) (node (lf 12953559213) (lf 1130507971215212582) (lf 12953559213) (lf 12953559213)) (lf 69826438291535) (lf 139647037456408)) (node (node (lf 103914386137229) (lf 1008911876358930496) (lf 103914386137229) (lf 103914386137229)) (node (lf 14564253893) (lf 747678904554258440) (lf 14564253893) (lf 14564253893)) (lf 2089211) (lf 1053928081825431576)) (node (node (lf 56628540203047) (lf 16443179016) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698569923) (lf 747682203089240090) (lf 14698569923) (lf 14698569923)) (lf 3195163) (lf 954848888546983964))))) (node (node (node (node (node (lf 155653) (lf 85769960357916) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 134703328296968) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51133264076821) (lf 101166210138144) (lf 51133264076821) (lf 51133264076821)) (lf 3440925)) (node (node (lf 3020136461) (lf 1144030862041055272) (lf 3020136461) (lf 3020136461)) (node (lf 16040583343) (lf 134702523662358) (lf 16040583343) (lf 16040583343)) (lf 123159933730974) (lf 3408225)) (node (node (lf 5704425491) (lf 100063611895862) (lf 5704425491) (lf 5704425491)) (node (lf 35738356211759) (lf 1103496269055787046) (lf 35738356211759) (lf 35738356211759)) (lf 16040943791) (lf 1053928081825431559)) (node (node (lf 990895282651873420) (lf 981901273039814740) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14564335813) (lf 82465519747080) (lf 14564335813) (lf 14564335813)) (lf 208915397443676) (lf 123151745089560))) (node (node (node (lf 1204359) (lf 864776898415689756) (lf 1204359) (lf 1204359)) (node (lf 10994736874783047434250) (lf 1103472078054785036) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 66526426882133) (lf 1071957877524906022) (lf 66526426882133) (lf 66526426882133)) (lf 3244331)) (node (node (lf 647215) (lf 128650914381864) (lf 647215) (lf 647215)) (node (lf 864788446912544912) (lf 1130511268944838682) (lf 864788446912544912) (lf 864788446912544912)) (lf 15772442819) (lf 3309935)) (node (node (lf 47832447000599) (lf 128655746220096) (lf 47832447000599) (lf 47832447000599)) (node (lf 1144019871287656622) (lf 1130512369932877872) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 974899) (lf 94567060504620)) (node (node (lf 35736342732825) (lf 119853479051350) (lf 35736342732825) (lf 35736342732825)) (node (lf 1053962173196812426) (lf 5534689831825006821388) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 17114783983) (lf 12885426200))) (node (node (node (lf 2483200005) (lf 1053928082765594652) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292621) (lf 1130485979774369812) (lf 97318390292621) (lf 97318390292621)) (lf 12765696388745191374874) (lf 3244351)) (node (node (lf 7600842271574581133446) (lf 954857684774584364) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 65425170161703) (lf 134704670638112) (lf 65425170161703) (lf 65425170161703)) (lf 61030076801067) (lf 3219847)) (node (node (lf 18143619751945) (lf 14630568026) (lf 18143619751945) (lf 18143619751945)) (node (lf 1597507) (lf 118759604838488) (lf 1597507) (lf 1597507)) (lf 2056419) (lf 1106020)) (node (node (lf 11208532131) (lf 1053962166686482522) (lf 11208532131) (lf 11208532131)) (node (lf 5302214727) (lf 7674755338759085572108) (lf 5302214727) (lf 5302214727)) (lf 3383707) (lf 981901273039798296))) (node (node (node (lf 1630343) (lf 14630469672) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 1130507970007253012) (lf 7449485359) (lf 7449485359)) (lf 6241820701) (lf 3342667)) (node (node (lf 1204243) (lf 12214632502) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 1130514568150859812) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7315742765) (lf 85771235328024)) (node (node (lf 8043492070650799079562) (lf 139653681234026) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6778691653) (lf 1130514570432561222) (lf 6778691653) (lf 6778691653)) (lf 7986798647) (lf 9060679766)) (node (node (lf 88255274378863047984037892) (lf 137999044263944) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1843409) (lf 972878684514615316) (lf 1843409) (lf 1843409)) (lf 3326223) (lf 1053962166686400536)))) (node (node (node (node (lf 286731) (lf 819740899860201500) (lf 286731) (lf 286731)) (node (lf 819750800901554310) (lf 138002265882632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12544200348022960848916) (lf 130854232637472) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3244321)) (node (node (lf 95118293049477) (lf 8053768232) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416605737) (lf 1130512368188047382) (lf 35737416605737) (lf 35737416605737)) (lf 139652608147614) (lf 3375461)) (node (node (lf 5704425477) (lf 8634085132875273601078) (lf 5704425477) (lf 5704425477)) (node (lf 11732417495893667069982) (lf 1130500274902138922) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1144045712696787118) (lf 1105960)) (node (node (lf 2214846491) (lf 1053958868151484500) (lf 2214846491) (lf 2214846491)) (node (lf 118761216065732) (lf 936831191234035720) (lf 118761216065732) (lf 118761216065732)) (lf 2007277) (lf 11543085080))) (node (node (node (lf 1335435) (lf 954848889621086236) (lf 1335435) (lf 1335435)) (node (lf 1053937981860438154) (lf 1130496974353940492) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 66526426882073) (lf 3178801)) (node (node (lf 1302673) (lf 8633895976193365557292) (lf 1302673) (lf 1302673)) (node (lf 417811) (lf 1130534358689366042) (lf 417811) (lf 417811)) (lf 1603340847750594596) (lf 3391859)) (node (node (lf 100615985488019) (lf 119860995244116) (lf 100615985488019) (lf 100615985488019)) (node (lf 1144019320927797406) (lf 1130517867491098672) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 811091) (lf 954863185621057590)) (node (node (lf 53330676293657) (lf 123152013983830) (lf 53330676293657) (lf 53330676293657)) (node (lf 5436432397) (lf 6124985642184786214924) (lf 5436432397) (lf 5436432397)) (lf 3187075) (lf 15033171992))) (node (node (node (lf 11074117765) (lf 94564711235624) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 137998641659924) (lf 97318390243469) (lf 97318390243469)) (lf 14698569883) (lf 3408193)) (node (node (lf 3288473613) (lf 94564711579692) (lf 3288473613) (lf 3288473613)) (node (lf 11437512780695877238806) (lf 1130494776941264932) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 109412288176133265261609002) (lf 3441021)) (node (node (lf 10330573015638421454868) (lf 15033204832) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 5033746499) (lf 1130511271360757822) (lf 5033746499) (lf 5033746499)) (lf 1859763) (lf 1138790)) (node (node (lf 11476983971) (lf 1144037459110953056) (lf 11476983971) (lf 11476983971)) (node (lf 14027448519) (lf 792714901499150356) (lf 14027448519) (lf 14027448519)) (lf 3260681) (lf 1053958868151468056))) (node (node (node (lf 9739988966106397196292) (lf 15704342568) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228243495) (lf 1103496267847827476) (lf 4228243495) (lf 4228243495)) (lf 14832853149) (lf 3424597)) (node (node (lf 1812127763) (lf 8633941017687197483062) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 1103475378334548006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1941739) (lf 1105944)) (node (node (lf 1286173) (lf 954868682172563520) (lf 1286173) (lf 1286173)) (node (lf 56630687883331) (lf 1103500669518282826) (lf 56630687883331) (lf 56630687883331)) (lf 25233924214) (lf 123154362990688)) (node (node (lf 11074289796) (lf 137999715434504) (lf 11074289796) (lf 11074289796)) (node (lf 5839167571) (lf 101165136347158) (lf 5839167571) (lf 5839167571)) (lf 3162391) (lf 1144037459110920216)))) (node (node (node (node (lf 548899) (lf 819740902141902876) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 138003205521416) (lf 26940786647049) (lf 26940786647049)) (node (lf 9003002017000365523092) (lf 828755801064947750) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211559)) (node (node (lf 774704907479523466) (lf 1144034160575987752) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11215908654132681310224) (lf 137999044313114) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 1585320401323098192) (lf 3506533)) (node (node (lf 954848892909928580) (lf 100063612010550) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691372719) (lf 1103489672254357546) (lf 106115691372719) (lf 106115691372719)) (lf 16040730801) (lf 9060401192)) (node (node (lf 4228112411) (lf 981901275053113428) (lf 4228112411) (lf 4228112411)) (node (lf 6107521091) (lf 96760244731912) (lf 6107521091) (lf 6107521091)) (lf 1941693) (lf 94566053412888))) (node (node (node (lf 7158066364012550996100) (lf 1053928081825906716) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 138001058463756) (lf 26941055131685) (lf 26941055131685)) (lf 66526963769369) (lf 3375413)) (node (node (lf 1433739) (lf 11543429164) (lf 1433739) (lf 1433739)) (node (lf 20669939748) (lf 138000118136864) (lf 20669939748) (lf 20669939748)) (lf 61029808136231) (lf 3375481)) (node (node (lf 100066162565254) (lf 139652204838996) (lf 100066162565254) (lf 100066162565254)) (node (lf 175926223028256) (lf 138001461477438) (lf 175926223028256) (lf 175926223028256)) (lf 2023669) (lf 1053942377423388726)) (node (node (lf 87046201075363972919787536) (lf 6845923414) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 6241787973) (lf 7010429357724455305228) (lf 6241787973) (lf 6241787973)) (lf 3252619) (lf 983064))) (node (node (node (lf 13221798021) (lf 12214255656) (lf 13221798021) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 1130494775867523092) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 6510321755) (lf 3162439)) (node (node (lf 5435957257) (lf 1008900882584829996) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091735) (lf 1130500274499485732) (lf 105015777091735) (lf 105015777091735)) (lf 9224444023324234498250) (lf 3359103)) (node (node (lf 50029859659795) (lf 835684) (lf 50029859659795) (lf 50029859659795)) (node (lf 14161584323) (lf 1103500668712976446) (lf 14161584323) (lf 14161584323)) (lf 2023543) (lf 983051)) (node (node (lf 15235113123) (lf 128650914381926) (lf 15235113123) (lf 15235113123)) (node (lf 1695947) (lf 6493992585651732906004) (lf 1695947) (lf 1695947)) (lf 3195149) (lf 123151745466392))) (node (node (node (lf 106507) (lf 105558888153128) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 1130488178931875862) (lf 11879702695) (lf 11879702695)) (lf 1008927827197329564) (lf 3408215)) (node (node (lf 14161191059) (lf 954863183272247350) (lf 14161191059) (lf 14161191059)) (node (lf 1515702) (lf 134702523793446) (lf 1515702) (lf 1515702)) (lf 69826438324327) (lf 9060401176)) (node (node (lf 10478164982626875768844) (lf 105559962075200) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 13893165251) (lf 1130534362313244752) (lf 13893165251) (lf 13893165251)) (lf 1040507) (lf 954848888546885656)) (node (node (lf 56627600613411) (lf 138000118136840) (lf 56627600613411) (lf 56627600613411)) (node (lf 14698586323) (lf 891813891356016662) (lf 14698586323) (lf 14698586323)) (lf 3293463) (lf 139646433280024)))) (node (node (node (node (lf 1204357) (lf 128653330300956) (lf 1204357) (lf 1204357)) (node (lf 58827026571307) (lf 1130484879725854732) (lf 58827026571307) (lf 58827026571307)) (node (lf 12618104419557713788998) (lf 891813892429758502) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3326247)) (node (node (lf 647185) (lf 128649974808616) (lf 647185) (lf 647185)) (node (lf 106114751766673) (lf 1130500273828397082) (lf 106114751766673) (lf 106114751766673)) (lf 1859683) (lf 3391851)) (node (node (lf 116558702747780) (lf 12885606464) (lf 116558702747780) (lf 116558702747780)) (node (lf 140200686117023) (lf 1130534359763107882) (lf 140200686117023) (lf 140200686117023)) (lf 130857723101360) (lf 128652189450280)) (node (node (lf 1302683) (lf 1053958868151599188) (lf 1302683) (lf 1302683)) (node (lf 99740291233317385788735498) (lf 101166210138120) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 69826975227967) (lf 981884780365135896))) (node (node (node (lf 2483101701) (lf 1008892086491807772) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416781) (lf 1130514566540247052) (lf 59926672416781) (lf 59926672416781)) (lf 1794139) (lf 3506485)) (node (node (lf 1695879) (lf 11543560236) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 138001460477984) (lf 1499191) (lf 1499191)) (lf 61030211084363) (lf 3473785)) (node (node (lf 48929945346069) (lf 15704342614) (lf 48929945346069) (lf 48929945346069)) (node (lf 869299194305118384) (lf 138002266783818) (lf 869299194305118384) (lf 869299194305118384)) (lf 2056439) (lf 1106006)) (node (node (lf 2886000675) (lf 8053899350) (lf 2886000675) (lf 2886000675)) (node (lf 1695823) (lf 7674512144379207122956) (lf 1695823) (lf 1695823)) (lf 3318163) (lf 1008911876090232856))) (node (node (node (lf 319495) (lf 100062269456424) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 1130500273425743892) (lf 1433647) (lf 1433647)) (lf 6510321749) (lf 3293511)) (node (node (lf 11879456909) (lf 1144008871808630828) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841239) (lf 1130507971080994852) (lf 105015642841239) (lf 105015642841239)) (lf 9224444022773874507946) (lf 3539327)) (node (node (lf 10404368998033136959498) (lf 15704342630) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15235342531) (lf 1103492972534120516) (lf 15235342531) (lf 15235342531)) (lf 8121147447) (lf 116557293224020)) (node (node (lf 55528357437477) (lf 137998641561608) (lf 55528357437477) (lf 55528357437477)) (node (lf 1958095) (lf 7674584206371291693076) (lf 1958095) (lf 1958095)) (lf 3211535) (lf 8053768216))) (node (node (node (lf 1155211) (lf 1008922871206674472) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 1103473178237517846) (lf 12819226795) (lf 12819226795)) (lf 17114603679) (lf 3391835)) (node (node (lf 12013756563) (lf 1008906378532274230) (lf 12013756563) (lf 12013756563)) (node (lf 12953559197) (lf 1103489671985922086) (lf 12953559197) (lf 12953559197)) (lf 13503516619794991923246) (lf 819740903148535836)) (node (node (lf 121506572181645) (lf 1008911877701107776) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630405) (lf 792714901499052040) (lf 1630405) (lf 1630405)) (lf 2056427) (lf 85769960259608)) (node (node (lf 88858040197222780681601030) (lf 12349038600) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698569875) (lf 828753601236353050) (lf 14698569875) (lf 14698569875)) (lf 3244315) (lf 981870486713860124))))) (node (node (node (node (node (lf 286725) (lf 774704904525938716) (lf 286725) (lf 286725)) (node (lf 95668720124038) (lf 134703462531080) (lf 95668720124038) (lf 95668720124038)) (node (lf 48933972254741) (lf 936839987327189024) (lf 48933972254741) (lf 48933972254741)) (lf 3522845)) (node (node (lf 80999653353768227677749252) (lf 123151745466408) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 101165137092630) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 139653010899102) (lf 3440993)) (node (node (lf 1946361877) (lf 981884781036519478) (lf 1946361877) (lf 1946361877)) (node (lf 69823350956087) (lf 1130517866820010022) (lf 69823350956087) (lf 69823350956087)) (lf 17114718415) (lf 94567060045864)) (node (node (lf 8117414155484147122316) (lf 1008922871206690900) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1712325) (lf 792716001010696200) (lf 1712325) (lf 1712325)) (lf 2056429) (lf 6711214104))) (node (node (node (lf 1335431) (lf 954848888681562140) (lf 1335431) (lf 1335431)) (node (lf 129204361732267) (lf 1130493675819008012) (lf 129204361732267) (lf 129204361732267)) (node (lf 48934106603545) (lf 972878686393663536) (lf 48934106603545) (lf 48934106603545)) (lf 3260715)) (node (node (lf 81605370723245044590002182) (lf 1144042956669141032) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 1130512368456482842) (lf 1466419) (lf 1466419)) (lf 15772442787) (lf 3342703)) (node (node (lf 84022336846697872777953286) (lf 12885884992) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1144019871287656606) (lf 1103492971191943216) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 1007715) (lf 94567328940076)) (node (node (lf 53328528777241) (lf 119853613269078) (lf 53328528777241) (lf 53328528777241)) (node (lf 8634058124478159274122) (lf 5682263784414951669772) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 17114718399) (lf 14227767320))) (node (node (node (lf 4630683653) (lf 11543085096) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577771) (lf 1103466581033435156) (lf 130304007577771) (lf 130304007577771)) (lf 14832853195) (lf 3277119)) (node (node (lf 1187857) (lf 8043735273822407524396) (lf 1187857) (lf 1187857)) (node (lf 65425170161687) (lf 138003205521440) (lf 65425170161687) (lf 65425170161687)) (lf 61030076604459) (lf 3375485)) (node (node (lf 48930482233365) (lf 128657491050586) (lf 48930482233365) (lf 48930482233365)) (node (lf 4765294659) (lf 138003206307928) (lf 4765294659) (lf 4765294659)) (lf 2056403) (lf 819211)) (node (node (lf 11476967587) (lf 1053962167626055770) (lf 11476967587) (lf 11476967587)) (node (lf 7449731147) (lf 6493929535256949604372) (lf 7449731147) (lf 7449731147)) (lf 3178761) (lf 1008922871206674456))) (node (node (node (lf 22541666164741) (lf 15033172008) (lf 22541666164741) (lf 22541666164741)) (node (lf 3154468903) (lf 1103489670777962516) (lf 3154468903) (lf 3154468903)) (lf 761885) (lf 3178833)) (node (node (lf 1543675923) (lf 128655075131446) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 1103496268921569316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 893029) (lf 2684551179)) (node (node (lf 981871590655615114) (lf 17046683768) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14295801989) (lf 1130517868967493702) (lf 14295801989) (lf 14295801989)) (lf 7986667575) (lf 139647037456470)) (node (node (lf 94569074278532) (lf 16441933832) (lf 94569074278532) (lf 94569074278532)) (node (lf 1712273) (lf 6125012669280108625942) (lf 1712273) (lf 1712273)) (lf 3195157) (lf 123152013983768)))) (node (node (node (node (lf 548875) (lf 8043600157037493141532) (lf 548875) (lf 548875)) (node (lf 26940786663461) (lf 134704133701640) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311307415701) (lf 828753601907441700) (lf 119311307415701) (lf 119311307415701)) (lf 3277089)) (node (node (lf 6346382602072256233604) (lf 139646433148968) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91880723694654925561987088) (lf 1130514567211335702) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1843297) (lf 3391845)) (node (node (lf 83418980732527781374738436) (lf 1008906380142968886) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11732696719620923834398) (lf 134702523826218) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 1958125) (lf 327691)) (node (node (lf 2214846487) (lf 116556286312532) (lf 2214846487) (lf 2214846487)) (node (lf 1663051) (lf 84664543035400) (lf 1663051) (lf 1663051)) (lf 2007261) (lf 954857684640038936))) (node (node (node (lf 1335443) (lf 8634031075386093895708) (lf 1335443) (lf 1335443)) (node (lf 1053936882281627786) (lf 1103478675124649996) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 66526963769429) (lf 3244337)) (node (node (lf 1433745) (lf 819749698234925100) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 134701180551200) (lf 12282388643) (lf 12282388643)) (lf 1603336999258325028) (lf 3424627)) (node (node (lf 819742003734659206) (lf 123159530176596) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581121) (lf 1103500667773452336) (lf 1581121) (lf 1581121)) (lf 811059) (lf 100064618528822)) (node (node (lf 87045020344130017658339344) (lf 1053965465221333078) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 6241738821) (lf 6272559594774731063308) (lf 6241738821) (lf 6241738821)) (lf 3195139) (lf 819224))) (node (node (node (lf 13221601413) (lf 1053936877918584872) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 1103472078591655956) (lf 130303739076749) (lf 130303739076749)) (lf 14698504347) (lf 3440961)) (node (node (lf 5435957261) (lf 94566053756972) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091763) (lf 1103475378200330276) (lf 105015777091763) (lf 105015777091763)) (lf 109412288167125515646877738) (lf 3473789)) (node (node (lf 10330573015638421438472) (lf 15033221216) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 6644359235) (lf 1130512370872401982) (lf 6644359235) (lf 6644359235)) (lf 1728691) (lf 15704342535)) (node (node (lf 12013854883) (lf 1053965466160939104) (lf 12013854883) (lf 12013854883)) (node (lf 1712335) (lf 101165002129428) (lf 1712335) (lf 1712335)) (lf 3293449) (lf 116556286296088))) (node (node (node (lf 9740061023700435124228) (lf 983080) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449468967) (lf 1130517865612050452) (lf 7449468967) (lf 7449468967)) (lf 15101305045) (lf 3490133)) (node (node (lf 10134659219) (lf 864791192066850870) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1130496976098770982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15906726061) (lf 196619)) (node (node (lf 18143888236565) (lf 981890277923536960) (lf 18143888236565) (lf 18143888236565)) (node (lf 12027664488512300269574) (lf 1103512764146368586) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 206716307161176) (lf 85764591550488)) (node (node (lf 94569074278532) (lf 134701314785288) (lf 94569074278532) (lf 94569074278532)) (node (lf 6107603027) (lf 936831191234117654) (lf 6107603027) (lf 6107603027)) (lf 3211543) (lf 128649974808600)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119857237147676) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333091880732508168) (lf 134706147213320) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 9003002018649834291348) (lf 828759099599880230) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227943)) (node (node (lf 774704907278172292) (lf 123152013983784) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 106114751783085) (lf 1130493676758532122) (lf 106114751783085) (lf 106114751783085)) (lf 1585320401323098144) (lf 3539301)) (node (node (lf 116558702747794) (lf 1144014369366769718) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115691372703) (lf 1130512369530224682) (lf 106115691372703) (lf 106115691372703)) (lf 1941713) (lf 123154362794024)) (node (node (lf 4228112407) (lf 1008922871475208276) (lf 4228112407) (lf 4228112407)) (node (lf 7181393995) (lf 12348293128) (lf 7181393995) (lf 7181393995)) (lf 1810621) (lf 12214255640))) (node (node (node (lf 1089541) (lf 981870487385358364) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 1130507969470382092) (lf 26941055131661) (lf 26941055131661)) (lf 12691792317210438565912) (lf 3391797)) (node (node (lf 1695883) (lf 119858310889516) (lf 1695883) (lf 1695883)) (node (lf 20669939732) (lf 138000520839200) (lf 20669939732) (lf 20669939732)) (lf 65427854647335) (lf 3408249)) (node (node (lf 819742003734659206) (lf 15033172054) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926222913568) (lf 134703329247300) (lf 175926222913568) (lf 175926222913568)) (lf 2007267) (lf 100064618807350)) (node (node (lf 1335331) (lf 8053882966) (lf 1335331) (lf 1335331)) (node (lf 7315529797) (lf 7231790286609372577804) (lf 7315529797) (lf 7315529797)) (lf 3260675) (lf 17046683672))) (node (node (node (lf 1105927) (lf 954863182198259752) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486540) (lf 1103475377126588436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6241869909) (lf 3211591)) (node (node (lf 3288604689) (lf 94564845912108) (lf 3288604689) (lf 3288604689)) (node (lf 135802505339063) (lf 134702523777060) (lf 135802505339063) (lf 135802505339063)) (lf 9224444023324234498218) (lf 3383707)) (node (node (lf 10404098780955983101962) (lf 15704342628) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 15235326147) (lf 1130534361105285182) (lf 15235326147) (lf 15235326147)) (lf 8523817079) (lf 1138808)) (node (node (lf 1351717) (lf 134699569741832) (lf 1351717) (lf 1351717)) (node (lf 16040714443) (lf 828752501322055700) (lf 16040714443) (lf 16040714443)) (lf 3244301) (lf 6711590936))) (node (node (node (lf 221195) (lf 105559827677224) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 137998775877654) (lf 12819243183) (lf 12819243183)) (lf 17114603739) (lf 3490135)) (node (node (lf 10403111059) (lf 8634031089679745056822) (lf 10403111059) (lf 10403111059)) (node (lf 12886417590) (lf 138001058676774) (lf 12886417590) (lf 12886417590)) (lf 61030076833871) (lf 119852807421959)) (node (node (lf 86322065875085) (lf 105561170034752) (lf 86322065875085) (lf 86322065875085)) (node (lf 113263053914246) (lf 666609712007053320) (lf 113263053914246) (lf 113263053914246)) (lf 1007723) (lf 1008892084880637976)) (node (node (lf 56628003282983) (lf 134701985955848) (lf 56628003282983) (lf 56628003282983)) (node (lf 14295916739) (lf 972878684648833046) (lf 14295916739) (lf 14295916739)) (lf 3490073) (lf 774704900767809564)))) (node (node (node (node (lf 1335429) (lf 10469965852) (lf 1335429) (lf 1335429)) (node (lf 10994466657705893576714) (lf 1130485979237498892) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12618104419557713788950) (lf 909828290939273254) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3457321)) (node (node (lf 253963) (lf 8053882920) (lf 253963) (lf 253963)) (node (lf 12953460909) (lf 134702523695130) (lf 12953460909) (lf 12953460909)) (lf 6913040483) (lf 3441003)) (node (node (lf 1237015) (lf 119859653066816) (lf 1237015) (lf 1237015)) (node (lf 140200551833775) (lf 134702523875376) (lf 140200551833775) (lf 140200551833775)) (lf 1007735) (lf 9060679720)) (node (node (lf 12819095703) (lf 116556286427220) (lf 12819095703) (lf 12819095703)) (node (lf 981897982089117834) (lf 101166881308680) (lf 981897982089117834) (lf 981897982089117834)) (lf 1720444884832141422) (lf 100062269456408))) (node (node (node (lf 4630585349) (lf 1053928081826021404) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 1130517865075179532) (lf 59926403915789) (lf 59926403915789)) (lf 51133398212635) (lf 3522869)) (node (node (lf 1433759) (lf 128654404042796) (lf 1433759) (lf 1433759)) (node (lf 34638307680295) (lf 138001997414432) (lf 34638307680295) (lf 34638307680295)) (lf 61030211084331) (lf 3506553)) (node (node (lf 18143619768329) (lf 983126) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115624304824) (lf 134704134553680) (lf 106115624304824) (lf 106115624304824)) (lf 2023651) (lf 14630838362)) (node (node (lf 3422871587) (lf 139646433280086) (lf 3422871587) (lf 3422871587)) (node (lf 5436465227) (lf 7969660049559096819724) (lf 5436465227) (lf 5436465227)) (lf 3350935) (lf 105559827677208))) (node (node (node (lf 581639) (lf 1053942375476805672) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 134702523645972) (lf 3288719403) (lf 3288719403)) (lf 794717) (lf 3342663)) (node (node (lf 14026940557) (lf 1053936878858616876) (lf 14026940557) (lf 14026940557)) (node (lf 105015642742935) (lf 1103489671851704356) (lf 105015642742935) (lf 105015642742935)) (lf 1941613) (lf 9059893259)) (node (node (lf 87421711769747) (lf 983142) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161633475) (lf 1103500669115629636) (lf 14161633475) (lf 14161633475)) (lf 8523800663) (lf 119852807929863)) (node (node (lf 6778331173) (lf 134700240912392) (lf 6778331173) (lf 6778331173)) (node (lf 1712209) (lf 8781388850795878055956) (lf 1712209) (lf 1712209)) (lf 3244303) (lf 139646433148952))) (node (node (node (lf 1269899) (lf 116554944118824) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 1130494776001740822) (lf 16040452267) (lf 16040452267)) (lf 17114554575) (lf 3440987)) (node (node (lf 14161240211) (lf 100062269718582) (lf 14161240211) (lf 14161240211)) (node (lf 12684992669) (lf 1130512369261789222) (lf 12684992669) (lf 12684992669)) (lf 13503584176538181550126) (lf 10470088732)) (node (node (lf 846763051944411276) (lf 105559962189888) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14564335815) (lf 101165002031112) (lf 14564335815) (lf 14564335815)) (lf 2056411) (lf 94560953106456)) (node (node (lf 88859811084653856798556166) (lf 16845832200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981901281160872082) (lf 747687700647411744) (lf 981901281160872082) (lf 981901281160872082)) (lf 3277083) (lf 1008892084880736284))))) (node (node (node (node (node (lf 548869) (lf 774704905868115996) (lf 548869) (lf 548869)) (node (lf 100066766635142) (lf 138001997414408) (lf 100066766635142) (lf 100066766635142)) (node (lf 12544200349672429731908) (lf 108863999754272) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3178785)) (node (node (lf 95117487743109) (lf 6711590952) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450033) (lf 138001058545686) (lf 1450033) (lf 1450033)) (lf 1144037465285836958) (lf 3490145)) (node (node (lf 5704458261) (lf 981884782378696758) (lf 5704458261) (lf 5704458261)) (node (lf 69823350956079) (lf 1130534359494672422) (lf 69823350956079) (lf 69823350956079)) (lf 17114718383) (lf 100064618266664)) (node (node (lf 990895282651824268) (lf 116554944135252) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1777861) (lf 101165136265224) (lf 1777861) (lf 1777861)) (lf 2056413) (lf 128649974317080))) (node (node (node (lf 1597575) (lf 8043735265026314502172) (lf 1597575) (lf 1597575)) (node (lf 129204227498147) (lf 1130494775330652172) (lf 129204227498147) (lf 129204227498147)) (node (lf 66526963769431) (lf 972881985465417790) (lf 66526963769431) (lf 66526963769431)) (lf 3309867)) (node (node (lf 1187979) (lf 100067101294636) (lf 1187979) (lf 1187979)) (node (lf 450611) (lf 1130514567479771162) (lf 450611) (lf 450611)) (lf 59930162274341) (lf 3482023)) (node (node (lf 84023517438318590189256710) (lf 139650862661696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1144019871287591070) (lf 1130514568956166192) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 1007699) (lf 12214919222)) (node (node (lf 53330676293661) (lf 1053962166686400598) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436432453) (lf 666609712812425228) (lf 5436432453) (lf 5436432453)) (lf 1148555360443678910) (lf 704536))) (node (node (node (lf 4630814725) (lf 954857684640038952) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 1130488178797658132) (lf 95119232770189) (lf 95119232770189)) (lf 121510733439179) (lf 3309887)) (node (node (lf 1140957193) (lf 954857685714108460) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 138004682096672) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 58830516477995) (lf 3391869)) (node (node (lf 48929945329673) (lf 14630715482) (lf 48929945329673) (lf 48929945329673)) (node (lf 5033730115) (lf 134706147819630) (lf 5033730115) (lf 5033730115)) (lf 2056371) (lf 1106022)) (node (node (lf 12013838499) (lf 1053965465221365856) (lf 12013838499) (lf 12013838499)) (node (lf 7449731143) (lf 828744804740546580) (lf 7449731143) (lf 7449731143)) (lf 3211529) (lf 116554944118808))) (node (node (node (lf 22541666230281) (lf 819240) (lf 22541666230281) (lf 22541666230281)) (node (lf 4228243499) (lf 1130512368053829652) (lf 4228243499) (lf 4228243499)) (lf 15101305051) (lf 3342673)) (node (node (lf 1812111379) (lf 12214796342) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 1130517866685792292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7315693613) (lf 100064618266648)) (node (node (lf 981870491076804746) (lf 954868679890862144) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 116561454579844) (lf 1130534361642156102) (lf 116561454579844) (lf 116561454579844)) (lf 17114783927) (lf 123154362826848)) (node (node (lf 11544076450) (lf 16844587016) (lf 11544076450) (lf 11544076450)) (node (lf 15101206673) (lf 747680004065984534) (lf 15101206673) (lf 15101206673)) (lf 3227925) (lf 1053965465221333016)))) (node (node (node (node (lf 286739) (lf 8264961085922410414108) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 138002668584968) (lf 22542605918217) (lf 22542605918217)) (node (lf 9003002018649834406084) (lf 828759099465662500) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195173)) (node (node (lf 702640716170477700) (lf 1008926169741606952) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11215841098488869093392) (lf 1130522263792844822) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 53332555800609) (lf 3424613)) (node (node (lf 117108525670533) (lf 100062404050998) (lf 117108525670533) (lf 117108525670533)) (node (lf 96114251527134608588390430) (lf 138001058709546) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1958097) (lf 1138728)) (node (node (lf 4228128799) (lf 1144030862041071700) (lf 4228128799) (lf 4228128799)) (node (lf 6107553867) (lf 90162369658888) (lf 6107553867) (lf 6107553867)) (lf 2007229) (lf 94563771711512))) (node (node (node (lf 1597587) (lf 954848890963263516) (lf 1597587) (lf 1597587)) (node (lf 1053937981793255562) (lf 1130500272888872972) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 53332287332377) (lf 3260721)) (node (node (lf 1695889) (lf 105564659515436) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 137999715434528) (lf 12282388627) (lf 12282388627)) (lf 1603340847750348836) (lf 3506547)) (node (node (lf 86871553228934) (lf 14227898452) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356162593) (lf 1130534360165761072) (lf 35738356162593) (lf 35738356162593)) (lf 679987) (lf 100064618643510)) (node (node (lf 87046200935750735069642768) (lf 123153356161110) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7315480645) (lf 6493920523659648335884) (lf 7315480645) (lf 7315480645)) (lf 3219847) (lf 835608))) (node (node (node (lf 11074183301) (lf 94566053412904) (lf 11074183301) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 1130493676355878932) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 9224362949183415074970) (lf 3522881)) (node (node (lf 2214731785) (lf 981879284820557868) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957927) (lf 1130496975964553252) (lf 101717107957927) (lf 101717107957927)) (lf 131407411962027) (lf 3506557)) (node (node (lf 1269787) (lf 15033368672) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 1130514569895690302) (lf 13356277955) (lf 13356277955)) (lf 9224480056518695862450) (lf 15704612970)) (node (node (lf 15235080355) (lf 128650914381924) (lf 15235080355) (lf 15235080355)) (node (lf 16040730831) (lf 936830091722489876) (lf 16040730831) (lf 16040730831)) (lf 3326217) (lf 1144030862041055256))) (node (node (node (lf 9740061028098951421958) (lf 17046683688) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 7449600047) (lf 1103500665894404116) (lf 7449600047) (lf 7449600047)) (lf 15101304989) (lf 3539285)) (node (node (lf 10403094675) (lf 954863182332723254) (lf 10403094675) (lf 10403094675)) (node (lf 12886417590) (lf 1103478676869480486) (lf 12886417590) (lf 12886417590)) (lf 1941677) (lf 116557292929048)) (node (node (lf 18143888236557) (lf 1008911876090413120) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027736546106338197510) (lf 1130534361910591562) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 25233924184) (lf 819740897712504856)) (node (node (lf 11544076420) (lf 137999849668616) (lf 11544076420) (lf 11544076420)) (node (lf 6107619411) (lf 828752501456273430) (lf 6107619411) (lf 6107619411)) (lf 3227927) (lf 139646433263640)))) (node (node (node (node (lf 1106053) (lf 123155772080156) (lf 1106053) (lf 1106053)) (node (lf 1333091880732491784) (lf 138004682096648) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 48934106488855) (lf 855785095410728998) (lf 48934106488855) (lf 48934106488855)) (lf 3260711)) (node (node (lf 253969) (lf 1053965465221333032) (lf 253969) (lf 253969)) (node (lf 11879702701) (lf 1130494776270176282) (lf 11879702701) (lf 11879702701)) (lf 15101272273) (lf 3457383)) (node (node (lf 116558232961156) (lf 1144014369366786102) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117047) (lf 1130514568553513002) (lf 140200686117047) (lf 140200686117047)) (lf 1941681) (lf 9060515880)) (node (node (lf 10671579287) (lf 1008922872817385556) (lf 10671579287) (lf 10671579287)) (node (lf 58829979639883) (lf 114354578259976) (lf 58829979639883) (lf 58829979639883)) (lf 1126034063100707004) (lf 954863182198259736))) (node (node (node (lf 872488965) (lf 981870488727535644) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 1103489670241091596) (lf 24741897609229) (lf 24741897609229)) (lf 15101272277) (lf 3424565)) (node (node (lf 1302663) (lf 123156845821996) (lf 1302663) (lf 1302663)) (node (lf 169328146415636) (lf 16443179040) (lf 169328146415636) (lf 169328146415636)) (lf 13208400242012121219110) (lf 3424633)) (node (node (lf 18143619768341) (lf 819286) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691389105) (lf 138001998348358) (lf 106115691389105) (lf 106115691389105)) (lf 2007251) (lf 12886007872)) (node (node (lf 2617548835) (lf 139646433263702) (lf 2617548835) (lf 2617548835)) (node (lf 5436383245) (lf 7305577262904345001996) (lf 5436383245) (lf 5436383245)) (lf 3285391) (lf 954868679756480536))) (node (node (node (lf 73735) (lf 100061329932328) (lf 73735) (lf 73735)) (node (lf 8707709974640019669132) (lf 1130496974890811412) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 761947) (lf 3227975)) (node (node (lf 5436088337) (lf 1053936877919043628) (lf 5436088337) (lf 5436088337)) (node (lf 101717107859607) (lf 138001058660388) (lf 101717107859607) (lf 101717107859607)) (lf 9224444023324234301610) (lf 3408255)) (node (node (lf 85232590831888008332066826) (lf 983140) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 1103490773510832196) (lf 13624729795) (lf 13624729795)) (lf 8121147495) (lf 105562176946240)) (node (node (lf 6778298403) (lf 137998104625160) (lf 6778298403) (lf 6778298403)) (node (lf 1695943) (lf 7231862348601457147924) (lf 1695943) (lf 1695943)) (lf 3293453) (lf 6845808664))) (node (node (node (lf 352267) (lf 1053947873035026472) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 1103472078725873686) (lf 16040468655) (lf 16040468655)) (lf 15101288607) (lf 3277145)) (node (node (lf 12013723795) (lf 954863184614424630) (lf 12013723795) (lf 12013723795)) (node (lf 1573049) (lf 1103486373450989606) (lf 1573049) (lf 1573049)) (lf 69826438324303) (lf 9060679704)) (node (node (lf 121506572230797) (lf 981890279936835648) (lf 121506572230797) (lf 121506572230797)) (node (lf 14027382981) (lf 738671705165299720) (lf 14027382981) (lf 14027382981)) (lf 1007707) (lf 85768618082328)) (node (node (lf 56628540153895) (lf 138000520839176) (lf 56628540153895) (lf 56628540153895)) (node (lf 14295916691) (lf 1071957876451164182) (lf 14295916691) (lf 14295916691)) (lf 3162395) (lf 10469310492)))) (node (node (node (node (lf 1597573) (lf 139648446742556) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 1130488178260787212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1777753) (lf 936849888703545382) (lf 1777753) (lf 1777753)) (lf 3162411)) (node (node (lf 385055) (lf 139646433263656) (lf 385055) (lf 385055)) (node (lf 11879686289) (lf 138001058578458) (lf 11879686289) (lf 11879686289)) (lf 7181475939) (lf 3457387)) (node (node (lf 47830433718291) (lf 12885721152) (lf 47830433718291) (lf 47830433718291)) (node (lf 140200551833759) (lf 1130507971886301232) (lf 140200551833759) (lf 140200551833759)) (lf 974947) (lf 819749699241558060)) (node (node (lf 1302679) (lf 116556286443604) (lf 1302679) (lf 1302679)) (node (lf 1053955576127045770) (lf 108863999754248) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 14093884496544902529086) (lf 1053942375476805656))) (node (node (node (lf 1409392645) (lf 85769960849436) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 1130534357749841932) (lf 97318390292645) (lf 97318390292645)) (lf 50033349713947) (lf 3359031)) (node (node (lf 1695903) (lf 11543707692) (lf 1695903) (lf 1695903)) (node (lf 34638307680279) (lf 138002265882656) (lf 34638307680279) (lf 34638307680279)) (lf 59930564976683) (lf 3539321)) (node (node (lf 48930482233367) (lf 123159932829786) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115624304816) (lf 138002669437008) (lf 106115624304816) (lf 106115624304816)) (lf 2023635) (lf 14630871130)) (node (node (lf 3422904355) (lf 1008926170010091610) (lf 3422904355) (lf 3422904355)) (node (lf 5436465223) (lf 8781316788803793485836) (lf 5436465223) (lf 5436465223)) (lf 3449251) (lf 105561169854488))) (node (node (node (lf 1237127) (lf 100063611633704) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 138001058529300) (lf 3288719399) (lf 3288719399)) (lf 6510321693) (lf 3162443)) (node (node (lf 14027202705) (lf 105565330604086) (lf 14027202705) (lf 14027202705)) (node (lf 135802505322647) (lf 1103490771363348516) (lf 135802505322647) (lf 135802505322647)) (lf 7315742821) (lf 9060024331)) (node (node (lf 120407194837147) (lf 17046683750) (lf 120407194837147) (lf 120407194837147)) (node (lf 1613893) (lf 1103512763743715396) (lf 1613893) (lf 1613893)) (lf 8523800631) (lf 9060515926)) (node (node (lf 6778363941) (lf 137998775795720) (lf 6778363941) (lf 6778363941)) (node (lf 1513262256791076880) (lf 6494001592850987663380) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3260687) (lf 1008926169741606936))) (node (node (node (lf 1400971) (lf 1053958868151468072) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 1130496975025029142) (lf 12819226791) (lf 12819226791)) (lf 17114554527) (lf 3473755)) (node (node (lf 7748434236364146507923) (lf 100062403936310) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565801250972) (lf 1103492970520854566) (lf 105565801250972) (lf 105565801250972)) (lf 17114718443) (lf 954848891969896476)) (node (node (lf 990878240020267148) (lf 1053947873035321408) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1712327) (lf 936830091722391560) (lf 1712327) (lf 1712327)) (lf 1007725) (lf 327704)) (node (node (lf 88859811120685952419553286) (lf 134702925594632) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1744981) (lf 792723697592205344) (lf 1744981) (lf 1744981)) (lf 3293467) (lf 85768618180636))))))
set_option maxRecDepth 524288 in
private def p24982 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x292675cceb00d9343e35886569a1b091c1154d0b8c321a0432d4d09836a08ba683c1bb03f9341603d857d0af60e82681c57d0af2122a680cc8104f633fe016822e99fb09ec1174cfb8afa15ec1e283c7164e31645914c9780fa325a67cc06900060492672cce50782283a67bc0810792030a677ccef014933d635885ee99e717bc678c6b10bb933be2ef8ced989e0492672c26319ca0a4605285e1052218c62dd863099d7001c1b74ce9898a2a32673c07500ee2a62672c0d901a2283a671c1c318d1338613f85890af20684193832b05a20d0266fc6c10bd5337603d816b02da02340248a4e999701a4648c0a5192217122fec6a10bf932ae28d80dd012121a60ef889a864b15e443784f310d100862c485850af60084665807b064a07bc13f8cab04a2072c1174cdb83ba26aa642c579066e0b4419141ef864a2ba458381ef041e285a0f7c1ef1909336615d832d19a532161928ae9160e06dc02d8ccb00f63214010857919b22cbc13a8243163601dc1328cdb03420cac19382bb066e07ec30a86b1190e177406183bb0149336e56380cf142d33661928ae9160e06dc665807b004208c42c485850af60a1c128827b045e00b46608aab00ea336466a80d5158d336613d857b199601ec1178025190a0eec66bc1a10185335612f805b0af2029464a85dd065a16cc1918615057607ea192c1a1064932fe19682bb06450c96665832502d6012c6428cbd80f6023a658ccb10c2116de0c88124864b2b1c50b8ccb0042091c58d85b704fe2c1c05c824b165e09742bc832506460cb465f4325999600841258b2f0422091c58d81bb04ba0aec65e832499a70a3462a81fa99a31b0430845b7999600841258b2f048e2c6c2c48579064e0d042db8a16999f04942f685af0bf20552655c2750af206846558326999b1b0c2fc4ccb8042332413a8579199606841934ccb804232ac664c5890b0a15ec663c25504b201fc13d8c8e990b00842c485850af615e405380ab015a0c9c14d8c8504aa327612c8c8f838a08ba642c021015615e4056832705362cbc1968c85015e029c11885890afa15ec06e83a116e62b1c1a08a1716de3274168805700f22c1c12f8211191d33161e9848a99871b043294b498d86176a010c021169132ee30381ae997315e419380c3065a0eec0d680a51922181a656c57d00fa0592646cc8d02de01ec51f4c878a8e14ec02f806105d2321a010cca9163615e46568021004602a405b80b91902285c1938aab066e2b1c64685b7165d32b62bc8cbb195a2cbc19b832701560a8a656cca9163632b41198ae9046a28fc025807b04ba32ec2be8ac7193a285c2db816b011a02ac642816505760b4c1688aab15222c1c07581bb197116de0d0825d0af20cac19382d305a20cb45488b07027a16da660c199190132ee6568ca9163615e405680b3017a096c13f8275160e2cbc119823515d228fc025808d02d632ec191832d158e285c65fc5b7028604f45388a9101da04b22dbc21101aa32740d6860d0b6e18bc1494cbb99522c6c6568275165e08cc5748235147e09fc58381bb04b602f415d82d319762a4265ec05b03f618442d585c501a2327465c813d000601a265dc04b03ca00b46408aab032203ac5638a171973016c09e8211024a07ec65bc5f10d42185a65ac12500d232ce2f58cb18d821712657c6090d861792656ccaf16920cdc59781a1108a15e40f38ae9041a2c1c65682d1065532be0d08579064e32b6422827f04ea2c1c597820d03ce2ba2655c337169132a62bd8c9f80fe327a653c081189132962dd861899471b2434d4ca18c3202942dd85e0992f15f464b4c9f84f608aa0f7cc9d158d079e0f3801d03dd32760c4857d031606345558a91193701f464b4c99837607ea192c3251521325e07a8168992b0a34649c0a50c56324636085d8991f15f42bd80d9051a18ac2d585d9014a0ef41df8c88991b05ac0b6816f14e228fc645c049011932265b38c5916dd321e2bc80b701720caa642c579190702ac056832a986b070c101459f8aaa167c61a85688b871b4c2e186c58d8a160a640c57d18ff01f40b44c7d87ae122a192c2d316910c8e19280bd0645073e0e681cf0a9d1706204866d0ada170435e4c7b88be069424a4c638aaa318a63cc2b518ef1ad431ac6c90c6931d635a856c8b7f16fc35b856898e71adc2df864d066131c6143833098df0f7428d4c6d88ba1252635c1c7006531a602581e898cf157c2d0463f8daa18fa632c4eb0b2d318e2b985a08d5b1ab4298466b8d7219aa2fac5c10be919e636a86788ce31b5433846378d7218da14cc2a10532030a630c5650852048c20e4c5f85f6165a62ec27b0451316e2b484930d0b1adc35c868498870d5c6214c5981020f441ab83a498af044401681ea98ab1844360862a98a702ac05784828c831b043204c5185f2165a627c6a10be131360cf84810ace04d2625c4af0393160c34786b90d95071e0e381c90a9d31261e983a4988f0f6c0614c458af215ec4b14c4381020f441ce448581020d446214481890a02fc2404c4387920e72620c4570aee0e542708c3f8882160c33c8c3d8daa1b1261dc27d045530e62b584ab186f1ad4346c6c90d1930d63598c338daa1b4a618c559085615b2617c55b0ad90fd61fa83f7006530b629182b29857072c13c820a9853114c2bb83ef0881) (q (ReplayFast.packedGroup 6 0x14645604dbb814a1764360862b052536e61968db784620a8a6dacb1f05822a02676c57904ea33b26d9c0eb032201dc1608cce9b6331144914daf827a2ae25a4c015014a2d242d646278d02189a098c5470a76050c09e8a5f150e03b402f812f026206741724ad38af62b4c5858c8f80fe323a6d6cda914ad36ae05285df0d4219141854d8f838a363a6d4c0ed1b49369e02f81309b4b017c0cf812e9b37064c03a8d9a9b47071412a465d8c9219726cec25b1b422bb41348d9c9b4301ec2bd82430455367e69b8d9d8a222c1a6cdc30b02aa191c34085fe9b33012c1238d97838a07926cac5db0149364e03f8d729b2335dc19a4a3382d605bc68c8a329b1f15ec03f823f0459363669981ac951f0cdc1764a13951e284a6c5c05f033a04b26c4c057018e3622527c0370072293c50d8d1914b53626042806b1a4617526c3c0eb0249110e22983ef088536162bc819904ea0c9a6c1c077043935fe14583349ae715ec6b94a47948e066c6bf4d818a222a426bfca470af6356c3d84d7d80ae033c0c681ad024a33d43054d5b990203bc64b8cd71486050c53a4a479aae356c5238a9b1526278c1088a9f152e0b5c539813d1ae9291e52389e29adf195c1b74a478af6291c5398a93027a1ec2523cd6f148e03b46ad85890b0e35f454b820f152a013c088818300f6036c6b64d7d9aae0b5c54f4d7b952a35e606d824b0545346603d80db049634626bbc6b70c9935be6b789e29aeb15ec3d84d73839609e41174d6f8af635bc3d84d718d6a35826b7c14315251de63bc8105020e20b23bcc7cb02121de22dcc627002a1a042dc4d6d849602426b5c273040535a62b58ac58b061ad436486c68c3b1a9c30e4a8f951e29d40a489de951f050409f89e694272a3c562813d1425359602f80ed0261355e6b282f31aad359e34284949acb15ec47287b1024624ea6b1c19b190135862aa856a82cb01f42be816902ca16242c3802d003603bc0f2824b030d01c60388af08cf71b2433d46b78d721ada6afc5e1014935765508c971511356e2bd886a9ab30f8c24c4d57950e355664b8a9e8cd31b243344d39874a2d3a622c57b1a7231126a9c57b1245353619b8a9e9a730c1447245a18aba1682692cb4f078a2d52672c07d0af63392676c19906553396116822b005a02f46404c97832e325a0b3c07d0afa03bc0ba816699af04f409c8a4a99ab1b543698c628bcb179436185c699932a642628aa69983097412f8aec997f0f6c2434cab815602c46454c6f957e063454648a19a4a29cc0c58a748f0f0304245470383122acc0c5818d1532325c53f45ab850e16aa372cced09f3016c2ef8617014a13e4100461f814a2d2431045b38d82187a2d7c58518dd16ae450802100e234e42d585af078a0f1c38145af804201c469c88a10b56035402d82630dca27cc03b80a51a7a176c2ee85af0b66188430a8787197e08d44eb807b195532fe02d802104c601dc05285dd0b6618542ed85af0c4206ec2bc821f098a1c0c259820105760a4419683229957350c2c2804b19551e1e0dd807700b6098c2bc82311992087c2628a0b0e0634142598ce5197e0802372c57b00fe09ec115822f04623324123802d036a350c6608cd500ea278a2d5c0d50af608442d5807f04f608ac1178cc9004a00b40188cc10f0e353c03a86e5027a29ca3c3c57d0af60eec1e083c5074a2da406e8cd68b5708442bd85791a9a16ac1dd83c51a622a3409e878909ee1e1a6a8c57d0af62c5c62c8b149a9b01dc372813d14fd16ae10880d500b6098c2bd8579014a17642ee85ab0b66171430a8d3d14fe04f403487890f0e001427981fc9a7b016c13180a50bba16cc30a85d90b5618ac69e48a180e200842be857b1a5a279c1088d4d157e316455e84b3064a22826a6c05b04c601e41e280a50bb217742d585b30c5618546a68ab31a9f01fc13d857b045608bc11881b519a9353602d82631a7b15e469e8c989a9706ec25982009a931ac430a4d4794fe295c4f98d45827204926a1c20d042227aa69cc19d05a63402699c60b1a471ac42e44d0180be04ca381c57d0af6282c62c8a068363016c1088d2280e300841318ce10af234e40388d0100be0674169832306560cb405980c104f62bb40968c97152e2ac40c58d370b12161c2be857b0af200bc07683a514a60604580816d098a1c0c05285d90b56121c303848d0361340667080711a7229f4699818d156101c62bd807100ea01dc54b8aed0332340269cc0d113dd34ce6708a7d00b2008469b8263014a17642ee85ab0b66181c2f78ab11a7234cc02c857d0af2049415d8323065a06cc6a0c48d090134fe2628b009a7b0aec191832d052534ee09e81ac9a7304f44f74d378afa15ec1e283c71602316457e4d3580b2029467981289a67038c0758cc1152d34c62be857b1a5f02041d04d2d81aa03444f34d2b856634a663b856a9a4f01ec0484d25831a06445494d23807201a2690cb0109662d8a2e9c6c30ba5324e649828e9a3f0aec64c4d1d8afa15ec54b8aa7096631645524c3d8a62160c61e86a89a37187c11145c38b86168268cc04b0119345e361862099e333c430a4d1580b6341a689c3d71a05194e01b85bb00da07f42e280130b56194c1b74d0587923412675c3c5078e2d8a2dec65d014a16f42f145bb8c2218642d585bb0b8a196c6754d118bba) (ReplayFast.packedGroup 6 0x34c454644f584d615e40fd830510dd0c36144819f14fa13e40cd8a7300ea0684544826b14ea033c0c480bf017a015c2be85790af60c340fe84f50a162a0454884b31516316454683c5014a17642ed86c10d86174431085f114fe131411144f5833629cc03a81890b120a1c19f8d531b922a4427a8a1289f302f4058857b036a06ec1178a7e861b015c144819f03422a2453e8a75019e13e413586110d8218ac18682931b690c360cf828914ea033c0cd8a7300ea29f40d08a8904d6062402b86190d02178405286150d62190c31185d70be229fc0dd830d044613dc6c045f18336067c539807514ea033c05e80b10af608ac6d082311b3e287227cc26b031236ec68442898312015c2a3853b023a0a2468e85f10d560c0413582c105da13e467c8dbb9bb2185262ac57d0af60f141e38dc289f3066c549820f04220b041358189017e02f42bc857b00ea2ad46de8dbf037623a418586450d4213e42858ac6942709b402b80d11b75238662a82928d570a2431245f1851217c4312c1a11575185e36486ab0a6117c61968d1d051204740cd85470a760c0416082ed11c231145498075058209ac08e8189015602f402b8dd11426361c2f886a10c2e189467c8211041e2ad46df82a31bbb06ec6bd4dd180ea15f42bc8ddd157a378c6e88ac09bc7062402b857d0af2034c1df80a50bb21b0424086651bc312341ef4ddd8afa15ec62c8395157d34761448ab0999f15f42bc88e1060a2522569c57d12390a260d0828894a708c465545eb80ae083c01d806885130a2409e80cf0336062402b8ccf14a637545698aa1163e03ac6c38d7d0bd605ac0b786c1146a17140358d1900762b6a569c189199e294c6ea8289027a033c02b826b15a634746c385ef1bb31ac4321830a9a3b066c2bd80bd016208ac673818900ae291c54d8a99037614642888aa915560f0426280a51a3a17746a4820095a7294c667858915a6375e14e833e94a7333c0cd8289027a033c0c480bd00ae2a5c57c80eb1b0e375c6be85ef144e05ac0b686b114a6190c6558ddd15da35e6133830a999f04740cd85470a760bb4144813d019e333c54b8dd7144e37640b58de11af21e8a6f0caf50b12377e19f82ee9bbb08c402b8da1048e2bc45658261042600ec14680691bb7348c3164dd983362a5c09e80cf031235b26ebc19b152e04f406781891b6705bc6b64d79831235b40b68a53053a32aa6b6c0eb00ea36740aa4ccf833604f4067818900ae16242c382c1199e05ac0c081831b6606b4024833f0c161ac42e4806b015602c401d8d6d15b5333e1608cce851315e4196828905760c8c6bc82c11b66333e09e857d0af2375c240848d199d375e05580b1006a00dc0478a34999f066c55080cf0312015c03585c90d62182c66781ae9ba3125c2404ccf815602c40b6816f14c6333c51a4db3827a033c0c4816b1ba206bc30586b10b9236ca6e8c5790afa35026d9c5890b0e066c0c1816b0af20aec19182c11542047409e80cf00ae01ac037803b042236cc6da4d9d8afa15e42fc86c30c1235040d74d79865a15e414482bb064604f457c83050f69333e024808e85130cb409e80cf0336062405580bd00ae333c5698a9700ea361c2f585f10d821a842e885c50bbe35e40528289159600ec034821315e20a8c6ce82311bae289a144c0cf015602c402b828900d200d401b8a271a320234578824719810a260cd8a9700ea0cb406780ab017a0a245788d190546289c1188d9f806e375a6bcc1a115f20cbc6cf8af095a7066c0c480bf016215f42bd8dd515a62a6c5238d79152a363c2888aab074233226bcc13d019e066c0c480bf017a15e42bd820f196a09b42858aaa95a706246ea8d79027a033c02b80751b0e17ac2f886c10d4217142ef8dd1145e2b4c01b820f00d1375609e80cf0422097c65a4dd180ae04f40c48d870be21a842f586c10b8a17446bc80cf017e02f42bc857b1ba2375465a806904da00ec2858dd29bab033c05580bd00ae083c15182311bb2375413685111ba5376603a80bd016215ec0da8005045e28ac6ebc16f010937562ef80750312029430b80bf017a15e42bd82010a16374c27a84f912c5374e58d8d8f15d1374602b813d0312361c2f886a10c4a01d405580bd037609941518d7b846208726bcc13d019e062405580bd00ae35ec03a8d870bd617c436086a10b8a177c30b86251ba208441078ad31b420a8c6bc8231159e06ec1328511043e029410084f515d12b4e0c480bf017a15e42bd8ad304ca029467d850b165d333e196819b0b12161c0c18ccf1af601d42c485870336060c02b813d031235ec6c385ef0d6217ec075816b02a936ce05e8da11af22b3c0d08db315b5374609e80cf031202fc05e80570af215ec65a806904be0994136803b15a636842858b1a9af704f4067819b031202f46bd8cb504be099454d8da1153135ee0cd80bd0422083c6bd8a9a999f066c0b5813d0312015c54b807501d6333a6e7c26704ba2c7a6e6c26f1635372e1978292986b02f405b8c349b9302fc05e8dc78af215ec2854d09817a02c42bd8c9903f6342453f4dc5819e34b455a4cf9817a02c42bd8c9903f634245594cb580ae33e4340861903f6003c0028cb499f3015c2e685f319f133c667881fe91c315f44704dc3957e316455e4dc18d4219126dfcab31b1e2aba6dec0cf01a6))) (q (ReplayFast.packedGroup 6 0x20c2e484c7097e31646e38a1d1182130a50eca91078a2a3225fc19f023a066c1448d9319ce062455e8a8b097e04f46ce45c98b92099c1348dc716a917266c98b111b8e2a02263c083033e04740cd82891b26339c0c480bf017a015c2be857b014a176c36185f90c4212fc62c8dc714a6055400780eb044633a454844bf951603ac0aa4083833e020c6e484bf0987315456344bf8512364c08e84bd014605ac162819b19ce02fc02b816d02de12fc1e28d31151a29a451d813d1a3232ac5718231007606e410e86230d62172403544bf871e189225ecd51078a2c6a041c1a10512364c6e4808301272a045254083833e37240b5811d058a066c1448d9319ce062405580b100ae15f42bd80a50bb2176c2ee86c10d861ac42e286070c4217bc3168a1318b212f45638abf098a088404182310126288225ec15108b205ac0cf81a1023a0b140cd82891b26339c0c480570afa15c42bc816d02de287409e8d6f1b0e0fbc240848d036612fc26384bd0986131415f8b4e898f04f40cd82891b26339c02b8223000a01aa25fc2bb0ae22d543128c45098e12fc15f4a1d9486287468c8a78942705ac55e816d02de299c51c8d19195635ec570462d83360a246c98ce70312015c05285dd0d6217bc05e80b7156629fc09e8d8705760822312c57d0af6322208eca4f142637241448d930afa15ec08e894503422c445aa8a2f098a2d3a08ec11d1426062431681a10c4a2304544462d82a206843164a4b962209a45aa411d942604740ce8a72945f0a2405f80bd016e02c42be857b149518b60b58a13145e3724162819b0512364c673818900ae2c445aa8abb04d205b40b780a514c628d42ed8d1919561b0c56d82310b5a18843164a139426293e6e48289017e02f405b80b10afa15ec6758a4b94b60e92509c2891b26284c5278a1303360a246c98ce7145e062402b8dc9150202942ed86c30c4217e4525815494a70a246c98a4f986a2aca525c00f043a08c46a04a1382d6066c1448d9319ce28bc0c480571b922a0405285db0d8618841628287142635b452580050076293c5678a2514a60872525c19b0512364c6738a2f0312015c6e48a81014a176436085c5033e34746be8a751496360609c806a9afb05b46be8a429a3b067c1448d930336339c6e48a81145e062402b80a50bb61b0c3108a131ada05ac05580b11a3a29e46be808f144135f60cd82891b26339c517818900ae372454080a50bb21b042e2813d00d529e653f8a1d14f232ac6bdc1b91af535be02b813d024d35b60b78ab3155e06e411b821c9a3b0a246c98dc9150228bc162819b19ce062405580bd016e012468e8a2a9a83066c1448d9319ce28bc0c480571b922a0405285df0d42191416280ab017a02dc69cc20905460aec196830a9a3b015c05285df0d4219142ed86c30c42081410481b5057608746dc830a9a130cb41514cf9803a0812675c2891b26066c671ca4719922aaa66ec4c5073530d60cd82891b262a640c4819f118229fa540c2671b99296e018820484070aec1014a2f9b920da40cd8189078e0efc30c8aab16e634140cf8a3f158e2a440b788c1827a35b21a1cd4107bd0b1614482c50686338458f4343858a02fc05e834319f6371c59745f1838206fc2748c3c8733099c008801302b60e64111434383360a246c98ce7058a2c2c133818900ae02942ee86b10bde066c1628a9b0512364c0c480570b12161455a819f150204f407581251ada0aec0b5816d02de296c5178c3504a232aa162cdc9058a0a246c98ce10bc217c40cd8ce70312015c2c485790af62b1c62a80a50bba2acc19f86b1124e248c32b84c506850b162f88ac700ae066c14485f119c2364c2f08abb19ce062466e8ab3098a315405285dd0d62195c162834398aa02fc05880570afa15ec2798abf18b20e9455e834306dd0b162f8819b0512364c673818900ae02942ef86a10c8a0c4415d8d930b1215e42c28c35155e094411988c0857f0b1415f8c3c99bb339c559818919ba188436185db18aa029266ec57b04420a2c435462d8512364c588819b19ce02fc05880570afa15ec01d81b9002a087c1a184c51a71184609e8d7c8be30a246c980bd016e16242c28ce1067e178430885f104a118666758b6707862dba308c2891b2618b409e814314e6338c3088cdd04661862671cdad14fd337611a861094e7067c544462d83360a246c98ce70c5a29cc01b8cdd046a1844550816f1b1133760cd819f0512364c0c48a991b6629fa316c0570076084c03485c90d6218b41478dcb04662c42539c19b031202ac0cf8a1314f22a545128cdd1ad9284e14488e9817a02dc2f846ab8bb2029230cc289033e04f450e8ce314f1184619788ae8be3070c10245e19b9e098458845d799ce2a640dd84f489f313e4136826f15f113e6583826b16a913d665081fc861b13144a242898512151c29d85790af606840cf82ed14fa0c341088a810a222a4427a81f711d213cc47244f58af213e427a895e89f315ec4ad44f5833e0a2453e830d04222a042888a91033629cc0d08a89041e29e46c78a7f00ea09ac53a80cf031202fc05880570afa15ec26284f7151a029462c83a50bba2a2c1a186b11add0c36144819f14fa06845448a750a8e14ec176830d188a333c27c819b14e601d413580cf031202fc02b84f50c321a042f080a5072e) (q (ReplayFast.packedGroup 6 0x62c51043a18af215ec58b8b4f04560a74193415181720f6c51d83d3077628ac513826d02a102e604180b9019e0e846898abc89870b0426288e4897b0f341eb8b64874302e406780c7144201ec0688ab509860314041857d0af612f434d83a10b5d1a6e0308273018512f61e984bc8b5f15ec2888abf158e2ac42628a5289872acc5278a20897b02e406980c701a215ec1e68ae116d22cac51e8a4f1632131443580671ae9070631081c0817315f42bc8083198a020c2be8579017206fe1dd848a817302e4133819300ea020c02b857d0af202942ed86c30c4206fc25e81c1159512f60df80830afa15e41cc848a896b15e42bd878687330f5c1ed8b66837f020c2be8579091602e413380750326015c05285db0d86188425a81c1037e018427880c1079a2da425e821d046216bc05780c100c201d40c98057014a177c35086451a71070613380750ae215e42bd843f087a131426141bf896a13c41b480b904ce01d40c98057014a177435886150cae176c36186210bf2020c0df8b01118234840dd84f504021d1c3a5821d04220c141188b2712420a6455f85c9073200440aa41bf84ce01d42b8857b087e10f4262822312b6088427481c1037e12c461e44b58af215ec25a869b16de0f6c3c3c2810a151a6e041857d0af21e1c59144b596e602e413380750326015c05285dd0d6218542ed86c30c4215c42bc8b5516022c9c0dd82110446087468384e30942132425a869b0d921b5c2ce886e96e702e413380750326015c05285d90d821994041857d0af22dcc1398b2316de0f6c28784871bc22da2591c0610172099c03a819300ae02942ed86c30c42020c2be85790af62c8c1ca83ab19f21d3c110848b046202bc1ed8091147d2dce5aa851116dd2d5605c826700ea064c02b80a50bb61b0c31080830afa15e41ca8223091606ec1ed8b069647020c2be857909162b861e683db16e502e657080b895c702042be857b07a60e82570c57d15b715e40418cc48173020c5398b5515b609bc0c9807500ae02942ec86c10cca02e4099cd930afa15e409983438106340a099c3cd06862c6205ccadb04de064c6348151017204ca565cc7d16c504ce0c9807502662896041857d0af231f457e413384de015c05280830afa15e43c3807f010615f42bc857b045608c463e85d90d8218ac1378b2304220a3a05cc07f04de01d40c98057014a17743588615010615ec1b48a2516023484593821103fa07fc0da82bb058208bc54680b90265289603a8057014a020c2be857907262bc43c3859b80fe176436085c500ae15ec11781c5159600ec109806c872701fc02b80a50bba1ac432b80830afa15e42bd84b30c5a122c06083cd045e2cac0da859a82a301fc03a8057014a020c2bd82711b1e293c115822f046206d40a88d1316c6176c36185ad0bb21b042e8807500ae2b8451c803b0725054603a8057014a176c36185ad0bb21b042e88a2500762b8c5808a2706960542571c0570966083c27a4a258bb61b0c2d685d90d82174403a805715c628941a5803702a305440424c6984de01d40c98057014a17743588657010615f42bc8b1715da315463e8b1498ab020c2be8579096618b458c8c35879a122a56dca7301062b6c5aacd130c312b6e58d807f1ae62c1c18084f9032601d402b80a50bb21b042e28adb165e084403f808300ae15f42bc857b00da00dc01d848b147e2ba40608d0c95b717743588615163601fc6b98b07060213e404180570af6374c138820f036e08bc0fd8025005a0aec160812d15212b3e1608cb494f309841358af094e715f42bc808314cf0f6c2454a5b858234d2529c4b312b5293e1388da0872702141c9815182a20052144c289158101c60388af494972d341938337166d290e57c8a43064d0a26040857d0af60f2406f82890749290e19b8af4947700845aa4a2f8b0a146a50ec057160e2cbc5b08211142700f4036495f819e2afa460cb6f0af22302470c2111a792306690895e8b7308442dc462d877a015c1a5836e8b93015c1b745b991c2326204cc0990149166e10884f4897f0a6419b8c86897b06d40dd820516010e660b580af016a05b40b78a69191628ea144c0270185047603f857b04fa08bc018857d07aa0e9204cc5dd1a4601b2041c19b0106034406380d301322a6c50f8aa91a0a144c67540998106033c0638a2101a62b046828abf0512364c5598dc9158e13142be857b01320e4c4a240998106033c0638a2101a62b046828abf0512364c5598dc9158e13140688ab50132066c673819f14ea03ac08e8aaf0386092c634411d80ae00ec0dc85b90445020e0cd80bf017a15f42bd811d01062a9462c8dc719d50b163168a908107020c0cd82891b26339c0c480bf017a015c2be85790af606840cf85c91b920b1425f8c5902b217e436185db014a28744a48945118213dc56342c59b92020c08e857d0af215ec1628949128a13dc1c88624858b12f46e480bd017e0a2408e81a10b92067c04182c50336364c67381890156015c2be857b014a176c36185f90c4219842cd8a1318b20e64316c0eb02b50e665448a8d0732337225ecdc9017a02fc144811d034217240cf8d93097a18b22f8cc85161d178e6c98b0e8b372b1c646823102b6003c10e44c78bc60292261c9630442088c2cd85f081070a240c480bf017a15f42bd81a1033e) (ReplayFast.packedGroup 6 0x178c510807500ae198404780911b26178405285db0d8618842fc80950bc602e403a857d0e7e056c0ac800f01ce05ac10e8231046a08cc2878a6d147a2b9c25a804f015e023204ac2811b2615e42bd8b19079e142a048ca210cc201d402b809109f202942ed85dd0d861ac42fc86150b36025405c85e3097a13e42be857b128a34c4096822d9a7e2c1a096ca2100ea02e40ad80e30afa1cf42bc89490106015c1088c991a0e0aec50e812d058902562cd85e3144201d402b809109f202942ec86c10b8a198404a8b51169a2be4108837714262d2a04ac59b144a288403a8057012213e433080b90afa15e410888e500fe08b404a8893143b15f42bd84f312890256330821100ea015c05285d90d82171404a806c91cb166c0488b1b1aa20e34634422d80fe02942ec86c10c5615ec4b184f5057606d4667822d04620a322cdca2100ea015c04884f9014a176c36186210bf2176436085c50cc2023c517859b011e02e403a857d0af215ec4a289490e7e056c0ac8943001e039c0b584f3043a29c450e8231046a014451f80dd0119166e04884f91442198403a80570af6166c57c8b111476084403f84b309ea06d411682311925166e0488a2100ea015c27c80a50cc2239457683430182166a472c0b90122288403a805709f202942ee86b10c2a1764360862b0cc215ec10888e500fe324c1498231199e08b415d81b503f523962be88e5163528860c9818b1575024628786610bc602e42be80911609198604785e316560f341a14071842201c204ac07500ae02942ed86c30bf202e401a8003000a00dc0ab8661147e05ac11880948cc301d402b80a50bba1ac430a80b9042232540fd82bb199d195e1ed84b48bc70f74258c08f0b0a29cc28d43a187b6146a0f7c4f9074207ba099c0c1016a15ec117822b036a08c466941319982099457840918422218a047c09104e6023c1dd8dc70106344c490408f812209cc04181310266023c25e83428267020c2be8579091604cc048808f1b2602e403a805707b600841e683d316322da413480a5061a0e8c2ed4133868602446c9807500ae0f6c04980a50bb61b0c330808f012202e403a8133079a0f4c570830d16d104c60c98656811f0d0c04882731b26020c2bc808f06020cac642865705760b7409884b1004201d402b8b0f04d202942ee86b10bde2a1c6d78d8689630f6459b4131811e0244041857904e60cac16e8327065a0c0432b80b900ea015c2be83db00420f4c0988269014a17642ed86c10d86181c3308481091a0c3455f8a8d027a06ca186c34b19b904c60488c850bc5023e098808f03260f5c5a6408f826202446c98511017215f42bd808f16222d3451d8c59061a2d3a047c0911b261444049807500ae029409880b90afa15e42bd808f128a252427989428263024404184b1032606440988a88896302446c98511012602e403a8057014a176c3618661144228ec1e98b4f069612c2510c0911b261444049807500ae02942ef86a10c8a176c36186210bf202bc1398061017204cc0ad800f043a08c469c41338bb21b04332813282632ccc03082d71ad600b409a4091810602441dd8d02812304c40488275010615e419383371a262cda098c091010615e413a8327066e04c40c58ab882631444048802104ea020c2bc8327066e2bd40418579012209d419582bb064e0cdc196807500ae09b425980a512c6176410786c115722b5c3038131146606b24b1ccf10149256e1328c98924315f41dd857b1a5e1862048c091068602e42be83cd15c212f458288e58966250a048c09107760d0a048c09115f2020c2be8579091602e403a83d707b60f4c5a68a3b169e12cc1a5862d0962189632a83a38d861982048c091077e0f041de85110c490246041857d0af2122c0c980b900ea015c1eb83db07a613e405285db0d8619840488afd16022c1c1a583a2812301d40c98057014a176c361862107b60f5c1e980bb11ca02445b148e580ea064c02b80a50bb61b0c2fc80b9010615f40ad894301c603ac259812f1521230602b80a50bb21b042e2806d000a13d23c3c29f018512c666e8b110756293c51a408f8bb61b0c2fc8193015e02d405c80750c4a0e9c1d5815916c228fc0b5804d011d024613580af016a01d41d383ab16b228e4527804d162a377404843a399ba0eac5768a4f144d054601783a28173020c2bc80b902a2031406780d1018e034c55d8ab5144209d4193807b15820cdc1e684b08e8f143c51d46d3814a33cc09341518afa15e404181510915195e0a785790316228455d82dd06550a2613a82888be315f42bd85af81020e92258cc87018505462c283cd07b6146c0418579018202e41eb8a4b07b60f342c2851b010615e406080b9079a05445a88327066e2cfa0a8c3db079a161428d80b907a616bc0a88b4f190a2cea0a8c5af01720f6c51d815104d20eec06080bb00ea015c2bc857b069613144b1895b096208144b081b518c6088c68d86d30c461b0436a86b10cca1acc32b83df0ad2109c1b645af817205441e980c1010615e42d78b4f064e0cdc59d45af87b602e451d80c1010615e42bd84c512b612cc521415187b60f342c281510a350e86131826d15e1054605c81511b2617c4588415181720f6c51d83d30776030405a80750106015c1d083ab02a2293c576826d18aa1c0c2de415182a2)))) (q (q (ReplayFast.packedGroup 6 0xb441938d930b1213dc1a0857d097e01f4041816901c632b40b5808f0af20cac15d8327065a01c45238d5b0b36086c14e878a897f023c0418579064e01c452385f91532097410d8a9b07b612fc14e872089ef023c09880830af209fc19582d1064e162427b8341036315f403e808302d2038c0168cad02d6023c2bc827f06560b7415d8327065a364c0308057096a356c2cd80af077601dc65c80a5036229d227bc08f0262020c162c57904fe0cac1688071153d04c604785470a7604c41018c971b8a3614676833705d1080e0678071152504c604780830afa151c29d85790af6080c12d832706560cb415d82c500fa325c656816905d205ac01680e3066e08bc098859a858b023c041857904b60c9c0388a9704be353454d4203811e020c2be857b040601f40b4802d19fa0b1405c808f00e2291c2bc85b900420d0c69b84f7042221ba2dcc2c50776023c2bc857b09f30a0c28542c58406023c116827b058a01dc03c8b16858b01c452380b9011e080c116827b05060d0c0108057014a176436085c5058a13144708b00845b15f403e808302d2038c0168cad02d6325c04780570af215ec193832b045e0cb415d8d5b0b3601dc05285d90bba1b0435886070bde06b40928a74840702e4047830100e22a6c5538a9704060f141de87471551080e1088071154e01e4047808300ae15e40528d4f0bba17e454c86b10506185468f832a8173023c03880830a8e14ec2bc8275064e0cac19b8d5505d1023e03880830afa15ec05c8aa100fa05a4017862100e202e4523808f15f2364c58884c50cae28ea0d8c0570bba1ac42f782030249023e03880b91aba023c0c68aba811f023c05c8b1f00e23574550857d00fa020c0b480ef14c604e46e281b10b8a1b042ec825f00f2015c2bc81be817315f456d80b882a305440b4411d8af615f462c80710106015c1ea811d0be200bc1a88c8115462a6c5528a9719ce00f4068821100da171436085d9014a0efc2878aa8817301c45238a730172364c2fc8c970b7a29cc05c8d930bf215f403e808302d203bc0478dc5192e2a0402b8579045a2a345348b17007204e403b81bf00ae1982116ca730172364c2fc857d00fa020c0b480ef011e371464b8a8100ae15e403c822d037f06fc052422d80e2291c6c9839300ae176436085c5045a13143298a56845b176436085c500ae194c53840b9845a020c2be85790b72325c05c819518fa2a2a05cca7309f2023c11680b90b7301c40418d13154908b6539808f00e2291c1168d930bf2325c6e283430b7a17e42be807d010605a40778c9715020da430c80570b722c5c5468a6900ee00e409c80a50cc3176436085c500d516e62be80830af2122c540805700f202942ec86c10c0e17140388a47192e0e4c2be807d010605a40778cad02d60f3433084c519ae2b1c1ccc32f03590e4e2dc8a9086872c9c58584c5165d08b6539808f09f20e4c1a1822d073102e62be807d010605a407780e3005a325c6e28579091615ec060822f01710e4e1b4861900e22aac2fc8aa7152e0e4c0c78a92872701e40388a9b01a20e4a162c57d00fa020c0b480ef192e2c2c52b8a7f058a2bb22f0cdcf0bc22c2a330c4bd00ae295c53f865380723602162c1390361023e0388a47010615f42bd8511058a2a8451d807d02d200bc04784c50c4331245a7408f858a023c1388b10858b0b141a144b58b12161c2be84b48bf301c467142c5858a0e622f1c0771a69166e53f861115650e6606080b500e2291c041857d0af60f3457083d315522da40b484c5005a08bc58c42c58b36030405a8071148e020c1cc8d1307a60b142628b6281730eec0388a4700ae02e403b80a50bba1ac42f785f9098a2c0454685e314d117e602b8a9114e2178c58340b98776030405a805701722bb453f8079058202946798d468b37030405d80b50a22020c2be859b02d200b4102822d818215ec05a857d010605a4016822f01de038c64b8071148e151c29d82ed07a608b42dec19515222a342dcc4c514fd08b654080d3077601c452380570b7a16e403b80a50bba1ac42f7822d00ae12cc5488a710bc70b046a245bd81a60eec06080b500ae15e40468b6f160202e45468a69037601dc16081390dca245a2dccb1b09662bb22cdc071148e2aac2cd8d930b71166e0388aab04de034c1dd8a47152e12cc2cd85b987a633222cdc07100ae363c5278a95143e083c32944b580fa32b40b4802301de12d406144bd819e034c56044b581b6061a258ccc30b89023e03880830afa15ec5508b1100fa023a162c071010615f42bd8aa5011e2c5205cc071010615f42bd8aa7162e023e67f8168811b015c03c85bd0c5901c605c857d10c601c405c857d00ce1ea2038c0b9011e01c425a84b1004233840468d3704220b1225ac071011e02e42c4857d0af215ec258808d096a25144a484f7067e2b1c197891c896b01c4258857d0af6349462c89208963143c2584095999e2b4a046ccfb165d01c604780b90cc2023404a8ce100e20b162be88628267015c1088132812b178c04a850f0cae2c1204ac661012a09740418579011a0876141832b05760c9c196812d80ae16e204ac08d050619842f1850f010615e419582bb064e0cb402b857b163201fc6b98ca9045e2c1411881b50422097c669408d811a023c04180918afa15e461a8a2e811b) (q (ReplayFast.packedGroup 6 0x1a2433645d78d4e1a7a2dec6a70d2d16e635386908a8f1b542a345b78daa1a622dac6490d4916c632486668b5b1a0435145a98d4219da2d3c6a10c1913de36184f68b431b0c30745838da2160a2cdc6cf0b05162636385828b0b1b342c145718d96160a298c6af0a61151e3548530802b16d400a453b8b62005227bc5ad0029136e2d4801486eb033c02b837489b3064c6bc44d780b6256a26ac0eb00b216da1a1c18b0685110e2bb844289a715cc2d044c3988a354a260c07f18b90e76040839c873f02041cf44bf8af61352105c0610415081e030820684130184104422f80fe08ba114c07f045108ae03f822a897b15e42d344118aa2104225dc57b09b1113e2be844e826b017c09a412f80be04ba20ac5510829103e2a8840e8827154420944b58af6135a21fc57b09b510f62bd84d282c701f40b1416180fa05821d2c0611855008601089ee872f00844f343938042277a1bacd8d00d10d0e03a80e702da0552192c4a300650c2e1088dca82ff0be4128417d82fe16540be428984c20354197828c837f064c02d82c11b0d05a6031837482cf1a043234165832a32d204ac6490cc5020e36085f680e3059459d807102ca2cca038c071029e151c29d8c9702ca0b9c6ab80830b120cec04a404180e6032c11c8041010905960108a010042282c04181651b2617842c4833f00e2325c01089f71a5a277c4f38195065e059c4ed81370336008464b89df00b201e42be8579195a05ac0d6860d0d42177c0df4167804227cc4fb85890b0a059c4eb8255046a22ba0b2c071192e151c29d82ed0b12020c6ef409f81ca04dc0924083813e0a24139806100e200845058511142e020c052c07d033602e2041c0211b2627cc1e28267192e277c02c89e7031e01e404180a50bb61b0c2d68021192e277c02c807900fa15f40cd8d1302d2059450380e301de27ac1a589db0372010c00a42c5804227f204ac39501290a260388c970a8e14ec1768288857f077461c4289829e355c03e80210af6282c2888a17098a27cc138822f005a358a038c071011d08b60e18205850207060308204826300c41b340718042280401080711415024e05580af091501c60388589067e00842be857b13ee04c44f34071813e06c428880711b26339c0c98d93012600842be857b142e27cc1e284c5128a1d340e086c30bb6029428c8082843b187c111407180e2023a0a8c07f187501c6038809e826709f42854091887e10f461e407180e216242a3853b067e02440a88b01164e2afc197819f05da04cc5464151812202f4058858900e20cfc0a885470a7615ec0cf82ed045a08ac10e824705122ac455a8a75155e0b041068852851308c42a3853b05da025421e843f14f2064c03a857105120cbc06a8d53072e0b1426084bb061629f415f88de8617016c14842c5960e2ba402d820d19290a262a3853b05da025421f8af11b6a237c6208c44845b151c29d82ed0b120cfc53c857b045a0a245588ab3158e130c53a4289812a064c03a832f01aa354c1cb839300b202942ef86a10c8a0a24262813315d90a260c98b0705820c2a116c57b068636c2048c07102a2024210ec07f0b1216142bd8c9d0455086e1e6851a83df00844fb41b18042282a0a8c1b100e216242a3853b067e067c176802113de27dc4f389df065e04ce16088de82630cbc4918395123904762ef80a480e301c4047c02113c501c60108a010042282c2c485870a8e14ec03882ed011e293c0c180210afa15ec4f789df13ce275c160816f10220e54406408f8a8e14ec03882ed0a22023a038c19f00e1023e010808f13e5027e0108a0080e301c42bd807f04e208bc0128a4f0042282c04f80b981be0f34061409f8042283c1d589d6811f00842bd89ef13be130c50b407180e21444010857b13de282c50b84c51a26294c50340838042279c06b8a0e80e327cc010c5790106023c08e807104fe0cac16e8021013e22841e984b4813f01c4670808e8043023c03880830af209fc19582d1064e16241a0809f011e01c4041857904fe0cac16e8d93096a07bc1ed8020813f01c46c986570bf101c6041857d0af604c404081510262020405c811d012e027c0478071010615f42bc857b152e2a6c10d8a9904f60c9c195822f065a0aec01881330749086e05c807115362a5c108808f148e086c19280208437047404b809f011e020c2bc821c8263023c041857d0af604c403e8169005a33f40988c97011e29cc0f7802084071a842f441ef823a01c45238703098a31ba0d8c57d0af2299a098c0b9023a025c04f808f00e2020c02b85790af62a5c54d8211026201fc654827b045e08c4193832b036a3362098c071023a025c04f808f010615e42fc821d15310476047813103de0474670808f026207bc08e80830af209fc19582dd05760c9c1968d93010215f41018cad02d206c425a816b01c60f542cd82690041080e0418131011e07bc162811c83df023c04180cf01a60a246e2411d82620204041857d0af602e408e8169005e0e9406083bb07aa07bc116411d826202e42bd857d18b2023c0388057152e2a9454d821104be047401083c70966175c38c8d4e8263023c0388a47010615f42bc81311b2609fc193832b065a0aec16e821b097a257c101807d195a05a46e2816b01c6144c2cd84c50041086e0478131010615e413f832b05ba) (ReplayFast.packedGroup 6 0x18d415c4b15831a2fe2588c52f0a46106a587c5550b392c2e35a8b078c6a0aca39ec013000a1cf2582c2f9053a0d02574c05f15d11b961a286e496032a1c1594afd9bb60a3a57cc0bb016e1222578cba1027e2e1a574cae715d22df402f8aed826e2e1a574c05f172a2b9e573813d02862f1a573cbcd02722faa570c201196e04a256dcb8b026e2dfa56bc023002e045a36dc5e90db51bfe09e814317911b8637f86e08e4707640ee872295a711ac2cb406380c6017c5f98b9f027a301a565c211041e303a563c06100be0c5c1714a01820e2802539c58f14e52b062e5865906da001c03545bb84be13d20fec5bb03f92afe0cb812e957b09b40fe4abb815e02b42d2850a95730d441ce4ab58ace12f2559c44b18fd2ac60c880eb02512abe2268c4295570994100411b82ea046a554c21f0c5216d427d4aa785fa060c381867f81de31fa2ebc5d70cfd2a965528777020e20aa552c10502121f1a370c6e102121bba37fc105020e1bfa38bc1df03b21c5a551c061038200ac0614aa18d6a1a342544a9f893e12a253cc5210a4629e254dc5230ad52a662c9859103061b0e36181808e97304c60e84c518451ca6538872185e61ca4059802b04161c3c39081f70e951c86390807b003201fc0158c13178208dc0f48c0c952f19c420e4a9580f600a400c807d0de211ac54a42038406125248ec55912391ac627586b08a6314c42ec8406952b045c0c24a93856a2a462f086bf0ad91c962728724951b01ec00c807f005629ca545c437081d2a262558a878b7218e2538c2f900f601fc14e8a7095030a9c08282b494ff0a9c15a4a7585f601ec03e846f03051c061ca84408de3020403e846914e91b8e371810502121bc2371c6e3020e1c0253ec3eb084a102253cc409056a19be2f0866e94eb0fcc2274a7383d6095a538c4ef04a929b62c285b9095129a600c802b03d51ac6040807f0d6119ae335857094c7279c2034a5789fe146a529c27903960702527ccb30249292e1398a46847b18d42c4823d057107460e881d30a9d291e0e181c08c4b0f0c1a583710c4a0e6a26dc05b036e136a521c3c5069612cc1b84a3f81a2034c6084a3d84e208fc51dc1c5045128e666a86b2946b30dc2b54a3387560e9c5da46d58daa0db2517cbbd02822e8a515c39d087d289e0278116944b09d419042038bba166a022c0450405288603f827b0185179620285e500d5287e07280eb174917962f2810c943b13bc69346d380b21b4a50bc25d037208cc10f4a13832e03d409a4a0f833209ec1904a0b84ea0caa503c49d095528061f58421081127f6236859693ef11b4207411b81de058208ac11b003604524f9c3f3081d27be2fc869c93d70bf4277859693cf17642cd49e388a612524efc46907e61042449c4df112514ae334868d095214ac20349db87e6104a164c2a7060a0b224ebc52f0569170621185c092c719f4335c66b0811257e2aa856c92b709ec1934787852e1e1a491c507018524866bb8332923b108c2df49178b0614742b648e5853a146a470c301114313fc25e489380f201dc26645bf958a15b2221c4430b7e19f2406c3cd07ce030a266c49f09991d3602d865b1a1e3294688800b03f91d1e0268cbc8e7b0dbc258806c8e3309841978daa8e0711bc0c346e5807a0dbc36ac4b100d51b460ca82c102491b3e0268d26864b129419246cd8876120a365c3cd09110d6e238859686b30d6c1ac854e843b01dc133821c837f0b040df8cb703f51b261f684408bd706dc2f58cb103f50ce619c85968d8f01ac2e785b107bd1b0e0248d268d83067413a833705a60c8235cc4eb0d6313fc25a46af84d23442356c1a106411aae0248cbc8d4b036c02586a48d530bf427782568d4f09d40d080b88d4b092c693469f83421a7a351c34506d9140628080c28d430f5c0b4469f8506311a34cc4eb09751a5e24881ae8d2305e42cb468f81ba05ec65e46898be2131c2e2865d00da001c1b646878be232ea101c4050219005610180148d0316941914677869e05a233ac5a5065519b60258cbc83db071c0f646678b4a0c9a129c4ed04a1093e1298593049d198e0ce8d008cc319e4220465f81ba349a0aac08302a9195e276825486ab160c2f4833286a70d541a9854e8ca701a465984d4849b012c1268d268ca3166c2ee84928c9f03b409742eb827a1352171c2e30a820baa324cd0b06dd13d602d84f48c8f016c4b145c38ae6170a046c3c3011904b612f812c8b7701742dd464584c2372a31ec07919b90c3603c830c8c4301746a5461f80e6362230cc04f18ad027e0c6809e8c2b06346b7460f831a37522e4c3bf0b91167e2b9859e8c1b15cc633460580be3132036c05700d901a602b806880d7015c035406f80ae01ba266c5750999132e2ba84ca899315d426444418aee11020aac07502a907ee02d81fa843f01dc10f415780ea055a0adc07502b50dbe02e836e810b01cc042436d80ba0db21b8c05d06e1056603a81588403016c10041fd80b607f20ffc05b03fd04a602c8128824f0164093412580b20492111c07704450e6e03c839a8b3b15cc2ce422180ee0882300c6b90d5917e635c868e8b131b242c445f78d92180229dc6b10a75179e35885e68be31b0435544db8d82136a2f7c6c10cbd17a6328864e8bc3194431e45df8ca218122eec6890d0d176e34486748bb3))) (q (q (ReplayFast.packedGroup 6 0x13b42bd846f18a11e3e3c7896a8f6f1edc21187b708621ee23e1c7c3084610c43e848c39b0a108c21887d88f6f259c21587b68f871f0c21589828f1f25d421287be8f1b1e3421184310f1d1e36461842b0f1936164c5842b0f95360e46488cd084a1e4a6c0c4570ae134e60ef8d389afb127c264496d87da0fac4b64d7b88ae11844c94d2187da34826bcc7e5085626aa6bbc42708661f526bac123150935ce0738d9a9ae30a641a04b01960212aa6a3c35f1a8d1fae21587ea96c72d8c2554a97952e1aca6b7c1ab02462faa221c42708852476230891c96c716e45b1469d8d3a132a593c55b164d347e2ba84df1a3d35b621884230fa5344e33886b28cc31984345488f88ae223a664c2a7199118060ef8d128acb0a9c2b286008997127c265463983ba18e26b5c5770aea270a25bc1f7096d358e1e984828baf175c2644d5d8f22048c46548d789c2235a1acc35902d1356e0c081831aaf012408b44438ab2110a6aac3ef18c1354e016803107f9354605784888b3b162436b859c9a370f4c1cf4caf837214ec3118d82984f10c468d4a638ab635a2290c52114c5245e48b85e1195e0aca54dca9b05650b1e153855b058d05965fa8c21174230945f18c2704d60b0409c80d102c9353e1e98d2e830b01f403d8184938b15dc2ba89c4922f1afc48b4caf8a52148c2df48fb8ab2156c47d410d821a32bc0d74d4d87d214bc6674d4b83b20aca6a3c3e9081d333e66784129a8b07546954d4183b2341269fc64b0669177e2ef81729a7b08e415c4d399ac22c1e61c86b50a5a2c1a580c523160132c6658856e979312745e446038ae615542728d388bbf180c2ef86370b0614a415a4d3988ba16fa543ca87140d134e18284d29a6f077c0ee884e9a6334c44e08459107534c6229845f106d1b6e2ab8559137918360808a7e891f0c14698848f06661b6c3064d31860a30bc3598c330c1934b622e8d2c8ffb11943fe4d2d88ca20e24e5c45d1395349623483f300a6013c20948e589de2392639cc730ad528d626f8a35153d34861f7898c93530fac4d44c2d8bc230b268fc36314c52c9e1538b268a570d8c2954d1d995634ba68dc10714f12f76272858897b32f445ee84b317b134665808a069a2b1ad40828b169a2707744284d0d854e158c2a34b0b961630ba31cc2a71a1a18e41594d0d893e16e42554d0b87ba13c428d4d0783be341615382b29a07128427984c899ff127c2ba8a6c91af139427488d699fb10b467dc10914f10d560d3835498fb0d8c5e64a7994f231f267cc4e118dd33ce2ab856a95232a4453f4cf1873e32ae1e48caa99db07745034ceb8ae6155431dc4e51ad117661e4839e881718ec2f085d90b06149c2054ce989ca2a824ebc9d7081519ae1f5866a998333044e44ce789ca16fa671c57509c21622670c4df0b1133762ba849f09be07260e484aa96170a9c5854cd98506146a66bc635056a0a9c4714cd5834e068c3f24c899912208234ec69d0bf22a7a649c3051925319e2ac8c6699a700bc00f8116999f040415a4cc9820e0ad2662cd910ad9133626f84cc998310844da4cbb85ee2b5265cc7870a351a4e2ec8692991b0f5413e822f006216ba36ccc8d0db131f62b686b50c6a19a463e4c8b8ae6322a597c5890ae21ad431b8b2f0ad5279e4f3840a996718cc1594cb1962e1ad22e0c3eb0b8132b600f81ea99570f5428d4c9d85360962342c6850add170608485590b8132662f082b4992724846174c8d8d6e3582645c5891ae132260d287bc8cdf19bc15c4c87839609e41174c8581de0462640c4270f8131f64eb840898f315cc2aa85be98df2b142b74c6985de2d02633c4270b7d2c8e5a58b22954f11bc553421d83260872402c0d310092dbe06a8b6e94e7162c5394ac181a62b02188c267062106fe13581be811b034c046412d81a204b2500c45b1401287606e8a1c98c7099c6c1464581aa191231ec3c50c790c361e1830c8c4309a4310461f806e187a545c46d151530f60e68c3c8fff014c3ff4c5d83362e2a55fc0f5157d3166182860c813f016404f40fd833603f2347c0490d1d315e25981fc98ab0f6c13e80c2989b070c1054a7d820e29f2624c3171569311e0ed84e7140d31161398208988300b400d81ea987b0b3c1034c3b8386081a39eccb300d50a26119828883fb1cf40fe448787b606842d28486955706ec5554c3788da1042615cae7170e2b9c09f8b9481fb03f4559480589220f7a3ffc23f1b2d1fd63fa81d903ba20123fac7f503be1ffa4f5c46f13d50cf617d833c982314f429a85430a92073c607c27303812fe603a80eb03222d225f9c425085210ac4cb4bcd89ca12a2550c557093a2a842b54bc989ca30e25e3c49d0ad61ad434686170afe12a255ec4b315792dbe0b88b6e973f31cc2b746cd892e1b325c5c44d02c52dfe0c680d50da52dce15d8a0e96cf13f419b8b6696df08e40424b698152005c6934b678b320ca25b2c2c10c1d2d8e35d856e96c315642b64b5998f215aa5aac1bb09e92d4654384ae969f099468a45eb841e17aa51cca391ac12d3611c8c92969702ec05b8d02967f34a453f4b3b8046005c2a88116966f13441174b2f8a460ad2595c44d15712c9e2b485470d65196632c8d0f189e344400481269647008c00b859705f6044258fc49f09be12aa58dc3a30c252c661358ace962f) (ReplayFast.packedGroup 6 0x376c14941bd836e06f41594c3d933a07744404bc78ab634a468247c199b62212296c52d05650ac63e082b0970f15444ca81dd10f51f060a3814513c912c60298401826207aa158c7db0aa21f043ea840508020ac43eb44af896212ba562cac519e512b62738b86856312742ab856b178e1ad4158868d09592fde2e2806897df12745364b5b81a61852589c4df19fd274e2c58535097e2c4c57d8b5b16ae2d7c26284b313a51b8e083882e830b04042c6858f0aa20614371456388621f5205ac58d0a6e02d46da8482896f158c25b4bcd81de31725e4c08904b10d6e2a882fd06b5076e0ed8b1e978b0c7c0974b8986ba11242d74b8783be1c725c2c1dd0e392e0e02b8b8285530aa415a4b8380b201745c44b2b8322062c5c1428d8e86084c1464b078aaa139c69c4b018aa215f42348596821b03940c6810c8cc311541f6849f06c62f341ca86608e030fbc38049bb8092197a4cfc58f0b1a06023f8c9bb0fe210944cf4afd878e315a578c18f01ae131a563c27d045d1d0e01d8742957300ec0354a9195e2052409e8bf4940308240e082d9039d1e3601b80848ed703ac093476781d6055a3b2c2fb030507460e882288ec70f4c595475787a62ae23a8c1d109810a366ed828c8e87084c034473b882e10d239cc03700d5137626e85be8e6b067c68043f187e22e145bd469781ae1a5a399c3d106af0d5c0b44731801a004c27a472f86a2346a395c05900b60b2a0bfc4ef02fd1c7e14082088e3b1c7428f8b008e3b2c1c2b547178212118c53c471581a22bf4036471387a60e72382c78d1b051bf617c8dd68df71194637416382ea058a04cc05701311bae01c80e702da033c0ab8db100d50d6661e816906b200c416c82068bcb01fc13c80c2895f0f0c1a5836c8457039c0c5815683a708ac11481d3087910a601c85e487e3050c09e8bc4856f13fc25f406380c61cea05bc31705e5018e38a8063056e02dc09186ea856f109c15b40b7816e018c15d805f05e62fd205bc0b70dd502ee068806c816f018c09182bb016e02ec030805f05e61c745c3820f17e102ee09182bb00be005c01282f317dd02de031843905761c5405d80b718621ad435986350ce2120c63084691a9a10343b340638e2a018c3758751085230c435e85dd0e6e06ac6364063816e02ec2418af90e2a2d2c03186e70e6a10a461886b50d7a19a42ee8a0118f61cac37d855108d20fc2031c7150dd6018c030805f062e0bb4152854d0ea230c42ac8d3d0d6a1bf4334846b14021ce42a88b4b00c2017c18b875105da1c2c6188559054a1ad469e868d0c6a1bf417d859709ba333c1af874303ba12ba1f8c2fb0e66165a031c0630e26018c3b18715056f10a437b40638e0a018c3ab83f115f2159c39a871500be0ada1f8c0630ec50ade37b82f11add018e031859915f1018e3828063056e0bc41f88ae90de50fc603182b70aa60404548872c856f159c3b24063816e02ec3b580b70176122438a87050dd6154c2b686b30ce218fc35a863505e2017c0318ae90202168c39382a70246318415b8bf705962e1c1f8820f0c930f1c0db86488e2734fc38a4705817602dc38284888e0f124c1ee88e48e0b2b1c38a87130b46154c2b3856d0d7a177435a868d08ba124c1ee87071616239438b87230e091c1e1ee873111ca1c7c3838c470e5d1cce26e845d0b1215d427587328ec311742c447138e2a109c38987608ebf042453f47138aa61c4c3af81dd179134fe21384330de534f62198a92952f2a5c5b041ad819e06b4699cd3300d52b1e05d80b700c2017c3b18d3d158e2fc424485670e6a048c37b4ac79a7a1c7437b805f002e00945638b87041e2fbe0f58bee958f1d8c05d80b702461cd4563848898bf11c462f4d3d85e602ec05b876b8ace12223b4cb4b016e008c2cb82fb02c11d9e1798ae888270e1c20947158e2a1dac3b38769093a155c27282be96df00fc5b7431183260c42677c4df1af9132e26f84ca991b13446464a9f89be2a7a560c5731b5927ce23489f2812315dc048471980b233ba36ac18f0e31196602c86588c9312cc3248abc8c2b00f4035423d827a2b0462786150022000c36a423b9a7a15fc11d823d1a7d34f62c485710c9618dc69e8334852b0a6c14a80c2924324842b54a93820a2a4a491c5051245336613a8cd89b770c6c18c80c2892b069c22f84949b732f8c5d0813917e932760448c9c9b6b01f4040844e9b670b542a74b85828604dc5c24db1999a171a381c2fb0e0536be22e8c6696fb061c0c180ef144d2bb62ab8d2895cf2b9c5ca8aed16f936b62bb89489b5713a42b84d89810236226d0c46110c1367e02781868547029c05982a29b3703046cd4d9d84e208a26cdc0af0545365e28884be9b27066463f4d8986a200ca6b9c35119560e72690c29d04b130961798b04843f131410f4b9986ba0e724d4cba1184a0844610455f84ce35ca0aec15d03010b262af82c8932734844d489929597362449247b78f6e2e645658c0c9aa302ac6a84d9181f2153a6c6c1d910d90ab61568d8c9b1f013432f4b9d815a02bc28547b78f6e2e726c6c2af00651ede109820d17351e3e3db878e973b30545658b9c9b130c144734d87837608726c2c08903052a9e0618089154d22362ac888c930715ac6b086da92eb13b417e857b08de165a36cc6d9161d25ae04482548fa3)) (q (ReplayFast.packedGroup 6 0x23a45d44653827a0d646eb80cf0312194c0348009149d194e6ef805706b206240678dd70ca6332c5d2826f03322eca6f6cb7506b202f46f0819b174a2e9c0678a471bae194c01d8ba886b30d646ef8b749bd704f45d34de981aa379e28c8bae86b337740d08359174d379605e81c09bc706845d9428985122b826f0cbbd02922e9a6efcba7027a37760cf8ba29bb30b5c6ec4ddb878e0f045db837d1775375e15d80bd04110d6605e8359057608226e5c51917750d665ba80cf176602fc50d8a1911d22ea41098baf176214445df8dcb06b22eda6e5c18904de0f1c0cd8ba5143e01d438c4b8985d62e923a1c74317512ace1d28077175928ae2898bae85c311245158b8885bb072c5d681c3175200c401580251b7e2edc20b8bbd0d3e06846e58d6f01c10736130826f175e2efc06f83cf0d35034e60883bf04e6034c0e68dd7006a00ec5d481c303d5073602e8a1b1432348c52981c104122eb401681cd05ba0b842a78bb31b2e06240c98ab31749375e6eb8b5e9bb3082c0168da69baf09cc525820918da2ea26eac25f15c1374e2878bba95c314445d7400f832a01641608ae11a2234d46a4800f04012b86004800b15c132de13f8b0d17552ac612d827304ea2eac5d981bb0582080465b8ab09ba32db40d94dcf865e17c43038d5f02ce0aec16b84d917462e9409e87190b42038c6e24dcd831a063c5d182dd17650a3e12e8233051d364607b8d909b97037c5dd8dc9174e2dd409e818d00ee015c06f8bbb018a02bc0558ab90b8a173c69185f10b62365c1348bb3177e16946f084889b930ef41df8d3a9b8f0cdc3404b6d827a2db26e2c16b02c1370e0c782610be1365e03b82671a2135be1e785a5092e12226abc3bd1a772edc684c733177131b61078bb105ae2eaa61ec061143628643a18069175200d40e1803d00660d4c5da4c2f97620b5c5d14c098a222efa5f5cabf17492e565d7821301b2098c529828f170f08cc5d64b6d826a2e8a5afc0d300d92d5e16b8bb0955309a45544b5585a22ec25a3c07716a92d0615d8b39975a283c5d24b3584222dd2586cb75159f0364136821115f92b2e5d18a2f159d29ae5298bac94630624680496389660d141e383708437030c491821a853f15d414f47738ee61dd4216877a928b13a43c847c1886210cc4ca476d923e0c14471414198122e540a08bea8e232b2c4b245d5985e24522d0c0cf1a750a7e2bb894484970edc1d38bb883c70f64102803102d105760ae8a6a81cb039438c415d853a0bdc0ae41bf80ee35ba0aec55102ba078c6ab829d156e27240df85a1091a090c14f84ef1b4a2a0c0c68143019e2ae42e585a7035e05ac12545a183c606fc0ae8551053a355c4e482b11682154421c424b8a6a1d1c65e8b35003e14642888b3d097e346c1d38b3883c70a743e081e3053a08c430f816b0aa20bdc12541e383c6034c277858f037e00ec14e823105ee1f042d080850baa348c036820f1b6a2bca2d0c16b12c5092e08a824b1391078e14e82f703c5092e0b88ab6837f06fc14e87c10b4206fc125823f1a120a7438883b7161916860df824b047e34242a885a1037e0a743b687c185ee28c23b6c1bf049608fc684829d0eda1f0454e83b1161b0bdc59a4a9d85ee2ce23e0c5d905ee2cf23b6c23f0a6a13bc6cb4297809a154414b47118aa216860298366852f0d441b3424b853a32ea0dfc29d049632ea098c551003a04c20aec29d05ee29ac0ae80cf156d057601180290b421e1c1dd815d01da2a0c0778a9d032201d45358c4115aa038c016858d0b1e154414b829d156e04f40df81150306090c58683270642141415d8b4704d21c622d0ca6b02ba03b454185a10da704f455b45a182ba03b40778a9d18822b54535802d052e06840df41e38a322cf20dfca830a6614e41738b3104162bcc10781b7037d05760118029005a163429985390b1e14dc14f8297053a0bdc4e485a10da603fc54181e3018605740cc82e71662082c63682c115e5078e2d08a6b053a0bdc6208ad50f822d0428c8b3d01a6078a369c5a1053a0bdc6208ad5139203d454e8551156e267c0b68aa503ba1db22d0ca6b053a1b4a0f1ca6b0076038c017801b005a154414b8231070201ac2e285c719a20d9c28881c103c62bec1d383d315fd078e2d0803b00ae154410781b703c62d7c5ab836306c21c4427b4b5f957a2d7c1d383d316d9272617b8a5c8f830a7428c841f0b1a12643e046c781a61b1a158c9c905611f0662087c1139232ea535c29d1b6127265358b87084627240ee889894d71544210842718791f061588a4d14d6292424887c09b7f0f640b44dbd85de27e26daca531496095a6d8c2f713f13426018801f14e5258e2a881150da70bdc55b814314b918460698ab90c2a2b72008c6d30cb200441b645d187da258c220415581d6033c01b816f02aa02141188d090c21055607581550ba136b622287569b0710dc6ac4d7d88de33fa39fc5770e7d1aa603d807f0d511d6623084570eb1175e1ca84e10bae11026b7c2670e310d5622f83549a7f020403f86989a7b05bc0d74d398aea138423285888c73137c31c4c99953e28d434a8523193134a62c08b8499ff15e42cb481599fe24fc22f881499ff1164229881699b711742328816999f294c60884be98db15443cb81090edd3186272871c98af034c0688b288567) (ReplayFast.packedGroup 6 0x2ec41608bb3057a2edc1e38191053601d402c8d5f0b5a0abc25980d116cd0dbe15e8bb7078e016c5d18191053601d402c84c70cba357c6528091175612cc0a742af857a2edc1e38091175612cc02d8ba3032201d402c829b057603fc100cd5f098e329432e814f8402004c1b740ff804600a4068895a812300b404882dd181e2eba048c14f01fe00b4368827f04e62ecc5d78091073503fe15e8bb700b62e8c0118029005a03441dd83c7077e2efc5dd82810172082c06182af01fe2dd41fd81cd01250f2e2d280928737016c5d1807500b21b545d3431187962eea185c27504f62ebc5d682dd04222d1a161c05b1746008c01480d10d4e037c5d9869b05822eaa15ec3d70615088e6f58b74823b04740364207842202ec08ec00503f503e60c68ba681eb34d4048c2bb040d019e2ff81670c4e17ec6a481bb0582318c0fd828b09b1016e0178067177e0f9c0488067177e0a045d5805b04fa2eb413b8baf166a135c15d873c80b702440338bbf05022eac02d80f5174a09f45d681bb04ee2ebc16e80f9018201d414d80e3005e184c6a48d17199a3444111815b078612e415e40678586184c048811d175e09cc5d5805b01ea2e941388bad037603e403a829b118236541888bb709662af45ba80670f5d0c4604880c1061700bc0b442c381ea2e94048811d175e09c45d68273175606ec07c80c10536038c0178d17199a088c0ad84b9098a0af621d85af1771047608e8bab17620b5c39e411d966a230408e421d86fe2eda08ec05b05ba03e404880f5174a01d414d802f1abe18c4652811d176619145d3411d818209ec5d681bb157a047207cc0f505862e92048c02f01f2024408ec169176d024610e8bbf023a00a401180d101f2030c062809117661b945d580f5174a0a6c25983c7057a0b0e0c58ba6857b01d432382bb0cc508760488bb30b4a034419582d3176103e607c811d8dca2eac0488bb316ea08445d886c1175d03e607c83d7176d03e61e68bbb0dca2eac10e80f9175a19640dd8abd0966186c32e811d069608be1e98bb8843b072c5dd8de9174d03e60488bb301f22ec41698a30823b17245ba40f981ea2e943728bab07b600b41178bbf077601d414d805b1abe16b425c83d7176e12cc27d40918e6a0f6c014802301a2030c08e85fd0e6a0f3c07a8ba503261b945d580e3005e0c2c0488bb915961d0a048c02f0e6a36fc5db83cf01ea2e9403a829b03261b945d5805b01ee03e4014802301a2030c18584c7012a357c313811d1b8217f4071802d143628641a5839b045e142c5d685990b4606ec1888c630a9e08740ad82c3057a126c27180908737016c0688a1b143212e41cd843b15c2153c267862e95c3168c2454acb80b612e4268862f9b0e2eb21f3cdbf176d0c2e0688dbf176e0efc5dd830b07862ee2185c3e71a3613fc244411d8e6a0f3c07a8ba503261b945d5805b00ea0a6c08e8dc90e6a0a6c3728bab079e00a401180d10c5e2eec05c8ba7175e0c2c5ba43cf804600a406880c50396030c1e78bba8e6b008c01480d10e6a256e06281cb01860f345dd4735977e230401786a1176e1cd43728bab0966016c07a8ba500ea0a6c0c98d5f194a0aec55582010c8e2eb40db8b35175228f45d748c1878e0f1469d474382b610ec65346e596ae1b9239ec0d11a011b96016820a85370a6c12d86d1805a070214dcbab04be2ebc068802904b61b441358bb30046030c1328bad04da2efc01684c1053616944ad46d1975609b432cc3db177d190e0978ba289fb1ccc5dc837b14650ca6194859909f907362cc8ba7031a0aec06280a7175e0a04068813d01c22ec41688bb3039a0cbc18786431a46291c3a14375827a06340718003143e37141ba436d832a01640e5813d0cb21b442e28d2319be0494004836d177e078c5db83bf1b2e29aa368c1cb00d5196601d8a4b17510db61e0826f1a210d665d981951746064c5f5428981a204ba05dc2110175034e1a283bf00ba072c372836f027a19745d88ba301a61cd455f8bab05a62e941368bb300ea2bc210fc0cf029201aa0fcca5303822eb40da819d84d2087a0c4c65906d9049e6528aaa81a303445dd81271596355a093cb75174e03445dd81cb024e2eac0c48075000200245d2819703322e8c5d9813d0e7a1b420c4c127175607e45df8dd503f22efc0688bbb039606740938bab031223041088ae083f303445dd81cb15962edc0938bab00b606246ef826d1a22348c30a837b176907d66048bae8397035c5d3419d96ea0d640938bab04d607e40fa8bb3033a072c144435995962edc05f8b8906b219dc5da43599bc2049c5d5805b031200f430a83590b8a07dc66f85f100ea00245d28125032e2e8a5c4cacb07022eda565cddd01a22eec1df8127175606245d380d70342066c5d98ba5143e09ac16080750e3204f45ba48e9847a2dd2068cb751bc637746ef80d08ca7143c5df40d1824e2eac06882111bcd03460938bab03122c640688de6833b06745d3813d17450d666f081271756016c0c48ccb00ea2e940cb819915962eca16ec0d5174d0a260ce8199174e2e245d14127824e02f46ec8bb0824f2e8c5d381271bd9072e62785cb00dd049e5ba8359019e04f43298bbf1bca070c0e58ba9175a00ec03485c50b9a337c318812705122eca093c18903320b7450f81268ca72dd46ed86530076))))) (q (q (q (ReplayFast.packedGroup 6 0x2efc04a8bab09662edc1bf80e386f62ed4399824b177502566e58a53175a03442888bbf04d201dc1398aa301c62edc5ba8a4b175200ec0e081b50776304402b800f03960f4c28b869917720d2c26280f51b3608c46da81f905fa188c3148d1702c214ec04a8d95174a054c18640f596ea292c5d4803b04e607040da8c4500ae286c50c829d01ea31b45d18bb117f2280407e8ba481eb21a442640e389fa0c42052c1cf038100461318d10801b0efc0c6813f082e02940068010814b04fc0c68417031101965db8bab161a196201acbb1006a2ebc13980e31b9a033c15d806105ae028c5d18bbb00ca06fc0528a1e80cb037c06883bb00ca1a6a01ac26700ee038c6e680cf0576015c068828701ea084c5d88ba905ae373c0e18ba3023a01ac1dd8061001e00d401e8bb51b1219dc5dc83c3176d0476197800f01a217142e586410b4e136407fc5a11b8a2e9207ac0e31b9a0aec5d782dd001e03445aa8bb3065e1c3c5d882d705b20b3c5d18c3d06ea293a071c13d185d03066228ba701be2eec05ccbb101470aec16b82d117460db45d9409b8422097c16e800f01a2348c6a4806f040e28bc15d8134812f0a04551405b801e0a22009cba716ea004c02d8a2a80270194068801300cf09dc05c406581022ee41e1821c80b704f404d80a1001e03440308bab0c1e2d9410882bb176601bc34085cb065a169c6e8848d00b5004e5d38b75175e004c1dd80d1018601945d58067012e073440683bb01a2122204bcbb3065e2dd4009813d0136028c6268ba9051a0e945c34067974e2dd41dd80d10026169424480d11019019600980d116ca2ecc406805b8b4a0eec244401385020a0c5d58b651765003e01782bd176e004c5d2800f07760f0c060400f80262e9402d8ba30536038c0118065001e019c5df815b012e2eec0528ba7175e2dd409e8b7e812f025c5d340c1855e2ee204bc00f01fe019415e8bb700b623a45d14067801e03fc0328013174a0af45db805b1746008c0338baf014a2eec4748ba680cf0af45db80f5175612cc00780ff00ca016c5d1829b166a03e4033400f80ca03d45d582bd176e016c5d1829b023a025c0a78bbf0966003c5d9827504f62ebc5d68b35196e2d3c5dd861b0cba290c4b18bb9090a2ed204bc0c100ca03d45d582bd176e016c5d180e3012e072c16e8bbb175e0b0c13b827102522efc5d685f30966049a0a7c06501ea2eac02d8ba30536038c141827d17662eb40ca82c10bc5047603280f51756004c5d2805b17460a6c071844d177201e408e814f177e0a0c5d9819514b5053e08e8013174a11345dc843b00ca03d45d582bd176e016c5d1829b0966003c3128bb3098a09ec5d6411d8182019402d8ba301c6025c0e582dd17762ebc161827704e204a45df8bad0bda0e8c1b7406581ea2eac15e8bb700b62e8c0688417177a01940e582dd01fe2eec5d780c1092e0b0c13b827109062efc5d684b315562c6c1b7406580b62e8c07c80f517560af45db80651766047413a827b05062ebc5d68bbf00ee06ec2598b350b75047608e815b03662efa08ec05b174603d45d5811d1762048c15d80651766016414d80d11a22131c69185b5029e059c59a8baf1b8e0cdc1948bbe82cf03d45d58013174a016c5d18059053600b45a384f5175a06dc2608a0f175228f4118832d192a2eba0a7c1f700de2dd208ec06517660af45db805b1746105c5de8023005203440ff8bbf1ade1a7c28880e080cb0af45db805b174603d45d580590536038c160816703fe2efc0ad8d111b2a1c646918d49029e0dac032811d16e9019607a8bab00b62e8c02c80e303e613dc0328b74829f016c5d1829b00b234446a48d0f01ea2eac15e814f176d07fe07a8bab057a2edc02d8ba300b20a6c259820103670af45db80f503662eaa0b3c0f517560af45db816700ee2eb413e8bbf036712cc3a4416782ce2ebc07a8bab00b62e8c02c829b1a2235240d98bbf04fa2eb459a84d683670af45db829b09662cd40ff416781ea2eac15e8bb700b62e8c02c829b04ee09c45df8bad096601dc6508aaa81eb1b4413c8bad05022efc03b829b04e62ebc16e805b1746016413f8bb3032a131c04a836f0be2181c6af81670182038c01680d1174e0cbc07a81950906122c24685990366048c187436f80262e9415e8bb7087611341868bb886170f4c157c44d0739056e016807700f22eb459b8bb8812312cc59a80678e9a1cc41b8401380ce004c5df80911756016c5d1819100ea0af45db829b01c6008c01480d104ee0f3c0ad80c301be2dd45d38bbb027a0efc5d8871905760b046e38bb282b7004c32c406780b62e8c0488bab02b60b045d982bb175e019c0098bbf01a219d20adcbaf01222eac02d8ba316ea183c5d3406785ba004c5df80911756016c5d18191057a2edc14d80e3005e0344060828304fa2ecc5d682c100ce0e6c0ad83c308762ee42d785090915004e0488bab00b62e8c0c882bd176e0a6c25983c700260abc5d782dd06de2dd4160830b17650abe00980c1057a2edc0488bab0966016c5d1819101c603441388275175a2ecc55882c1082e18841b78bbd0c26072c6668bbb0d9a056a009c0ff057a2edc1e38091175612cc02d8ba3032201d402c829b1abe131c652865d06de0abc5d78b35157a2dd4009800506e2048c66542af80b62e8c0488bab06de) (q (ReplayFast.packedGroup 6 0x11ac2378486827f16940d082830d3e01f4193876514ea11ac65f4135828a1a5a094c1450089049e0a186ea824b066c0b0411d89fe312207fc0e7085103f62b88525095103e627284e113a1004e17c801281eb03d407c8b93041e300207cc213041a2e4207acbff171e08445fe40e389de2a62069c57b18c9034628185008183149461c40b98ab2155c4d240a38ade052c2fa86bc813b00bc00f811081372fcc04d84310866261204dcbf3135e2fcc217898c812b02543f487cd08421f6a04cc19b1ac5025e6158db8812b02546b687c4812b10b46404091853a0cea046ca91028101be1538a9280d307744324065884600d202dc4ed06b500d61f5836308c2101a009c4ef160100460d08488801f03bc0b1400b81aa0042004c7950f6a0c143d1400785f60cfa002c005000e2eac12f826d03e9001e0028009176609840074005800e004c00280e100160872009c00700162edc00280af01be2eec1de83571771002e02d8ba3077e0f1c5dd8013177d001e0058007175600265aa8005015a0822003c05b17462dd46f58007000a03140328baf00de0cb41598007000a03145ba8069006a0004004406f800e002c02d8ba300de03e4004c00700120012037c05b174600140628b7500ee01d404e8bad174a2dcc65a4065800e002c02d8ba3000a03145ba8ba7031a32d45d882bb066e019403b80751671019602d8ba3000a2e9c0c68009818a2dd402b85f10b8a01ba003c00b00b62e8c00280c516ea015c108820f175e2ea45d880df066e2eec5d3813d031a00242f88d110b8a343c30a8065176a001c001871903ee17241bd8bb68013016c5d18ba7031a2dd409e807700ea2d040044065800a03140358b748017016c5d18005018a2dd402b8bb3032a002c5d78ba7027a01945d582c10bd602345d440658016003e5d78b7501820012005c06516ea002c1098211012e2ea40e18baa801700140628b7500ae016c5d18bb3032a002c6888d490be217140078bab0582081a007c06516ea003c01d8ba903860014056820a801f019402d8ba3176606545ba8057000a0314005800f01a203d4665400b80ca2ecc02d8ba3000a02b403b800100162eb40488ba9038a025c04a85c519a202646268baa81330b040fd4097800a02b45ba821104162eaa04ac005018a2dd400780d101ea01a2048c06500b62e8c5d98b75042602445d582c10e1102465598065976601945d5809100ee29aa048c2bb00b62e8c0ca8005018a2dd402b85f11a22181c67a809100b62e8c0ca800516ea003c0688bbb01be2e9c5d782eb065e03fa048c00507ba038405c8b7480cb0aec02d8ba31766065400280c516ea015c0328b190bd608445d48baf011b00242f887190b8a000c0354009800a016c5d180c516ea01dc0048bad024a1ffc6278bb50b961852032c05b04462e8a002c005006b016c07c8ba2800b01940028bb7011a00d45d5825f16ea084416e8091176a00f404c80791a110246032808d006a2eac12f8b7505ba015c0488d11000a2edc03c8bb907a219da048cb75011a00d45d5821101222eec6918095176a00145db83790135025601e8b5e80cb01945dd8091800a0872032cd57000b003c068806501420012032c06517762dd404682dd006a2eac12f8211012207f2002c12f000902462598652800b2e8c04680351756097c5ba821105ba015c04a8bbf09660f1c048874909ea191c2f8800502462fda04acdd300cb0da404680351756097c5ba821105ba03445678065077e2efc04a8bad00fe09f4061805f174603e436f80570be2344404c86890b8a3524002806f024607ea04ac00f012a03e46d28ba2812b00d45d581bb00ee0efc5ba808d04be084416e8057001e03442f88d110d1217146a4806f03f6048c321403596ea023416e809504f22eb413f8bb3012e2ea401a8c3a812f00ec109806d0b9a18c41474035806a2e9a04ac061011a2dd40688095177633dc5dc80970426291c5d44097812a2eec03080d1071a0f342f280c3175a143c5df84c50a1e145425a871a812b02341438b7501a2291c5d4803b04262d7c2e68631172a1964551408d975e02346f380e2811b14640518bb716ea03445dd80d3177202345d6807f0d362eac2888bbf146609b409387ff041e2ea2046cbb7012a2dd45dd80d3177218b432d8ca5023a025c5d58265155603f404682bb14622e8a04bc21901a62ee405180d11822025c34d843f177e13143a7411d81a62ee45db8bbb0146034408e8bab04e62a8a08ec09516ea18b432a8d17037609940468511177e0d640ce82751b6d03f61df8b750396015c5d8833717660d641608d971a922aaa069c0a301a2020434d8bab176e2dd42888bbf177609b4093820f1752145c50d8a1901a6165c12481e681a72dd404a8dad176a034c5d340a3976e025407e85910b2a028c2888519177e2eec08e8db51755047611883bb16ea09b4093820f175208fc5d681bb0239049e5ba81cb15f902e605c8ba6814702542888bbf16ea14645dd81cb1b360eec02b800f01a2049c5d58a4b17522ec419b8ba71766028c0c783a516da2eb455c8d231b2d049e5ba826d17620cdc5d38bb3031e023411740fd943628640938d9b0a2e03f2093c517046202541dd8a1b143214445df8597048209245d68ba90372047655484c5045d03f619c8bb081eb2db45d340958a22) (ReplayFast.packedGroup 6 0x66c227430f84a20c3c12a44e78036022c16c44db91ae162226cc55508a6316a0dbc1b7084610ac3e744d789ae26c421987dc89af109c3f541bf87e606fa265c1a10185131e1ed8c48898b114c04f44c18856108c3e344ab88c617020dfc5510afa06fa24dcb430b7d125e2b9857513a1122e2ba8954862b0c540614137854e3512086c13702190cf6179833c890f0c0437e433d804a0cf40d08a0a88930c0451c416589fe13ac0b288a084f722840d084ef09fe1ac445080a304f6073221fc55118bd05960b280a2885f1a2c2db84ca8683001c05b834087ab0c641ea442986be0db220dc35f1a9a2c9a205ca1303010fee23d833f07f311e414c42e78ab235a200bc01705cd00ce00b803283ff005c0ff42ad802e0ab20ccc0170331050600b814082b7005c0ad40d1802e0342033c01700cd086e00b821a852b005c14a43f5802e36ea1f3c01712450f5600b8aa6879f005c6b843b9802e28821d7c0170f0d0e8e00b880c8737005c34f4299802e0a62061c01701850dd600b83f4869b118461343398cde29f2199c1a306690c9613d88a08583005c17d846b09fe13ac35880d30a6614d423e88a1087a36ec22682a1133e36143b289bb0a3508760908c7483d3077424e81e5854e343465941cd802e11e44068cb882cb09ec2bc81d306b21d42051c6b9014608f2089c2f9068103d600b8324806b31f434980348153026421e40a389461c4a031c577187d01866c8812e80bf0d1432440558856028a00bc0170e15009e2728102804b0bec1a04023841a27b200bc06300aa2d2c030805f00460a74277801702ca087462883750a7214cc17982ed06020c5c07a834d0665005e02a82f90152005c2378cbd0399008e0f283e308da11bc5b48017004e0d9c01281e90046044c370872317ae2f6c1db800483cb0e6c16080170046044401281e500aa2d2c28b872306e21b84526833917a90b0600b80230736044401281e50e460b041b886e0873701540548023002e0dc408b8d270e050d36030805f07e20d3453d821113b90d3609e813713b10cce37b8a390df10c0e2188cfa85c704145ac42c180c22f445bb821117a50ad65ef8b7b041e2f4a152c9eb1a4d06ee23489da82cb009400b81ea821710ec0ab405585ee0152081c5771b01027e21381ce811b13945f74055811a0154377837100c5015604687370376018c081810b021204040b286f70de60fac20f8b610d7e17a435986710ab21b7424680610836107402a83330662063406a81af0c16181c6918cf500d6027c4fd8b9b16162c9c1a684da80ab1b74246806100be01541808195054a0b8c5cd86e7092e0c0c6018c1f019e0efc3434165891a1bdc0b286f2854b018402f830105820b8c373416580be15642118b6117ea2e8435f85e902ca06340678d33035d0596030805f198a0ccc143830102c906ee1ff808d0046005c0dd82a50de6045c2118be2854b023437b41bb883e06ec37b408d80be008c00b808d07fe0e8a0ddc46114f1023602f8023002e0e8c046839b0e6e017c1d78097020206ec2ad8b3e8377017c04b81011522018401183b9056a1c9c15281ba8773018402f85e10c6a1afc3258c3106661cb418082e2811b1d6c04683af886e018a046c05f01190e6e02f839b011a10dc57c43a3822e2b9a1cdcad715d10dd603087b686e311b46c1436f88160ad4294852f13cd0db6238841486d727bc67743698b1e0d021acc44907a62e6204dc46d0829025604d809486af0fbc4b440338afa153c1fd83f900650ca625e848a864f108c216888486230f041ef430f809607aa186c45d0ff90bae2b9896483230bac0c5819117cd0bae58a8be485d32cac5c6818d17010b9e03f8c5485bb0b7417387a108461e62173c4250862240a16ec79711de10ac47b42ad855a36ca16cc17d030e11ac6c942cf80ee097468842c389ca13a446c42bd85fa207215bc5dd09290ace1ea839c849f01ec12742af99b20c9a14dc02f003e0462147c81f021224ca146c28d020a1b8a146c7cd02121dea144cb8510dd02962a580a484d71f1c26f87ca84cf09ac1338c1284ff1db44ac4279875e0ed41dc8bc284eb03dc6c54125824a113a139c55907de15a4689841a83fb062c0fe412189ca0482093c18b024d003606b800c84e311542e8426d88ae1c02132c2fb1939092e1df86a2847f031c39c417f853a05fa05ac0b1016908ae0b6822a847b13ac15b422f832e326a111c0dd0e8d05964d48164843b2cec59142098aaa1b6a103c4df0d3908062318cfc8133113404c41ff809e31aa0fec0c91a7907e60c8876a83eb08d43c640cb81962d320ccc199144107ce219868518f507b6277835a8147048c05141cf9ace2d820e6c4ef053a052c690412188c214aa08fc121023e2d220e5c55113f9071618e8ab4837f34940f6409185f202420ddc56705ca2f1417441b987c610e20dbc98f08621f72052c2e705d209fc05241b398062fc409e8b9a833b09fc1054189893a31f20b1c1dd0b0a160c2dc85e102c5059e27381df0d1a18d40b1c52d095505862138b6082b70a64003414b83ce07ac2778da282830c9434c413f87b60a0c2d281410342052c0ad8161027e01f414c850f01c105860a0815b05f6061c59d815b050606842d28141029614343b4415b850606843334153877e08f20a7c18d035d052e3b283268283))) (q (q (ReplayFast.packedGroup 6 0x156c2b586b50c6a1adc20f88d7002a29fc081810113be1f82074c121027610ac145855b0ad61acc61986b5008615d446b8c5901d226dc2c4845708ea268a074c55b054e073a021c043024203a40a281d70ab615ac35a863514fe2a9400ac55b0ad61ad431a8a7f178e1acc31f82a70e5634e400a41d78ab615ac35a868d08da107c1538b59020210541af8a9f1a721dda0a2c0e90086156c090856b0d6a18d40a287730ebe15d43e2845f04d6298a074c0430242075c21584310ab603a441241d783ae04842158043083e11b42ad856b0d6a18d41708a3506be183420a41d7824210cc21880430ab604ec074882882770c8c09040e9854e0b8a021c12102760b1c2ad856b0d6618fc35a863502d60a9c6828a7f0e5600542ba87c7080613845314015808615ac35a8ca30aea127c4498a3503ae185c0748349002a0112163c55b0ad61ad431a841f028a154453f8101186e15144f541458ab615ac35a86350d1a15d420f8a7f020218bc314413b82420b1c18284310856156c2b586bf0bd21acc31f86b50c6a0a9c6828a7f027605141658335041a21e2182c121060a0c8e219842b0ab615ac35a86350d1a15d420f89ab14fe040431742c782420b1c3c782f1069a154416d89eb06460024599434d8f76109c3dc42c782421e3c090843308560c144b7428b854e0484215855b05160b1a182c55105b627ac191857d1a9e01c2163c121086610ac4b7428b92e2073e2b586b50aea127c51a861706be0fa2090c121058e2174475879f039e085c45541cf82420b1c3cf885d11d615bc35f85e90d7a17d435a8635039e0a2c40841cf82420b1c3cf81cf069a23d20e7c55102420b1c42e82f5122234a418281ce858f04843d882c70242156c2b486b50c6a191c53f42c7858e156c2b486b50c6a04844358d4111790cce0818890860b13bc17e89eb1afa130c1918b32858f156c2b486b50c6a0ccc664812105ea0b1c4cd81a910fd0b1e277855b0ad21ad431a82fd0d6618fc16d864908360b1c0d4830513a1106e45288970c06226a199c12112fe048443b855b0ad21ad431a81a983ba3412090c1a902421e52145c1a306660536082814d0571048609081a90835085e2b786bf0bd21aec30e828b1afe076410b81431961106e46f88530ade1afc2f486bb0c3a123c65888a70516106c6bf448f83b2229a20dc143042d04860d481210aea106c37d8808883715bc35a8d390bfd0536109814c824306a417a8121091e106c1a688f2891f0bd40d4812109de15bc35a82fd0aea19242708b850ec22422090c56f0d6a15d442d84df0b121174090885910aa10dc32c441b893e137c0ee8b62858f156c6828c73041a0b1a1f4c3e915150b26622871f0a3507de10886228353106c0d4855b0ad21ad431a881915021eb20d4c1a90836156c2ba84e10c1e16fa0d4c41b09f6156c2b486b30c7e1ad431a82a703520b246a58d5d059607dc46a42c98836219a0d4c55b0ad21ad431a8d0514fe010c1ff816b0d6618fc17a82db0cb615d467c89cb0592123c649810d03521f9220dc41b0ab615a435a868d163e137c2ba85bf03ba368232dc2fd09de192220dc65b08a2106a32dc4df0aea31ba32ccc69168a27aa324c2c5039513ee2ad85690d6618fc27d88750f7a0a9c4b8855b02460b2c0fb897c89f7156c2ba84df1ad2114420d863909f50c464f9879a85c320c454087d485b715e40f642758c923354644897884e70be46c241f581b20c420c9c42704e5031e06381f481831474060415587a60b820a9c0cf02a5047e16d827480b3016408f414783260552060c57f018101be2ad806e81ff051c07f435d81aa370a170c35d05c1175e22b85d68cab14ec3f8465399521d42325c4611a3d073e475879f1202242c0d581ce88173594205464990421ddc0d58838883715bc35a86350d1a15d424f841b153d18be26f8a9f0c5e0d7c22884148c8f041440d450d8a1a108c21887a68a1b1e94234c42b12510e7e234850d073d032e03980ca8c87252c22989408c83107c24c809486af0d5c4b3462f98de35a42ac855b11f610cc3cc462d8ae235a42fc851f0ab2156c25488fc8c5335dc6bc415f8156057a1fbcda71aca0fdc61b46278ab6215a2f2c4650bc9142623284610a11189647e842b0f39188e12f871486cb0d9402784148c43156c2ab890e8c373414471461589c2271a071c0ab0336038a309c46108ae2642307c461125d181e230860687f716941fd45eb8aae17aa303c465105517fe27088108a5f1f04297426d92aa24dc136894086770bcc19d45f388ca17ca2fec93508561eaa2f9c45d101d165623085948bd715642ad88fe84ab095412843f587ea13e22f2c4571069178e22e894a8ba3115c47845c98a4e101a092c467024917060ec8b0a8b7715d445e45b588c2115c46245ad8096367a18ec31d0a0e2ad22cac4650ff113ee43b88710b2a21ca193c32709f5168649484271259095633682548b2b15d448e4563926e10ac3d644c18982158c4c3453b8a76262421587c88a7710c421187d68a5f1f9421687c68a5b13943b0449b89ca117424d452b88ce165a292c31f09f9145e5298a4704a114361e9846882bf0bec235815f0a1914560e984b48a1b1b0c3b2446987e611a409280ef089d142622b88268a030c7c18e84fd87c20f9406144fb90f2109c43d44f58912) (ReplayFast.packedGroup 6 0xc5c2328457061a11d43fd431789ca2e1407e836310c203f41af82c1020206ec5c283170aee218a18bcd69158a156449c41f389ca2e1418b84e5170a322c07e82c106be040419c81bb158207ca19cc4e501fa0d8c6458882839b0c740e6431788ca1fda07ec0fd0a3e1474536430389d22342170c7ad15262062160cb2f0a3a14a45ac4265820e0ce20e9c579087d05562a48154839b13bc0e6418188de06020e5cce503a105fe233849882bf0bf4273415b830e03bc6c94021804205fc0ad8c49062e1444003415b804205fc0ad84ef053a29c4132863f06360b2a0adc15b004205fc0e584ff03a6057c18141d38042072c27f815b11ae122c170415f8e52141417d815f079d072e0ad81d30582072c181c8d707d213cc31641cb83a6056c16081ca85c3188432d42c1804205fc0ad81d305820c6c39082fb08fa0f3a160c72111ae18fc25e855305820a7c0e58b850a55072e46b864303950b060af85d083a700840bf86b1058213ac170831b0632168414c84eb01460f4c0e942e189d60b0431f84bd0a7a11a417080a282b700840bf8a7506060c5c263847b02b50c0e010817f060629d417d83fa860729d4181831b05f611e41e7c2f3079d05fe0bf80210852112618b86fc885330940bf43e991ae2e120bfc17f0677191c199c4ad10890c0e23c847b0532164c19d417f804205fc181811d11ae122c2a28d2d11ae122c6b485830a46155c2f08d4b11a90c0e0bf88670c42188c2f988b8839718846b58d6882ff05fc01081cb189211d4278895512a624dc4a084a105bb0fbc2eb41cb90ce22e447185630b8105fe01085790d6213fc275817f03960e7c2c94289883e10a20f9c88d1ad1008601081f309ca0a220f9c02112b106c62308bdc80430fa4224802103e613940d841f390321eb40f9894a8363322c5c2830c80430c0c1f4829d09de358435b86b505f213942ca855105ba072c00980211a3a0ccc0d88d39072a1fea2cac4e5170a1654645430387d205fc2a882dd0042219a0bfc6070f5a2064181892e80430be4277829d02fe072c643802103dd12a6254842708661f62306c7b1085624ea012c2f3004913665878d0b09b1112614e8449000d0b762bd84ed05b90fa630b860d07d212b45c288508c1b185c3068371160e196432488488cb319645838d610d6a1a340ee8b1f08e20bec2a880d3117919661b886470cb1183630b86470c19185e4ac85730aaa22e43118d690bc60dc430b465b8bc635a230bc4e90c1e322a306c60d0ae6358435a8617160e211c23085888c2f21f423086168cb30c3430b464988ba185a323c4e5170918fe17d833a8c5f13944a245c985f60dd2290c5c90d6a15a428e85208b9319a42e4454389c21de2244c359087902962a485430149027604e81ba8743122436583a08c5b0a7c295c52b1ad117ce2b586b50c6a35046a585f30a5235a21fccaed1a810e7e23d83f8813b02741cf46278336030a2e4c5c90b11189627488a88c4713a445c46178aaa15cc6b4860d89ca13a442545ff8ab22a5a2fec395128d164e2c983e30a35174623e82988b4313fc27e851a885f10bc58f459d93020e544bb4547929e24c4210893c8a8b22546d78886828b13bc0a2452b88ba223a1b0c4eb14ad04ee1b0813a899b13342fe44fb9192233421088d289e7156431344e399822672046c3630119133621984270f4d130e37e84ff06320c6c25bc4fd11c90c9e19388991116108444044b58aee22d2254c9ad08561f9a251c363132d0c962bb87a882a3054419282698d5a2282105c6ff15b50676105819d04d105460a88c9f0979123e25f84b509460e721f8c3f117962e4c09c8be888d3168c389843c88bf034425f43e989ca0fa2218c5590aae26ca20dc5a10807108c216893487ef1184496439389ca1eb21a4c349072606ac41d43e989d2236a1c9c7bf0692208a191c3230ef50dd62be8ad286db15cc2ce436b89ca13a4463435794c624521a6c4e90e490d260d281a312f50cd62a48d3f06e90c8e3f481a70f7d0c462be852a860b15dc4a342e38aee2502170c0311b39023e0c5818d011e325c1c9420d96ee08345bc42d985b20cfa010cd4300410b762368c5081eb12fc25a808101e90b2e18c821a858f0dac58f428b88ca2062140c5570ab225ca135c4610ba109a614084bc81fb15ac35a86b70d1a03f210ec4230439095e03f807b04ad075e25084f3096d073e2778a8c828b1aa41d78bc9018504ee4498cef099a09a4657412192da0d5a074c575093e12a46a38546812f34e441040438aea338200ac121002a010c3cf842b1201010e00a80430242230c2ad856b0d6a18d435b841f14fe04044ef87e3004e1fb2021c121086610c421580150ab6107c4d6898b07ee15ac35a8635083e0bc453f8101012d0056090801505ba0054074879d0242107c3cc855900861dbc26f8575146a35a41af84590621010e074801502421e642ac879d09be15d420f8a350086115c1af831081d303a409080150856202c232862509be15d42f58d6881d3048400a82dd024200542158575083e189426f804308ae23e44ef89f302020d7c64c40438c5a2cbc1af810106d900562ad856b0d6a18d400a80430aea048438284e314c603a42018a7e81d3005409080430e0a03a42ad856b0d6a18d46a0878081d30054090843108d1005607480430242)) (q (ReplayFast.packedGroup 6 0x172c2d38c03092207f45fd83ab0616307206ec5cb0b52021421a40c5882e36a45f840858922300a031c063081a306420f806b183e01cc00087db07660edc1da8bc100921aac69382db18f21f72031c06b183e103460c8381183600041d983b7074e0ed45e086ab180605ac0ba8bfb1736062c0398b5b0b8a020c6d48bf10832018c3b3406b870a01ac60e8c19010a0ec45e04085870a0e244f984810002012435582db0cbd01ae0358389184101ae1e48385083e27cc1ce8b99188600bc2078c1b00d6105c6d28bf080d71a3c5e08c1b183201cc2878b9b184608fc1e385c519861a8a020c4af047d003e2898c14801b08c411c81e71819002e08a811101e6103a000c0010082307c0628c0301ba003c60c8b9b001a104c01e85c50b96020c2d380f717f6002c1db81ad035e2f0424680db18a6305421d832f02ae305c0758084801701ac5e08c0301ee2fec0b68be100920004078800b022103de0078c190082002c0008c1f01f631741be406b801e30640208c03183e02ac035837c8017002c5fd816b001e30640008c0301ba010460f80c517360034209803d076e17142e581ad1782020c2d380db035e3054246832f18a6305c21d811f02ae03ac5f8400b801e30640008c0301ba15042a68041183e03140568af31736003402b8413076e348c5e080db0016022460a81cb155e304c60e83bd059d003e0078b9a81bb063c0c68c17010b047c5f8400f9806010460f800f17e20e1c610806180c20dec60d406b82e20372030c41702a5003e00080f71b490036000854b0a8202ac5798af500c206ca000c52b183201ac6108b9b010a2f0460181490082307c24880db182a015c06280ab014e2bcc57a853118360efc0bf8c2304c607d400686c70cca2fc4000803900760d742f88d0117c2303460b818b01da0b7c5fd835303fe112c007417f8082307c2988c1b077e02145e0806b18422e6c60180db182a02bc2a2821f0002147c60b85a5079605fc008451f80ae0d7428f45458082307c2988c1b077e01ac6108b9b1806173c2d888048a6314ac1bd8c188a5701ac6108b9b010a2f0460181490082307c005816f874e1ccc60e4085810a300a06ec0dd17c1037e1db8c1880d701ac6018bc1010b2e6c0208c1f010a01cc2fd860b076e306406f815983fa0eac5fd87631839037e0208c1f091a314c21d83ab183a11345fd816f03160562035c38100e6002c1c38c1880172e6c60d80c5007a01ac2e285cf1a4616c40208c1f1806036c60a83bf00ba03141d383df183a123404c8bfb00ea062c1ae800b059e305c61180df182501ce6018073173502160558d230109148e0b78bfa89a30eac5e0437d874e307206fc4d1157503760b5816f17f603bc5c540418082143c6114041973603745e0803718060314020806b00e706cc0a18da917c101060208c1b078e037c60a82631736015c06e8bc100e6300c06285c50a6217c40c58bfa808301041be8c20810b08fc0d981430a55010606280df01ba2f04601852318322e6c01b821f0082171c2e98c15015a14c45fd816f018e02146098231147514c62e285231832037c60a82631736015c06e8bc100e6300c06285310be206345f883b1183a14fe226822e8a630f1c1e28c1b155e3072020c5c70ba630546068b6f00822f841d8816b02de30745e68bfa8a47037c60a82631736015c06e8bc1006e01cc60180c506ee306c1e383831842087c2e285230be114ae3278be08a47062c0c68bfb157e2fc228fc66510090fde22e83f6872f1fe4082878086530ee400b8328811f023c1cb451185fa034a11dc23b0bbd1416067868689e700e436344cb879a132a03bc0770d5d04fe1cd807b027d139e69b889d03b22362231c583185a35a2186c463061912de2708d02851303f41448c6e8957009400a41a5834a234c4f188ce860713941814321815a02ac1904413807a01ac5ad80cf1809071e6a981c682732f3c5cb813917d910462098410894f1344285428f851a167c14744958942175a244c1df03ba1df2234cc7b108506964698793034a201a233c4c70905117e230808c887f15cc328442987d6158429843fb8ace05921f4c4eb08bd0f3e06884b6872729644ec8a51025a2952184c0bd017e142a127c07f049d054629f854902a10c1e0188cac804b0a2c14e802503e50b8625688b08517079c010415182a208f213ac1df0969024617980908347077440041378ab604dc037417383aa3182037c1f30042068c0378d2d123e05342ac856b0d7a17746b48577103205cc1e789be82e700840f981a31a5a01bc48f814d0ab215ac35e85dd103212ac0b982c10202277c20f849503e6252c0d1c1f3051607cc037881904ea15646b48577058204140d18c8b0fdd09d616081050fa9068e23a87e081971524244406f83e601bc0108581019505ce2978495132905360f98936819709d44a5809f126d01be0f984e100de032c4aa8623039a2562065c3e903e6206449b814d019628e20a6c1f30ac5032e18383090aaa15ac35e85f50d6619c435a86350bee1b640f987410b020e4c17081a3020a2c44662817305720f1c0a680ca87d307cc010891e879f109c24a406f83e60d5c47181f30ac601bc1c9435783e6206219ccc8b06ad0c5e2b98958843b156410e41cd88f613fc35881cc861b042415c84a713ad07ce2728b8503e6) (ReplayFast.packedGroup 6 0xb6c6758950818b277c49f84e50aee1c7414480c183aa01ba034c6b500d22c5a050c1891295021614681f31549020e21b894f00f2020c4a38085060a114c0d585890d8a19cc33c893d128e0b6c03c85511aaa30a4050859d07f623b2050c43703a6038c23388e6810b251c21b8305129e107c22982028107251c21b807901060284698841f010902861a48449184902162bb85890d06278c4a74083886e34c403c841f01060d2404283050405021669889c112f620ec4698577020a08ea041c4371a6201e420f83050b121b142b886730d0616dc31b81a512ba0214050811d018a020c060894e810b18dc1828079086e021425084f11892031404180c107de159448640838106240a062c8371502241a060cd5511cd028623489cc810b12842fe84c88107341c4da40798f6601ce3d68073083e15bc35a807900de0754060852c80f301e404182db0c5e122438e40838fe6082424e84e5057e1e2203cc073083e180a03bc57300eb14b435a4073886e1f942728b850f0501ae54782f280cf299c61a851a80c711ec18e83a280c3180444f81d911b50176421883f102618e4401405189ce2b52007c489001d01264ec89e905622842022c55d07d610842b982030cd610fc2cd836d0b86063c06b85db078209bc072841c808315bc15b86bc803f012407781750221003e3c881d90f090036237806e80070f6c2d284f88003300c00f8c1d001e0f0c1de8c1b183e00041bb8c188003003400f8c1d001e0ef460f83c5184630840018be1173600e410f85cb0b4e17142d980a1077600041d88391071e2f04093807b17f6066c00b80c300ce304c0428c1502d6285c3368c0c801f01746118041182e063c0068c21003e307403c800317c200045cd8039019e087c02285cb04c2099c2d38c15002e003c028819b178212445fd8243183e05b407f8d8f1831003e0c7800317c201cc0b8806300c2003a022c057008901760208c1704de063c0068c21003e307403c800317c22e6c02b8039019e0116648821e80830034610801f183a00040d08045079a0ee4609805d18320d1c5cd8057019e01042e28d230bde0ec45e0807b0736308c03b863d0316063421d8bfb045e2fc202ecb9b00062f8401c81a1000201141e683b918260034610821f0b8e174c02e8bc102e2031c06e405d8b8a16cc0d08001079a0ee4609801f00f6363c1cd84cb04621d2c12d8220808b0034610800317c201cc60f849109e62e6a01fc64506ba18aa006c3870712306400f800c805f13d4240401f87a6300c0018be1003e306c6218aaf08762fec0938b9a803f2e6c00f8c1f007e3064601800317c201cc5ad85c5010600bc246809906862fea017c073003e307c01f8c1916b6172c2d383bf00ba300c06b808100062f8400080510186096c022802f17f5011603a818b02da141201fc06b1782018c00fc38900062f841e9802f17f600fc00f839d173610ec0938c02807f032460c803f1782000465e816b1806000c5f08c21005e2fec0738073008a179c06240c9807e2f04035c00115e61b3c6d6872f0a221d1a017c44d03360c2c0178c7e807f30840018be1007e300c064817100c601ac5fd844d090a3064202853f17e20434246809880d7300c0018be102e2018c61080e7031603142f3812900d630643048485199a042a031cc1f01be03346108c1f180612440318b9a819b307c066800317c201cc5cd83b7183208fc2e285cf0756020c2d88c1d06f2306c1df83df091a02643ab8bfb087608ac601406b80062f840b68c2100d62e6a062c00317c217ec1a1408580e609dc1418c1500c2305a035c00317c2062c09a8c1f019e03fc60c84850876049a030c0d5073101460018be100e6067c0cd8bf118062fec0b6814e801b0df460f400380c2003460c805107c6000a028c0f3183d010601e821e801b01ac610806100e603dc60d8085183e088c5e0800d183a2e6c0628040801b01ac0428c1f173601841118bc101ee306c0288c2100e608fc2e285cb19be169c2d4800d07fe046407680ef17e22fec20b81f8801b01ac610806100061234039873b17e203b462e800d17f502160308001010a0d4460e874709a102165cd806b184202140788bc081ef03dc1bb8c1e81ef02145e0834f075630741e8816881bb146460a408580020184355406b8006018421b811480c32bd4579800300c22f0400080490549018603080c9180501860018da917e205ac24680731736300c0a7860b1a4608fa006c1fd1805000e035816b000601cc0308bc10a322e6c60a800d0c3d01860358003009228743478af315ea1a42001cc1f01ba30840428c0301f63064028800301ee047c5e040039736307c60180d701f6306406e8c2100e605ac0318bc102ea2fec0c586970b4e172c55c8c0d000601845f8406380e608fc2e585a702b1000e076816b173603746108c1f00c601cc0008af315ea05d40bc824d17f6062c34b860b0c12348c666821f0006055c21d86051b32079c0e386a5061d047e0318073190a148c3ba40fb86be037460f816f071503de00086aa81e700041db86ab17810376031843880d70454031c063184201ac60f80f3183227cc07b8c1b018a037207bc3a71886307206ec06301e63064610806b183e0ffc0398b9b01ba2d6a079c063184201ac60f807306f6306c6018491018a1f4a078c073047e)))) (q (q (ReplayFast.packedGroup 6 0x217a02ec0350af214cc4f58567027611d44ae80e7138a264c0068d0d0c661d7c02e415b8ace04ec4ae80e7006a11d44e2899309ce07940a2c567027600d423a8d7b001a240c13280e28277001c00a400d806a11d42b3800d12ba264c47b899d02c22202006c00d006a159c003801503e611bc299851106d611d42a98599025215ac35b8102801b159c0038015006a11d4299861311e626442bb8bc714c607541b5800d0a2201ba01ac0350276159c02a892e82770fdc0a280350ace01540ad85530ada1ad431a81230c3607540378567000e0054275853306ea0bf445c81d90275056e2b38007002a154c2b686b50cf613ac1f6853d09fe10f41c6844081cf127425089ce806b255c0ad80e71102222c0a2895d093a00d2073c95d09ca039a0b0c1e90afe039a0adc95d093a05142b388f7006a240a0a2c56701ef151c02a852e818312cc00040258eae27da003c00706361bf41454007800e0a2a009c1830cfe061a003c025000e004c1e68482815f0f6c25e4025804a03dc06080af07ce2392093cc410041044617d815b0ec903de17d807d0056006403d80f70305030614a81630049001e01282fb002629d4145800708f20a541ea833e800f29d418d839f000d00960a2806f004a29a4261402582220094060800b02d10446093806e802705840b780130222168c0df806e822305bc378811102e2107c00589f3070a0d820b8c47500d23124012816108ea34b462480250c4215a435e85dd02de1bc4088849307ba0d8428d848b09b905be23a83f70516112401286210a5e01a42b486bd0dfa17742d2870682d32c2c471416385f60d020b0c2fb06820bec54a811082b3150c15c4073956a01cc28d40ff84aa2b1c00e8cbd01fd055e13e8cab094d054e08380e28143233405088dc82730c74061821b098e366a062c983018a05242b740c5818a15ac2ab85590ade3584005811d137903160a9856b0aa615bc00588a106021ac42ab85590a022224218828106c2077409c80c482a715bc6b084d6829f0b844974149883e002c0e681e7001a35620a2c1e700dd04ee436833310cd04e631b86b71535016e231851d0a5234aa01fc05b007d011602d804480b3016c02c413580b60a42054c2fd09da0dd429a80a8825325240918946824f11240f34123928212b463088b503aa01bc4a182db19d20d8c495411f823e08dc11c8b08823f2b3411a8ad08233356c08a411188fa11fc14c4065879a189a02dc75300b631843a2405b8e8a0774386405580aa019402d8025043a2462032c05b00aa0094032842708561eea032c06501fb1174034406580d213940f9847100b6015401284ad1b5e31e449388df115e019417e82f5081635d202dc0251236015607e84ab0af607cc256805500b622ca02ac06908ba01543ca81ab013d0156034845d09ca07cc07e8025095a015445d806908e20bf417a80e30816048c5428c6680ab05843598671095615ec0f98ce906be038c0d58d5500aa04040dd805b116903f61fb84e501fa0d8c5c28860821b0c4c18a40fb81f607aa085c20b027103fe6d1825881f700c427684a5044e03ca07bc59103d6095a079c4bf056612ea078c349064503ae075886c81df160c2f084e7057103a605580ad014e0a84066c4fd06c102e652e8a5f0b2d026e6208a2680f3139430a400b8c1a15d400580b909c210c46b4400b8136033407b85770172002c2ac863a8017026c25480e9019a03dc2bb846d0172107c272807909ca1f64037883303aa0d94082800b05720d7c5a8407980f20a2204dc4cd09be03a405c841f16260d7c03c809a81d3033405c87c3118615dc26084df1ad2155c32a40cd819a025423a81b70c1a138405c8c8a819b158c20f89f306be183454f85b90d76133423a89828173033426080ef017211d40db8d610d6a328c2aa88c3146a0eb425b853a819b158c20f80b913e60d7c4ef81010b022a840668c991371033621580e28173115c07980b901e203dc51a856b0d6a1a3458f8047083e114435980cd194603a4215875d095a03ea074c68d163e011c65180e90dea03ee15583ad027503de4d3842b0fc503ce4d1842b0fc103c622b87c281df0fdc20f80ef13be27cc080835f0952326431440ef88ba03bc2158457134103be22b87de81d70ad4106821304222f42072c10706dd038e3d680e301ca1ec2074c1db0efd03963d984df01c9038e275857b0f5a038c35a868d0f5e03a43c587a70f6607cc10e835b0f4903a6623877e81c701943da8d610f6501e608082c080cb1eb43d987a70ab201940748069099a01e4071802505e2126a071c7a702c21ad403286ed0dd203ac3d489df0202038c58b40eb8576058435a867b0c6a30a422184c507de064c2ff834b09aa03ac2f68ccd06860ae415481e109ed03a62ac8475064a1ea42b584ad0d6a1e2c16d877108b22f72032c7a70ab21e94286856d0d6a19a403240e7893a06a40ee8a888017002c20a40e5970a1dfa071c1dd0efd037e272845d02c503760838396814b14f405240d79a7e0fa206ac2fd1b09033e22a86c8819b137c07440c985f60b62052c5350149031e17e8144818b193463840a1894210a2039c31f075d01a64a7894d0aae15ac35a868d00d202844964069929e01cc4a5806919e62532039c94b129e01cc694886480e7253c25688b7020203140398105102e) (q (ReplayFast.packedGroup 6 0x1429a85330b1e162c04a8a53097e00d412880b5013602f40d084bd005d026e09c86ca805f01641f183cd0b1a14dc0e080310bb200ba04ac50f00b301fc002858f0aa2162c28d822d09e208141648a5304a2007401881b500c227a45728ad115be28fc5668ad500ae0efc12e82d705a229dc56c8195059e343c691836700322b74308824b068a0162030c55109ce004c030407f86fe01fa030c6d900c101ee002807b164207dc57d407b80f607dc046caff074e2c0a03fc00506f60e042c5851b0aa21a840f18733060e008c03f83270b1a356203fcb5d16e20e9c5b5407b800a2ca402fc3a71649014e0098bc703f6260c63b81bc8047014c01189e904222b22011c2130045014e00289f515a2083c5774035800a163c2c581c30069011e002811f145a288c1198a288087280c50289e900be27b200cc0191406011c4f44035861e079a015c0530aa21002014c3631101006601e803b15b9003e1d38a02800b003c05980b1014e01ec014801900fe00ac03e855114e60a8c39082bb006a0cdc0c2812f022e298452489d9148200140a38a44806b006403f802b00f629cc1518a690042014200dc52f09c5003e00d8043001e00d44f4806b81c6018e556809b018d00d600d80cd0086003c01082f6801f00d456a815d001d010e2c6858f0aa21a945be4035811a033a00dc01b006a154408a85330a7200b44fc82bb05ee0cb419b82ed157e27644f289ff13c205b42af89f1147a27a40ae87f4806b154408a8035051a276201ac02d03e2154408a8287018a1aec30e82150efe03744ec402d85e600d200dc01b01c6154408a858d0b1e162c0168a49017204f417982d7148100b62a880848037038c2a88115005a006c21c80951586050c537402d8a6614e4573806b05ed006e2c68551022a146424c8381033e3694067802d003607ac17b806307b60a54010828d0085018e2a8811502ba0084031408d93f22adc2c6858f0aa2162c0468143032e02e40768118819f2adc2c6858f0b1627e404681430c9e02e204dcaad05e616342c785510286026c526819702560462066c15d09cd031e04d81430c9e2932057c2f7156e36c40a1808d0c9e2722054c0a31661026e2a88143027a290404d8a76811b0234541405183ce014201ac58d0b1e15442c581150069028e388805504fd023636989f880c72574273828d17b1010e2738a4c806b021405c400980122cc2009c01307ee028c09d80c50d6a18d4334808d008600d4084830d058100d60098035011a028c1fb80a90aea068c03140a980260234051813b018a1ad41fb8bdc80870234051813b018a1ad401a801307ee02a4021882c811b028c09d80c50d6a00d400983f7011a02a4051800b0e2d02a600380a3002624b448c800b0081028e01a8013000e003405180a9125a24644158999034e155c47089208153028c01a801300d2080440c40a3806a07ca046cce31079018e2bf805a806b001c009803500aa04ec00688a10c4215ac35e85dd034228941b083dd07ee14bc0514035801a004c03180350152228418f83010d620c7406286bf0bd2001c046891906620a1c06640a991420c7c35884ff063a11ac23e80a901aa030a046c0130806018c01a80c50d7a177400983f7011a0f74051c49300d1023600380a3011a003427f88a106021ac427580c50d6a19a400983f706c201cc143824307a62e7c0908279080d023627f86b109d6031435e85dd0d6a004c1fb85890aee01a4216849307ba01cc23e8122806b003403184ff11420c7c27586b1063a031435e85dd0d6a19a400983f70a2a0f4c061808d006a1624226852700d2053c20d8409092604041ee817d01b60d82046c01300c600344508301018a1af42ee83f706d6001c181842d09260f741b08287173e139448f407589161622031c0c50d7a177435a867b00260fdc005806308fe0a7c034849300ea16241d484e11336033c4e1406380c6004c18e808d018e11f4034829f018a1ad433d826d00eb01d4062408d80c60bf40e784ef063a00342bc8c8f011a05741d78c41060e0dd40e380af07fa07ac0ff815e811b13bc17e896b0435018e00983f7018a1ad426d85bb095a122a01ac0c5011a1ad2009c035001a018c06286b500260c7423d847908de15e417e80c713d6073c0ae80c30b5a02240a5406388f211d4003813b09fe2284275848f08f60c84194401388ea041c00987590e7e0d342c44013863a11ec23c803508de11d4061814900c6004c46b84610b1214841b18d6a80270d841fd80db0b1e004a083c4750b320dac08385890aee04a2083c61302ce16d2046c58900b609d4171403580de079c01a81cd018a1ad423a8509053e162402ec06f03aa031435a863502b100d623a800d04f604ea006c107001a00d423a85670b3205142118129127215dc22a805d011a108c46588fd09d2298a02ec107001a0514211805d006a14cc4ba814c828b041c02e80350ace14cc0a2897503e601bc0ea8168828b041c01a84750ace056c0b08145161618920b0c567006a11d4083815b09ca05120adc107001a00d42a98461184e11d40ad82e30c5e16fa0adc1df096a339a0a2c917161609aa083c05d006a11d42cc812909d613fc29e843d071a051400680e3020e10941384145806a11d44c9895d0ace240c4da8161111501760ad856702760174489814503ba) (ReplayFast.packedGroup 6 0x1400e810f09d613fc18e84110452055428a400b8026001c007800908e200140008151082204040058cd70d69003e00482db0025002e06285eb0ad5002600480c50d6a18d4000835700de075415c81050f590026000800e800b015402080050012002c00089b70ab215a435a88411a722742004c00900022552004cd610d7616f402080530002015c00484ef000a01040008497006e01bc00a81d504923104183801b19e20fcc09240159ac21ad400080150c0e0174173403789de002401b800500de0754002801b8002179400d805a802b000469c88308013138400280011a5a322a002c001002a031435b8005000600240814005800a15f4019805580a6002c14580e3006b000445c8217123d0056020833d00290016034804100aa0014277805900060bf401a4059818a1ad4229800100ea006e000800989c22552002c001002a004400d801500220fdc000849700121acc619833901f2001403c405791c625640eb895280ab0154145801480ab031435a805500d10106009837100d2004c02b800b0276031435a800700020b6c02c80970002010440c40598002001c41e804112fd015e09d80c50d6a015600088d708ba01d2029c00110cd004602881ec80030cec00884ab00aa00040f9401182e6014c06286b70021014e19d806f00870bf40214051858a0144571807080a3161c2be8111066e023c04481ef027e16aa014c1d50042255c0ee8028809b0bec0164049897a25742788494808f0af4021c4ef006900661228241003100060008974807f0004288403d8002172201dc0010fa100e60008164806f0004188403580020dd2019c00113d500c60008032805f0004156402d8002034a015c0010ca5009e00081d0804700042cb401f8002153a00cc00119fd005e07a84bf01da0bdc0524011804e000a007c13711c500264af85d4800b000417d829d09de13641ba8003825225040008947000a002400a857b000601544f588b5095a251a004c94100120dc44a3806900ee0312004c947018a1ad42b98941036224aa001c0e3128e002403781d5000620d468a80c4801307cc4a34005800a251c0038949090e28e2002c8b5128e001c4a48b071281000e0f981371209000629980010006001428784bc800b14e4001800107c600bc29986cb033e0bb401a400380020f8c05a83e5079a000c002858d0a6a163c2a8858b0a6e0684008850105960ee424180d70026113c2ec803105de0c3c0284001800600142c6858b0a6e146c004844f000216940d08a6680030024002858f067e00bc54e8db105ee015c59e8b1d1662000455b83bd042200fa004c0050012162c28d808107b6003c23f8507018611d403f855101c20a5c21c838a80130204002858b0a3613c4001802f0b1a163c2a8815700120c0414181a107360cac15782bb065a190400b825104e618641c98551051d005e00283690b16146c27881e700c201ac01b4009801200142c5802f0a6614e42c783a1067e067c17682ef015100260078477005e001429985390b1e0cfc17b80af05ca0022007c081000a162c28d80030a6a14cc01785390b1e154400780930902299c0ab819f06120e6c17680f3005a334c0c0400f871a00142c5851b07b613c4017858f0aa2004c1b085af060e32340118251113a228c27382c68007000c22683d3033600142c5809900ce0f8c1b08d2e8007066c002858b000600ec28d801701c2003c01c802b003200ec2c580050a3613c4017802300f608c455f801f0efe01840318ae68077000c0cd8533007500e6001819b0a6600e401dc3cd07ca0f8c2878199097a1b2a01ccd99000a162c28d80e1002d00ae2a884b1005e008c1af8003043200142a8858b070a146c27883db007200ac0098132807300141c283610336000c2c5851b002e0e1c2c684991aa1003e001819b00fa163429a85510b162824007843d01a20f9450683ab074e2754501804d1b320e1c1b38499009205d414d400f805e086400285510b16003c1af83850a3613c41ed8133002600ac25880228057228c103889c801f01fc0178a091406003c0118043142a143c1d38a0c801f36641d889d4800701642788003141200dc287802b001e283201bc0050b1e162c4f4825100c1000e01e800300fa0f94032825b02620e0c1f1819b005e00142c785510b1600ac1878023006e363c02387151092211c427842d1659000e01e858f0a6a162c25d8059000613c4002802b04a200e40308ad08073066c01b805300bd00de01c80370076288c08d8a4c80a7097c002858f0b160944017802318ae154403685c519a20184029886c80bf00bc0118af715d60984564803b04661c5201ec02f00b213c40cd8005007a025462b805f0136023457d409b8422097c0fb80bb046217340f3863105260cb40308cba80bf0014594805f164102560cd805900fa0f941f183e70d9500f601c803d006e299408d8a3680b3066c03e807f005e00142a8858b0a360e141f28065050a016400981c50632274c6de82ef007a014458e8001046207da02cc0050b16146c1f186ca805f154402c83e307ee001429a85330b1e162c0178095002606741d2895d003a070c11e82510cbe011c45688c911b2237427d82a706c615d40504095805e016401ac3e3079a00142c7855100220cfc051803503722d4a01ac55101ed00be02c83e307ca))) (q (q (ReplayFast.packedGroup 5 0x2745f7804f06c6002e06f800a802b0d7c5f74009800a0004003881519ba075402a831d002a0d7c004850f0a3212f41278524802b205426f857517dd00260028003000e000426f8575089200541c5841f00b20134024864b0602002200ac055000e13bc00a800300c21a841b9807309e20b7401a400d8002003400cc1dd001d003600084e500aa2a1c000800f0352006a002c47506e2003423c801909d613fc00280cb1142123c008802a803311d40018007072a0dc40268457088219f42fc80010cc22c7c0ee800a800b008c0028019086e0032011c4750046003401c402388ea00e4275847509fe032c29e843d086e009200cc47509d613fc06580050a7a003411e843d08da27dc00c8d72800b11d40e6826908f2001200fc4e500010026496891906aa0022008c6fd0022001c011801f044a00a405f8a71160a0434179402994e20f3a011c01f0022001c17c829d09de195c129804b04aa010c07d401f8022001c074801f053a0be432b808709de2c1437e8253005a15ec538830f060e03ec6208c83094a00bc2238140803f02b40558011000e03a400f832b0121007e277829d05f20044003802d14e2294c1f2851b099e089c01180e10af60be4044808702260cfc16a82cd003e00c419a847280470a7417c802d007611b4042811501c2091c02e4011960a004447283e107ca0bcc538810d0df9004625c82f9053a0cb4277823109e2019437e82830226145c07180b7173a142c1dd83d905e60aec1698cc7170603fc0088051004605ec0bb810b07e20364014825d026a0ba40968190805300042178029040d019653883e107ca0fd437e406381be003a000c00112ad01260008048808f000402340618002039a02fc0011b19017600080ea80b7000407740598002020a02bc00101e10156000895c80a70004273404f8002128a026c001132501060008304807b0004175403780020b0a01ac0011279009e0008924804300044b2401d800222fa00dc00111cd005e0008930802b00043aa401380022072007c00110d9002e000888080130004417400780022582002c4ed044a140c24740018012001c00284ed00020a7401e8021024e03ec045804f019100060048007000a15ec01980010bc6000448f8007000a15ec004803300d2000449b809f03561eb2003c00112a6001c00583f900a5001e003800111c5002e00088b8800f001c00083170016031435b88b90c1e36aa005c00908e20014026800700020c5c06286b500a60dc4034845d0b1218bc2198034800f002400280070026003c00580150ace11c42bd84eb09fe0c7428a83590822009c00b40158016003c004801308e2) (ReplayFast.packedGroup 3 0x154676800e800715f4001400b88b60112004c465002500160048055006e00140008529003a017c68c4005801201540028001093a014c07e81c8801300240b5800505b6011c0008041001a002c496400d801205ac02380410002117c02a4009801a0054004800100a6015446b8a070d2a178415c80e3020a004a00ac009063a159c27584ff023a145417f802d088a00e2004c009001a005445086b109fe13bc00d847d0a0201ca00dc009001a047418e80151142068427f86b109de0014629848304360f5c667805500ae0bdc60580c1180d002600480158ace0032004c00d000a001c2ba80550002137c0048cdb002a)) (q (ReplayFast.packedGroup 2 0x5c03480210b12039436b800a8007005c0078005003e0084004800d0006004c00e40038ae6000401f8033000e000c24f845514d9004e2b9800103be1184625400f801e005a005c03509a6002a007c36300010026002803d0012007c04285710c6e000400c82b8801b00042728451000a00f400085850b72) (ReplayFast.packedGroup 1 0x1400083710005000601e800100c601a2001c01702a60014001803d07ee001c008801f00b5001e013800307ee003c002801f007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24982 : (runProg 6 (evenMask 217) (s24982,get4 s24982 0) p24982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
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
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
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
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h38 h64 h68 h76 h80 h84 h90 h93 h100 h102 h107 h111 h116 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s24982 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4917 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,(R Z5996 u68 68),Z943,Z943⟩,⟨Z2140,(R Z7412 u80 80),Z2140,Z2140⟩,Z3452⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5155 u84 84) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),Z6192,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u111 (R Z2448 u107 107) 111),Z3756⟩,⟨⟨Z440,(R Z5477 u107 107),Z440,Z440⟩,⟨Z1553,Z6428,Z1553,Z1553⟩,(R u120 Z2854 120),Z4084⟩,⟨⟨(R Z701 u80 80),(R Z5648 u124 124),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z6748 u68 68),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R u62 Z3191 62),(R (R Z4758 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4985 u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1047 u29 29),(R Z6044 u80 80),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2243,(R Z7593 u28 28),Z2243,Z2243⟩,Z3519⟩,⟨⟨(R u7 Z315 7),(R (R Z5183 u84 84) u115 115),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1228 120),Z6260,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u57 Z2518 57),Z3823⟩,⟨⟨Z500,(R (R (R Z5516 u29 29) u93 93) u115 115),Z500,Z500⟩,⟨(R Z1600 u93 93),Z6502,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u57 Z2940 57),(R (R Z4200 u29 29) u93 93)⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z5789 u107 107),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R Z1921 u102 102),(R (R Z6844 u28 28) u68 68),(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R (R Z3234 u47 47) u64 64),(R (R Z4811 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5046 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1104,Z6102,Z1104,Z1104⟩,(R Z2316 u47 47),Z3606⟩,⟨⟨(R u71 Z332 71),(R (R Z5234 u29 29) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,(R Z6332 u80 80),Z1358,Z1358⟩,Z2731,Z3866⟩,⟨⟨Z555,(R (R (R Z5560 u29 29) u93 93) u114 114),Z555,Z555⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6554 u28 28),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u121 Z2957 121),(R (R (R Z4397 u29 29) u93 93) u114 114)⟩,⟨⟨(R u1 Z830 1),(R Z5821 u124 124),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u7 Z1987 7),(R Z6961 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3337,(R (R Z4859 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5105 u29 29) u84 84) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),Z6134,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u62 (R u38 Z2365 38) 62),Z3663⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R Z5423 u29 29) u93 93),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1387,Z6376,Z1387,Z1387⟩,(R u62 (R u38 Z2780 38) 62),(R Z3974 u76 76)⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5582 u29 29) u93 93) u124 124),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u38 Z1718 38),Z6628,(R u38 Z1718 38),(R u38 Z1718 38)⟩,(R u57 Z3032 57),(R (R Z4602 u107 107) u115 115)⟩,⟨⟨(R u26 Z884 26),(R Z5966 u68 68),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u120 (R u100 Z2062 100) 120),(R Z7097 u28 28),(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,Z3388,(R (R Z4877 u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4952 u29 29) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z968 u84 84) u115 115),(R Z6006 u68 68),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R Z2159 u58 58),(R (R Z7449 u28 28) u80 80),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3470⟩,⟨⟨Z287,(R (R (R Z5160 u84 84) u107 107) u115 115),Z287,Z287⟩,⟨Z1187,Z6200,Z1187,Z1187⟩,(R u111 (R Z2452 u107 107) 111),Z3763⟩,⟨⟨(R u26 Z459 26),(R Z5488 u114 114),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1563,Z6450,Z1563,Z1563⟩,Z2866,(R Z4131 u84 84)⟩,⟨⟨Z705,(R (R Z5756 u107 107) u115 115),Z705,Z705⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z6757 u68 68),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u126 Z3199 126),(R (R Z4767 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5014,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1070 u93 93),Z6054,(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2249,Z3525⟩,⟨⟨(R u71 Z319 71),(R Z5216 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z6276,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,(R (R Z2581 u52 52) u58 58),Z3833⟩,⟨⟨Z519,(R (R (R Z5542 u29 29) u93 93) u107 107),Z519,Z519⟩,⟨Z1604,Z6514,Z1604,Z1604⟩,(R u57 Z2944 57),(R (R Z4316 u29 29) u93 93)⟩,⟨⟨Z775,(R (R Z5794 u107 107) u124 124),Z775,Z775⟩,⟨(R u38 Z1927 38),Z6887,(R u38 Z1927 38),(R u38 Z1927 38)⟩,Z3317,(R (R (R Z4818 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5066 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1113,(R Z6110 u80 80),Z1113,Z1113⟩,(R u111 Z2332 111),Z3613⟩,⟨⟨(R u7 Z336 7),(R Z5275 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1364 u28 28),Z6350,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2740,Z3875⟩,⟨⟨Z564,(R (R Z5565 u29 29) u93 93),Z564,Z564⟩,⟨(R u1 Z1668 1),(R Z6568 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u121 Z2961 121),(R (R (R Z4403 u29 29) u93 93) u115 115)⟩,⟨⟨(R u65 Z847 65),(R (R Z5841 u114 114) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2007 71),Z7048,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3353,(R (R Z4863 u76 76) u115 115)⟩⟩,⟨⟨⟨Z162,(R (R (R (R Z5110 u29 29) u84 84) u93 93) u115 115),Z162,Z162⟩,⟨(R u7 Z1145 7),Z6148,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 Z2380 126),Z3708⟩,⟨⟨(R u1 Z396 1),(R (R Z5430 u29 29) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1391,Z6400,Z1391,Z1391⟩,(R u62 (R u38 Z2792 38) 62),(R (R (R Z3993 u29 29) u76 76) u93 93)⟩,⟨⟨(R Z651 u93 93),Z5609,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1765,Z6656,Z1765,Z1765⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4654 u115 115)⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5974 u68 68),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z2083,(R Z7191 u80 80),Z2083,Z2083⟩,Z3417,(R (R Z4887 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4962,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z976,(R Z6014 u68 68),Z976,Z976⟩,⟨Z2185,Z7517,Z2185,Z2185⟩,Z3498⟩,⟨⟨(R Z296 u102 102),(R Z5168 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1206 u56 56),Z6232,(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2472,Z3780⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5495 u114 114),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1579 u29 29),Z6460,(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R u120 (R u116 Z2911 116) 120),(R Z4151 u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z5762 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u38 Z1874 38),(R (R Z6780 u68 68) u80 80),(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u126 Z3207 126),(R (R Z4778 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5023 u107 107) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R Z6062 u28 28),Z1076,Z1076⟩,Z2258,Z3550⟩,⟨⟨(R u71 Z324 71),(R (R Z5225 u29 29) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u26 Z1296 26),(R Z6300 u80 80),(R u26 Z1296 26),(R u26 Z1296 26)⟩,Z2630,Z3854⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z5549 u29 29) u93 93) u124 124),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6534 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R u57 Z2948 57) u58 58),(R Z4350 u115 115)⟩,⟨⟨Z782,(R Z5801 u107 107),Z782,Z782⟩,⟨(R u38 Z1931 38),(R Z6891 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3321,(R (R (R Z4822 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5072 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,Z6118,Z1124,Z1124⟩,Z2348,Z3620⟩,⟨⟨(R u7 Z340 7),(R Z5292 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1372,Z6358,Z1372,Z1372⟩,Z2761,Z3879⟩,⟨⟨Z606,(R (R Z5571 u29 29) u93 93),Z606,Z606⟩,⟨(R u65 Z1692 65),Z6584,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 (R u121 Z2997 121) 126),(R (R (R Z4414 u29 29) u93 93) u124 124)⟩,⟨⟨(R u65 Z854 65),(R Z5859 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2016 71),Z7082,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3372,(R (R Z4868 u76 76) u107 107)⟩⟩,⟨⟨⟨Z194,(R Z5117 u84 84),Z194,Z194⟩,⟨(R u71 Z1158 71),Z6168,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u126 Z2393 126),Z3716⟩,⟨⟨(R u65 Z421 65),Z5465,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z6408,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,Z2825,(R Z4012 u76 76)⟩,⟨⟨Z663,(R (R Z5619 u107 107) u114 114),Z663,Z663⟩,⟨Z1791,Z6674,Z1791,Z1791⟩,Z3124,(R (R (R Z4737 u29 29) u76 76) u93 93)⟩,⟨⟨Z917,(R Z5982 u68 68),Z917,Z917⟩,⟨(R u57 Z2097 57),(R Z7217 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3427,(R (R (R Z4896 u76 76) u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4973 u29 29) u93 93) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z6030,Z1023,Z1023⟩,⟨Z2204,(R Z7589 u28 28),Z2204,Z2204⟩,Z3505⟩,⟨⟨(R u7 Z305 7),(R (R Z5176 u84 84) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 Z1217 120),Z6248,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R (R Z2506 u80 80) u128 128),Z3801⟩,⟨⟨(R Z491 u90 90),(R (R Z5511 u29 29) u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1588,Z6476,Z1588,Z1588⟩,(R u120 (R u116 Z2923 116) 120),(R (R Z4171 u84 84) u115 115)⟩,⟨⟨(R u71 Z745 71),(R (R Z5774 u114 114) u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1888,(R (R Z6796 u28 28) u68 68),Z1888,Z1888⟩,Z3211,(R (R Z4804 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5036 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,Z6076,Z1088,Z1088⟩,(R (R (R Z2291 u76 76) u107 107) u124 124),Z3568⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5229 u29 29) u93 93) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z6312 u28 28) u80 80),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2719,Z3861⟩,⟨⟨Z548,(R (R (R (R Z5554 u29 29) u93 93) u107 107) u115 115),Z548,Z548⟩,⟨Z1643,(R Z6546 u28 28),Z1643,Z1643⟩,(R u121 Z2953 121),(R (R Z4382 u29 29) u93 93)⟩,⟨⟨(R u1 Z817 1),(R (R Z5807 u107 107) u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u38 Z1943 38),Z6895,(R u38 Z1943 38),(R u38 Z1943 38)⟩,Z3325,(R (R Z4829 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5095 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1128,Z6126,Z1128,Z1128⟩,(R u62 Z2358 62),Z3647⟩,⟨⟨(R u7 Z344 7),(R (R Z5301 u114 114) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1376,Z6366,Z1376,Z1376⟩,Z2770,Z3883⟩,⟨⟨(R Z623 u29 29),(R (R (R Z5576 u29 29) u93 93) u114 114),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u65 Z1700 65),Z6604,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z3021 57),Z4560⟩,⟨⟨(R u26 Z875 26),(R Z5958 u68 68),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u71 Z2022 71),Z7088,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3382,(R (R Z4872 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5148 u84 84) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),Z6180,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u111 Z2435 111),Z3733⟩,⟨⟨(R u65 Z428 65),(R Z5473 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1541 126),Z6416,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2842,(R Z4046 u76 76)⟩,⟨⟨Z695,(R Z5632 u114 114),Z695,Z695⟩,⟨(R u100 Z1846 100),(R Z6735 u68 68),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u126 (R u121 Z3151 121) 126),(R Z4747 u76 76)⟩,⟨⟨Z935,(R (R Z5990 u28 28) u68 68),Z935,Z935⟩,⟨(R u121 Z2126 121),(R Z7294 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3443,(R Z4911 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4919 u84 84) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R Z5998 u68 68),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2149,(R (R Z7413 u28 28) u80 80),Z2149,Z2149⟩,Z3454⟩,⟨⟨(R u38 Z267 38),(R Z5156 u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u71 Z1175 71),(R Z6194 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u111 (R Z2449 u107 107) 111),Z3759⟩,⟨⟨(R u26 Z450 26),(R (R Z5479 u107 107) u124 124),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1558,Z6430,Z1558,Z1558⟩,(R u120 Z2855 120),Z4105⟩,⟨⟨(R Z702 u80 80),(R Z5753 u107 107),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u100 Z1855 100),(R (R Z6749 u68 68) u80 80),(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z4761 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4989 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1049 u29 29),Z6046,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2245,(R Z7596 u28 28),Z2245,Z2245⟩,Z3521⟩,⟨⟨(R u7 Z316 7),(R (R Z5188 u84 84) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1229 u84 84),Z6264,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u121 Z2550 121),Z3824⟩,⟨⟨Z503,(R (R Z5517 u29 29) u93 93),Z503,Z503⟩,⟨(R Z1601 u93 93),Z6508,(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R u57 Z2941 57),(R Z4230 u114 114)⟩,⟨⟨Z770,(R (R Z5790 u107 107) u114 114),Z770,Z770⟩,⟨(R Z1922 u102 102),Z6884,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u111 Z3254 111),(R (R (R Z4813 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5052 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1105,Z6104,Z1105,Z1105⟩,(R Z2318 u47 47),Z3609⟩,⟨⟨(R u71 Z333 71),(R Z5268 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1359,(R Z6334 u80 80),Z1359,Z1359⟩,Z2732,Z3868⟩,⟨⟨Z557,(R (R (R Z5561 u29 29) u93 93) u115 115),Z557,Z557⟩,⟨Z1659,(R Z6555 u28 28),Z1659,Z1659⟩,(R u121 Z2958 121),(R (R (R Z4398 u29 29) u93 93) u114 114)⟩,⟨⟨(R u65 Z840 65),(R Z5824 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1990 7),Z7022,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3341,(R Z4860 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5107 u29 29) u84 84) u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),Z6136,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u62 Z2367 62),Z3670⟩,⟨⟨Z387,(R (R (R Z5425 u29 29) u93 93) u114 114),Z387,Z387⟩,⟨Z1388,Z6380,Z1388,Z1388⟩,(R u62 Z2781 62),(R Z3976 u76 76)⟩,⟨⟨Z647,(R (R Z5583 u29 29) u93 93),Z647,Z647⟩,⟨(R u38 Z1729 38),Z6632,(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u57 Z3033 57),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨Z887,(R Z5968 u68 68),Z887,Z887⟩,⟨(R u120 (R u100 Z2073 100) 120),(R Z7133 u28 28),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,Z3390,(R Z4879 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4957 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z969 u115 115),(R Z6008 u68 68),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R Z2161 u58 58),(R (R Z7452 u28 28) u80 80),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3471⟩,⟨⟨Z290,(R (R (R Z5163 u84 84) u107 107) u124 124),Z290,Z290⟩,⟨Z1193,Z6208,Z1193,Z1193⟩,(R u111 (R Z2453 u107 107) 111),Z3775⟩,⟨⟨(R u26 Z460 26),Z5490,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1574 u29 29),Z6452,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R Z2877 u115 115),(R (R (R Z4134 u29 29) u84 84) u93 93)⟩,⟨⟨(R u7 Z707 7),(R Z5757 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 (R Z1866 u68 68) 100),(R Z6759 u68 68),(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,(R u126 Z3204 126),(R (R (R Z4770 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5015 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1073 u93 93),Z6056,(R Z1073 u93 93),(R Z1073 u93 93)⟩,Z2252,Z3545⟩,⟨⟨(R u71 Z320 71),Z5218,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6292,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,(R (R Z2582 u52 52) u58 58),Z3835⟩,⟨⟨Z531,(R (R Z5543 u29 29) u93 93),Z531,Z531⟩,⟨(R Z1605 u93 93),Z6516,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u57 Z2945 57),Z4330⟩,⟨⟨Z777,(R (R Z5796 u107 107) u114 114),Z777,Z777⟩,⟨(R u38 Z1928 38),Z6888,(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z3318,(R (R (R Z4819 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5067 u84 84) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R Z6112 u80 80),Z1114,Z1114⟩,(R u111 Z2334 111),Z3615⟩,⟨⟨(R u7 Z337 7),(R (R Z5279 u107 107) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1365 u28 28),Z6352,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2741,Z3876⟩,⟨⟨(R Z569 u28 28),(R (R (R Z5566 u29 29) u93 93) u114 114),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u1 Z1672 1),Z6572,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2962 121),(R (R (R Z4404 u29 29) u93 93) u115 115)⟩,⟨⟨(R u65 Z849 65),(R Z5842 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2010 71),(R Z7071 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3355,(R Z4864 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z5111 u29 29) u84 84) u93 93),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1146 7),Z6150,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z2384 126),Z3710⟩,⟨⟨(R u1 Z398 1),Z5439,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1392,Z6402,Z1392,Z1392⟩,(R u126 (R u120 Z2800 120) 126),(R (R (R Z3994 u29 29) u76 76) u93 93)⟩,⟨⟨Z652,(R Z5615 u124 124),Z652,Z652⟩,⟨Z1779,Z6658,Z1779,Z1779⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4666 u124 124)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5976 u68 68),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u57 Z2086 57),(R (R Z7192 u28 28) u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3422,(R Z4888 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4964 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,(R Z6016 u68 68),Z982,Z982⟩,⟨Z2187,(R Z7568 u28 28),Z2187,Z2187⟩,Z3500⟩,⟨⟨(R Z297 u102 102),(R Z5171 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1207 u56 56),(R Z6236 u80 80),(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R (R Z2475 u47 47) u64 64),Z3782⟩,⟨⟨(R Z488 u76 76),(R (R Z5497 u114 114) u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1584,Z6462,Z1584,Z1584⟩,(R u120 Z2914 120),(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u7 Z719 7),(R Z5766 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u38 Z1876 38),(R (R Z6782 u68 68) u80 80),(R u38 Z1876 38),(R u38 Z1876 38)⟩,(R u126 Z3208 126),(R (R Z4782 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5025 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R Z6064 u28 28),Z1077,Z1077⟩,Z2261,Z3563⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5226 u29 29) u93 93) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6304 u80 80),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,Z2632,Z3858⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5550 u29 29) u93 93),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6536 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2949 121),Z4354⟩,⟨⟨Z783,(R (R (R Z5802 u107 107) u114 114) u115 115),Z783,Z783⟩,⟨(R u38 Z1935 38),Z6892,(R u38 Z1935 38),(R u38 Z1935 38)⟩,Z3322,(R (R (R (R Z4824 u29 29) u76 76) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5088 u29 29) u84 84) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,Z6120,Z1125,Z1125⟩,(R u62 Z2351 62),Z3642⟩,⟨⟨(R u7 Z341 7),(R Z5296 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1373,Z6360,Z1373,Z1373⟩,Z2766,Z3880⟩,⟨⟨Z612,(R (R (R (R Z5572 u29 29) u93 93) u114 114) u115 115),Z612,Z612⟩,⟨(R u65 Z1694 65),Z6586,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3018,(R (R (R Z4415 u29 29) u93 93) u124 124)⟩,⟨⟨(R u65 Z856 65),(R (R Z5864 u115 115) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z7084,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,Z3373,(R (R Z4869 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5118 u84 84) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),Z6172,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2396 u102 102),Z3718⟩,⟨⟨(R u65 Z422 65),(R Z5467 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z6410 u28 28),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,Z2836,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R Z678 u30 30),(R (R Z5620 u107 107) u115 115),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u100 Z1792 100),Z6688,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u62 (R u57 Z3125 57) 62),(R Z4741 u76 76)⟩,⟨⟨Z921,(R Z5984 u68 68),Z921,Z921⟩,⟨(R u121 Z2115 121),(R Z7250 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3428,(R (R Z4897 u76 76) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4975 u29 29) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1027,Z6032,Z1027,Z1027⟩,⟨(R Z2210 u47 47),(R Z7590 u28 28),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3506⟩,⟨⟨(R u7 Z306 7),(R (R Z5179 u84 84) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1222,Z6252,Z1222,Z1222⟩,Z2507,Z3803⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z5512 u29 29) u93 93) u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1589,Z6492,Z1589,Z1589⟩,(R (R u120 Z2928 120) u128 128),(R Z4176 u84 84)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z5775 u114 114),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1897,(R (R Z6808 u28 28) u68 68),Z1897,Z1897⟩,Z3229,(R Z4805 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5040 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1092,Z6080,Z1092,Z1092⟩,Z2295,Z3569⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5230 u29 29) u93 93) u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,(R Z6316 u80 80),Z1341,Z1341⟩,Z2722,Z3862⟩,⟨⟨Z550,(R (R (R Z5555 u29 29) u93 93) u107 107),Z550,Z550⟩,⟨(R Z1654 u128 128),(R Z6548 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u121 Z2954 121),(R (R (R Z4386 u29 29) u93 93) u107 107)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5809 u107 107) u115 115) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1977,Z6896,Z1977,Z1977⟩,Z3326,(R Z4831 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5096 u84 84) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,Z6128,Z1129,Z1129⟩,(R u62 Z2360 62),Z3649⟩,⟨⟨(R u71 Z363 71),(R Z5302 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1379,Z6368,Z1379,Z1379⟩,Z2771,Z3886⟩,⟨⟨(R Z625 u29 29),(R (R (R Z5577 u29 29) u93 93) u115 115),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1701 65),Z6606,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z3022 57),(R Z4582 u124 124)⟩,⟨⟨Z877,(R Z5960 u68 68),Z877,Z877⟩,⟨(R u111 (R u71 Z2023 71) 111),Z7090,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,Z3384,(R (R (R Z4874 u76 76) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5150 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),Z6182,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u111 Z2437 111),Z3735⟩,⟨⟨(R u65 Z430 65),(R Z5474 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1542 126),Z6418,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2848 u56 56),Z4062⟩,⟨⟨Z696,(R Z5636 u124 124),Z696,Z696⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z6737 u68 68),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4749 u76 76) u124 124)⟩,⟨⟨Z938,(R (R Z5991 u28 28) u68 68),Z938,Z938⟩,⟨(R u121 Z2128 121),(R Z7322 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3445,(R Z4913 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4931 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z6002 u68 68),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z2151,(R Z7418 u80 80),Z2151,Z2151⟩,Z3458⟩,⟨⟨Z268,(R (R Z5158 u84 84) u107 107),Z268,Z268⟩,⟨Z1177,(R Z6195 u28 28),Z1177,Z1177⟩,(R u111 (R Z2450 u107 107) 111),Z3760⟩,⟨⟨(R u26 Z452 26),(R Z5482 u114 114),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1560,Z6432,Z1560,Z1560⟩,(R u120 Z2859 120),(R Z4122 u84 84)⟩,⟨⟨Z703,(R Z5754 u107 107),Z703,Z703⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z6753 u68 68),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u126 Z3197 126),(R (R (R Z4762 u76 76) u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5012 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1053,Z6048,Z1053,Z1053⟩,⟨Z2246,(R Z7693 u28 28),Z2246,Z2246⟩,Z3522⟩,⟨⟨(R u7 Z317 7),(R Z5189 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,Z6268,Z1235,Z1235⟩,(R u121 Z2551 121),Z3825⟩,⟨⟨Z514,(R (R (R Z5519 u29 29) u93 93) u124 124),Z514,Z514⟩,⟨(R Z1602 u93 93),Z6510,(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R u57 Z2942 57),(R Z4232 u114 114)⟩,⟨⟨Z771,(R (R Z5791 u107 107) u115 115),Z771,Z771⟩,⟨Z1923,Z6885,Z1923,Z1923⟩,(R u111 Z3257 111),(R (R (R Z4816 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5059 u29 29) u84 84) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1106,Z6106,Z1106,Z1106⟩,(R u111 Z2323 111),Z3610⟩,⟨⟨Z334,Z5269,Z334,Z334⟩,⟨Z1360,(R Z6336 u80 80),Z1360,Z1360⟩,Z2735,Z3873⟩,⟨⟨Z559,(R (R Z5562 u29 29) u93 93),Z559,Z559⟩,⟨(R u1 Z1663 1),(R Z6556 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2959 121),(R (R (R Z4399 u29 29) u93 93) u114 114)⟩,⟨⟨(R u65 Z843 65),(R Z5833 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1993 7),Z7042,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3351,(R Z4861 u76 76)⟩⟩,⟨⟨⟨Z155,(R (R (R Z5108 u29 29) u84 84) u93 93),Z155,Z155⟩,⟨(R u7 Z1141 7),Z6138,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u62 (R u38 Z2368 38) 62),Z3689⟩,⟨⟨(R u1 Z389 1),(R (R Z5427 u29 29) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1389,Z6382,Z1389,Z1389⟩,(R u62 (R u38 Z2789 38) 62),(R (R Z3979 u76 76) u84 84)⟩,⟨⟨(R Z649 u93 93),(R (R (R Z5586 u29 29) u93 93) u124 124),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u100 Z1753 100),Z6636,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u57 Z3034 57),(R Z4618 u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5970 u68 68) u80 80),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u120 (R u100 Z2075 100) 120),Z7175,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,Z3413,(R (R Z4883 u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4958,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z971,(R Z6010 u68 68),Z971,Z971⟩,⟨Z2177,(R Z7491 u28 28),Z2177,Z2177⟩,Z3472⟩,⟨⟨Z294,(R (R Z5164 u84 84) u107 107),Z294,Z294⟩,⟨Z1203,Z6212,Z1203,Z1203⟩,Z2454,Z3776⟩,⟨⟨Z462,(R Z5492 u124 124),Z462,Z462⟩,⟨(R Z1577 u29 29),(R Z6454 u28 28),(R Z1577 u29 29),(R Z1577 u29 29)⟩,(R u120 (R u116 Z2905 116) 120),(R (R (R Z4135 u29 29) u84 84) u93 93)⟩,⟨⟨(R u7 Z710 7),(R (R Z5759 u107 107) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1871,(R (R Z6764 u68 68) u80 80),Z1871,Z1871⟩,(R u126 Z3205 126),(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5017,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1074 u93 93),Z6058,(R Z1074 u93 93),(R Z1074 u93 93)⟩,Z2254,Z3547⟩,⟨⟨(R u71 Z321 71),(R Z5220 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R Z6294 u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2584 u52 52) u58 58),Z3837⟩,⟨⟨(R Z540 u76 76),(R (R Z5544 u29 29) u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1606,Z6518,Z1606,Z1606⟩,(R u57 Z2946 57),(R Z4334 u107 107)⟩,⟨⟨Z779,(R Z5798 u107 107),Z779,Z779⟩,⟨(R u38 Z1929 38),Z6889,(R u38 Z1929 38),(R u38 Z1929 38)⟩,Z3319,(R (R (R (R Z4820 u29 29) u76 76) u93 93) u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5069 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1121,Z6114,Z1121,Z1121⟩,(R u111 Z2336 111),Z3616⟩,⟨⟨(R u7 Z338 7),(R (R Z5283 u107 107) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1368,Z6354,Z1368,Z1368⟩,Z2744,Z3877⟩,⟨⟨(R Z572 u28 28),(R (R (R Z5567 u29 29) u93 93) u115 115),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u1 Z1675 1),Z6576,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u121 Z2963 121),(R (R Z4405 u29 29) u93 93)⟩,⟨⟨(R u65 Z851 65),(R Z5848 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R (R Z7072 u28 28) u80 80),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,Z3357,(R (R Z4866 u76 76) u124 124)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R (R Z5113 u29 29) u84 84) u93 93) u124 124),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u7 Z1148 7),Z6152,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2386 126),Z3713⟩,⟨⟨(R u65 Z415 65),(R Z5441 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,Z6404,Z1393,Z1393⟩,(R u126 Z2807 126),(R (R (R Z3995 u29 29) u76 76) u93 93)⟩,⟨⟨Z653,(R Z5617 u107 107),Z653,Z653⟩,⟨(R Z1787 u36 36),Z6670,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4733 u76 76) u84 84)⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5978 u68 68),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u57 Z2089 57),(R Z7197 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3424,(R (R Z4890 u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4971 u29 29) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z6026 u68 68),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2188,(R Z7578 u28 28),Z2188,Z2188⟩,Z3501⟩,⟨⟨(R Z298 u102 102),(R (R Z5172 u84 84) u114 114),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1210,Z6240,Z1210,Z1210⟩,(R (R Z2477 u47 47) u64 64),Z3783⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5498 u114 114),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1585,Z6468,Z1585,Z1585⟩,(R u120 (R u116 Z2916 116) 120),(R Z4162 u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z5768 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u38 Z1879 38),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u126 Z3209 126),(R (R (R Z4799 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨Z35,(R Z5030 u114 114),Z35,Z35⟩,⟨Z1079,Z6068,Z1079,Z1079⟩,(R Z2264 u36 36),Z3564⟩,⟨⟨(R u71 Z326 71),(R (R Z5227 u29 29) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z6308 u80 80),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,Z2633,Z3859⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5552 u29 29) u93 93) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6538 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2951 121),(R Z4362 u124 124)⟩,⟨⟨Z811,(R (R (R Z5805 u107 107) u114 114) u124 124),Z811,Z811⟩,⟨(R u38 Z1936 38),Z6893,(R u38 Z1936 38),(R u38 Z1936 38)⟩,Z3323,(R (R (R Z4825 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨Z88,(R Z5092 u84 84),Z88,Z88⟩,⟨Z1126,Z6122,Z1126,Z1126⟩,(R u62 Z2354 62),Z3644⟩,⟨⟨(R u7 Z342 7),(R (R Z5298 u114 114) u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1374,(R Z6362 u28 28),Z1374,Z1374⟩,Z2767,Z3881⟩,⟨⟨(R Z620 u29 29),(R (R (R Z5573 u29 29) u93 93) u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1695 65),Z6600,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3019 57),(R (R (R Z4416 u29 29) u93 93) u124 124)⟩,⟨⟨Z864,(R Z5954 u68 68),Z864,Z864⟩,⟨(R u71 Z2019 71),(R Z7085 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3375,(R (R (R Z4870 u76 76) u107 107) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5121 u84 84) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R Z6176 u80 80),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u111 Z2430 111),Z3722⟩,⟨⟨(R u65 Z424 65),Z5469,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z6412 u28 28),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,Z2837,(R Z4017 u76 76)⟩,⟨⟨Z683,(R (R Z5623 u107 107) u124 124),Z683,Z683⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z6713 u68 68),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4744 u76 76)⟩,⟨⟨Z924,(R Z5986 u68 68),Z924,Z924⟩,⟨(R u121 Z2117 121),(R Z7253 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3437,(R Z4904 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4977 u29 29) u93 93) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1044 u29 29),Z6036,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2212 u47 47),(R Z7591 u28 28),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3512⟩,⟨⟨(R u7 Z308 7),(R (R (R Z5181 u84 84) u114 114) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1223 120),(R Z6254 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u57 Z2509 57),Z3805⟩,⟨⟨Z493,(R (R Z5513 u29 29) u93 93),Z493,Z493⟩,⟨Z1597,(R Z6494 u28 28),Z1597,Z1597⟩,(R u57 Z2938 57),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R u71 Z748 71),(R (R Z5777 u114 114) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1919 u102 102),(R (R Z6829 u28 28) u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R Z3232 u47 47) u64 64),(R (R Z4807 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5043 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,Z6084,Z1095,Z1095⟩,Z2304,Z3570⟩,⟨⟨(R u71 Z330 71),(R (R Z5231 u29 29) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1352,(R Z6324 u80 80),Z1352,Z1352⟩,Z2723,Z3863⟩,⟨⟨Z551,(R (R (R (R Z5557 u29 29) u93 93) u107 107) u124 124),Z551,Z551⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6550 u28 28),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u121 Z2955 121),(R (R Z4390 u29 29) u93 93)⟩,⟨⟨(R u1 Z825 1),(R (R Z5810 u107 107) u115 115),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1981 7),Z6897,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3328,(R (R Z4832 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5098 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R Z6130 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u62 (R u38 Z2362 38) 62),Z3651⟩,⟨⟨(R u71 Z364 71),(R Z5308 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1384,Z6370,Z1384,Z1384⟩,Z2772,(R Z3895 u76 76)⟩,⟨⟨Z626,(R (R (R (R Z5579 u29 29) u93 93) u115 115) u124 124),Z626,Z626⟩,⟨(R u65 Z1703 65),Z6614,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z3030 57),(R Z4589 u107 107)⟩,⟨⟨(R u26 Z879 26),(R Z5962 u68 68),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z2030,Z7094,Z2030,Z2030⟩,Z3385,(R (R Z4875 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5151 u84 84) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),Z6184,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u111 Z2441 111),Z3737⟩,⟨⟨(R u65 Z431 65),(R (R Z5475 u107 107) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1546 126),Z6424,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2850 u56 56),(R (R Z4066 u29 29) u93 93)⟩,⟨⟨(R Z699 u80 80),(R (R Z5638 u114 114) u115 115),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u100 Z1849 100),(R (R Z6738 u28 28) u68 68),(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4751 u76 76) u84 84)⟩,⟨⟨Z940,(R (R Z5992 u28 28) u68 68),Z940,Z940⟩,⟨(R Z2131 u107 107),(R Z7398 u80 80),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3446,(R Z4914 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4935 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z967 u84 84) u115 115),(R Z6004 u68 68),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R Z2157 u58 58),(R (R Z7446 u28 28) u80 80),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3469⟩,⟨⟨Z285,(R (R (R Z5159 u84 84) u107 107) u114 114),Z285,Z285⟩,⟨Z1182,(R Z6196 u28 28),Z1182,Z1182⟩,(R u111 Z2451 111),Z3762⟩,⟨⟨(R u26 Z456 26),(R Z5486 u124 124),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1562,Z6448,Z1562,Z1562⟩,(R u120 Z2860 120),(R Z4130 u84 84)⟩,⟨⟨(R Z704 u80 80),(R (R Z5755 u107 107) u114 114),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z6754 u28 28) u68 68),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u126 Z3198 126),(R (R Z4764 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5013,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1056,Z6052,Z1056,Z1056⟩,⟨Z2248,(R Z7737 u28 28),Z2248,Z2248⟩,Z3524⟩,⟨⟨(R u71 Z318 71),(R (R Z5208 u29 29) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6272,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2579,Z3830⟩,⟨⟨Z515,(R (R Z5520 u29 29) u93 93),Z515,Z515⟩,⟨(R Z1603 u93 93),Z6512,(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R u57 Z2943 57),(R (R Z4314 u29 29) u93 93)⟩,⟨⟨Z774,(R Z5792 u107 107),Z774,Z774⟩,⟨(R u38 Z1925 38),(R Z6886 u80 80),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R Z3259 u128 128),(R (R (R (R Z4817 u29 29) u76 76) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5063 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,Z6108,Z1108,Z1108⟩,Z2326,Z3611⟩,⟨⟨(R u7 Z335 7),(R Z5271 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1363 u28 28),(R Z6348 u80 80),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2738,Z3874⟩,⟨⟨Z561,(R (R (R Z5564 u29 29) u93 93) u124 124),Z561,Z561⟩,⟨(R u1 Z1666 1),(R Z6566 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2960 121),(R (R (R Z4402 u29 29) u93 93) u115 115)⟩,⟨⟨(R u65 Z845 65),(R Z5839 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1996 7),(R Z7043 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3352,(R (R Z4862 u76 76) u114 114)⟩⟩,⟨⟨⟨Z158,(R (R (R (R Z5109 u29 29) u84 84) u93 93) u114 114),Z158,Z158⟩,⟨(R u7 Z1143 7),Z6144,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 Z2377 126),Z3696⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5429 u29 29) u93 93) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1390,Z6384,Z1390,Z1390⟩,(R u62 Z2790 62),(R Z3990 u76 76)⟩,⟨⟨(R Z650 u93 93),(R Z5608 u107 107),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1763 u102 102) u114 114),Z6652,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,(R u121 Z3057 121),(R Z4650 u114 114)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5972 u68 68) u80 80),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u120 Z2076 120),(R Z7189 u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3415,(R Z4885 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4959,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,(R Z6012 u68 68),Z973,Z973⟩,⟨Z2183,(R Z7512 u28 28),Z2183,Z2183⟩,Z3489⟩,⟨⟨(R Z295 u102 102),(R Z5165 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1205 u56 56),Z6220,(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2467,Z3778⟩,⟨⟨Z484,(R (R Z5494 u114 114) u115 115),Z484,Z484⟩,⟨Z1578,(R Z6456 u28 28),Z1578,Z1578⟩,(R u120 (R u116 Z2910 116) 120),(R (R (R Z4136 u29 29) u84 84) u93 93)⟩,⟨⟨(R u7 Z713 7),(R Z5760 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u38 Z1873 38),(R (R Z6779 u68 68) u80 80),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u126 Z3206 126),(R (R Z4775 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5019 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1075 u93 93),Z6060,(R Z1075 u93 93),(R Z1075 u93 93)⟩,Z2255,Z3548⟩,⟨⟨(R u71 Z322 71),(R (R Z5222 u29 29) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R Z6296 u80 80),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2586 u52 52) u58 58),Z3840⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z5545 u29 29) u93 93) u114 114),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1614,Z6532,Z1614,Z1614⟩,(R u57 Z2947 57),(R Z4346 u114 114)⟩,⟨⟨Z780,(R (R Z5800 u107 107) u124 124),Z780,Z780⟩,⟨(R u38 Z1930 38),Z6890,(R u38 Z1930 38),(R u38 Z1930 38)⟩,Z3320,(R (R (R (R Z4821 u29 29) u76 76) u93 93) u115 115)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5071 u84 84) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1123,Z6116,Z1123,Z1123⟩,Z2346,Z3619⟩,⟨⟨(R u7 Z339 7),(R Z5290 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1369,Z6356,Z1369,Z1369⟩,Z2758,Z3878⟩,⟨⟨Z599,(R (R (R Z5570 u29 29) u93 93) u124 124),Z599,Z599⟩,⟨(R u65 Z1689 65),Z6580,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2964 121),(R (R Z4408 u29 29) u93 93)⟩,⟨⟨(R u65 Z853 65),(R (R Z5858 u114 114) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2013 71),(R Z7077 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3359,(R Z4867 u76 76)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R (R Z5114 u29 29) u84 84) u93 93),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u7 Z1149 7),Z6154,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u126 Z2390 126),Z3715⟩,⟨⟨(R u65 Z418 65),(R Z5464 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z6406,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,(R u126 (R u120 Z2813 120) 126),(R Z4010 u76 76)⟩,⟨⟨Z654,(R Z5618 u107 107),Z654,Z654⟩,⟨(R Z1788 u36 36),Z6672,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4736 u76 76)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5980 u68 68),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u57 Z2095 57),(R Z7205 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3425,(R (R Z4893 u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4972 u29 29) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z6028 u68 68),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2198,(R Z7588 u28 28),Z2198,Z2198⟩,Z3503⟩,⟨⟨(R u7 Z304 7),(R Z5174 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1212 120),Z6244,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u111 Z2485 111),Z3789⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5502 u115 115),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1586,Z6472,Z1586,Z1586⟩,(R u120 (R u116 Z2917 116) 120),(R (R Z4166 u84 84) u114 114)⟩,⟨⟨(R u71 Z742 71),(R Z5772 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1885,(R (R Z6788 u68 68) u80 80),Z1885,Z1885⟩,(R (R u126 Z3210 126) u128 128),(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5034 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,Z6070,Z1082,Z1082⟩,(R u100 Z2279 100),Z3566⟩,⟨⟨(R u71 Z327 71),(R (R Z5228 u29 29) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z6310 u28 28) u80 80),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R Z2635 u52 52),Z3860⟩,⟨⟨Z547,(R (R (R (R Z5553 u29 29) u93 93) u107 107) u114 114),Z547,Z547⟩,⟨Z1637,(R Z6544 u28 28),Z1637,Z1637⟩,(R u121 Z2952 121),(R (R Z4370 u29 29) u93 93)⟩,⟨⟨(R u1 Z814 1),(R (R Z5806 u107 107) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u38 Z1937 38),Z6894,(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3324,(R Z4828 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5093 u84 84) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1127,Z6124,Z1127,Z1127⟩,(R u62 (R u38 Z2356 38) 62),Z3645⟩,⟨⟨(R u7 Z343 7),(R Z5299 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1375,(R Z6364 u28 28),Z1375,Z1375⟩,Z2769,Z3882⟩,⟨⟨Z621,(R (R (R (R Z5575 u29 29) u93 93) u114 114) u124 124),Z621,Z621⟩,⟨(R u65 Z1698 65),Z6602,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3020 57),(R Z4462 u124 124)⟩,⟨⟨(R u26 Z873 26),(R Z5956 u68 68),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z7087,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,Z3378,(R (R (R Z4871 u76 76) u107 107) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5123 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),Z6178,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u111 Z2431 111),Z3729⟩,⟨⟨(R u65 Z427 65),(R Z5471 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),Z6414,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,Z2839,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨Z687,(R Z5630 u124 124),Z687,Z687⟩,⟨(R u100 Z1845 100),(R Z6734 u68 68),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4745 u76 76) u114 114)⟩,⟨⟨Z926,(R Z5988 u68 68),Z926,Z926⟩,⟨(R u121 Z2119 121),(R Z7256 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3441,(R (R (R Z4907 u29 29) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4978 u29 29) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,Z6040,Z1046,Z1046⟩,⟨Z2242,(R Z7592 u28 28),Z2242,Z2242⟩,Z3517⟩,⟨⟨(R u7 Z314 7),(R (R Z5182 u84 84) u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 Z1224 120),(R Z6256 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u57 Z2512 57),Z3806⟩,⟨⟨Z497,(R (R (R Z5515 u29 29) u93 93) u114 114),Z497,Z497⟩,⟨Z1598,Z6500,Z1598,Z1598⟩,(R u57 Z2939 57),Z4194⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z5781 u115 115) u124 124),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R Z1920 u102 102),(R (R Z6841 u28 28) u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R Z3233 u64 64),(R Z4809 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5045 u114 114) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,Z6100,Z1103,Z1103⟩,Z2313,Z3572⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5233 u29 29) u93 93) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1353,(R Z6328 u80 80),Z1353,Z1353⟩,Z2729,Z3864⟩,⟨⟨Z553,(R (R Z5559 u29 29) u93 93),Z553,Z553⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6552 u28 28),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u121 Z2956 121),(R (R Z4392 u29 29) u93 93)⟩,⟨⟨(R u1 Z828 1),(R Z5817 u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1984 7),Z6900,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3333,(R (R Z4836 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5100 u84 84) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R Z6132 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u62 Z2364 62),Z3661⟩,⟨⟨(R u71 Z370 71),(R (R Z5418 u29 29) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1386,Z6374,Z1386,Z1386⟩,(R u62 Z2777 62),(R Z3903 u84 84)⟩,⟨⟨Z629,(R (R (R Z5580 u29 29) u93 93) u115 115),Z629,Z629⟩,⟨Z1712,Z6626,Z1712,Z1712⟩,(R u57 Z3031 57),(R (R Z4598 u107 107) u114 114)⟩,⟨⟨(R u26 Z882 26),(R Z5964 u68 68),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z2055 u36 36) u56 56),Z7096,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,Z3386,(R Z4876 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5153 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),Z6188,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u111 Z2443 111),Z3738⟩,⟨⟨Z436,(R (R Z5476 u107 107) u115 115),Z436,Z436⟩,⟨(R (R Z1547 u90 90) u93 93),Z6426,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,(R u120 Z2853 120),Z4082⟩,⟨⟨(R Z700 u80 80),(R Z5639 u114 114),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z6743 u68 68),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R u62 Z3181 62),(R (R (R (R Z4754 u29 29) u76 76) u84 84) u93 93)⟩,⟨⟨Z942,(R Z5994 u68 68),Z942,Z942⟩,⟨Z2136,(R Z7400 u80 80),Z2136,Z2136⟩,Z3447,(R (R Z4915 u84 84) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24982 ok24982)
