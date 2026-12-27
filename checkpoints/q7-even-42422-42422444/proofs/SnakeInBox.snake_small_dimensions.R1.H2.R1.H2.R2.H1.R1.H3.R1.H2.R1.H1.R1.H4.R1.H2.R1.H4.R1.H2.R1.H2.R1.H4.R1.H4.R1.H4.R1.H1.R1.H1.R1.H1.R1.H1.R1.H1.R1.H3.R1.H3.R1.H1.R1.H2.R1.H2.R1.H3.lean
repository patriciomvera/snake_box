import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s22589 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 7822320312737077985344) (lf 155659) (lf 155659)) (node (lf 1531963) (lf 138003206307928) (lf 1531963) (lf 1531963)) (lf 57731139264549) (lf 3375445)) (node (node (lf 14161207443) (lf 123159530176596) (lf 14161207443) (lf 14161207443)) (node (lf 56630687899719) (lf 891817184522125320) (lf 56630687899719) (lf 56630687899719)) (lf 109412288167125515646877738) (lf 3441023)) (node (node (lf 88521223348365) (lf 126459138850916) (lf 88521223348365) (lf 88521223348365)) (node (lf 12396644407632502259728) (lf 1044936279357980704) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 206716307046488) (lf 8265006121918684200988)) (node (node (lf 1333122667527831560) (lf 1103490770423824406) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 16711885001) (lf 8560145030894435418160) (lf 16711885001) (lf 16711885001)) (lf 3227925) (lf 1035922479141011500))) (node (node (node (lf 4630585349) (lf 8412724209487914467392) (lf 4630585349) (lf 4630585349)) (node (lf 12953559213) (lf 134705074274384) (lf 12953559213) (lf 12953559213)) (lf 61029942616135) (lf 3178845)) (node (node (lf 954848892909928580) (lf 1026940568519524438) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 48933703852103) (lf 127558247841800) (lf 48933703852103) (lf 48933703852103)) (lf 15906726061) (lf 1008900880973791243)) (node (node (lf 10625756950164884652048) (lf 16442679304) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14295916691) (lf 122058140057636) (lf 14295916691) (lf 14295916691)) (lf 2056427) (lf 8412697168098940895260)) (node (node (lf 26941055131661) (lf 1103478676466827296) (lf 26941055131661) (lf 26941055131661)) (node (lf 1126021967331868826) (lf 108863999754308) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3244321) (lf 8634103141776224976940))) (node (node (node (lf 352267) (lf 8412670170690432434248) (lf 352267) (lf 352267)) (node (lf 175926222913568) (lf 891795194289242120) (lf 175926222913568) (lf 175926222913568)) (lf 9076870068535266394310) (lf 3391851)) (node (node (lf 972878685320429716) (lf 128651317035094) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 119311039013063) (lf 7969885229540465754124) (lf 119311039013063) (lf 119311039013063)) (lf 2007251) (lf 981894675969933323)) (node (node (lf 12013854883) (lf 16844881928) (lf 12013854883) (lf 12013854883)) (node (lf 12544200349672429617172) (lf 7305703377987562766374) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 1153058959936815292) (lf 136349911810076)) (node (node (lf 8707655931444491223180) (lf 1130496976098770982) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332287299617) (lf 972881979022803006) (lf 53332287299617) (lf 53332287299617)) (lf 3522869) (lf 8486367067296275890234))) (node (node (node (lf 2214731785) (lf 9150639012831959007304) (lf 2214731785) (lf 2214731785)) (node (lf 1597507) (lf 101166881308680) (lf 1597507) (lf 1597507)) (lf 8121032777) (lf 3449251)) (node (node (lf 981886983818403986) (lf 1053962168028708954) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14027415693) (lf 828752501456273430) (lf 14027415693) (lf 14027415693)) (lf 8523817079) (lf 15301640203)) (node (node (lf 125355869642884) (lf 1103464382010146836) (lf 125355869642884) (lf 125355869642884)) (node (lf 66526426882121) (lf 8781623047872106397734) (lf 66526426882121) (lf 66526426882121)) (lf 3547567) (lf 9150449846254446313516)) (node (node (lf 4362477613) (lf 138003608846378) (lf 4362477613) (lf 4362477613)) (node (lf 1859683) (lf 8560262136579375169606) (lf 1859683) (lf 1859683)) (lf 3547567) (lf 8412724206189379584058)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900825487046672448) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11585104751532957843482) (lf 138003609010238) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 13134568226422340206660) (lf 3539285)) (node (node (lf 1220629) (lf 125358553464916) (lf 1220629) (lf 1220629)) (node (lf 98531217785703672605851654) (lf 108856349327368) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9224444023324234498250) (lf 864776894657298443)) (node (node (lf 846764701413228684) (lf 1053967665586847844) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1728595) (lf 8560036937906308562980) (lf 1728595) (lf 1728595)) (lf 141303956054201) (lf 109961632350236)) (node (node (lf 10994736881380117200906) (lf 1103509462121775126) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51133398278171) (lf 8560181059691454447664) (lf 51133398278171) (lf 51133398278171)) (lf 3277079) (lf 94566456410156))) (node (node (node (lf 4630683653) (lf 1008911878103760960) (lf 4630683653) (lf 4630683653)) (node (lf 1564735) (lf 134705074339928) (lf 1564735) (lf 1564735)) (lf 61029808136231) (lf 3440993)) (node (node (lf 10805764245) (lf 119855223881814) (lf 10805764245) (lf 10805764245)) (node (lf 48933166964745) (lf 999883789067042828) (lf 48933166964745) (lf 48933166964745)) (lf 1957999) (lf 94566456066059)) (node (node (lf 123708011454621) (lf 137998775795720) (lf 123708011454621) (lf 123708011454621)) (node (lf 1744981) (lf 122056797093924) (lf 1744981) (lf 1744981)) (lf 1007709) (lf 123155772080156)) (node (node (lf 11068532859376786292772) (lf 1103473179177041956) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6241869909) (lf 936857586492899398) (lf 6241869909) (lf 6241869909)) (lf 3457321) (lf 126455380754476))) (node (node (node (lf 9887580933094851559428) (lf 1026930672914841672) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 141300197744817) (lf 792723697592205320) (lf 141300197744817) (lf 141300197744817)) (lf 9076870068535266164902) (lf 3178861)) (node (node (lf 1269787) (lf 8412724223781565628506) (lf 1269787) (lf 1269787)) (node (lf 118761216090310) (lf 828752501322055700) (lf 118761216090310) (lf 118761216090310)) (lf 2023635) (lf 14227767307)) (node (node (lf 6778298403) (lf 138003205521416) (lf 6778298403) (lf 6778298403)) (node (lf 134154714497172) (lf 855785095410728998) (lf 134154714497172) (lf 134154714497172)) (lf 14093884496544902529086) (lf 8412553061706957799468)) (node (node (lf 1450155) (lf 138001058676774) (lf 1450155) (lf 1450155)) (node (lf 123710025179345) (lf 972886377069330500) (lf 123710025179345) (lf 123710025179345)) (lf 3522871) (lf 8486403096093294919738))) (node (node (node (lf 5436088337) (lf 1026937269984608340) (lf 5436088337) (lf 5436088337)) (node (lf 5033746499) (lf 936845484885409800) (lf 5033746499) (lf 5033746499)) (lf 136904835899593) (lf 3187075)) (node (node (lf 18143888236557) (lf 125359358771296) (lf 18143888236557) (lf 18143888236557)) (node (lf 13960298636) (lf 936849887629803542) (lf 13960298636) (lf 13960298636)) (lf 8523800679) (lf 1032203)) (node (node (lf 3288653861) (lf 1103478675661520916) (lf 3288653861) (lf 3288653861)) (node (lf 66526963769417) (lf 936849888971980842) (lf 66526963769417) (lf 66526963769417)) (lf 3227913) (lf 954857684774584364)) (node (node (lf 12550824083) (lf 134701986119728) (lf 12550824083) (lf 12550824083)) (lf 6778806307) (lf 3162439) (lf 125356808634426)))) (node (node (node (node (lf 1335443) (lf 116561118134336) (lf 1335443) (lf 1335443)) (node (lf 102816351084699) (lf 16846143556) (lf 102816351084699) (lf 102816351084699)) (lf 13134568226422339960868) (lf 3490135)) (node (node (lf 10182981046450943836164) (lf 1035944470984310868) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 126457260597442) (lf 936857579513495560) (lf 126457260597442) (lf 126457260597442)) (lf 9224444022773874507946) (lf 1026906483658555403)) (node (node (lf 2214846487) (lf 128658296356966) (lf 2214846487) (lf 2214846487)) (node (lf 5704933395) (lf 792723698934480932) (lf 5704933395) (lf 5704933395)) (lf 9445854497302812229816) (lf 116558702215196)) (node (node (lf 102815948431523) (lf 138001058578458) (lf 102815948431523) (lf 102815948431523)) (node (lf 12765696388745191374874) (lf 1044957171152650288) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3277083) (lf 9150566939844758159404))) (node (node (node (lf 11074183301) (lf 8634112159970596012096) (lf 11074183301) (lf 11074183301)) (node (lf 4228341791) (lf 1103512766159634536) (lf 4228341791) (lf 4228341791)) (lf 108203214782563847118569510) (lf 3424613)) (node (node (lf 14563942551) (lf 15301640278) (lf 14563942551) (lf 14563942551)) (node (lf 44535120437257) (lf 828755799320117260) (lf 44535120437257) (lf 44535120437257)) (lf 1007735) (lf 102260353220619)) (node (node (lf 2617548835) (lf 134701314785288) (lf 2617548835) (lf 2617548835)) (node (lf 46734814781461) (lf 8560199067492894195748) (lf 46734814781461) (lf 46734814781461)) (lf 2056429) (lf 8634103132980131954716)) (node (node (lf 95119232770189) (lf 101166076616740) (lf 95119232770189) (lf 95119232770189)) (node (lf 6241820701) (lf 972891881070067792) (lf 6241820701) (lf 6241820701)) (lf 3309867) (lf 1053936879261270060))) (node (node (node (lf 11610988677) (lf 8634085142770878251080) (lf 11610988677) (lf 11610988677)) (node (lf 141300197695665) (lf 792724797103849480) (lf 141300197695665) (lf 141300197695665)) (lf 57731273498697) (lf 3391859)) (node (node (lf 85232590957989897410068490) (lf 8634103167064992415834) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1663051) (lf 8781397857995132813332) (lf 1663051) (lf 1663051)) (lf 1859795) (lf 704523)) (node (node (lf 6778363941) (lf 138004279394312) (lf 6778363941) (lf 6778363941)) (node (lf 12618104419557713788998) (lf 936849888703545382) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 141303889002688) (lf 837764097147093036)) (node (node (lf 1400999) (lf 1130514568285077542) (lf 1400999) (lf 1400999)) (node (lf 141302345441489) (lf 972891874627551300) (lf 141302345441489) (lf 141302345441489)) (lf 3473723) (lf 8412670162993851039802))) (node (node (node (lf 5570207763) (lf 116556688965716) (lf 5570207763) (lf 5570207763)) (node (lf 14161633475) (lf 104465953177608) (lf 14161633475) (lf 14161633475)) (lf 136355080093896) (lf 3416479)) (node (node (lf 10478164982626875817996) (lf 126458870415456) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5436465223) (lf 828753601236353050) (lf 5436465223) (lf 5436465223)) (lf 974951) (lf 8633850931400998748188)) (node (node (lf 7046832167) (lf 134705073782804) (lf 7046832167) (lf 7046832167)) (node (lf 136904298930389) (lf 8560226092389193351210) (lf 136904298930389) (lf 136904298930389)) (lf 3244301) (lf 8486457131592242069548)) (node (node (lf 20669825044) (lf 134705074012208) (lf 20669825044) (lf 20669825044)) (lf 15369789635) (lf 3195211) (lf 126456320278586)))) (node (node (node (node (lf 1089541) (lf 12885606464) (lf 1089541) (lf 1089541)) (node (lf 9224218816401005428890) (lf 134705074192454) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1099005867797004452) (lf 3391835)) (node (node (lf 10537312389) (lf 136353669906516) (lf 10537312389) (lf 10537312389)) (node (lf 44535120453701) (lf 972891874627551240) (lf 44535120453701) (lf 44535120453701)) (lf 7315693613) (lf 837764092583575563)) (node (node (lf 4228112407) (lf 136355146301546) (lf 4228112407) (lf 4228112407)) (node (lf 6107586579) (lf 855785095276511268) (lf 6107586579) (lf 6107586579)) (lf 1040507) (lf 10469687324)) (node (node (lf 15772115115) (lf 138003608715290) (lf 15772115115) (lf 15772115115)) (node (lf 122610245066907) (lf 972881985465417790) (lf 122610245066907) (lf 122610245066907)) (lf 3490077) (lf 8634085127377715462188))) (node (node (node (lf 581639) (lf 1053947874377547840) (lf 581639) (lf 581639)) (node (lf 12886466746) (lf 792714901499052040) (lf 12886466746) (lf 12886466746)) (lf 135805324288199) (lf 3408231)) (node (node (lf 14564139157) (lf 15435874390) (lf 14564139157) (lf 14564139157)) (node (lf 57730333810761) (lf 101164465553420) (lf 57730333810761) (lf 57730333810761)) (lf 1666398940256026706) (lf 954868679756480523)) (node (node (lf 11208532131) (lf 16443179016) (lf 11208532131) (lf 11208532131)) (node (lf 51132995510293) (lf 8781695104366632828964) (lf 51132995510293) (lf 51132995510293)) (lf 2105533) (lf 126454307012636)) (node (node (lf 103915460010125) (lf 1103500666968145956) (lf 103915460010125) (lf 103915460010125)) (node (lf 15034212570) (lf 122060287705176) (lf 15034212570) (lf 15034212570)) (lf 3391797) (lf 7379562422871689527354))) (node (node (node (lf 9961593097067841011718) (lf 9150611991234194735176) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 9445602264933595545760) (lf 972868784883023880) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7047274569) (lf 3252619)) (node (node (lf 120409073868947) (lf 126458467762266) (lf 120409073868947) (lf 120409073868947)) (node (lf 14698504387) (lf 936849887495585812) (lf 14698504387) (lf 14698504387)) (lf 2040053) (lf 119855223881739)) (node (node (lf 94569074278532) (lf 1103478675124649996) (lf 94569074278532) (lf 94569074278532)) (node (lf 48934106603593) (lf 1071957877524906022) (lf 48934106603593) (lf 48934106603593)) (lf 3293443) (lf 8412580083304722071596)) (node (node (lf 1958055) (lf 1103509463195516966) (lf 1958055) (lf 1958055)) (node (lf 1013431976446263456) (lf 999910181238816838) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3375425) (lf 1035930175722405946))) (node (node (node (lf 12013707411) (lf 9150566961834990714964) (lf 12013707411) (lf 12013707411)) (node (lf 55531042021381) (lf 118759604551688) (lf 55531042021381) (lf 55531042021381)) (lf 59930565173291) (lf 3539325)) (node (node (lf 88521223397517) (lf 1053965466563592288) (lf 88521223397517) (lf 88521223397517)) (node (lf 7449731143) (lf 999889287967440928) (lf 7449731143) (lf 7449731143)) (lf 2039929) (lf 8633913981795782049820)) (node (node (lf 7046733833) (lf 1130494776001740822) (lf 7046733833) (lf 7046733833)) (node (lf 16711885013) (lf 972878686393663536) (lf 16711885013) (lf 16711885013)) (lf 3211535) (lf 954857687458938924)) (node (node (lf 170432221659158) (lf 134702926594110) (lf 170432221659158) (lf 170432221659158)) (lf 15504007331) (lf 3211601) (lf 1053944575842664506))))) (node (node (node (node (node (lf 548875) (lf 900825484362317888) (lf 548875) (lf 548875)) (node (lf 34638576050203) (lf 134705745166440) (lf 34638576050203) (lf 34638576050203)) (lf 59930162520133) (lf 3391829)) (node (node (lf 12013756563) (lf 9150593983432754987092) (lf 12013756563) (lf 12013756563)) (node (lf 56630687883331) (lf 972881979022753800) (lf 56630687883331) (lf 56630687883331)) (lf 109412288176132714901618730) (lf 3473791)) (node (node (lf 103914654638221) (lf 1035953267077333092) (lf 103914654638221) (lf 103914654638221)) (node (lf 1513254010252492816) (lf 1044923081460056096) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 136905775456441) (lf 8412580074508629049372)) (node (node (lf 1400875) (lf 1103500666028621846) (lf 1400875) (lf 1400875)) (node (lf 1117015867454554312) (lf 891809487940780080) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3277077) (lf 1053936877918928940))) (node (node (node (lf 1409392645) (lf 8486511185782886891584) (lf 1409392645) (lf 1409392645)) (node (lf 12953559197) (lf 138003609157712) (lf 12953559197) (lf 12953559197)) (lf 61029942616103) (lf 3318163)) (node (node (lf 1237015) (lf 1053962166686400598) (lf 1237015) (lf 1237015)) (node (lf 57729796874311) (lf 6272586616372495335436) (lf 57729796874311) (lf 57729796874311)) (lf 1941733) (lf 1053936877918584839)) (node (node (lf 10625756967207516225552) (lf 134699569741832) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14698569923) (lf 1044936279626416164) (lf 14698569923) (lf 14698569923)) (lf 2056411) (lf 119857237147676)) (node (node (lf 59926672416811) (lf 1103496268653133856) (lf 59926672416811) (lf 59926672416811)) (node (lf 1126021967331803290) (lf 114361557975108) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3277089) (lf 125355869110316))) (node (node (node (lf 614411) (lf 8486457146985404858440) (lf 614411) (lf 614411)) (node (lf 106115691389089) (lf 122055857192968) (lf 106115691389089) (lf 106115691389089)) (lf 9076870068535266394278) (lf 3457387)) (node (node (lf 118759605059732) (lf 16643981398) (lf 118759605059732) (lf 118759605059732)) (node (lf 128107132035271) (lf 999907978323214348) (lf 128107132035271) (lf 128107132035271)) (lf 2007219) (lf 109959619084299)) (node (node (lf 15235080355) (lf 134703462531080) (lf 15235080355) (lf 15235080355)) (node (lf 134154915848402) (lf 7969786164642314584102) (lf 134154915848402) (lf 134154915848402)) (lf 1720444884832141422) (lf 10470015004)) (node (node (lf 8707709976289488486540) (lf 1103478676869480486) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1585320401323098192) (lf 7969885257028256448574) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3359031) (lf 8633941019886220738618))) (node (node (node (lf 3288473609) (lf 136352864600136) (lf 3288473609) (lf 3288473609)) (node (lf 4765294659) (lf 855780690384781320) (lf 4765294659) (lf 4765294659)) (lf 136904835916005) (lf 3473785)) (node (node (lf 119859250946194) (lf 136354072559706) (lf 119859250946194) (lf 119859250946194)) (node (lf 15906463885) (lf 828753600967917590) (lf 15906463885) (lf 15906463885)) (lf 8121147495) (lf 15435874315)) (node (node (lf 843815) (lf 1130488178797658132) (lf 843815) (lf 843815)) (node (lf 53332287332425) (lf 1044957170481561638) (lf 53332287332425) (lf 53332287332425)) (lf 3383707) (lf 900814489246040108)) (node (node (lf 12953460909) (lf 134702523875376) (lf 12953460909) (lf 12953460909)) (node (lf 6913040483) (lf 1044957172629045318) (lf 6913040483) (lf 6913040483)) (lf 3195205) (lf 8634085135074296856634)))) (node (node (node (node (lf 1204357) (lf 954868679890862144) (lf 1204357) (lf 1204357)) (node (lf 1414197357163397146) (lf 134703462531140) (lf 1414197357163397146) (lf 1414197357163397146)) (lf 13134568226422340206628) (lf 3359063)) (node (node (lf 1946329107) (lf 9150611997831264501844) (lf 1946329107) (lf 1946329107)) (node (lf 98531217821732469624815622) (lf 114354578554888) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9224444023324234498218) (lf 900805692213133323)) (node (node (lf 846763051944411276) (lf 136354743648356) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5839167571) (lf 828755800930730020) (lf 5839167571) (lf 5839167571)) (lf 136904835801273) (lf 954848888681562140)) (node (node (lf 11611234467) (lf 1130494776270176282) (lf 11611234467) (lf 11611234467)) (node (lf 51133398212635) (lf 7969930285327948841008) (lf 51133398212635) (lf 51133398212635)) (lf 3162395) (lf 8412697176895033917484))) (node (node (node (lf 4630814725) (lf 8486529200181396406336) (lf 4630814725) (lf 4630814725)) (node (lf 4362592315) (lf 1103509466550960216) (lf 4362592315) (lf 4362592315)) (lf 108203214782563847118798918) (lf 3490145)) (node (node (lf 12416376981) (lf 1026943867054456918) (lf 12416376981) (lf 12416376981)) (node (lf 57729259986953) (lf 828750301761896460) (lf 57729259986953) (lf 57729259986953)) (lf 69826438324327) (lf 864793387331960843)) (node (node (lf 15101075617) (lf 134700509380616) (lf 15101075617) (lf 15101075617)) (node (lf 48933972369429) (lf 999907979933827108) (lf 48933972369429) (lf 48933972369429)) (lf 893021) (lf 9150593952646429409308)) (node (node (lf 11068532857727317475340) (lf 1103478676735262756) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6241869853) (lf 972886383511928902) (lf 6241869853) (lf 6241869853)) (lf 3162411) (lf 1035922480751755308))) (node (node (node (lf 9887652990688889487364) (lf 13422477384) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 106115557171377) (lf 101166075904008) (lf 106115557171377) (lf 106115557171377)) (lf 9076870067985174806694) (lf 3285391)) (node (node (lf 50031738724379) (lf 8634085152666482901082) (lf 50031738724379) (lf 50031738724379)) (node (lf 127557309112518) (lf 6494001592850987663380) (lf 127557309112518) (lf 127557309112518)) (lf 2023603) (lf 116556688949259)) (node (node (lf 368677) (lf 16443490312) (lf 368677) (lf 368677)) (node (lf 134154915848340) (lf 101166210383910) (lf 134154915848340) (lf 134154915848340)) (lf 17249018081) (lf 8633913990591875072044)) (node (node (lf 1450151) (lf 134701315031078) (lf 1450151) (lf 1450151)) (node (lf 123710025179297) (lf 1044943972181000260) (lf 123710025179297) (lf 123710025179297)) (lf 3359035) (lf 8633977048683239768122))) (node (node (node (lf 5436219409) (lf 1053958868151484500) (lf 5436219409) (lf 5436219409)) (node (lf 13624729795) (lf 972874282441244680) (lf 13624729795) (lf 13624729795)) (lf 1117020816129425608) (lf 3219847)) (node (node (lf 51129505521691) (lf 9150612004428334268512) (lf 51129505521691) (lf 51129505521691)) (node (lf 15839346828) (lf 1071957876451164182) (lf 15839346828) (lf 15839346828)) (lf 8523800663) (lf 7084324429206577840156)) (node (node (lf 2617548809) (lf 134702523645972) (lf 2617548809) (lf 2617548809)) (node (lf 12691792317210438565960) (lf 1071957877793341482) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3260681) (lf 8043735273822407524396)) (node (node (lf 102266595197074) (lf 1103490772168654896) (lf 102266595197074) (lf 102266595197074)) (lf 7181492323) (lf 3227975) (lf 9150611983537613340730)))) (node (node (node (node (lf 1597587) (lf 9150539929242110165056) (lf 1597587) (lf 1597587)) (node (lf 9224227824150620029098) (lf 134705744511044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 128108474425509) (lf 3178841)) (node (node (lf 10537312403) (lf 128657088397396) (lf 10537312403) (lf 10537312403)) (node (lf 15436677319) (lf 972886377069330440) (lf 15436677319) (lf 15436677319)) (lf 1941613) (lf 10469212167)) (node (node (lf 4228128799) (lf 1053968765098475622) (lf 4228128799) (lf 4228128799)) (node (lf 6107619411) (lf 7674638258362913259556) (lf 6107619411) (lf 6107619411)) (lf 9187586568371679461560) (lf 954848891365916700)) (node (node (lf 129204227498147) (lf 1130507970409906202) (lf 129204227498147) (lf 129204227498147)) (node (lf 12765696388745191309338) (lf 104465953226814) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3375389) (lf 981879285223211052))) (node (node (node (lf 73735) (lf 126456722931776) (lf 73735) (lf 73735)) (node (lf 8523341883) (lf 1130534363923857512) (lf 8523341883) (lf 8523341883)) (lf 128108608643271) (lf 3457381)) (node (node (lf 14564139159) (lf 1117018059967332438) (lf 14564139159) (lf 14564139159)) (node (lf 57730333745221) (lf 999892585160196108) (lf 57730333745221) (lf 57730333745221)) (lf 974947) (lf 981886979388424203)) (node (node (lf 2885984291) (lf 137999849668616) (lf 2885984291) (lf 2885984291)) (node (lf 51133264076869) (lf 999917875538624548) (lf 51133264076869) (lf 51133264076869)) (lf 2056381) (lf 125354795368476)) (node (node (lf 103915728511141) (lf 138001058660388) (lf 103915728511141) (lf 103915728511141)) (node (lf 12839366271999406669852) (lf 122059750834256) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3457325) (lf 136350985551916))) (node (node (node (lf 11611119757) (lf 123158724870216) (lf 11611119757) (lf 11611119757)) (node (lf 141300197630113) (lf 101166210138120) (lf 141300197630113) (lf 141300197630113)) (lf 7047274597) (lf 3424627)) (node (node (lf 102814874558611) (lf 125358956118106) (lf 102814874558611) (lf 102814874558611)) (node (lf 58829979607107) (lf 999892585697067028) (lf 58829979607107) (lf 58829979607107)) (lf 1859763) (lf 8456421387)) (node (node (lf 6778298373) (lf 134706147213320) (lf 6778298373) (lf 6778298373)) (node (lf 12618104419557713788950) (lf 972878685722574886) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3187075) (lf 7822284272944942678060)) (node (node (lf 1564843) (lf 1103496269055787046) (lf 1564843) (lf 1564843)) (node (lf 123709622460577) (lf 1044949469739221060) (lf 123709622460577) (lf 123709622460577)) (lf 3506491) (lf 8634031091878768312378))) (node (node (node (lf 1812127763) (lf 8412697198885266473044) (lf 1812127763) (lf 1812127763)) (node (lf 15235375299) (lf 12348588040) (lf 15235375299) (lf 15235375299)) (lf 136355080077512) (lf 3441021)) (node (node (lf 10478164980977407000588) (lf 1035951068054077536) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7449747535) (lf 936849887898239002) (lf 7449747535) (lf 7449747535)) (lf 974935) (lf 94568469331996)) (node (node (lf 7046750217) (lf 1103509461987557396) (lf 7046750217) (lf 7046750217)) (node (lf 15101272277) (lf 855785096081817648) (lf 15101272277) (lf 15101272277)) (lf 3260685) (lf 8634031084182186917932)) (node (node (lf 20669825044) (lf 138003608895536) (lf 20669825044) (lf 20669825044)) (lf 15369789603) (lf 3244363) (lf 1035930177333149754)))) (node (node (node (node (lf 872488965) (lf 105561572687936) (lf 872488965) (lf 872488965)) (node (lf 12953559227) (lf 138003609075782) (lf 12953559227) (lf 12953559227)) (lf 1099008066820260004) (lf 3440987)) (node (node (lf 14295474325) (lf 14228111444) (lf 14295474325) (lf 14295474325)) (node (lf 48933166964805) (lf 1044949469739221000) (lf 48933166964805) (lf 48933166964805)) (lf 1639370194860933164) (lf 864785690750451723)) (node (node (lf 1318945) (lf 15704506474) (lf 1318945) (lf 1318945)) (node (lf 102157552558725185994768402) (lf 891813892295540772) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1007723) (lf 1116978477548617756)) (node (node (lf 129205167022243) (lf 1103509462390210586) (lf 129205167022243) (lf 129205167022243)) (node (lf 122610245001371) (lf 122058542874686) (lf 122610245001371) (lf 122610245001371)) (lf 3522845) (lf 123156845821996))) (node (node (node (lf 9740205138888510980100) (lf 136352327729216) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1581121) (lf 101165002031112) (lf 1581121) (lf 1581121)) (lf 128108608413863) (lf 3457383)) (node (node (lf 14564139169) (lf 126452293746774) (lf 14564139169) (lf 14564139169)) (node (lf 48933703852041) (lf 936849886958714892) (lf 48933703852041) (lf 48933703852041)) (lf 2023669) (lf 981890277923356683)) (node (node (lf 11476967587) (lf 16845832200) (lf 11476967587) (lf 11476967587)) (node (lf 12544200349672429731908) (lf 828755801064947750) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 2007277) (lf 1035913684658733084)) (node (node (lf 130303739076749) (lf 1103509463061299236) (lf 130303739076749) (lf 130303739076749)) (node (lf 1835231) (lf 1071975470918910040) (lf 1835231) (lf 1835231)) (lf 3424565) (lf 7822284280641524072506))) (node (node (node (lf 1140957193) (lf 126457259802696) (lf 1140957193) (lf 1140957193)) (node (lf 9445602264933595480224) (lf 122056931065864) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 66527500738633) (lf 3375481)) (node (node (lf 102265051635858) (lf 1035947769519194202) (lf 102265051635858) (lf 102265051635858)) (node (lf 15772246211) (lf 122058139926548) (lf 15772246211) (lf 15772246211)) (lf 2007269) (lf 15033171979)) (node (node (lf 125355869642914) (lf 134702523580428) (lf 125355869642914) (lf 125355869642914)) (node (lf 66526426882133) (lf 8560145025396877279270) (lf 66526426882133) (lf 66526426882133)) (lf 3326211) (lf 8486367059599694495788)) (node (node (lf 1958079) (lf 1103512761730449446) (lf 1958079) (lf 1958079)) (node (lf 1153045214564909216) (lf 7969930297422576746566) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3408193) (lf 1053944574500323386))) (node (node (node (lf 14161191059) (lf 981901275455766612) (lf 14161191059) (lf 14161191059)) (node (lf 11953868501719538221060) (lf 127555697704968) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 61030076801099) (lf 3359103)) (node (node (lf 86322065875085) (lf 136354475212896) (lf 86322065875085) (lf 86322065875085)) (node (lf 1712209) (lf 828753601639006240) (lf 1712209) (lf 1712209)) (lf 1693419988264484952) (lf 102265050841116)) (node (node (lf 7046832137) (lf 1103478675795738646) (lf 7046832137) (lf 7046832137)) (node (lf 136904298930377) (lf 122058140155952) (lf 136904298930377) (lf 136904298930377)) (lf 3244303) (lf 981879282807259180)) (node (node (lf 170432221462550) (lf 138001461477438) (lf 170432221462550) (lf 170432221462550)) (lf 15772442819) (lf 3244369) (lf 136351925076026))))) (node (node (node (node (node (lf 548883) (lf 8265042170506912530496) (lf 548883) (lf 548883)) (node (lf 1414197357364863018) (lf 134706147819630) (lf 1414197357364863018) (lf 1414197357364863018)) (lf 59930430971941) (lf 3424597)) (node (node (lf 14161240211) (lf 8486529211176512684116) (lf 14161240211) (lf 14161240211)) (node (lf 56630687948871) (lf 122058541875208) (lf 56630687948871) (lf 56630687948871)) (lf 131407411962059) (lf 3506559)) (node (node (lf 103914386137229) (lf 128658162139236) (lf 103914386137229) (lf 103914386137229)) (node (lf 15101206729) (lf 6494001601647080685604) (lf 15101206729) (lf 15101206729)) (lf 141303956185305) (lf 105563585773596)) (node (node (lf 58827831877675) (lf 134705073799190) (lf 58827831877675) (lf 58827831877675)) (node (lf 1794139) (lf 972874282441408560) (lf 1794139) (lf 1794139)) (lf 3162391) (lf 11543429164))) (node (node (node (lf 4630618117) (lf 8634085138372831739968) (lf 4630618117) (lf 4630618117)) (node (lf 12684992669) (lf 1103509466014089296) (lf 12684992669) (lf 12684992669)) (lf 57731273252903) (lf 3375457)) (node (node (lf 10256777031044682629126) (lf 14630469718) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 44535120453641) (lf 828747003226963980) (lf 44535120453641) (lf 44535120453641)) (lf 15906676909) (lf 1053936877918584843)) (node (node (lf 12953329821) (lf 134700106678280) (lf 12953329821) (lf 12953329821)) (node (lf 14698569875) (lf 1071957877390688292) (lf 14698569875) (lf 14698569875)) (lf 2056379) (lf 9150566931048665137180)) (node (node (lf 26941055082509) (lf 134705073881120) (lf 26941055082509) (lf 26941055082509)) (node (lf 1126020317460381850) (lf 118759604551748) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3359011) (lf 9150611975841031946284))) (node (node (node (lf 1155085) (lf 8634031099575349706824) (lf 1155085) (lf 1155085)) (node (lf 141300197744825) (lf 122056528363528) (lf 141300197744825) (lf 141300197744825)) (lf 8781695141208057757862) (lf 3506539)) (node (node (lf 118759605141654) (lf 1032278) (lf 118759605141654) (lf 118759605141654)) (node (lf 128107668906183) (lf 999910177346502668) (lf 128107668906183) (lf 128107668906183)) (lf 2056439) (lf 116554004594699)) (node (node (lf 8338730055520019054755) (lf 134704133701640) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1098997070630109332) (lf 999895885439959078) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 14093884496544902529086) (lf 7084387488397454164012)) (node (node (lf 8707709974640019669132) (lf 1130500274633703462) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1585320401323098144) (lf 8781695118660283990078) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3408183) (lf 105565599039546))) (node (node (node (lf 5435957257) (lf 13422805064) (lf 5435957257) (lf 5435957257)) (node (lf 5033730115) (lf 96761587040264) (lf 5033730115) (lf 5033730115)) (lf 128108608659657) (lf 3506553)) (node (node (lf 1286173) (lf 14630764634) (lf 1286173) (lf 1286173)) (node (lf 15906513037) (lf 828759098526138390) (lf 15906513037) (lf 15906513037)) (lf 8121147479) (lf 15704342539)) (node (node (lf 15503515811) (lf 1103473178103300116) (lf 15503515811) (lf 15503515811)) (node (lf 66526963769429) (lf 8781695105466144456742) (lf 66526963769429) (lf 66526963769429)) (lf 3178761) (lf 8633977040986658373676)) (node (node (lf 12886352044) (lf 138001058758704) (lf 12886352044) (lf 12886352044)) (node (lf 7181475939) (lf 1071978770393317446) (lf 7181475939) (lf 7181475939)) (lf 3227973) (lf 123157785346106)))) (node (node (node (node (lf 1335429) (lf 8265096213702441074752) (lf 1335429) (lf 1335429)) (node (lf 105016045559963) (lf 134704133701700) (lf 105016045559963) (lf 105016045559963)) (lf 13134550210374361710628) (lf 3408215)) (node (node (lf 5704425491) (lf 1026937271729553492) (lf 5704425491) (lf 5704425491)) (node (lf 13423403202) (lf 118753161936904) (lf 13423403202) (lf 13423403202)) (lf 9224444023324234301610) (lf 85767678558219)) (node (node (lf 846764701413179532) (lf 15301853284) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 6107603027) (lf 828759099465662500) (lf 6107603027) (lf 6107603027)) (lf 9445854497302812360920) (lf 8412670146501176623132)) (node (node (lf 12550774955) (lf 1130496975293464602) (lf 12550774955) (lf 12550774955)) (node (lf 50033349713947) (lf 8560226095687728234544) (lf 50033349713947) (lf 50033349713947)) (lf 3195163) (lf 8634058105779951190060))) (node (node (node (lf 10000375941) (lf 125357211287616) (lf 10000375941) (lf 10000375941)) (node (lf 69823350956091) (lf 134705745477736) (lf 69823350956091) (lf 69823350956091)) (lf 108203214782563847118798886) (lf 3514795)) (node (node (lf 14563860629) (lf 15033172054) (lf 14563860629) (lf 14563860629)) (node (lf 48933703852101) (lf 828753600296828940) (lf 48933703852101) (lf 48933703852101)) (lf 16040943847) (lf 900822184887795723)) (node (node (lf 123158188531868) (lf 134700912082952) (lf 123158188531868) (lf 123158188531868)) (node (lf 51132995625029) (lf 8560181053094384680996) (lf 51132995625029) (lf 51132995625029)) (lf 208915397443676) (lf 1008892086894460956)) (node (node (lf 11068532859376786243596) (lf 792723702625468452) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6510321749) (lf 1044943977549987910) (lf 6510321749) (lf 6510321749)) (lf 3195179) (lf 128654404042796))) (node (node (node (lf 95118293049477) (lf 119860189937736) (lf 95118293049477) (lf 95118293049477)) (node (lf 106115557105825) (lf 855774093314916360) (lf 106115557105825) (lf 106115557105825)) (lf 1908841) (lf 3482023)) (node (node (lf 85231410240267290920763402) (lf 123159932829786) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 127557845983430) (lf 828753600833699860) (lf 127557845983430) (lf 127557845983430)) (lf 2056419) (lf 119852807929867)) (node (node (lf 6778363941) (lf 16846143496) (lf 6778363941) (lf 6778363941)) (node (lf 48934106587207) (lf 891813892429758502) (lf 48934106587207) (lf 48934106587207)) (lf 17249018049) (lf 102266124582956)) (node (node (lf 1564849) (lf 1103490771497566246) (lf 1564849) (lf 1564849)) (node (lf 123710025113761) (lf 122059347279940) (lf 123710025113761) (lf 123710025113761)) (lf 3391803) (lf 109963645616186))) (node (node (node (lf 1543675923) (lf 14227783764) (lf 1543675923) (lf 1543675923)) (node (lf 14161600707) (lf 122057602236424) (lf 14161600707) (lf 14161600707)) (lf 136355080093924) (lf 3375485)) (node (node (lf 15944730714125) (lf 1026943868799320160) (lf 15944730714125) (lf 15944730714125)) (node (lf 15839395980) (lf 999903580947726358) (lf 15839395980) (lf 15839395980)) (lf 1040503) (lf 7822194192156302082076)) (node (node (lf 7046750245) (lf 138001058529300) (lf 7046750245) (lf 7046750245)) (node (lf 12691900407449987481672) (lf 1044928579018194986) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3326217) (lf 8265096202707324796972)) (node (node (lf 2523172) (lf 1103496269726875696) (lf 2523172) (lf 2523172)) (lf 15504023779) (lf 3260743) (lf 1026922978078392378)))) (node (node (node (node (lf 1597603) (lf 954868682575216704) (lf 1597603) (lf 1597603)) (node (lf 9224227824150620029082) (lf 1103496271203270726) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1099008067021611234) (lf 3277145)) (node (node (lf 14295408787) (lf 9150639019429028773972) (lf 14295408787) (lf 14295408787)) (node (lf 15436669122) (lf 122059078811656) (lf 15436669122) (lf 15436669122)) (lf 7315742821) (lf 10469212171)) (node (node (lf 2080595991) (lf 136354877866086) (lf 2080595991) (lf 2080595991)) (node (lf 5839151171) (lf 7969786163542802956324) (lf 5839151171) (lf 5839151171)) (lf 9445854496202495295672) (lf 981870486714236956)) (node (node (lf 129205167038635) (lf 1130512368456482842) (lf 129205167038635) (lf 129205167038635)) (node (lf 104576584816600607743361050) (lf 891817192172601406) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3391773) (lf 8412724198492798189612))) (node (node (node (lf 188423) (lf 1035933475868033088) (lf 188423) (lf 188423)) (node (lf 8523341855) (lf 122055186022408) (lf 8523341855) (lf 8523341855)) (lf 131407277777095) (lf 3539301)) (node (node (lf 12416458901) (lf 125352782102614) (lf 12416458901) (lf 12416458901)) (node (lf 48933166948361) (lf 999895883695128588) (lf 48933166948361) (lf 48933166948361)) (lf 974931) (lf 1026922976333217803)) (node (node (lf 2886000675) (lf 134701583253512) (lf 2886000675) (lf 2886000675)) (node (lf 51133264076821) (lf 8560262117887677497380) (lf 51133264076821) (lf 51133264076821)) (lf 2105589) (lf 9150611967044938924060)) (node (node (lf 97318390243469) (lf 134701180813348) (lf 97318390243469) (lf 97318390243469)) (node (lf 15034212570) (lf 1044949475108126800) (lf 15034212570) (lf 15034212570)) (lf 3522861) (lf 11543756844))) (node (node (node (lf 94568470126724) (lf 8486529204579442917448) (lf 94568470126724) (lf 94568470126724)) (node (lf 7121298999747529801888) (lf 855775192826560520) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 66527500755017) (lf 3506547)) (node (node (lf 120407060603027) (lf 9150612001129799385178) (lf 120407060603027) (lf 120407060603027)) (node (lf 12175256455500754599946) (lf 828759098391920660) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1728691) (lf 1053962166686400523)) (node (node (lf 125905692565667) (lf 1103473177566429196) (lf 125905692565667) (lf 125905692565667)) (node (lf 1777753) (lf 122058140074022) (lf 1777753) (lf 1777753)) (lf 3227907) (lf 864785692227010604)) (node (node (lf 1958059) (lf 1103500667102363686) (lf 1958059) (lf 1958059)) (node (lf 141302345375905) (lf 122060286918724) (lf 141302345375905) (lf 141302345375905)) (lf 3522875) (lf 116560715481146))) (node (node (node (lf 10134659219) (lf 8634058127770183745620) (lf 10134659219) (lf 10134659219)) (node (lf 1017928978064261315) (lf 108863999754248) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 1925227) (lf 3473789)) (node (node (lf 10478164982626875768844) (lf 128657893703776) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 5302214727) (lf 999903581216161818) (lf 5302214727) (lf 5302214727)) (lf 16712130791) (lf 7084387479601361141788)) (node (node (lf 3288637449) (lf 1130531059751780372) (lf 3288637449) (lf 3288637449)) (node (lf 136903762026697) (lf 891813893100847152) (lf 136903762026697) (lf 136903762026697)) (lf 3326221) (lf 116559775957036)) (node (node (lf 4228177943) (lf 1103509463866605616) (lf 4228177943) (lf 4228177943)) (lf 15772475619) (lf 3342667) (lf 128655343566906)))) (node (node (node (node (lf 1409359877) (lf 119859653066816) (lf 1409359877) (lf 1409359877)) (node (lf 12685107373) (lf 1103509465343000646) (lf 12685107373) (lf 12685107373)) (lf 1099008067021611172) (lf 3490139)) (node (node (lf 14295408773) (lf 1117009264277127252) (lf 14295408773) (lf 14295408773)) (node (lf 57729259987013) (lf 122060286918664) (lf 57729259987013) (lf 57729259987013)) (lf 15906726117) (lf 94563771711499)) (node (node (lf 53330676293661) (lf 1117021358905032810) (lf 53330676293661) (lf 53330676293661)) (node (lf 14698586323) (lf 936849888569327652) (lf 14698586323) (lf 14698586323)) (lf 1007707) (lf 85770363387932)) (node (node (lf 1053944578930204834) (lf 1130534358689366042) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 120410684874907) (lf 1044939579503476798) (lf 120410684874907) (lf 120410684874907)) (lf 3178785) (lf 9150593961442522431532))) (node (node (node (lf 106507) (lf 12885934144) (lf 106507) (lf 106507)) (node (lf 175926223028272) (lf 1044916484389896200) (lf 175926223028272) (lf 175926223028272)) (lf 131407143526599) (lf 3539303)) (node (node (lf 101165808402580) (lf 15704342614) (lf 101165808402580) (lf 101165808402580)) (node (lf 57729796874249) (lf 1044936278015803404) (lf 57729796874249) (lf 57729796874249)) (lf 2056437) (lf 1008911876090232843)) (node (node (lf 12013838499) (lf 134702925594632) (lf 12013838499) (lf 12013838499)) (node (lf 12544200349672429731860) (lf 828759099599880230) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 2007229) (lf 128653330300956)) (node (node (lf 6936768500368374268044) (lf 1044925281758674980) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1827034) (lf 1071984267011932264) (lf 1827034) (lf 1827034)) (lf 3473717) (lf 8265006138411358617658))) (node (node (node (lf 2214731789) (lf 1035937873914544200) (lf 2214731789) (lf 2214731789)) (node (lf 9445602264933327044768) (lf 1044926379994693640) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 8121032805) (lf 3408249)) (node (node (lf 119857237680274) (lf 128657491050586) (lf 119857237680274) (lf 119857237680274)) (node (lf 15772377291) (lf 122055723352084) (lf 15772377291) (lf 15772377291)) (lf 2007253) (lf 123153758814219)) (node (node (lf 125355399856260) (lf 1130514566540247052) (lf 125355399856260) (lf 125355399856260)) (node (lf 53332287348809) (lf 8560181054193896308774) (lf 53332287348809) (lf 53332287348809)) (lf 3416479) (lf 8633941012189639344172)) (node (node (lf 1071961176731369638) (lf 1103478677137915946) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1153045214564843680) (lf 8560226107782356140102) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3440961) (lf 12482953274))) (node (node (node (lf 10403111059) (lf 8412724220483030745172) (lf 10403111059) (lf 10403111059)) (node (lf 11953940559313576148996) (lf 130854232637448) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 61030076604459) (lf 3383707)) (node (node (lf 103914386186389) (lf 15033417824) (lf 103914386186389) (lf 103914386186389)) (node (lf 53331750412361) (lf 8560036935707285307424) (lf 53331750412361) (lf 53331750412361)) (lf 206716307161192) (lf 837755301054070812)) (node (node (lf 1333122667527847972) (lf 138001058545686) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 15101272265) (lf 1044936280431722544) (lf 15101272265) (lf 15101272265)) (lf 3260687) (lf 1008900880974135340)) (node (node (lf 16711688377) (lf 16443179076) (lf 16711688377) (lf 16711688377)) (lf 15772442787) (lf 3342673) (lf 12483280954))))) (node (node (node (node (node (lf 548899) (lf 109964048269376) (lf 548899) (lf 548899)) (node (lf 1414197357364863002) (lf 1130522266477199422) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 57731139018789) (lf 3490133)) (node (node (lf 7748434236364146507923) (lf 8634103163766457532500) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 98530627489893313900199942) (lf 1044939574134423560) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 129207851638955) (lf 3539327)) (node (node (lf 846764701413228692) (lf 9150639028225121796196) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15034097864) (lf 828753601907441700) (lf 15034097864) (lf 15034097864)) (lf 141303956185273) (lf 864776898818342940)) (node (node (lf 10994520700901422022666) (lf 138003608682518) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 51133398278219) (lf 7969885249331675054128) (lf 51133398278219) (lf 51133398278219)) (lf 3227927) (lf 1116987273641639980))) (node (node (node (lf 2483200005) (lf 123158187999296) (lf 2483200005) (lf 2483200005)) (node (lf 864795044787617948) (lf 1103512764549021776) (lf 864795044787617948) (lf 864795044787617948)) (lf 56631493189671) (lf 3408225)) (node (node (lf 1237138) (lf 1117012562409111638) (lf 1237138) (lf 1237138)) (node (lf 57730333745223) (lf 7010456379322219577356) (lf 57730333745223) (lf 57730333745223)) (lf 1941677) (lf 11543085067)) (node (node (lf 15100813469) (lf 134700240912392) (lf 15100813469) (lf 15100813469)) (node (lf 981901281160872082) (lf 8560145024297365651492) (lf 981901281160872082) (lf 981901281160872082)) (lf 1007725) (lf 8412724189696705167388)) (node (node (lf 11068262641749675245580) (lf 1103509462792863776) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6510321755) (lf 127555697705028) (lf 6510321755) (lf 6510321755)) (lf 3408169) (lf 1026915281496997932))) (node (node (node (lf 80999653353768227677749252) (lf 116561655005256) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106115691323553) (lf 747687700647411720) (lf 106115691323553) (lf 106115691323553)) (lf 9076843046387410583718) (lf 3539307)) (node (node (lf 118759605141652) (lf 136347898544214) (lf 118759605141652) (lf 118759605141652)) (node (lf 128107668971721) (lf 1071978766501003276) (lf 128107668971721) (lf 128107668971721)) (lf 2023651) (lf 981901273039798283)) (node (node (lf 1351717) (lf 134704670638088) (lf 1351717) (lf 1351717)) (node (lf 1098997070630109332) (lf 8560081975002093977638) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1720444884832141374) (lf 7822257251347178405932)) (node (node (lf 8707709976289488437388) (lf 134702523793446) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12986944727638820388896) (lf 936857579513495620) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3424567) (lf 9150449853951027707962))) (node (node (node (lf 3288604689) (lf 981901273039814740) (lf 3288604689) (lf 3288604689)) (node (lf 5570601027) (lf 891809487940616200) (lf 5570601027) (lf 5570601027)) (lf 136904835915977) (lf 3539321)) (node (node (lf 18143888236565) (lf 8486529217773582450784) (lf 18143888236565) (lf 18143888236565)) (node (lf 15839396042) (lf 855785094336987158) (lf 15839396042) (lf 15839396042)) (lf 991351) (lf 16643981323)) (node (node (lf 15436406946) (lf 1130494775867523092) (lf 15436406946) (lf 15436406946)) (node (lf 66526426865737) (lf 828759099868315690) (lf 66526426865737) (lf 66526426865737)) (lf 3211529) (lf 109962706092076)) (node (node (lf 12550824099) (lf 1103486374122078256) (lf 12550824099) (lf 12550824099)) (node (lf 6778806339) (lf 8560262142076933308496) (lf 6778806339) (lf 6778806339)) (lf 3342661) (lf 1008908579568877626)))) (node (node (node (node (lf 1597573) (lf 8412670166292385923136) (lf 1597573) (lf 1597573)) (node (lf 105015911211163) (lf 134704670638148) (lf 105015911211163) (lf 105015911211163)) (lf 13134568224772871192612) (lf 3424599)) (node (node (lf 5704491029) (lf 126458065109076) (lf 5704491029) (lf 5704491029)) (node (lf 126457260597442) (lf 127550328700936) (lf 126457260597442) (lf 126457260597442)) (lf 9224435015574619766954) (lf 981870486713761803)) (node (node (lf 2214846491) (lf 1117018060370149476) (lf 2214846491) (lf 2214846491)) (node (lf 5704933443) (lf 7010555471708161441828) (lf 5704933443) (lf 5704933443)) (lf 9445854497302812360888) (lf 8634031075386093895708)) (node (node (lf 15772000427) (lf 134702523695130) (lf 15772000427) (lf 15772000427)) (node (lf 12765696388745191374922) (lf 8560262124484747264048) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3244315) (lf 119858310889516))) (node (node (node (lf 11074117765) (lf 1026926276613275712) (lf 11074117765) (lf 11074117765)) (node (lf 8523358271) (lf 138004683014254) (lf 8523358271) (lf 8523358271)) (lf 108203214755541699262988326) (lf 3391845)) (node (node (lf 12416458903) (lf 1053967664244621398) (lf 12416458903) (lf 12416458903)) (node (lf 57729796874309) (lf 999890386136907788) (lf 57729796874309) (lf 57729796874309)) (lf 16040935654) (lf 954865381221548043)) (node (node (lf 1335331) (lf 134701180551176) (lf 1335331) (lf 1335331)) (node (lf 51132995624981) (lf 999910178957115428) (lf 51132995624981) (lf 51132995624981)) (lf 2105595) (lf 8486529180390187106332)) (node (node (lf 97318390292645) (lf 134702523777060) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510321693) (lf 1071965575314260038) (lf 6510321693) (lf 6510321693)) (lf 3244331) (lf 9150638997438796218412))) (node (node (node (lf 10537246853) (lf 981894678385999944) (lf 10537246853) (lf 10537246853)) (node (lf 106115288670369) (lf 1044925280483049480) (lf 106115288670369) (lf 106115288670369)) (lf 66527500755045) (lf 3359091)) (node (node (lf 85232590831888008332066826) (lf 9150593986731289870426) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 127557846040777) (lf 8560036929110215540756) (lf 127557846040777) (lf 127557846040777)) (lf 2056403) (lf 128649974693899)) (node (node (lf 827429) (lf 134705744510984) (lf 827429) (lf 827429)) (node (lf 48934106488855) (lf 909828290939273254) (lf 48934106488855) (lf 48934106488855)) (lf 17248821441) (lf 9150422824656682041388)) (node (node (lf 1958065) (lf 1130512369261789222) (lf 1958065) (lf 1958065)) (node (lf 141302345490593) (lf 1044946171204288580) (lf 141302345490593) (lf 141302345490593)) (lf 3440955) (lf 900822188511789114))) (node (node (node (lf 1812111379) (lf 1117009263874195540) (lf 1812111379) (lf 1812111379)) (node (lf 15235342531) (lf 1044931877552914440) (lf 15235342531) (lf 15235342531)) (lf 128108541542600) (lf 3391869)) (node (node (lf 18143888187405) (lf 8634112177562782056544) (lf 18143888187405) (lf 18143888187405)) (node (lf 5436465227) (lf 1044917583901917206) (lf 5436465227) (lf 5436465227)) (lf 7986798679) (lf 8412490002516081475612)) (node (node (lf 3288653833) (lf 1103490770289606676) (lf 3288653833) (lf 3288653833)) (node (lf 123709622493385) (lf 8560199070791429079082) (lf 123709622493385) (lf 123709622493385)) (lf 3195149) (lf 8412670155297269645356)) (node (node (lf 2523156) (lf 1103500667773452336) (lf 2523156) (lf 2523156)) (lf 15772459235) (lf 3342663) (lf 8634112156672061128762)))) (node (node (node (node (lf 106663500726404) (lf 1008911876090413120) (lf 106663500726404) (lf 106663500726404)) (node (lf 9224227824150619963546) (lf 1103500669249847366) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 9003074085041039229092) (lf 3359067)) (node (node (lf 117108525670547) (lf 1053958869493825620) (lf 117108525670547) (lf 117108525670547)) (node (lf 1646665) (lf 1044943972181000200) (lf 1646665) (lf 1646665)) (lf 7315742765) (lf 85770362912779)) (node (node (lf 4228112411) (lf 15436071014) (lf 4228112411) (lf 4228112411)) (node (lf 5839151123) (lf 8560081973902582349860) (lf 5839151123) (lf 5839151123)) (lf 2056315) (lf 1026906483659030556)) (node (node (lf 15771984035) (lf 1130514567479771162) (lf 15771984035) (lf 15771984035)) (node (lf 12765696388194831515674) (lf 936853188446388286) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3473693) (lf 8486511174787770613804))) (node (node (node (lf 319495) (lf 128655746220096) (lf 319495) (lf 319495)) (node (lf 12953575611) (lf 747678904554258440) (lf 12953575611) (lf 12953575611)) (lf 131407277777063) (lf 3359079)) (node (node (lf 14563942549) (lf 1053968763756265558) (lf 14563942549) (lf 14563942549)) (node (lf 57729259970569) (lf 855785093665898508) (lf 57729259970569) (lf 57729259970569)) (lf 811091) (lf 12482723851)) (node (node (lf 10699552938607316860963) (lf 134701985955848) (lf 10699552938607316860963) (lf 10699552938607316860963)) (node (lf 48933972254741) (lf 1044957170347343908) (lf 48933972254741) (lf 48933972254741)) (lf 2105581) (lf 1026906485403975708)) (node (node (lf 130304007577765) (lf 1103490771363348516) (lf 130304007577765) (lf 130304007577765)) (node (lf 15034212570) (lf 1071971072872398928) (lf 15034212570) (lf 15034212570)) (lf 3375413) (lf 1116987274044571692))) (node (node (node (lf 253969) (lf 125357748158536) (lf 253969) (lf 253969)) (node (lf 9445602264933595545776) (lf 891803990382395400) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 8121032807) (lf 3539315)) (node (node (lf 120409073885339) (lf 1026940570264436826) (lf 120409073885339) (lf 120409073885339)) (node (lf 12175328513094792527882) (lf 8560081965106489327636) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 9224480056518695862450) (lf 14630469643)) (node (node (lf 125905692565637) (lf 1130494775330652172) (lf 125905692565637) (lf 125905692565637)) (node (lf 53332287348821) (lf 1044936279760633894) (lf 53332287348821) (lf 53332287348821)) (lf 3260675) (lf 8265006130714777223212)) (node (node (lf 1564839) (lf 138003608813606) (lf 1564839) (lf 1564839)) (node (lf 1153045214564909264) (lf 1044953867785797700) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3350935) (lf 954865384040333370))) (node (node (node (lf 10403094675) (lf 119860995244116) (lf 10403094675) (lf 10403094675)) (node (lf 55531042054213) (lf 114361557975048) (lf 55531042054213) (lf 55531042054213)) (lf 61030211084331) (lf 3506557)) (node (node (lf 88521223397525) (lf 9150639026026098540640) (lf 88521223397525) (lf 88521223397525)) (node (lf 7449731147) (lf 7969885237237047148570) (lf 7449731147) (lf 7449731147)) (lf 16645021926) (lf 8412553052910864777244)) (node (node (lf 7046832165) (lf 1130488178931875862) (lf 7046832165) (lf 7046832165)) (node (lf 14564368585) (lf 936849889374634032) (lf 14564368585) (lf 14564368585)) (lf 3162383) (lf 9150539918246993887276)) (node (node (lf 170432221659174) (lf 1103512762401538096) (lf 170432221659174) (lf 170432221659174)) (lf 15504007363) (lf 3178833) (lf 9150639005135377612858)))) (node (node (node (node (lf 2483101701) (lf 981890280339488832) (lf 2483101701) (lf 2483101701)) (node (lf 12685107357) (lf 138003609108554) (lf 12685107357) (lf 12685107357)) (lf 1892455) (lf 3539291)) (node (node (lf 117108525670533) (lf 1008926169741606998) (lf 117108525670533) (lf 117108525670533)) (node (lf 40136939708425) (lf 1044953867785797640) (lf 40136939708425) (lf 40136939708425)) (lf 1941739) (lf 981879282806915083)) (node (node (lf 10625612834976808796176) (lf 16644030584) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14295916739) (lf 972878685588357156) (lf 14295916739) (lf 14295916739)) (lf 1007675) (lf 8265123215508996046876)) (node (node (lf 1417261) (lf 1130494776672829472) (lf 1417261) (lf 1417261)) (node (lf 1126021967331868874) (lf 1071961177267748926) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3211553) (lf 8486529189186280128556))) (node (node (node (lf 221195) (lf 1116998269160849472) (lf 221195) (lf 221195)) (node (lf 175926223028256) (lf 101165136265224) (lf 175926223028256) (lf 175926223028256)) (lf 135805726941383) (lf 3359083)) (node (node (lf 118757994446996) (lf 1117021358502264918) (lf 118757994446996) (lf 118757994446996)) (node (lf 57730333745161) (lf 1071957875780075532) (lf 57730333745161) (lf 57730333745161)) (lf 2007267) (lf 12885426187)) (node (node (lf 15235063971) (lf 16442228744) (lf 15235063971) (lf 15235063971)) (node (lf 12544200348022960848916) (lf 7010555472807673069606) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1941693) (lf 9150638988642703196188)) (node (node (lf 8707709976289488486564) (lf 1103512761596231716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1843297) (lf 891817184522174526) (lf 1843297) (lf 1843297)) (lf 3506485) (lf 8412580091001303466042))) (node (node (node (lf 5435957261) (lf 128656283091016) (lf 5435957261) (lf 5435957261)) (node (lf 9445602263833815416992) (lf 1044928579017981960) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 7047258185) (lf 3424633)) (node (node (lf 119859250954395) (lf 9150639022727563657306) (lf 119859250954395) (lf 119859250954395)) (node (lf 128657491845314) (lf 999883789738131478) (lf 128657491845314) (lf 128657491845314)) (lf 2023543) (lf 15301640199)) (node (node (lf 1026915284114751620) (lf 138003608600588) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 66526963769431) (lf 8560262118987189125158) (lf 66526963769431) (lf 66526963769431)) (lf 3449251) (lf 105564659515436)) (node (node (lf 1450033) (lf 1130514568553513002) (lf 1450033) (lf 1450033)) (node (lf 1153045214162190496) (lf 999917877820325958) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3522881) (lf 8634058113476532584506))) (node (node (node (lf 12013723795) (lf 8634085149367948017748) (lf 12013723795) (lf 12013723795)) (node (lf 1630279) (lf 104458168549384) (lf 1630279) (lf 1630279)) (lf 109412288176133265261609002) (lf 3408255)) (node (node (lf 103914386186381) (lf 8634112179761805312100) (lf 103914386186381) (lf 103914386186381)) (node (lf 53331750363153) (lf 999895885037305888) (lf 53331750363153) (lf 53331750363153)) (lf 206716307161176) (lf 7822284264148849655836)) (node (node (lf 1333122666856742920) (lf 1130507970141470742) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 16711950553) (lf 1071957878195994672) (lf 16711950553) (lf 16711950553)) (lf 3195157) (lf 1026915279752052780)) (node (node (lf 16644571321) (lf 134703463465030) (lf 16644571321) (lf 16644571321)) (lf 1876069) (lf 3277139) (lf 1116994970625966138))))))
set_option maxRecDepth 524288 in
private def p22589 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f0e0f082408c3308b411e45cd8cfe170e33885cc8b7306d4646453382560f7a0fac65f0bb9048e091853303e916ae27e85a98a5a1974338866e8a6708cc290891a8a2f16f425ec64d0b510d16029810c83eb048c4e787c3045207d428b8977068a14cc29780ab015209621a2c5170246273c3e1852312c626641db85250a4212f426785ab0fa60dcc1a245ab8a661484292812b020e023c37c45178a4a148c06f85ab03ea05842908525182e13b425e84cf0a2e0d142dc87db0fed16e62918371076e261a28bc16103ea14842928c1709da048c4e787c30a2e25f409281fd0fee16e41aa80be8b7313fc32e89290ce205ac64845178a4a14843e981f50a42149460b84ed0246273c3e181fb12fa170c0fe867d0fee196c3e584fe83eb14842928c1709da148c3ef8123139e1f0c114851703ea16e40fe87f70fb61f4c18683a90f9613fc32e86710c320e423edc5230a4214943ef84bd0a2e133c1a2835506e61f6c27f87e3062619742e58bfe8b7314cc291852f0a4a26444e2825883eb14842928123139e1f0c29181f50fee07f44bc899083eb048c290852503ea305c27689cf0f8608a429985230a5e16e43e587d3013602540708991131602d40e5825a8f971494290835b0fb516e627f855d8cba19c42dc8531811207ba091c55d024625fc4c985230a4a148405185ab01be12f42678531140e0d143e987cb0fc6049c05f47cb8a4214941ab87da8a63148c4fd8531076e2822298c5210a4a0dfc1be81ff0fee1f2c2308c6e8247075c0e681230a6227244f281691365048e292855d0a4208e40e681db03ae1334262812302c61fbc221844d18df14842928c1703fa1fdc62acc110cf719ec32d4c1189c213f2298cc79132207345fe8c810022002c2988158938b049406f4123824627124e0c67f0b9719c430c455d8aba145c628867f0ce217344ab455d8a2e14842e5891d09ce15722e5c521138220e428b82070b9619f42db81fd13f6075c0e689c9182227924e0c5211236145c10385cf0cc2171c2e5867d0b6e27046178c1182d207b232fc6610cbd25fe4c9816112fd25f64be816113212746308862d0d09180e3388602939f08ec4e7822f182d1f0e29085250f86273e290822b046620e24e0c957047a31542e5454789d6151a0cec5210a4a06744cfc01117f925e603b80e292cf304429649578466081a33dc67d0cf631822bfc57f0cd6159a499c30d180d16ae03b8bfc8b3b04e40ac45698cd216aa2a9c6590ad1048e63781d70a4a273c64d855302460584639898b0472267c11d810f015624cc4b3803301ce31f2091c1d70aa6326c63785230a4225e40918111022a267c4c58bfd1902074c009853112ae270416f81a113a211f43d645538082074c4e0412383ae25e401a8c6f139e149402c85770aa616740918c71133d048e2928523047208ec09183bf076e275a4e7c5230a420bdc17c89d1184e273a64dc063126532660f68c45040d325e33e85ca992b07b4649cc5f09f932462dc81ec8adf19ac2b74c07897214b4603864e8ac7158c2a34c8f990e288a646c02f00a9322e2bd8058991319642f54c878a460ef22c3c6590b0d32162c386590af5320e0808c688b0b19a42c24c6b80b231ac2b245918c961642640c0f918f531be2918c6e98ff19ac2c645318a6614c40e981c28bd319a42f44c7d823e0164635859c98f7149429180de98f314cc2978525047231de0e6825e98eb167c335857e8c8319c432041618a4a148c636415b82b600340b04c738a4a31c6121823898df0ef45174c6d80fa038a635c6690aed31a6016805498cf2fec27d4c65801e00540ac454589d215142b1c67b0ac619b6336852c97fb149429180e28b9313845fe434389ba0d0a2b0c5610b91157610385cb0b9a158c2ae85b70cb617140f684fd02da07da622cc450b95050e0a0814309ad318e26c837508ce1432630c4e1188d30fe61f85ca98bf197462ec6710b71157e32f855f0bba08f262dc1df047917de2a985f706053166277828106a1315e09f801698ab158c2ec4c538c0a0cf2628c4ed0a8d313e11f81f90bb2313633e85c298970f0c30186710c4d312604d8106988f14642a34c458cfa16da610c1ef0b7714b461085ba9887058c0fb46538ca612e2302c6610c09310630e862d0ba5185e33e8616987f19f432d4c3d82520f7a61dc55f0b8e07e261cc4b90c361984329460b8cfa182a61bc6610b7530d625182e698670f0c32f86610c5130c626d8342985f13b411781f6985b0c2c19d4c2b827a04ec6124c29842a074c6124c2784d60b7a28ac54b0a290866292821d0431309629282188b1308842a044398c961622219c4330872135a611c4110c6314b43188c218cc219ca09fc13d027e135a60fc4f50a2530761bd85149837136428a4c19879a0c1a60bc5210a4a1fe260ac47308de13d4288852f09ad0f561ea854098270f341dc4c118ce6157c2dd81ec981f08942a04c0d84461502605c38f181314b430b8c078cfa19b2602c4fd0816300e32e862f8ce218ba260c4cf09823006253854097ff0e9c1c84bfd89fa15145fdc65b17f319f433d4bf797ee22041ad88ac97ef0d7c1b2886c97eb11841b4850097e7139c27f4bf1863e0c8400b4bef8a3e08ac1024bed874e2fae28e8313071d20165f5835f06c220125f5c80306d2205a5f4c16302f9) (ReplayFast.packedGroup 6 0x32de0fe8510996b097c659c1cd04b132c628684c7082d32be2e081ec995b181c3274cab874e0f12654c31d068d329e24a8c00994b0c741a44ca3845a0822650c6210c7e120264fcc3703dd32760ca8218990b0d6c642833c99370fbc2444c9982520962648c6270785321e06b83a0990b181c33284fe98a7314c30d4c8189c213fa63ec65d09fd31e61f983f1002d03c61d780f098e70d9419e8089021a0bb408d82fb078d31c610e85408adf0ea42b74c6f811e03ca631c5b5035531460ca848a985702e40834c298a5a12c427f4c1f8cda325c1054c1d8b5213ea60bc19504253006021804115bd2ffe2d484fe81e300fc01e811d01e12bd608d825895db197c27f4adf87ca12022b7c30d0729047e0058158808f047c2b78046945f00c40ae4a23945e04545114a2f95ea046408b8ade9447045c5764a1f89b6057250dc3f5091115ee010829f051215ec01d4979894e0baa025c05f004a012a4abc49d12ad10fe1fe8978887b0e141da4079802601e403d8295087a10fc26b426f84de09b426b4a1194220936129824d0a81284602981e494130c341c7424b849615024f9c01b056227ca503c49f091d27ee1f7841493e724a401d49e587c6103a2cfcc7f0b3e047a4f0c263050d275e03a80a6932301242b7c56f0b3d25fe1c28c1292af0fbc24749298ace15bc024467d83da19e662282048cef07b462e85db047906ee21c8556837306ec0dc85408ceb0cdc0484673985605622c1c09102bf160c2ab413f827e057a338c55b0b6d07061318288837b070429f81bc8207040c02a466f893e1502335c4a1038519a60fb8c4d0b6d158e28c8562830f01040c340d180ca0342330c03d1251172628c85c88cb314946144657807a264232ac51f1931194e28f89568c9b1464628464b89b2307201dc0330075120e28d84828903146c240447f8a3611fa1cbc51d072d0e4e28e8392871f14741c740cd807e0332025c03d0095033e01f80ce851700e4145428980720a22023c03d008d0b5e02182d6850f00e414340a5806a029216ac04305a9012601e80488a8714642a142058a3e08121cac51d07290e4628e83908c9314745ff420b8a3e082a104c51f0411081e28f82068a9314642a446438cc2194a307c6610c1d171e33085c68c5b19c432445958ce216522aac6590aa9160632c85808bc319a44bf45df8bc2177a2eac5e10ba917062f085c08b6b17842da459b8bc2166a315c62d0c551876316861c8c2318b430846078c5a181a2ccc62d0b3118fe32686428c77193431d46338c9a18ca2adc67d0ab504de33e81368c6f19f431f45fd8cfa18da2ebc5d70bf9179e2eb85e68637192c18d46158c9618522d1c64b0b45178e33585e28a5b19e4296464f8cee14b2324c66f0a59188633a852c8bff19cc29644b98cae12e22d2c6550971156e32784b88937192424d43b38c420eca18dc5ff063504de2d281368013156c00445598ab200222abc557001115562aa80089333043c4cc47e38a3a1f8a2a3c5190a8d273e27a8c628a2b136428a49c589b2307a20bc4db082d122e290848a842b149410a450d89b214321d0c5230741123e290848e8747148c1d143a58a460e921cfc523073d105626d8414883b136c20e441989b6106220dc4db08350d2e26e834a868f13741a3434989ba0d22246c52109191246290849089131484244450f89b2143a289c4d90a25144626c8510842f149410b42138a4a084a4a4c26b0519001e00389489283001c4a04951800e25424d9c4a30a8109d61f88274933300fc03780e7019925e61fd801692bf16f42d9c64d0b65253625381be9277153c1108c0084bb129c173425584ba14e412a45f58bae17d22c5c6690b151bd6003893a8afb053c602438d8f8a08cc41e438b871a0e2c60340598afa0162311c37d07bd17c600880a68bd708bc37a45ad800e321c4a645838c96160a003c0070a42148c29285f10b1b038c091c01305bd001e2f585ad03a2321c003858d024517c60038c87133117ae0ec85ad8a460ef44eb816f13e6148c1de80070a4614842d682df00262ff44cc45ad839e001c09181c90b1b25e44f0457b8bd215922bcc66b0be1062602c8c85014904d6291852105bd03461588300800f321c4af80070af204d4068803f022e080c0c440d180b601940684189945e06242908523184e286c17c857b0a4214943fe84ab0fe915ee01980590af619642f5828904c628422bcc9e103a226ca0c4c5210a46309c50d829f1421001e4af8a2f143e001c03189f3039a28240e489e108fa080c29085250fe9001e50f8007026b282409a81d713ad04d60e68622800f257c51782f7007e00cc08b80590af219ac2c685ad0be204d40e8800713c104d64af8a2f05ee00fc08b803300b215e433585ad13ae26cc4f0847d040604d40c449b393ae0724311499388f6301a2fbc4f3180d15de02c85f70aed264600d804a930f154c2d7495f839e07644f9816f13ad03464af82e11445001e00380d085a7154c2fd40d188fa0b5a003c203000a001c06882d3031125fe2bb80588ca319c432884b892fb0b041834979945e11f450f462382de27ca2d8c6230b61179632c85e492ef04ec0e145ef8bae17ba4b1c02f036204ec0ac49298066016c023803b0fdf154c2b841878406061a3f1c3a706260e423edc041030d1f2e5fe80770219)) (q (ReplayFast.packedGroup 6 0x1072648c5cb192138b6064820a9c570d9463985009c530c2c3214e2789b2152c2a04e2586be21a256fc49515bd388e04483449c4313b411785489c3f0224064810a98e7197433286030c5631ca706c51b07d6138c3288e0c9c3b0c2c4524e1b8a3e308270cc1ef18be30426eccdd90d01385e189886c90a30d941b388509c2b0d6c1b3884a9c2719c40f74e1180fa0372707ccff0679383632e84fc9c1719742804e0788c60fb47034e09811e1ce269bc4631a6d381e27a84409c0b1cf404788929c0716dc0f64e018956216a6ffc4ab11e137f6255888e9bf7112432e4df7811e37da6fcc33b06a20a641e14df7823a07bc2ee82409beb1254602457d88ba15f20fac24103ea13f2642c30b190937ce24a88209be307cc6f7cc370c3537b6007815c9bd712ec2a040c7818e0312661c4d9198537a61058c4503d9379e140842a9bcb0fac25584829bc708b43ee4de18c1e0d426efc30506f60f5a642c08f09ca32126eec08f1b1f363c5f94ddb82ae106a6ecc65f1821375e3a0808f11313756316865d1821373e11686549b730b0c225846c9b5f01dc0504d9d892a1cca6abc49511d1269651483c1134934e624a88889943146c24a83e5194134be2d4850099d714946ab4bfb89da2fea666c4571a71216617d8858998b12846d74251855609425f0cd9d17c127ce0938cc4889f113c675439786260e5a1c9c3a70725017e02f89f28cc3006c3304c278282059a4cec2ef1b71103e24a840e932f07f46974995845e19324c6c3ad1999192e2a5864a931700fc29085230086265c6138995008226340e8898b03aa267426684c51b9d326e24e8c9a9ba7035c1d14dd1807e01041054dcf8852112c3714dcd83be096a631c36f07ad300625186e1092600f402084a7093e1b943538c0102a2318c3234dcb8a6e371a6e4c3710a21371e1a184c90a21371627585429b87114c0a68499199d3706008800b02b936fe09c816693af0fbc24e8416818f275c0634ce98062028242cc2a5179521560478cc6873321646748854810b02141cc4dbd863a0e826ddc3f9002d319e2708c670a8536e613282d49b6f02141ce80e29b6b0e6c1dc4db3893e0fec16d84889b63052c0a786ee9b5f06540df4dad87520c3419d4ce199c20f1a6d5c39b01b936a60ac841a808f01740234da782de2d725e5cbcb05620adc5ee4bcb978e0af45e54a0b856e282a6d2c4151b1b13441a443d187a20b942a0425185463632125c2510495368e0c28bee9b4317040f94d9f9b3e29d415a8ba09b3f0aa414d8a72854f0a9c1598a8897c32f845e482bf17952f8615a82b717c1367614f82ab05522f5a6cdcb5f02de2e3a6cccd1108210a86150829b1515365e54b829b151d36564a1829b127d324e64981ee9a0b0ea46824d93894611ca6c8c16b1639363e32e8c5d03dd00062f68c890872322c00080a482ff16f425e817e9b1b0a745454d8b87ca12542054d6187da105a52ecd6114b93626239847107da106a224cc5d03e5111622484c70889361e14f8ba29b0b13842a14d8385ba12226c0c4a700a60bb26bfc26905a935f60a781ec9af70a645394d799ade29d26bbc11b01792b5e10f8ad69aeb008401d827d0bc6159a693c4991a4d35ce1858c589ae30e9c2b14d6f854a0ac45d0457b84c615ea6b6c67103d935ae68881ec9ad3178c13d4d67845e19346b2c23d1ac7177c3434d6182d229ba1a2c22506892b5e06b810694732b5c51c81731595357e0b7816b161935760b78b74989f045408b8c4e9ab7134426a81449ab317942f943998732038a6abc0551aab087c2a0427384e6135a6a9c081014d3546018841a9a9f04ac05f4d4d8a4a086c2a045898a9e16226a5c295059935261ba834288130f942044d47896a340a6a2c4e109f5331e1d68cc69a870b741754d2b87da34aa6a0c3a7071d34fe11284a700a6070a69ec22f047d34ee5298b4b053e2d3269cc16316ad34de1f684149a6b13d4699c54d0a1d34c604481f09a5f15341bc85109a5b0dfc2884d2b88ca1052694c4f107d6301a558c1a51561349e0a684109a4b33841e24d238932348629685c11a39347e18283de9a3b05440f64d1b8952152268cc1ef0b82199c27f4d17894a136c2a04c05829e0f9422e8c049a2b0dbc1a14d138816344631985bc9a1f022408545c984661722686c4db1365342e27f8d0999da1972683c3e508153416186833c9a070cf4680c1ef19ff17043044c1f8a3e307a67ec51f0c5907e627381f899f7170c2e24c3b98761a020fcc1f909fe1fbe2b086668caf006c01d87ef0cad33e6092825899ef049c0844cf58c861a02656ccad0675151628c849709561512679c4e90a9133c612781e499df08fc2ed8ced98ba07b2675c45b10b5308e24c8c2299d31154227885699cf300c27e440f87ca103a672c5a917e5338e4e083908beb17d40044ce18c56193a66fc06505de062233ac0290ce933766138cdb893e122a2bfc2b5066e00ec2bf809099b3020c0714189806a062266bc4a30835335603e80a699a711fc11481830425177661b85dc97f708cc5f98bfb188d2bd61148af499a304ac65a4ccf87c6102a666c30b06ae0cf2663c30b198d332e1e28cc98c561a12663c3570a8e0cf43028680998b0dfc1ed4cc38a9a1502660c07701b532fe1a184d1082932f618e834299770dc46544cb98a9a) (q (ReplayFast.packedGroup 6 0x18d4486882d09da3c6411785628c6b091431a8ee11036087c759876b0452085410b84d5030620e41178f129a1f05446874f138ebe05447808d0e8ed73b8440d8f1f1e3a3b8478484d510721dac1d384ed0ac51dae3bd8f130ed53c760a8881f99da265240dc21f1dc23acc40d8229042a085c26a8183103e054468783ad074e21ec41cc09b06f20d1a40fceb30f121e4c18984f3074e301c1f287b09037087c759881b1072176c11f811b020e022440f483998ba18b40f683a702a21e4a0d6c1ad008a042240fc81f02a23c743c9481f83e617042968eb51e01206e759881f103620e427983a706263c861f28c069e3f206440e84eb1ae13c761d38c209e370e9c472447f87ca11fa78cc3a711a53c5e0a78efc9e2b3aa424b87a29e270eb47194f11875a2222787c4d51e1518d624a8ea88b6b0eb43ba41ab82a2349c0d585b50c693c3604c804f02153c2e06b8f09843e1962643c3bb190d3c1e17181089e030eb47804f05875a0e9c4394f038a3a146c3c64eff82a23bf66b58d069df730243f14ef982c610b23b2cd210ec93b6613b8e789d7f0c4c2fb4c4b8c2e0e42193cc4b1b5909161938efb04890d8e1b18357109539f675687669ce33ab43c74245848a39c406b8ebe9ce309142518ee71db21052736c33d1d6234926d4c3ed11b3128c20a4545816a1442122c32708d2087c251824501ae39c473688d9009e3ba460c8108848b0c9c74985070a0a11a42518eff08c63be4122821f1dce39f4064854509a6079c6d44e7d9dce128c10f8e6d11b319cc20d45458a8a14ac7758ecd1d96125c77687a90c3a39f22a2c51b1e060eb4327861d0a8a0eb4776878e8a8b07942a2883d1dfa21922a2c51b075a19b431b864f0c3a151477688d89e073c043ba889b0a3619b431b8545111d3c061d388769dff3be412283271d26141c449850508d207943d6883710be3bf60f0836316f130ae05d8c2a9df30c9c77c8efb8a9a3a4a77ccef911f93afe251821f1d7d3be6413879b1def07846b34ef58c5a19fc2a14ef38a32146c48e4133826615542d787da99a70fb420c45458a8a12ac1f58cd2819b03342c88556986730cc27f4ef1861a1922759c51b1d653bbe6578c289ddb0c341c84ed987e60fc476c4eeb9126125c3ba4ee989463a6a773c4a3001e013c63a4ee589ce07da467c3ad0752233a771c1e104790c9e1938ee1877639c276fced5042521e61d388789da30a342224327848a3b7c2518ee11a5613dc2518c75064e013c7688ed89daf138474b4327843e135476b83269dbf128c76f8ee1802a003c1f88da89dbf128c16f8edd860e0b9a122ceb51d26154474984a3043e026c0928349021a041c26884d50836335405e8963048a084a76dced504293b6610f8ed5002e3b5e06986589dab079c0f4801699bf010c66f4ed38a3a146c46f4c298cce30a263ac2df05d502460488c7502413b4626d852503ce0fcc26b4ecf86f207f460d4ecd9236125c3da4c9199222fb2765c8dd092e1e3a764c919092e1eca763c4630a253b1604d8ec386ee0d2a75bc3091d6d3b0606482149acb35942a44ebf9cda105275ec4970f353aee18483429d730a342234d2b894634aa749c4db0946355225ac3a70a3619b430b86210c7e0e4c6a080c9096e12d4240856303063a4a633c35f18cd3ade298834899db33b433f4eb586f23a82759c5190a3a2382687c5ff0c4230dc2d981f1035601146874eb18112046c0834eaf87022712756c14b03d939e628e8e789d571874342899490eb0eb41d388749c73138471c4ea9920a12643d64ea786aa3a82752c4e517fd16a65f984990b513a8e6fd85009d43026c1a54e9f8f6212644844e9d9a22333a398c73109321bc23c8c22f0a8d1cae68e87908e4b1c9446783ab0e551c961d383af0e493a6e02782ec9d332d440b78a769d2f138c27288ba9d2b0324749c229042d07d608e81f49d23134c1094e8b986e3a2c0f84e8f980613ea746c36111551bbe24a84970ddd3a2e04483489a27344c0f94e89845e3a1e5f9865b1d0b2fe43264e8380620d22740c88d1cee1de22afc55f09f939fe117867699cf125467384089cc3077c730486f862621ba465c8cb11c21ec428e8d2291970ea41d688ca86770d8c13b833a9aab14946aa4e7d8d0a39ee25584e90a8539e61868cac98fb194463e4e7782a2390272bc3b11cad340625d84bf08810d0668083409c9f393c2074e0f86b20c2c7074e7589e2156a6f3c3eb0956379a62dc22918b539ce712887c9bf314642708bfe8c2318ac308860709d60c2c6fc4e71843e035c1d08e6f89aa1962736c4d30cb139ae680898c9cd30c2c6814e6787ca146c27681ed0b7a16dc319855b065a103a732c1511a1334245f94d0b82a2342a731c4ff0cba18bc62e840f067207ca730c11b0481397e09583da84e70cdc207427184e209ca72ecda10a59396e10d8cc29cb30d6c1b288aa9caf394c4764e5582a207ca729c3651ca3023c7264e4f9b4218d2726cd471a31317e0f78c5f09f5392e2718457192539261ad87169c8f34246084e45892a18b2721c1ff0179390628d83e5092a18c6318840a9c7f09c416f4e3d99421b8271dc343063e0c7416f4c718a4a31c271cc4e51181228e465835f114538de6fd84fe9c6b317c2804e3389d6158a576c4e115d938c61108cc29c5f0d541a14d899b12) (ReplayFast.packedGroup 6 0x91413989070b520d7c45745a9848a06b40668273120e1e841f3c14b1a1109ce13980cd048a0f9c6018f1884e709141f3864904e603342d4835f06d23b1442445a98a3633921f3c0cd048a3c4412280cd04e60f9c28d864919c90f9e72c8e2484e7091470580cd835a09cc26a80cd07ce23dc3cc81511c5e033445143e784e60f9c3c1457d9cca1e321f4cc290b8207b40a88f0319c9033613980cd07cf13543c540cd8afa09cc26a8e81019a0d9467f88970ee61464690847b10e90336740857d1c72039410085a91ad63acc3bd878d0f621a943518773061a31f427f83e707d2197432d86030b962fe46d6833d1dda318413c808d01991dee7598d228b530eb46858772819b045c066447b81ae11ea2bec8f9092a09cc26a8c8710f621ac2d48c0507ca125428d857d0f120c4c63e45a98ef61e4c1af85a890d7146c273886a90f709cc26a8c8711f20f9424a851b1a661da42be887b0ef134ce24a851b02a234cc2738eb11a1535ae754827291f309cc26a8e810f17026c1a4427384e61e2c47a440b9ad6102a3c5c3e50a3623e460182730f1535b61fb8dba9a0f125433f86810c5e183c6838e77081d2746189864f1c6618741148ec1072123e613988a38f061e640a88e8111f2117472347839d0217de2738df48afb13842be435393a20d4a139cd6d0bee228c1af8273074e147469187829adb17dc4518273074e35b4602c36906be30143b44d6d892a14746904c059d8a1d8a576c0890695228e45182730bee09141d3851d1c9e1e0c3248ea48aef01a42bb48a384e617dc24a83a70a3a3392139c5f7048a09cc60186491cda13842d48c05114516a62708ed30b5121ae1f28e9e8b53342c3c642738bee09cc4358eb10a322bb443a85a90f192bb624a8ed290d717dc13984e10a32087c06b8c87042a0c24576835f06ca1da4435815107ca35b2576c2291d963b843c1854715da1a02770c2450c923b4e2708c049d9708a42708ecb075a224c122864918093ac61af836510cd1da61af83650ed138de6778eb11c6d3b2e24c84e10ac53a7e0a88d6d06120544717c4e703da17043338e2f09fd39b613985f718063b2c73685290f1e139c0a8809b1d3e0f946b6830906913afe6b5840e9d3f139c4518d0a9cdb139c7368f030ef60d7c5ff4e6d9c9e228c687c51b1a4119c60a886708bef39b40d685f70192343a2fbc3a70a3a0e1474a85f71d7e3a7a2fbce95096e0f942fb88be9d3f0e9c28e8e9e9a1f06b473683a70a3a3a5410f8c250306343c1f28ed31d7f054475f87869a1f3a5468787ae9da70e9c28e81ad1d3f3a544b34e77853a0d42736ce81035a238c601c31d190d232e24a8c0290f71e4c203c30d18f909ce7408e6d1d6621ec73b88cb092a14b431085c10c66101c13987929cef21ec3bc889708ba39da736ce81048a226c1d683651cda1ec474f8dfe9cdb3a0444d8365075a087c06b8c250306146c24a85ff1942181416883a5061239b2740c1ad048a3a044854e679cce259a740c1ad11f606b43d98e81035a3a541d68ef31a413aa626a8c869d2b126424a87ae9d0306b444c4e55848a23a2705c1ad121509ce24c81511caa09cc777440786ca0eb4777862d1cf2101c7054e6380d60c0a727c4991bff05447774933875224ca63ec4e718f90b5617b82d48bef3b4c2fb83e51df6237a699c3a712cd34967318333066a393a23dc47b074933fe24c84950ee5300e27d8c031a0d265e67f833e9037312c2db478b8f161e6a0d6c1ad048a23a40d6881b11e9238611488d189d60c4c6718c46903706b4770881b0f3521c646683a91101206e1f2851b0f172334456876b82a20c4c338c4f31ad918d627986708b3f013c08644b589aa20e223dc0d7043e0b647868ed4871737fc47e41ad8c6a153426c8245043e039410081ad1dc2167c1c588d1115e0e9c438876a8717091431a81ad1dc20804072859f09da3acc60484d90a9a21c410f8f050f16087c25a862d0cfe150c23d838b11611e2e2a6878b092e3a522cfceb3047622d446b89090f4e0c4c1d384970cda34a430b89030fc613d42cf8997111906b631a8c090c6a06b47708f01103522a668e878e9037153426c881b10e3124c6aa481b8a32153410f862d0cfe206c326476b8a3218b433f864d045219b430b854d0ed607240fe8256835b18d41228d331812087c100887b1d6608ec07286490cda185c0d688e11182225c2cf87e2835b21ec31085b30cda185c2ff854d047603941f288a903fa049412f81df10e23bc4064859f0f1205440d6459f8bfe1814316862706ae263469283c31332043c034859e90e321c41898e2989e6190a43dc3ad074e21ea454c8a910f613cc7144d338c6a0914643830909920c7406b891b1a660eb444d4d338a3613642a68d4d0926087c2ff860503fa04942888d33020e0d542268089067a3a0274ac563103708a440d4ccb9996311a604c997099220e240dc1fd19f10e2e1d3866d0c2e13ac1c587e28ed71f8c74a85468c6b091431a86499d52125c24a87a28c6b18d40648ee11d660914324876b105a234c4588eab0fc51dae45a876b11ad192631a80c91dc23acc40d8f131e2a0e9c60483a70fc63bb4324886d061220e278acf1d0f1d3c4e40c876b1039206e31a80c91dc23c6c759866d0c2e23943f188c48ed70e9c77d4635848a18d478a82451dc2)))) (q (q (ReplayFast.packedGroup 6 0x6ea259c2dd0749102e64a84b30815376e17783029bb314dc69b4dcd81120d1a6ddc1f703f604640524cf599ea311a6d6c521093e330a3f0c2330fc11a0e31d86829b370eac3164d998852108c5d64c3b89da30ec3264199833206340664d6b894e07920a1c14302cd2c2e00e806f01ce01840678b0b0075357e14a801502cd351617a8269050d350e03e8daa8aff00742bf4d3384c60a6c19b827a9a530fbc2454d259a16176a690c3f518a1347e11582069a27122c0c1820a9a1f2e7c2148b949a17170c1034d0781961f8a67bc377195133be185835099d70ddc1a14ce3853e2f4a668c5c304093326710878d185d33161bb8cbc995f294c2148a74995b08ac0fb4c918c0630b260bc21d182d321e62881951d2131462508c5092f3014c4bc447f892a11fa63fc54d1d9d31862538dda881312542044c4f843a3312625c49f1a852ac62528ab08ff314643fc4c498a3634a2614c10f189d30162a78cd0800300d40004c038562008401d4b91878633246234b7d811e07ba5b3c373068d21fe1b98e5e90a304741d783c4908b2144422836910fd19ee33d8d4490eb2f845468875153d2d8e1168cee968b0fc420a4b0b98fe159a55bc22302520432558c3f302aa105a550c0d50126042a44ac895107d29b65a4816b14e1296e00b80d31db5200e0c281a88b5316a41ad836710051fe628f851b0ff127ce1d38c9093a30c7c1a4493396ce2ac458548f9845a081a1e3c3ad078d1f2e2a087cb021123de0e481cf091523765b98ab7034a2c6245fc1851bd1047e008811e915301b405248a786e60d2a338c3ef0ce1228e53c8b7902de2d4a44ecd9b153d225611587fe90f708b411f4875853a2a4a437c1ff0185173611785cc8f431e845258d5f160d21ae0a5817c90270a8c15e8a748f43204c3d0486197022a1c0b78b5a909f213c5a2817b14b5213e0b8817314d91f1e5508b9102de2d8a2e6c2330f8d08261168c470b9a0822409c17502d2294a400ca7b16fa05bc5ab47bb81c6042a3d0cb3d1abe29823c9c2330f751e362e386808e571cac59e817314c11e0e0f6822d0cf11dde0b18c2e8ed708ac3fe476589fa304474b472b82e205ec52946a387de12840ca86718916073c69f46219bb2361223dc4a10a421622027c0f706aa11ec066854f02520f6c1ef821f077a035c31081090986013c1728cea8b4b0544689447b81ee3a9c2d286490ce211ec3d6851b07ca1dd435184e112661e3a351c79309ce24ca338c5a50c9211ec3b288931d66192446e83a91a4116a64008361101516962d287b3123e3c7441d447b843e035c23d86588b4b033410f85251c4e049c3518f0f0e55101e18683a90ce105366cc81ec81ef03340a6840706e6149406684dd043e153c2a0812907be0b941a18109063a03da240c183090112d606b83a481ef14dc1de80f6880f053420384b503fe16942d48cd5013603022d4c21f1891169609380cc896b053425a80cd029a152c2038f0901ee15f606b83bc89030b4424040f7869603dc1ed4407829a0dcc06643e988a224520a6c3e9029a39943d643e98a4a03341f4854f043e101c261854109aa04a40a6872b07ca146c5f9865d09ce19442be8e1710ed15f61868e1c880f0fa431083e50a3605342d28e65080e1e3a207c2291b990fa60a6840f0ed6192423d857d07d20ea42d4476b8ed605343bb84950a3639943c783a919c91dde23d840e8ed705343ba84950ecb054422e8efc8b5339943b9440f881e19240a684e71d6616943b585a90eca23723b5c78f0ecb0ea45ff45a99d6605446928bfe8b4b139c6858774881f19240a6821f01ae0854114840f0b4a3a1c3da891b118a05442728d248b4b37e46ff87b4881f204444d877502a2138471b42458a32146c44b41ad995e18220a6c14d048a3a5426184d5019a087c29285a90252153c2a088991de61cac0d687af117e237c0a8830b0752103c13b827310c106b677980cd0252087c1f2891f09da238c0d683a90ab61694300861d0ec70cf40448783020d1cae10f80d71e0e0e922d4ce951de61cac23d85a907ca24622d4c5a9035a0ea42ff8c07186e13b468e87b688f7135423d472b8eee204c78e889c8b53229c18585a8848b0914066821f0a4a389c249877b11261e8475988dd07520c343b24245819a087c2928e2709261dac3c682450ef61d8c1d48d0e848b1cac3c78151048a054428d8e67109d1d8e18683a907ca146c73c85ff04ee38a43b1476b8f421dd443b83e50a361dac43647a1819a1e3610f85251c4e135406b83a505c633da3c4c1510f651e0e06483908ecb32b413b8764848b09dc75f414d829a0912338cc4b0cd9091648f8ef31d2a087c44c8f0b11c60ea44e888c2829b03340a686210d45053612286710752224c1d4889b10221dd443684eb06261e0c4238995029a341a3c1c0cd0ef7049c31146719e16091446e8f0b0a520f9443b88a506162294338878e8d4b13d435246a38a960ef44f94245843e033432482450d460e14395877b1db214744e8884a8ef73b64432472b8a960ef46ef46a58a960dec233850c8d47147410f889b13a221b231ac4eb0626338c2a146238a960dec68f4621843e035c11b8214848b19247858eb3048916a631a872a881f18843198cad081e2252139c3050c45091629685c1115106b6186886e819b033472a80cd035a) (q (ReplayFast.packedGroup 6 0x23c37d46f98df2023c3e947d18fa22df437b4f6b923612544864f69905a3d9624a8836890f121c26b4dcf828e373a72bc0e710f5394639988891ca2242a528c88d1cae1cda3dfc7bf14a13bfe03f80a69ddb08cc2a34e638466193272ac095013a005a074c10f01d110b6274842c9ca73d247b2461186b21842585c10f16150cee1d6833a94730ea451c4c078546301a71fc21d1ca9200e24b88029c2f04ac70b4e1d85e6398a027c3ff009d03de1ff80f698df0ec46374d7f85ea35fa43fc54f10fd32de2a68cb688ab148422a419787f2065a6ffc5211bfd36e602d8e1c93f712744fd4c579b7211ca52dc21f14b52f2624b8efe835712640d54bc787523bb2565c3b11ca50e761ce8e3e952700c462b40e980ba03a2052c11501490a865498acb05520a82549ca93178e0ad41568a90978f2f1c15d8a8895272a4c5e44d799af22ea21ebc3710a960f5a7abc4a31ead3d9e1e1838f05f60b441734f659ec203327b1c163085d3d862538d549ebf0ffc2364c4389e2310a7aec4671a693d6e1ba8cbc8c230eb43084f59823a34f264cc371068d31de2a7822318ee32627abc30505cd1d8e18687629eab0fb466b4cb789ea32da7a9c4a718e12f6e1f18dd295272a4c5ed4eaf88ce3aba5b5cb6b157e06845bf4f51922a12ac48c4f4f89460b64175442d87d612ac216467b822619ea40ac815011e1c1a7a6c48f03aa12227a5c11f19d105160cd814484072cec1018b489e93127c6aa4f4789ce16aa789c49d1e253d160a789669e87147c3284f4185e20c0a79fc8cf09a212ca79ec111024112e61f184ef097109be137828c9e77153c6a64809845608cc4044f3980de15fa79bc109005a041a22dc031005e042a22ac4a11c610fa603b80dc87330e641f4845b08aa24021f4c3e91215360e24f8d829e6b053c79881f2983b0d9460e4f338942065410e81c49e6334442064b318062030a23ecb3908fa2cc2797c5370a7e095a796c30505d932662a7822319312a4e56582b11525069e0d3895f03d93cae252841a8b7716ec7564f2984663152793c38f05a225e2792c1851cbd024e04983449e4712840ca848e919f0b745034883893e129c0664879919e21e44414f1f843e149478ec4dd0a81101e28e8406889f019c64543998732113c4314f1b893e286a78cc3cb1b69202e1af836510153c5e14b89489e2b0f346da41c185e20a640e04f1387de106a788c39b07793c3e1c283bc9e1b018c01d428780c200ea000c001050d24ee49d83069e170b044a44f0982323b8a783c2ef04ca0b5a771c04119153a9e1e483ba933b10f44ce4c53843e0432582cee30bba3ab2565cacb151a0a945e84acb85320a7c54c47df8a361f7a3e0c7c104561fca528c82f04561fb23dfc22f04661efa44ac22f0f8117362e68894949708cc3de47df8a3a147c3ef4a478202285a50cc34f1069195e02d8656942f00b405049a3906a261626d84d9130a268c1ad814f11d5261626d84d909ba0d5c1af8ea692df0d3c4c248499302285c4b78a19106906261ad8848800b06240008005050d28f651e8b2316ae05ac53d4a3d947a05cc0b68a4a947b2c1c0bc8a5290030dfc286472b8e56200251cc30d18a60e3a51bca39146e28f40b78ace946f2b2c0b88a36948329045288b05148e29045288b0514913c0e3eb822b10292946520817702f205b45284a4782e2291a603c2a505322a3a200c401180d3bf60a38e5c9df70c2c1ad833c968f023c5a34ef997e630fc5f74d3d9a7a2652565c17302f62b2a607c4a7181d31066208394979711341558bca960b05cc0bd817916093bbe119856281d303a4090417f82fe07c2770c37506953b6600a801303d536366c68cd69d1f125478b46ff901a0ebc37f44099d1e1022205c52b08ba102a769c3af075a1c32767cd49063e31d2765c12501360d12760c3f302aa335a045c08b03dd3afe1d7862c9d4b136c7524a21929e28845124e9783b6122a510c2a5143920d6510883509b2230a41ac83506ca3a5a758c06500c627b2754c1cb08853a9e0a7888a9d2b139c64a483586aa022405f8e9519aa20d23cac14f02961e5274ace9514413a960da815a9443137443649a589b6136423949a389b613740a7887c87830d544d289a30782288274fc2c31425300e0328c028fc31f844764e97915a049c74ac08f0e313a0622e88b09a6700a46994a19869e286273cc185041538d61fa848a9ba713c477c4cc18a2e21aa2fec4f102c63ab421685fd0b6d2d1e1d88c20962f02240f783551c692c2666083a48817053c2054417894a105a52ec2dd1ba51fbe11984e708ae310c3f78c109483290452e8a4e948329040b7816b162d29065848175168d00d601980350072290273bc015001a087c76f4e6d827228ba1a9c4eb06a6311a048c06d02220242733c14f0e91397e11982049cab12840ca82170426134c0418dab091d358e251841c906b14f408347c1906a08cc3e04d3d9ac634f2727c3b10c59391e2a583710a19378e40c8de3118938e671c845708ba240271cc90b08a6245271bc45f121538be00f803a814b01cc0524197895a065c2454e2586e60f6a1b5c34f06d5387600d803a9c2f0dcc05f8d53068d382e25284149bff08942508e269bf3152c1ef4df587da118c20b426b84d60a52694c49d1a51377e01a803703f506ee0fd8dbb006a) (ReplayFast.packedGroup 6 0x26544864c318802133476284cd1a5611347398c311a1139963728ca70dc135de22e888899ff11744744cbf88ba2412202c37d0a6510062268cbf080a1334200836f059d32fe7f584cd1a5632fa299c54f0a6532fe65f852b0a5211747ff4cbf88ba2224399808f16fa16fc3038efb1161101665f8405083a32fc2028f03099933de6168718997f133468c8f971ff910162668fd120023adc266840519ca363c759808919ed10762518d768803100422688d907e6358c2518cbf083a33fa654ceeb15963af2200d003197e32a432484cd060a100475b8e651f2f0d5465e8ff89ccb39947e9879a9d6f3e5c7fe440189ce14b42e0900503da3adc20050059f2e3392801c4cd060a3f427ffc889168e1cca65fc4cd060a13347ff84a5197e13347818fff9ffe400622e8f969fff3f442668ffd9b1e3fee1bb8aec9fa311747e84ff99ff21ca41d588cc9ff30d7c1d787189fa70e9c1d78723194a3ec60448d8e9f2f23a41af88b099ff13341828cff1e0734ac7f54cff99fe346668c8711075e220268cc3ad07621ca267fcfe319fe3462739c4571f2e223a72cc88906b622c268ccce50a36346444947938faa3c0c116879299ff13e47288405880a342244ac3eb1f611f0644a87c08e63396473946ef8dde377467f441d883a0562377c6ef0e6133fe67f876f092e221a769ced31fa621f2654c45d1211133665484cc865f0cbc6c74831875a2ffa3adc831092e1d6a685c4f91a1536a61af884a9953118422684f91b52342a584cb0919513fde3368bcb97f22652548c4a71e392a2648287a30fd23fbc41642519796094454482af1521204e4098a7705562ea273cc0cb1cf13346668867e9feb033447a88270f363fbc3f24d1989ce339468c851b011e1cf27f9c85f092e1d9a7f8c5b7189a30ba434c36106ce21a27f7c1851df139862738bf31bba342468c86670e66051c0448e60865f0cbc63e4c3f987e3c927f6cc5d1d59096605b80b904b1345e1128d169fd7115c45c888f190a1ce27f4c457111d3f9e0178031021930362a78c0c9fcb12942c44fdb8a32146c48d4b459222125c3d444cd88c2115c42d441d801610742268b4509b6105426884cd098e3f6a719c44d059d32fe1bb8cbe9017202c40b835b101932fe2268cbe883b113420e4d77889a2d146d2841507e63952665c22d1c650d4e18583ad06a6331c6658089014635da584c31d16113f8e7f1845d1ce53f8e22e8e589fc3014463a4fdf86860fe618f8e5506950fde1fc83f69f1b0c7c1a143f789a20fdc7c64fdd837e3dfc0e14c3389c20e9c6194fdb95260d22070c07701c13f6618987d787561f5a7cdc3ab1f3532161d88c849faf0ec41d487209fab07b42ee86189213146428d89089fa322247e98fd111d13f4e76983b10e4d3f4627c83651ca1321e10e8c869a17000c404865d18ba35f442b4841846619340658d0b0cfd06260c488409f9f0894084c053021139862ef8e609f9b032c1d5866d192e194a63bc12918ed202627384fc8f9f0ecc42b47b98f9e20243dc47cf84561f3a572c3091b992b865728ae102ea28fa7e5c1ed03de051c0448e609f933adc63e4e61868a39847d14fc5844a3f127e3ced904dd30a604d88a689cb13942d5458b892a217a1d9c4990ecd07e67a98f49009d03ae11e818303be34fa039cd1f045607e4614823f00e603ac067858b076538c62538e309c07053c1f18e751c0537e61bf81271bf136b61118dac9f8b129c02981c497bb08745ee4e91832a3a447914d519aa20d227e1c51910c93f067e0820f09653f0624f82dd03b612327dfc3ef1b053ef62508540981714746054fbb942e3ee65f883429f6f098c13d4fb58112324a7d9cbab16a610a45dd4fb186163d0a7d7c2f10af53eb60478e6a9f5705a44984fa989da08cc6654763875a1d8a7d3c4a109153e962a7812b04e5391e723837109920d1a7d1c22500a6129c0e34fa1844a12947134c49892e312202bc05700753e7e1d4876299c7338c58d4f9d89ea1442671c4291649301e0cd8c2497bb065464e821709a6076c628485990b22a6c6718bdc90b321646038a969c6f2c342858b149b4b128c6d24c31828e358a3bec46906ea143429b8cbe8edb13241ba8c30800b1da43be835b0ed9000e001845d08c2215a001ce3710c50006002800300013e6e06588d09f331ed40f0883c9f2f0d6c45c4f95843a084a7c9c1e10f653e461b7834a9f1f2fc41a44f8d9caa0d1a043c4d1010d3e2e2538f2c9f132dd41a78ae49f0f0d3c5d44f85869e378a7c1c46913f53e061f78f4c9b43053c6d084b89eff00bc0ae47ff8a32147c3ff4f7d97ee23ec46183571131366625083fd0326122a380c21d032a19aa37ec3b1011e39721c5c38b11e90c0e14b83028bd717ac38086fc977b086c1094b57977a36645ab4f5185f215ea28bcf51123d060628b81809ef70654694413597fa004c09a4f7980a6129c63a4e9d829e35f42298e9c9eef0d0c2688cd69a4b03246924c4583de311468f47cf845e1f3a271c4e308ae13f26b0c4651ac13496692823e9eeb0fac6e94f7383fe03027b8c11b1a793dbe009800f01413db60a38d609be7139c649481b895a286a3ebc0cb103607ba383c6fd011e1f5a2f5c5eb0e0308ac1198706810f021c6b646ff8dfe0ec41d68700904b226c1d688fc8fa737cc41246fb8faa))) (q (ReplayFast.packedGroup 6 0x125c10f8ad71f3e1e3a039c4f90286139c038840109fa197462e81ef0112199c2ef8fcb024e03dc1c484e709fa197462e8ead00e5050e0c480f70012139c03884010286219c28d8bff092e32a437941439d2a139c27e865d18ba07bc0a3865b189a13e40ff855f045208ac37d827b0a4a136c6958f2b09a2134c26381431f2a07243d0418981ee139c038840109fa199c2ef865d18ba3f2c06688670293139c20084fd0cba170c28d8bff092e3bac6d1874d06163be423c8c7c80e701cc3a340f78012139c20084fd0cba317474a8feb03dd01ce27384fd0cba317432d8c4d0e89002620080f700e6139c27e865d18ba13e400481ef0e620224045831b02922df4724414989ce13f432e851b1a7231ca045c869031101ce07b8071062e0f1c1df840109f201cc045852b1ca1022e28d8401077e3ffc039c4e709fa197462e81ef1d2a009c32d8c4d1bbe199c2ef86410b86146c24a83e50812329c0fa8bc9029216c45ff8c7d01160eac1c3831500e615542d785f30fb611fc16a8ade878f039407b8071080207d41e384cd0c910f1e18b84e700e2100427e865d18ba07bc04480e503ea049c07b86670bbe146c5ff8fcb11120ea45448ad711a50e2610f810719aa390a18bc31701ee139c28d85f71da62ffc26686ee862f01c4273840109fa199c2ef865d18ba3f2c066855c83eb139c4658409005613f432e8641194e0f9424a865b189a170c62e851b03de05245ff8c7d0b62377c2ac8315062e160a07bc0f703ea139c20084fd0cba31740f7808911623b0c1e341f58802002407bc0f700e2139c20084fd1ce6196a04dc09b071103de0fa837309ce100427e865d18ba146c1f280f687d3026c10e83e91ca907d6200851b03ea192428087530a0207d40668a888a03100428041f5880201c428084e709fa199c2ef865d18ba146c27c8e9503de02240ff8fcb1d8611cc3a98d571b3a07d40ba8a7a8ea723a47b387328abb139c27e865b189a197462e8e950aba1d16115855e8abb3ab473340f783de2b9463e407181ee1004038855c8e073b047ef46ff811237ca317c3730685179e13582c88aaf08741f440718aae01c22d4c51b07ca3aec2ad455788020dcc5768df280e3155c07b840100e215742738805090313ec32e8c5d03de3fac0f6407181ee155c20084e7100a13ec32e80710901155e07b84010aae157627384fd0cba31743828b7d1021155e07b855709f20ddc65e84a31d860d0c18f83f903fe31d47608c83018d155e273840109fa197424084e7080213f432e8c5d0a623b0a240c6ff0902146c72244819042203c565870287d3079c0c8815f87d2309207bc40101ee057c614812709ce12042d484fb0cba170c2ab838919fe3c94273851b15ae16ac1d4881c8aaf139c2ae84fa82bf30a424085a902be0f9c3a9415f844a057c408448189ce13e47da831a878f0d846854389824e0d1218dc12706fa3dcc66a81070a7209ca13dc4a31b11057e093809b06e6041c66a80be81ef057c40584e7080213e427d865d18ba03dc1c1827b06363ab43ab431b89f208940298fb102163354437427b8802139c0af851b1022307440c849306163c94112831a81ef03dc20084e702be202c27d865b0a3609ec4068817061634ac41183eb1ce909ee07b840109ce057c40584fb0cca18ac32e851b1a563ec44088c1d04f6125c3ad80cd0eaa22543a2427b9b020d1417d811b078d03de0af827b0802139c40584fb0cba1904317880d102e20843e9830b07ca362c7a181470f7a120407b427b82be202c13d431b80a638aa13dc40109ce146c13d880f1ed2307213dc4e709f619743208c5d0a3612547678c1d0711057e0af8ec51009057e0af809b1b1a099e0a38d0882bf1004038c5011059002627384fd0cba31740f78e95004e196c6268ddf0c82146c24a83e5194e339c0a480711c9e3d1c328808b0756099c2ab80090636179c1b0827a80e3009c27e865d0c82146c1f28ca719ce0524328807104ce057c33a474b8802157c756874a9fd7051c0448d8c9dcb1b6c07886948abf139c0f6855f02d23b927f1c1e10f093f8675687749fa73e8c0e48fc49fa30b1c2394fc9838a07240e3409f9b1a335c04bc09f012e31e27cbc16f16e53d9e1d78d2e9e4b125c3af4f038ffa3fbc3da4cff8ebe20f479287c48b6312545f9865b0a36139c67f8bfe8ab334741c34389901e34743a943878056329c1f2851b09ce07bc0a48c7d1bbe099c03885590aae16c418d838707122b7c68f87da9d9f12547674efb86163832767c8cb07ca051c2404da38f0a368c3ee4e919eb63b3a61ec54f18793a0610e8e909cc30fc446c4e33874e3d9a715c3ad1c5533d628c8cf4983b0eb460e48018a9620026bbc51f12cd19c6250867089033f1424089788e9708ac3a545018a02197462e851b07ca3f22682c4e718bd32fe0078fe090cf346465f8bf710cd33fe1f28ce7065a156a65fc0cd1a3131ce4448e4f0e65219e7fa83ad1022224c3ba8fef0fa91c2e38583ab10cd1c861d383af0e4121f6782887c986311743f448319a0a32ac4cc8bc6899b20b47308888880330c42008e33099a33fc65f851b1062124c295864908ba3b14112805311123f8c5f98c7306163a02418c4e71d8a33fc7f188311aed38ce71984cc9d6f14dc29c81be9c670df41828e329d67026c70b4e7397f2) (q (ReplayFast.packedGroup 6 0x7440e581bc9a7307347ca4d2788c6143a690c1e10f45024e73080931562005c0ab8d6297e313446308bf09a3f148c7184c63860a0ef46314cd199a21522689c1471e250fce68983f311b11a0e2758e7b0d06379a689ce611caa36921c5c4a91f7e0e2a683c2d91a0d235e28c851d11ad344679288368f97128c3e547378e6e023c4464d0786460eec1cf4d058d0e151a321c4eb075e146406583130c6a341c254861b0c3e190c2ea83e11a2533fe47d83ad11312ffe24c8bfe99cf152c6e44ca9829e3902641c827075a204212fc5370a7e097a63ec2db12f121561118125013118c6425886510aa1c221d9cfc30ece0ecc0a8863098e7356c1a14c5f80aa0baa60ecd8303aa233a5ffc51917c11f8e07387e297c3054472e4bdb895a336a5e8c1911ced2f262908fbc83630fec16d81b105d52e4650e8a13053e253a5adc2db002d2d0e0c78fc4963f02ec05c83449613112c16284428b3f0fd42cf4af583c61c02576c4c51bd52b960ad8a408b3f12b457240998132167a25ac2dd09692b960cc8cda94bb0eec52e4a8b802a37b252dca8b14b52b5e16e8b0887f30ddc1fc8cea92a31d746c185d509522542555c21d032a313c79983fb00a2073476f4a9b87c639d2545c19b1dbd206e16e881a82bf066c0af445d88ba0c5a544c31b1a0929b62988ca494970b747918e8109a23f02466c8cd074e0eac39448cd919a0ebc3914997895a34824abc2d11a8105160f3814492a31a1c71048f986e632f246fcc210962324a3bec45317b505161fe81448e7f12747c043fb87f61cfa3b6c76d0ef90d4e2758352919713ac777402d805a3eea464c4eb1721230605d825a912b11743d1487d9a22349a3a4c7ef0e9121d657a8caa90e7075c52048719db209c2437c14b1619219e28c851b1181025e2688097069121660b188909053023c6a38c5e9047023c4cb8b7c90431dd45be86f2902f2c7c53c817516f11ee66f187b905021f02409c14b1d29203e2a0810d101b049c2a8480b8a9e1d12402c44d13ae10023fbca6d16311f9e0b98b428b6b16d43cd47698de21d6c3b48365111117d67c9883a84d309a42fa8d7e8b630b444ab408789a6021a232c4650b611f7e0448389994a0e22390c44d13f61002004c72100111d6e3ad88e88fa706540af47bd9232125448540f79c2a03da2f3c5e705cd1da63ad84990ed11d363f484990e991d7668f875d17dd1e663f283ad0fa91e3e78088708ee71d7c24c882c8eab1d541178a4a8ebb060c0648f3e8de31bc43d9475b89321e6a38ac3a907621c521c5c757075a0e2a3abc89b1bfa224a3aac7e7045620a23a9c5191de91d2e24f8f4c8cdf148433747458a46150239fc2db140d1c361dd83a08de31264485455988e615622afc2db12ad1566001895085671bc42af82bf05660ae454542a790ea2f8415385588de3157c37882b5055a2a6a378ca8f05762f4a2afc55f0de20abc1588a9e8de32a6415b8be68ddf2c9c5ad816b150d17de0e881d91a5117ce3ef891d0e7e1fdc7e688de88ff11fc42f44258a9a3e721e3cd9f078d10862108423084a2eba210cb4d08422d622d8c949086a326a2c1c43f0915157e5eb8bd1057a2a322aec05b00c22aaa2adc1cb03ae095a128c25110b115665f08d96899b204c26644799af211e46c38a768a03128c78e44cd94f62ed41528bac878f0f1c5d2448188c634d223fce0110c911e66b78d7a88130c2c46243c794f20a7c5d543899b1a128c4e88c75005e3e3c7608054870f3f5c43983ab0e190cd647c8e5703dd0c661828d80812b363466b8095013a31e20fac4011e8d001618c800509ce10040fa8e951926051c0448d8d1c090c6e378808f0ee507d600281f506360c642738401066a13f432e865b18ba31343a584e70802324c0448e95028e128c093821f020e167c069836198f2106a19ac75d09ce100427e832b9fda197218dc31b000a07d4273840109fa197462e865b189a1d2c756875c863700140fa831909ce100427e8c930112197462e81ed028e033475687990de22b2c6c6877283eb07d400284e708020c6418d8e0519250c6e27384010e060d542404319800a0c64482431789ce0c5a18cc4e708020c5e27e865d18ba35f218ac4b7067d07d6273840103ea13f432e866718ba177c7e541f5800a20da0a1cd8d1d82055c7c7413387d612ac6e94071863201c2039c87d1e0a0ea44644071994e04cc56f400991920eac393400580e60d5400484e7080213f432e8c5d1d2a07bc0a380051eee01c407b8b7d06ce1c22038c4e709fa196c1aa8f770946198c31d851b1a56106c1f0855b065621b4447834d1ec500162738071080213f432e8c5d03de022474a814700e60d5400486670bbe146c27c8f771f96001418d80f7066a0d9c7f985aa800b0d547bb8ead000903de4368361108d01ce039800901ee139c038840109fa197462e814303ea377416acead0de507d620084e709fa197462e8fe082930df46958f57060a179a0a1ce95028e050c6ee814903130fb479541498e323bec39c414389ce13f432d8c4d0cba31740c4889a80e7050c09380f700e2100403981490752139c27e865d18ba199c2ef8fcb1ce2139c27e865d18ba07bc04486670bbe3f2c32d8c4d15ae3c0c0c4c22f0abd0526273840109fa197462e81ef0112199c2ef8fcb0b96180c28d8bff0292) (ReplayFast.packedGroup 6 0xffc07182111f8a34fc0ab815518f236041308e611e9e072c0e7897919ba112c0028271060e0a5c23481ff122a0e74657855d1aea198455c42718a5e084469f8fc5044a09340848157068a01dc0e580e318f205544bc80531e9e073c66e844b1cc20c647d084708423038c297824d068a0894084807700a6136c1b081551e9e25e4138821119b10d860e48fa281c7131c795824d068a0894084807700a605547a780e3031a132c1268345044a042403b80531f8a34fc0aa8f4f1a72038a126c24d031e19c2126c24d1fa6014c112815515423de2126c1270126014c11284db002639847a7836113660934406439d94fa198455f43618a4a1eec05a86f4849b11a41838d80812704940498d8109b609342348686849b0d841a28225021201dc0aa824d012625e41ce841309b61c2469581e3068a089408480771a7e2ff427b84d704223b62384c22502120d1403b8d8117fa24ea343c5ad12750d8611284a5024a0d14084807710aa0d82126c225049a0d1408480770cf33c4c63e8154849b148425284db049a063c69f4093824a024a30cc30d011e384a075c619011207bc2db8c5d192e176c07582048c33014c11283450216046c6924207845a014c30c85db18ba170c0f78e1f040d186643d86190236077c0848fa30192373a318c5c11af9176627682331ae10c5630383148b63060c2d883948b17173422e87be86f70dec18282ce834b2c945bf81a5157d157e7f381588767053c0a587a484f713e413d42678a9634b20fcc4f51d8d0306060886304ce03dc0fc87091852157a133c3b3089a03044318d0b0802099c4eb455f8766214c060844d10c6342c20089d7028e36a468443b390ca03044318d0b0182218c608865d18ba0ecc213c14703d90ece06088631822196c5fc8cd707da0fbc23f8d8483f30ecc0608863080207e442383b10abd07e60608863080207e442b80e50712022421345638cf207ba213c4270182218c46f83ab075e213447c8852884f07e442b80e50182218c1d98ff30802109c1c48ec101122fc41a183551d46051c13d455f81ee20a2213c0c110c614ac423808f01ee39321d9c1f910ae0fbc060886319ae23640a3844d1d290d4e1f78c61043a0654628855f03b63b7a0fcc0c108ba218a060c865084e1764429884b0a8e19fc1a987090182215c26c83b3100e15346048dad03f2211c2c587cd075a33f21d9c865084e212c2a386870bbe19fc62e83530e12030442b8d1d1f961d9a1a9c0e50bb2214c21383530bb2214c1d7886509da0ecc7ac880687670de443284270182215c2a68cb9196e31fc262885b089a0f8c2b183b30926088478e45d981821764403837f03fa32dc23785148bb30dfc43284ed0bb21c242a584270182136431887cd1ea61f3c2b183b10756211c65e884c8c6317643848865132a0cd619a86868bb3152c21380c110ae219426c81f90f9a13b42ec884b0c62201c2b18c29108e0c2c1d48cf5109a0f841f2895110bd18c60fe8c768bb3162c6ff87ce884f030442b886509b208bc11988070f9a15340fc8865045e201c11987cd04361c24213885303fa3012213c0c110ae109c3b381510f9e3f0c1d78966884f109c3848865045e201c0608857029e08cc3e68525043615347e185d90b161bf454888468bb321941178455100d109e432822f100e030442b854d04661f3426c81f886a718c442340c19096367443283530f9a08cc53188070182109c42d84631a4e207c29b8f6c81830d4c3e68a63100e21941198d9d1d0a16dc2ec81ef10f6022408d80c1014630ea531c86506a61f341198d9d0a9a349c425885b167e1584682442790ca13b41aa8379108e0c2c2a3878d19ea1a042138de086a736744328a6303be3594403822f1b3e13d4763835506f20dfc425884706a6214a6cfc1df1aca201c42d877710c935966ce88650a9a086c12b8d270452216c583c1630f19298e6ce84d91aca15346938a631b3e11fc24e8d4c94c7298c3b38d9d1aca1534693885b0296058c58681cb160d367e4258865028e07b42db8bf91b89298e6ce8d650a9a349c42d821b0ab6367c0b18a63039e2cf2693c4f51a4d298e6ce8a631b462d626b2c86509da201c1178e7f1aca08f40a384a90bb6317473e84a51ef637d423f4da382c6216a3c6c4ed03ee1e343264d9f89523dec23f4d9d9b3a216c43281fd100e1dde3bb85610d0e26526cec46319a634dc2528c6519830fb423184f51d7207641468e069683058c75681e119812cfe1198c4292bf07844af4a9788023a52531c4a51a6d257e0a588039006257c7564a579a4220b219ac5df0b82175419a415582ae055400b4a5594aa298c54b817114ad298e0bd8da694ab2e245338173168121864308a5502f605cc59f4a5594c605c452a4571853215c42f28c8904c6070413e841f1ebd365e29b82ec9aaf175c6ab4759829e052c3ac41c58a7214dc0f281c90389105e23184168edf052c3b74d8988023752153c28f054d361e64e84d31e4506c60aa84a3036239540a14d839d36057225ac2dd096a13443a54d7f829639724f2c15113c935ee2a78d0c9af33f1c1464d6f88a60f8c21742ef85de03426abc2991e812c3e02085e0950f1dd40f08810836f06dc0f24a4d949a2c9c5c08175150d29365268a6302f22c3a6a3cfe3103129360bb817b149935060b88a6a837b))))) (q (q (q (ReplayFast.packedGroup 6 0x60128acd0002012457d805d155a03bc02f8f0b00ba2ab40248afb004a2b340778b4b0052294c69d879880bb2d5402e8b4d00922bec0128acd12923c4414b8af114a63c3c585405d80922bec1708b5116960174578803f021e0a6417880390aed01767888b548093012455682e100b9019e1c282de80bb00045a8805d169a252416280b115c62d2c5298c030aa60194019872b074607340e48b491e122cea02ec00108160bc40008b4b14a6300c2a9806500662d541e58db515e200fc08a8c8a8093012414b89491a7501260128acd00922bc40768a53169600a43cc404980023c645aa400196aa00945668001155a2d4c1708b511696294c60185670bc634cc5a680490775008e00581e9193a0152000cb53004a2b34022802300022bec02e80ef16aa019c5788b4b066e01bc5718091077e36d2037c39b00f5019e0008afb004a2b3407780670b0201ba033c5a100cd00065a98025159a294c02d800115e203b479c8b4a80032d541cd8c1316aa0e6c5298b5301522d34154805b16a2017c0728d43076a000457140a996aa294c01280a915e23c5402f80e51a86030a054c025159a03b478b80a881bf30645aa4001869e0bc44e38b5507360f3c6d580df0026000416f81190cde08345a440cf856a030202fcb511696017c52940a9804a2b34011879880f738446298c6c80df009456680e700de2d4c33a8b4a80cf0094566858f1332019c59e81c9039a080a033c025159a01bc087858f019e0e140338121077e0ee203cc04916960efc5a88a5300ea06a45a7407598060b4c177404996962d441df8a53180619c42b682cf0bae19e2012c709004a03440248ae300ea01e45a8807b14a604140d0407b997a02a41de83d880f301ec5a68079051a01ec5a680d1004a09b41a18f6e80f30c14384404980f62d343848271002601245a8830505190126529827100f62d345a589c713920124179807916b109c6051827101a20312138cb4b01a2009438489c713922d541e783cd16a2294c0828049155a0bcc6348b59037207545238c730059068650b8aac81d30084143407b969603445a980250e120efc14d80e906520d0c03d81a115c60d3c1b586130bd216146a280a516aa09c45a741a181d203441948b4b16a60a6c0548afb14a6008403085b3007503a601280e9155a06843b38ae283431c240688b5316960a6c13f834f10960c1416440e981a22d4c5a5829b0e120c045a8830503421c241808b51060a01140688b5316960a6c0748a53169e0bac02d82f5093e15ec20f847e81d303445a98b4b004a294c5aa8d4301d10c065a582f10092294a0d0c5b515c504160688b53057636e42b685d700b61c241df830105e62d640d083a3167903465a58709020a03441c54105820a2d420d4c37d129104161e48b5481a30df438440498e120efc0684025969601245a88025155a040457d80fb15e2043c38483bf01ca01a409086ff0b4101265a58025155a040457d80fb15e2043c082870901ca0efc4e389c914a6008403081210b42154c01d82b507a22d4a012cb4b004a016c52940258e1201245a981a915c6009407283bf14a6017c5a883d315f6264479e41a98f1e01260248ae30352294c074caf10e120efc15a8db90ad6168c07480a915f506a60d480498e12009407283bf009215cc2d18f3d024e2bea3cccdb900b624a23c7c0ad16a51d9e03a8a168ebb294c6dc872b147a16e4556470987762d52068cc030ada175c06846ff94a6154c601438b87160302343cff103dd11fe23f84af16b119c6601856d0bae0bbc338467985de2d3c135843516b20bcc068467192922d3a32ccc0304ca35a42b343b987722d522dac34f109516ce2b385e31f6d104e15e80c0881702c457143a385e6073c5ac42cb859603021c5c2b114a509c66d58af08343195c0d081d5167509a67538b5483533354571409392ea25cc2a0407380e606a404940739a3201cc0cf81a9019a1e620d4c1a900e6067c68c878f06c209c43cc8c8304d21d742e78c371a3906a61f7827100e614ac0a58ead0b7a16cc3c788cf030606a40f08c828127024c138807312be320a138c78f07160e8c29b881b04e2100422e838b00e609a4695840b108a0f9a205cd190f1e01cc0cf836104e21e644128c3f18210e8e138845d1a321e3c29182231a1a09a21c5c38b04e2102c134438b904a09c4039838b11e2115c1958c1087171e3c412838b04e20eb47f48c6710d909c61388cff1a321e3c29184db044615344d9427184d234643c782230a4609c46618cfe84e301cc3c7819f1a320d8424f8799012601cc0c2878f02a209c46f485bd019218fc56f82d107760e8a138cd1d00e5024e44983ad11e901ce2da8d1900e6104c0298c4a80e709c468c85b50126196443c845d00e5104e32c841308ba33fa209c2711a3216d404986590826100432c82711a3216d40498413024a1bfc1a246598b6a09c468f878e8abb042c0c18e2c8887035c5ee441391160eb4475422b845603aa138c2710b690e762858b8686c3297406642718f1e346413880e3044a035c7e986591516116c76a431983aa110a138cd19044a320c3cc8271075a081c47e4271844a081c44d426991120eb4474424d89ea1432108c3591ae5042601c804304d1038e26d822500a609343e5824d068a089408480770cf2024c02980e5033e) (q (ReplayFast.packedGroup 6 0xf2c1ad8103084a0d1c0cf815b099a240c132849913623082266c519033e056c2638bff029616ec5908497076e307447f435b868601ca1a3c3cb0206153460d844d0a22137c26384cb084a13340a7844903e619fc2de85b70c66325c6c5834711e61e5c477835b0fca08cc10281831a363e9a1adcc5103b6305a1a3c4cd0a9a306c226814f020607cc2de86331b1616fc30384490cfe144426584c9084a160c4c6835b0f56244c448822110720d1c65e873b0b0a236c3e987d70fe50d6e266814f0a9a306c2268103089219fc0f985bf0c0e16f43198d8b0b0626341e584250a8e3bb411485f702b61dc41ad8b208bef153460d844d029e362c28884251222132c60b87f08b07153428884cb084a22ec3c088b70c9a08a41198c170fb11336212890086b732f41db431b9176224439d885d06160ec41ac8d02848b1cec04788908207091408184251c121094081835b111d040e2a68511099202241a38102834b156c06f41038bee0394266854d0a22132c21281a502c600040ec81d103ae36fc0b381cb0ab62ef4006801104aa3cbc11087070206160c3bc8933030a225a0d2c4cd0a9a144426584250bee039406f81d903a2075c6df81670396156c5de800d0022095479782210206160c18d84ab173e0694119874686371be418d823311b917de266854d0a22022426484250bee091406f81d903a2075c0b381cb0ab6003400882551e5e08840818583068e1bb438784ab16d517de12284cd0a9a144404484c9068e1c4a266c4cd011e18642fb83cb82560f2a30cc2450e3917de04784cd0bee0d5c122872c8bef10940b180011b7e072c40b44cd811e13341228718899b14642a68c1b0616023c2668469048a380c39944cd8182023c2a68c1b089a144426384cb099213641228c1502c61a0c00084518bee1cf21adc54d0a2213246e64245824a031a0fac4cd018103de22880c080df0d5430c806f000a0bbc43f40ef8e0630a402a40d1892a22c2037c0d106b6224c07b80d106b60914077849500dd03de068835b048a03dc07788870c4201ba068c0f701a2117445740d1800a03dc068886701de07d2068c49501a1188624a8e5881ef100407b84e71a5613f432d8bf90c4222f44628e7b117118861ad889b112639ec44746198c322fda02acf8d0712128c04e8cbd00a9186622e8355080237cc74a8089028e3ddc76185b48be7052c3bf45b581820da42f940ef8c3216d461480ee8c33186407b40ef88ba18842da86590cd219c407787168ce319a41d580ef114119a638a870a8cb318842da835b0cb20eac43b83ab01de234a32cc71101de1cca310c3550c3232f407b46198b6a184e7d280048b6b16d44668355197a01ca2f9ce8d018116d61aa8ea100e516ce0ba8b1a8b47364453b45a183c21e6a2c7c81f045e359c0b4878c8b0b236c18988ba887f398454540d381a60fec21f849f1d2e3b7a2c0c66903dd03f61b884d90a9619bc65d831d01fa2b5a2bbc7e3195515ce1128bc88abb0ec42a9c08f062b053c0f98f35062a16fa272c5371f9112ce28e861888ff00dc5874421893227920decdbf0379106e1d48a08882f0fb420b440b8a4a396a201c7bd0be50fc61d8882287a30f445be43d383de0f465e585b687970dfc06343b999ea19fc2018c90871707f41c543b583ca2dea1d1c0cb1882328a058c5cb01610e2e2a68cf8870b08cc46841a9860a06a46348d968303052c0c08eac86d729842858a6e862f247c116883a860311e4060415f86860d2c26a831f02be395217bc22117910bbe65e83bc849b118c12640fd81fa12ca16fcbd905ee2f92169c3f108350a167cb8a7084e31d3c3db822d0ec109b62108b5684d305ac6714265829e052c3d3425f846e2ef2106c3b11051080e492892f1346251a04bc09711b106a61b78cbd18c50686277828519dd04862008620822b136c7f2410f8436063411b8216820b3e9406040ef8712128c1b9809d1f1a1c0c02ac05518e903a67608bf10c5d037e0b1800081a3022c7d2873081630c3479340a9844a014c2ae8fc4812329f40b78b7e80f732bc53e40798196194a037c40109c90176037805d00f2204c3d1407980de0c5c02e406f80ba056c44a81ff08ba079452b886e80bb07942fa815b076607fc58640579d7a23d2024cac915aa05d451d40258a7e14dc659825e803b29646a08a9e801f073c7544001969603445a98049052e00945668a53003a015c0078afb00022d3c4e389c9066e19645a882c300de159c6dc875d155a0174395406f804a2b340688b53066e294c0008b4f04ca012400e82971ad101260078afb0092037c5a8404980022d3c5a58a53180601d42b383bf00922d5202ec2e51421015e0078afb00ae2d5402e8b51182600046a98cd5074901765a6806f16a6294c154805d169501be0078afb0162015e0128acd14a62b8c0008b4f169a0bd40078afb169634ec02b8b55069e2d4c1e583ba80bb00045a78c0300ca017202bc02913c217b42f784390ada015c454405f80660ad40308c6b01d1003e007811b018d003e0078b54809315e44ce400f84d22d2c0078b4d16a201a45298c031aae15b2007c001169e2d2c0248b5100d2003c14b8a53180601762b685d71bb5003e149828d004a012400089c71392274403c838309ea0ba4146800f05ce097429b80551ca635e2024c3c912f9) (ReplayFast.packedGroup 6 0x17e1b48880807b00f402f4417807a113a0ddc03d0375016601e8058881700f42f043e7807a15521dcc67d0fc90e8e05c847884170eac64b8617019616c4105439d9b7e160a1cbc14b117d09560eb81cb04a90e56236813508dd0e4e2ea8e5e871708cc276830b0a8e0d5c1dc88ca86c30b6c39f435f88d22364263851286770de405043259a4e14dc6fa432396fa023c707429b873a2e2212bc0010a162d72108c7211d2908260478df2834f1174469419d811e160209ac3810141048e1b58a6a81ff03fc0b7817b16bd03fe3f38b8e81fb0a6c06040f38a9a08842ad81e30e5503c615082c9018102a647488b10f460d7c1f34041811202a201fc089028500f6020803f008200f4273872109f900f601e8041007f1174370403d8cba31742ca8675007e00f40f681ef028e02240718d8d0d2a31bc364404386a612ba020c2110d7e010402186a6808300f402081e10296069a021c0fd01fe00fc021803d02461b6434b80f1064a1b2a078c0f102461b7407f869701fa1b641d5803f008600f43698313072a187c2cd80f30112229a091c0f10db604d4373819d041200fc021803d0082048c1d583230676095c65183a30ba60c242cc80f30112326436442578dce152c26c825717910cee091803f008600f4192c56f0c3e166c6374323807e010c755839684af0874358419d8dce152c10480fd0086010412b86470c8a175430e8323033a0c941d58e3c864b03f437384d9042200fc02086bb19463d4c359419d894a1b9c2a582570c8e175426c821118e20672191c03f00861b541cb86ce84af399437286e7008601046f286e3041f13d4231880081e3082401f8043026a03c42c986170726048e36b80fd8dd2084435f803f008203f410480f10b26325c651812314961ada104c0ff0d2903f609184a10dce136407f8211007e00f410486890d7a152c63886ab1ba2174c2cc8c6f01fa1ae2104c12314961adc01f80411946174c2cc86e701fe00fc01e86950db631bc3648cbb01123112091c1230dc9067601f80410d6e328c35f4123833a048c6e886b6833b048c02180410ba218fc6538de50dc61adc37086e7007e01042528df5028e37a209ac2110d7d048e10886bf0dce03fc12b821d094e389c09a83250646048a09ac1350dce03fc12b821d094e389c06c870c826b1b9c07f8257043a129c7138d0702471b9c07f804300821a5436d86e51dca0ebc2cb8ca10c7e1b846f28155041103fe373821101fe1afc09a81230dba3bdc3504123826a1afc091820f0d3e0674582420f8dd208bc01f804307262704326419d845e1b62091c123026a0d82091c03f0082048a09ac053026a0cec01e8043158904d609a803d00a6010419d8ab2826b0cec029803d03aa067427a86e304d6074409a419d841e067426c838b19b236dc2c68521090d0e2e19d8053007e00f4554433b833a0eda107c053044a083c7e7810b007e00f405a8aa4841f0cec10781cd1a7d0cee5e8819d01c6220c0cc8fc51a7e05740e78c87197d0676029803f007a01040ce80d7031a2a8a0cec053007e00f402086bf033a2a8c0e98aa70dd208b435b429985320302104c4170dc5067601f804101ae048e35f86e90d6e328c11686d10baa341207fc4d90a9603fc6ff8123181d04d65578ac708522b0a091c043007a148c4c580530246257207fc043008203fc4c5819d026a277a07fc2110ef60dfc07f8c011c4d06ae1268a5681ff152c01e8041043e30a4104833b0d5e1ab4358835901fe13d4126850d0d6a113413b81aa841300fc020869b0d3a1a6427982090d5103fe10f86ad0d6200fc01e86e305260a0456080ff15ed0cee01f8041029637a2108c2110dce09661bf80a08247048c5fe425798f6262a108c6db08161b9c600821101420de436383810d821b340fe854d09b2010436c83b70c22174c3428dd10a8e1acc114821b1aaa095c12c868f011e0724569421181420de4600838103fa153426c803f007a173c30f859b0baa3744108833b0d8a31bc6aa868c867707f42a680a107020de42e7861f0baa3744108821b0b96189c0398355007e0cec365887511a10cee18981fd0a9a02841c083790b9e187c2ea8dd10422086c2cd861b0c1e18140398355007e00f4637833b0dc6316434586c311c20e2a19dc4d91a6e030419d8e530d2108462e7861b0c1e181435786b10d5a0c3419d82110d6a349c37145cf807e010c2b78bed0d89102e37385cf1802102a2e7c6710d6e37442e78c3708aa19d675686a68ce319c401f80410db61a5435b86e5075e307c24b8d1f0d4d19c62a684d9044630043a2466989f2017232cc977038d176647588d5121e17643f5426984d201ea310c7bd01c63b2230cc96b12da15022fbc4ed09e6231a050c1fd014117ce09c8f7e8b0b2abc51a816f15690ace15980c0854f0a9c060458383a2072c0df44258296053c3d143cb90fa34721a3c1d903a2336a095c1d1184e075c7ca4103829e17ca050c3470206153421283cb01be156c0b381d70396088c006801104aa028409583bb15b513361ac80c0879715346e343c789920d0a1adc22104ae06bc5de4347884a0f2c478854d183610941a3846906b60a4c1e3435b8a9a306c2128103068e11a448b85110996132442584cd045208cc1ad87c8899b331c1a1884286b7086c5de81c904ad0d1e2a685110992))) (q (ReplayFast.packedGroup 6 0xac26d84d900da253c21b847312a6251414b8943127e070464485fb1c3901b6032806d02ea0df44db406d807200ac036843714420b2a036c41f0056136c25f84bb09b2110423982c900da0bc4109802b1d62107c03e857b13f901f6109853d0a6a13640ff81d7118101b61098eb1144e3d445064065842600ac20f8039126e27d421d89eb13da01944f440398426136c29e853b057a084c0368039126d01b60bd821309b614f429d8177057a24ba01cc179135500ae01c806d128e084c4f7817b005501b603684d909ba0c147be406d848e00aa01cc02b09b6136400182c100720764160802b089a136c25f84bb09b2110471c40398056113426d84bf0976136433a402b807200ac163824e805701f4036802b0426039c08b89aa81cf084c0ba80bf82d6270a015c1d7005501f601c830500da24bc33c8946807301b410984db09b200e423980be8073136c26c8473129d00ae0158039129e0b1c4d240398056084c01c807d058e0ad203ec039134a084c15a4039805601b426d84d91fa226ea015c0e7083e01b4109825f05160a5c01c89ab125e26ec4db802b136a098c03e85650bd20a2417c89bf086e045e0b789a880fb084c78689aa80730a2c14b825f01ce107c10982a9050e24dc4a7893d128600e449f826302d224c421b895305f20a24644894b042624dc03e8417125a0f3433c407d80da137429d81130232045c49689271256304c1e6807d0736080c52382ea850f097c109828705390ad60ba89f4850f039c12f828b0552084c166828702ea27a2143c01f052e107c109826302ea05ac4f189c3086e27dc17c82890bde15b414389a1016a25a44d183cd13e10aa6109894702ea27ba145c25f00da136c26c80c105160aa42398a2a855303046ca80c104260aa414ec17513d50a2e49789b7055226e212fc06d04be136c26c82c308e5097e4a789bb1456097c182867884bf0ad406040e780da084c07384db09b211b2015c35b127e00ac497424f80da084c073c94f017f27d4051c175137501b610984db0a7a14ec15e806c8127084c051406d80da084c04980a382e605c449b40938426270c0bd893080db097c10984db0a7a14d429d80a30586253c4fa806d012639b4052c16f13b101b612f80a3049e084c16182c114563a7c044894f13ea018c036857f014a02fc51683cd077502960578cd501ce269a036c06d05162622051c0a501460a721bec21309b614f429d82bd8272074415bcfdd02b50a7614e82b71b7e276215bc21302de27d214ec4bf097634040ec84468147097c163829d049e0adc05184d903fe353c1dd8849145228644b842b789b637040ad821309ba0ada14ec4db02b6370410984dd053a0ade5178ce9027634fa14ec4d9049e084c29e8535053a25844b481ff015e096c0b781d712c90a7626c825f058e13741458983130202fc41a896f079a3df2145c4db01f7370405340a584be0a5c26d84d9128624fc4a78263058e37042368947083e02940538926814b136c6e0815b042614f426e853b069e20d414589250bda28bc67484390cb2029407d892a84bf03044d2829d09b62a2c146424f93fa084c26d84d913c624e41278a0308e611b4161841f13fe097c0b7800084bf084c4f1806303b23d44502424f842605ec4f1421384be093c10984db09b2000c4a7424f89b6084c12789a509b2137406082b5056e0e0c001837c849f084c12789490a760b9a127c2130182136c26c824f0782285415e847314390f0612782130182136c26c82a5055611cc512424f8426030426c84dd134a093c50e82a914560e0c1bec3c914590ad615f82b514250ade50782b714550d6e010801f13690a765c8829d1416250a14ec29d055624fa12fc2131349093e109824789b61364001406580ca3eba109c24704260df426d84bf0976130c26c84dd0a76072447b81cb039e078c1ca825f1612315c32485330c8e0eec0398679078235dc3f242478396073c25d84bf04260df426d84d908da2c240ff80c68427091c0e684c30a7a13640ff89f90392084c32685cc848f093c49c8125048e093c14b84db098614f429a84dd0a761a0c4d78ea502b637041ad8ce912b6067c06d86190cc203b44c74683849e05ac33ec1cb000119e626d84d909ba26140a78731116519d62238e3886fb12fc29d88f706f919c622e88e881cf039c4cd437d8ce201bc2008a2b06fa0eec516467189b612fc25d84d9001e38e4338464d897e14ec326467189b212bc28b8a308cd72414255890c8c9b23dc002464789b6056c4dc89d502d6251a322c18f11ee19aa243c525090d18fe74a8feb1be5025e2388096840f0894103461f83ca2c32308cacb011e392c4734415893a0fbc27c847108291786398858c8b9f01cc22e87310b9d17760f38c068133026407f405f86ce017a2e9c6490c5917463ba8785190a1bca2e7c4f91ca116c620d8beb10d9166e18588b08b2f380c2938e9c80af015c1b28eea8abf157c0a58a888b2b14746cd459380e610043248f468b1b1ccc10688888adf01cc7a3455f892e208203acb6d16e22dbc03a8a5e8aab06b46164095812a0e0a18dcead0bba1f0a122c245063512c62838509153d121e10f8e2681ff087c52d401d81fe00721d1c2a9018109d618f827485430e8c15041158b5a045223cc12904463034083899f0abd113e4b384b11929) (q (ReplayFast.packedGroup 6 0x3e2c2ab832100590436662806b0a3a043424984a3093e0444089c45d00de10040048d2e8223331439285f7021a127c251853f092601ac28e83771d8602741a18f8d0612193c33685ff121618745fc839101923b6c1148c47118e24741f28e28821b3314035851d021a1c9408883771d8602741fc83430aae0c2462f82d1071e1874378864e82233314089821b06ee057c08841138032331408683b702261544638411383fe17d41da410d803204346a68005007234ac78987210eca051c32e8c5d1ff607ca086c4e708ba3314035851d021a01bc20084fb0cbe04440048ec307f2155c32485fe82230ddc02a410d8a72012c1fc41099f1a3952068c3770bcd02ce023841d09ce13f432e8c5d00be051c698805f028e0d2c1aa8d0880ab1c0c02a409b818230d44a482a0811b1d541dc408b88ca0a4a036ceeb0c59009e76b84fb0cc618ec32e86411fb6083439e87390e861a4c74a8df307d612ac2168e0d004e0234197842b0b9204c4187830d07ce34bc08485af092e1f6c241405f84f6011e22e8025804a20b40128669004a00e4023805f1d12243202fc09b0b69011e01280c10072017c408882f06ce011c3df8e86808f0d9c5f9865d105e14640028047096a01ac1d487730c59017e33480050942089402f87bf10d22fcc32e865b0cce31742e18bf90bbe07b411e814703be06fc0c18205132a1fb202fc86917e6197432d8bf9008e26544464047800a110c03583a901610096023802511f202ca012c45d0116139c22e802509fe197462e805991122df4399404781821174023802501a22944270805f00da01ac61984ff17f63a1c17e82ff0cba196c33282350c06172c626862b1bbe01642c888311111034600c802508ba011c1c388d709ce022c6c7873719ca13fc249865d0cb63cec62e8bf91cc61f42023c047077a21fa023c45d004a011c2da845d09ce002446b806b1b1e339427f875b0cba19942e5862b0e6615dc4584025804a3acc059c45d008e02a2012c04709f2030400184730ab2006422e80d11822196c305865d0b86138428c812504463a546f9876f011202341b38107021a032432981130a9e30343378493004a0b941718d89187a094419c80b304fe2f3c5478bd315de2c0c677811119bd044e3b78c110cba172c30185190ade164c3ca874d0ec612d403540d184ca3a52036c45d0e4e3774440404788ba2434060817900da011c0b980d100d603041b48c810cba317453640d186d23204332862b0cb62fe432e85cb18ba138428c819f08ba32ac6198c4700d20bf408987330dbe3afc0f7840b0aee034424d417980da19c20b9c45d08c21782023c06d08ba030402388ed17ea197462e81250a620d12023c019018201b4072819f047613e42538053024a3b2c02f800308e61564023824b163e34fc0e8889c808f29ec55e8b01003619ec023406d80da01e600c812908f6153c11084a7181e014c7e7880b197e267c0ae8fc880db153c110845d02e6100403c84e719260224036873680f300640b984010a9e088422e8179094e01f4260880b00d630446f9865d18ba170c03c808916ce1f420bcc40108ba304432d8bf90a9e01f473186f682e7006423d40dd975a05cc53a406b82f20374035854d044604940fe8cb482f320742c788e4822f14647fb40dd91c6117447188d301ba039e78981470421037647188e50802304432e8c5d11a639c4071806a817f0d5c46440a582c61a1a051c2770181024e4028f77162e3632035c8e500d6163c40e407d80323d4a036c4c116cd01ae035806d034e238a036c06b11c61c8c390863f041221da035c0a106fe01ac03688a51f5a1c8a036c33b10ed01ae19d8073026a030438f88810646227a032c1a91f21012e1fe80110336177446780dc807300e422e882c80731174486822f000a117427c80390096359c4ca8d3d1eb23a1c33f86810236170c2e38e3914ae23a4250806b1c6a01940ed8e3f09ce05c46568c3080d7060c0ca8bef0fd1019627c800306aa0c141ec404b88ba1cca01cc22f18a900de15680c080572224010c08f0e65006600c8065083e00e401584db097e136426e853b00da051c010804b124224c449c8935006e024c4a78473127e01ac4a18435058a122c4a3806f11321ef419b83331cb901ae4a2806b04fe0bc40e082c9191202cc05d8ee3124e0444496404b89b613640bd816f13a62764239829713b2107c4e58c030aca15b42f485d70382273421a8e1d13b5008600c853b042614f426d803900da056c7ee812f00ca00ac26c89ed126e27744e189e31d62024c4fa847313d2107c109802100963ebc4f5404b852e136c0ad819f1b82084c26c843513ee0bcc01d85650ad211fc3ed8231014e279c0ff897b048604444d040198056084c26d807d02b6258c0cf801913da24dc4ac804b13d1006603e84db02b6067c4b18039005600640b789d312aa272c025c2b10cad0066015807d12c604ec50f801909b6056c0cf8065007213644a28931124624fc049804b129e15d42b884730bae250c14b8e1d086a254a03ec03900db01b403e8117125d01f60ba8faa80db084c49b80bf1355019601c821309b613642368e39129e02944fa40398426136c26c803908da38e40e8894f13ea028c10984db0a7a14ec09c82b6807301b403280390876253c0ba837d137501b60328039083e) (ReplayFast.packedGroup 6 0x11e0238025082a001201cc00501ce015c01c80050a4206a405985ce80af009422e84f900ae024c02f845707321cbc44280391f4a184202fc0a90296024c02b815b004a117427c846d00ba1ccc02f88890b1a26f47d287690df902a62e8809380ae002402fc15b00bd015e3908813000a0fbc01284f91e261ea43798057028e138c0cd8dfa80af002423888d8804f1ea40f08832804b009c22e8093004e1174012805709f23e9402e409380ae02a2037c2330fd101b625083f5031e23dc25681dc80af015c00240598ede023c6d8405787ea063c5ed40279a56001424e802701821184404865d18ba109a002c0b30009006667b8710800b016400c8005094a009c0a38a96804f358402f400580b200640028d2b00be051c03984010486113a00cc00500e6100401387f900ae00645a28f468033001402c84010031015e013800500b2100402b801981c6006202bc4010eca198c32d863b189a01b43d68057167e1ed2036c7f91dae01cc200806d0fea16ac3f78ecc80db01cc24b8f4680af04cc3a8402780b2015c0718401000a00663b2865d18ba0064200802706ca082a02bc00508021d9432e8c5d019a01cc200806d0c5a015c2af824280db317428c80b0803310043b286630c761d5c4498f75111d001630980590032128c0368ee70a46044c002406d8032093c02c84a300de001402f8113044605641018007133e30aa00cc0b30032093c766806d0126197462e862d0163146c75687b081271004404406d880201b432e880880db14a476687431c9e226a00cc24f00321004608865d18ba146402c80b11d5a024c70c806d011e1bca058c019049e1004608865d18ba0164090806b01620ec475681ef0fbe1dd2090c52b0802304432e8c5d07521654090424f80b20454002412181261c4200cc0e500b2038c058806b016600647ab8d2b05a2048200cc05901c6128c2008c110cba3174002805f0032051c69841218802304432e85cb0242106c3ab40b180b2148c2008c110cba3174251800502260b5202cc24f0162117401284011822197422e8c5d0012016212fcc110cba09462e18c5d008102c6002845d004a02c4094854f04e502c622e8025121202c4004859281631174200824f000a02c40358f290fd2035c08740b188ba23a422e80250802093c608865d08ba02c40048888849f1174486409383da051c04940b3801202ca125c47107e5091e10f845b0ce5090e02b8d08847b022411dcca500d505160448144846b063469f423183be1962058c3a7016104c61118130844f0e7c03542139b7a01aa108ca87047a2042106c82b132a240a105cb7d0e51082607180788407049c2a78cb48383146460589930ea504161ac8104837f08dc64341b98626371431a867f0192172c4ab8d868353129c02a41a786fe0bbc1eb419b811e1dd20c9c3711d823ee2020c1ed03de051c02040978012025a00cc01908f1062e00c887082f3006417b4173803215ca0b2c0191af1057e00c880a828b0064407413f803210ca098c0190cdd044e00c8c0c8223006409f410d80322a4a084c0191e91038600c8e5281a300647b040cb803209ba055c0191e75027600c893a80cb006460740618032355202ac0190b1100f600c83d4805b00642a0401f8032135a004c01f00120dd46a484c91dc2152c2a28622803f002475a800906ea02846a4831f09920c247708f5b0eda027400f8dcb0a223abc29c802d02be0fa47488c5f05c20342016c089076e01ac11c851d1736378c3df8da10f81007e00483751eb60edc6a4831f09a2132400f8d4b07f200b40b2800f109d00b600483751a92132400f83f9063e352c7ad83b709a2059400787c6803f00640048ee1015602d41ba80a11eb60edc6a484cf01120a5c2338507119a00b42f38f1d07f20b0c01a8055033e31c411c80e11446062c030801f0cae36fc0dc81b30b09007e26883291ab607640e583471c76007c5978b3316522be459582f50079007e00f806480c308e454e8a8514863e1454a401f80c238bc00f85650ace102c2f182df05ea3edc5e6406595fe05d4522405580120dd40508d4909a23b843b6815b044e31a47488347028900b6035851d09263082004c0651d8a00b4662806b06ee3b0c04480090926128c253849f00aa1c9428e866d192e032c5f0810909e61e1a084c66d17c216a43d740cb920e1cd43f58e790f490156035851d02250026761808900ca3b140168cc500aa042427380090e42324a004c7e508ba01ac00488ab0e4e032c47687e111a104267628ec3013a043462f82d106ee0d0c1848089198a01ac1d3810880ab01546628ec500ca1c94761809d021a317c168837706860c24044806b076637c41c740559d8a3b0c04e810d18be0b44016837706861344184808900ca3314035805519ae230c0a3874103e616dc30b820b17da1f92086c3f91d820ddc1a183091d8602240328ec5005a3314086811100de363a088c06b0a3a17dc39284030f7a3c842ec410d80ca33147608ec306ee0d0c268830901123b140c98d99140e12a4168806b021a17dc392838f0c3a1a142a1891e821b01ac22e800902130e3c64f861a80cb3b141b78f91021204347608064821b00b4182836f1d8a0efc1948297080a08e40ff858b172e2e4c5cc803906da18542b58c0314e100b67628cc5021a0dbc7c880651a2a)))) (q (q (ReplayFast.packedGroup 6 0x82c014811509d618743428c470c361814185852b03aa0cf40a484cc83ab124c03a827101fe00b412941a18926022a014c4930052022e1508f8080d3075424740299efa04cc059820b06160fbc23a83ff0a56124c0458d2b19ae098c27781e303420d441418029185a0c9c30082fb0c2e0e3c168848f12c60ba2014c30b00d2189c30185cb131a0e3c01482d71ab209f2034c3c5078601a418185fb0bf217942bc827d1e0e00a451c41e38616183430785cb0c5238ca045c1331efa0fbc295849307062364045847101b618941e182fb01e104261f782a2809f04240274107858e16da012c107004a03320e0cfdd02723ada0d4c9491db903060d482ab018229da0d4c2bd14f506660cc8a73054a2e820ccc299056229d20c6c051043a078c0c6894c822314940d4405180a20094088819903820654002821d03d2313c017804b07f63b5400b8c9d132e036413183e303ba09dc05941e980a200940cc85b9155501460288199039a1c02028c1991d02321c2428051043a0a1a028c1951f2a079c0f48e8100a22d6a0e0c19509420704269848f0046079c26a8f331d0605720e0c1950942305c0e681db0e021234011c2db00450666088820d004a09fc10181170229044608881990165044610e852506a6063c08885510a01066608a8329004a094c1e9820282f3125c0e040ed95762bcc0768ad882c32c4c09ec2b51491047e08f8f548227146408a411188ea03ba083c0d7093a00b204bc2530ac500b6292813d022604440648097016600b40838ead1bde2f1a09ec203020e3bdc08a409781ae0094292813d022603342cf8096827b3c7c614855081af009406b8005020e0544441802d087a126408880c9080e02cc004815b000611cc59b40d78126035a087cf0f07b5035e2928113021d024e29b8025093e013a035cc65012500b606b821f005a39bc153402d8222149410f802d027a01ac1e78f3702c2309414e8ed482c3087c14e81d31db504f610f8e6e82230094066821f0332309410b84d31d2d043e012805c820f0264012c10704120092083c10701c2043c2a84107820e03840888550820f04cc070855101c6001408a80c9020e063c1f28ecb0a3202cc276830d18723bc2088c1251f9d043e06b810e820f014c0708af50aa100960128114807b03fc13880eb040500960718053044a129c29282bf007a176c62e8024807b038c0688551057e149402984a7040600f40838e7f03be28bc7d14107844a064432c8c5b1ced00f6029822501c6129c7e98345023600f412082311b05036e30b8bf907ea082c16282d1091212a46e2811481ab153c2368e3901aa06a40bc8247095e28ca06ace3904c6001403a824f07c6169404c40ab80ea124c055808583ba03fc7ec820a80eb0b2403a825904a501d62d6808900ea153c0948ab707ba0b940894075811204a4111810700ea0214064820901aa153c09840d5831e08dc04c839701fd02160b083c91bf101d60448161079237e409482230112041c0b082090252153c111825b0b5a044c0e781cb03920f241df84050afa021478780d50516036c26384f71b2612440c78ed118ca334c001842508fa01d206dc209039e072c0e4816501b6007c225849103d611c41318247027a106415d84251671036e10481cf0446153c06d8855026235ec0888d6d08e610941238b3882c32adc61e81290446041c6a782e502c2044a164c0891c2d036e15d800307da098a041c2a70106036a163c617058b04cc5f6820a8583002400142bf829e001215ec2a517690a8e150874a852f0aa4428427d852e09f201dc2970075030615180c0853f0a7c06042a5854a0302158c2b101810aae15580c085730ae406042bb88b2030215bc45f01810abe15780c0856b0aec06042ad857e0302140c28101810aa61ae80c080d70e8403542a7874a01aa150c2dd00d50a7616c806a85170e6c03540d981b201aa06bc0d700d50a1e250864482bf0ca413f80730752088c0af806a84ff07741d5806b050e23e413f428986e63f7a143c0b307620772125c009049509fe0ee83af026509ee3f287951aed09de27884b280ef352c1534023843a012c02880171f1e01dc01140d581aa01aa077c37301dd0016002890a84e700142fb4271800a0c5a137c00504e1098e002891484bf00143c44253800a375a127c0050de1092600287fe848f001428b4243800a1732119c0051de508460028ec8841b00143de420b800a230a101c005107507760028740831f001448c4145800a1e72099c00511f50486002883e822b001448f40ff800a1fea073c0050f0d034e002871a8167001444c40b1800a04543de404f800a013c749890a815300143104099800a1eca049c4a305a5011e335890080730c740354025828a07ca002c0050126011c01c802508ba13e471c890d04be1fa2049c005004a117448080930656138a049c005008e009422e87a70e921e7a002c0e70009015e3c98210808f00e4002804700ae3c4c04986a3048e127410f83051e5a3ba44b180d28127001402b84f9007204241b08551046e215407f405780ae024c0f281cf0072087c00281091b66092412980988127009401c805f09f211b402b8ae480bf07440b381d71ced015e00281950072015c0f18d3e80af13e40128e3908ba1d9432d8bf908da00142508039043e0e740ff8ccd0419) (q (ReplayFast.packedGroup 6 0x114202ec04100961c44001804104b22204039804b00aa1bec6bb84931dd60fbc02e8643054501c6020814b0336012c379406980ce012c39c40598006096409a806700960104038807501e6016403482bb11721cbc4428fad11cd01d6033839480b3000c12c80410f2a040c3b78e6b00820162038c003026a019c15b814f072a01a600180f302b62c8a033c003009601047ae84811a6a1134033825900e6220439488e90146154a033c00300ce34d422684811eba01a402083bf00e639ac458806b81460c52034c00300820efc03980671a6a1134240889b11122ffc0344067800634d422684811eba010403a80730096017428c80671112348c034cca90eea115444940678006010403a807301420d540478733029e028c0d6801880bb012c020889b011e1d0a02ac0410e32023c436404b824a012a028c0a30681013e14683008097000c2a682231969010619d8002807f34dc001403d8006376469340358be2059a016ca3f14ea01ec014c34f1171009601280291502033c5e1402981fa0a7c5414025978229fc1d18bbe804729c458c817516e5007e00080dd060e0302002c14f0fd1000e00f8133000a00a40748002803f000c00280e3005200241df8005000600a4760814317e20d0c1aa80950362395404d82fb00460b4414e89f30415000e0128029000600e43c5800304fe00142518029011608440c7851b00720d24044834306e600a400480051dfa0252001c115000a00a40018099092e063c789814707de002429584930416025c05481dd005a3714254848905a22fac30d85cb186e189c00f402d8052082c33f868518ba18ac00fc1f3052e022445381328007000c016801f04160c4c13f800509463d5464682eb05a2302a00fc02904960012001c115000603fc665820a8007000c002802904fe007c073826f09d6027c623814719d9007e01a80fe800b007c06b8005007a094433f800301ca090c02a80eb0a8e048201ec01f01ae03fa01ac22d1609007e002801f058200a200fc03d007e00d400180510052002413f811508d60774020801f041a08f470d401f807214841fa80690542137c041801e80833e6c105403f807a000c13840358006014401a80fe807b000c0584035804a00d41168114806b000c0288003047207fc5ce40258006080a002c05d0007000c0148005007218ba002c00300ea0014104808500060444002c099000a00940558002804b09fc28e800300ea35fa002c0291d66000e105811500060094002803502660e9c15488411f520e1408d80c91f9e077201ac003000a010401a81451cc63fb433f4035862609cc1d3809902f2063c24f80db0b6e3ab2001c00301fd00960048028800b000c0208005004a09fc014804f0422092429685c1047602240f881471eaa0afa012c02900721e2a002c005007a09fa002c029000a0094027820c804b00a407181431d820424011829d1ca900160018029049214b42e08025000a00fc0f74025800609242ff80290072053c74540038052012c0048003060e0972011c0290012129c1c481a904ea3952001c029008200940258009004608cc0cf827f04020b444a4800304c20c7c7c689d1053a0224056803500ce3d540a3807880cf063c002820d00ce19b460581530c6e01c2001c0290082009402580230005019e014820d1d1617fa001c0290012063c012827f00ce0eec0c68213028e03640aa80031c820012011c4a7001214941fa8f2300460274176404b80d6131c2648025016600a410d80410926093c1088d511eaa012c0ac40b3804a09fc069406b804a09fc29280410052045404c85190b763ab4249824f042216dc7aa811f00d6036c01c810d0475024e53c8ba5053e2eaa027c3bb0542013a03cc10703e5013e01c8226808300a4004847100820fcc014404181aa098c71c846d0052082c004829305020eec5f1403d9d9600a6059803d026600a401682531cd6082a014c0ff016601040ee851f00522d1a020c0ff0a3e00f403980290a5a17042ea8041007a013c00280ff00e600a412f8d76809f00a407f803d00e6038c28f8092807b013c01e80b30946057c105807503de16fc303830b020a0cf2027c03d0166013c13f820b000a0c2c03a81ef0b7e181c7d280a3067d013e002854f00ea01e4111804f025204c404c825f01fe063c0c28803081e158a069c1150a32024e2dd8098807b024c01e827f0052094c70d80b180a203fa049c029007a02cc0ee8093031e146c04c814b0df9024e02e803d03ba02cc0148d1302261bf201ec03d005b024c016403d848600f41018b05013101a624f82a107ea3c6c24784a90306334202ac8190456034a014c029000a02cc127820b022a13ac1858495031e14842958527092602c415081a100aa014410180ff00d2286c246826303060e4c25c40698a4e124c2548e210cfe19441f0806883430a8408a820b02660e2c07f8f2309a20eec11340b1822a14840588133071603fc02881b9095206fa058c11500aa0144121803d01fe3e6c0ee40a9892600b407f40978f06068c7ea4029812e00a410580a9016604cc1298e6a812f00a40c784970416026405480b103ba014407f811504e213ac0d0854908ee025a0d0c335040500a629580b304160c2c0d08115005212a46e2867f0b960e3c168873e805306841f7852b0926122416885b10166) (ReplayFast.packedGroup 6 0x8c04280290122041c03e40918122008c0428001040600b41dd816f16f50246011808500b200a400081c91f2a132c059810704060eec01680b702d6035459081b503923e5426581e7016606a4598815c805300040338ae71a1e2e540148b98811709b40aa8b9a80df0eec0838aed0349019e0b1815480b3021414980588047019c0e881cb004603fc0c780b30be63ada011c1cb03a2059c0eb8dbf1abe003475b808b0222083410480030046055409c81eb069a03542cb806e80cf07440de80ff031e02cc29b85390396070202cc0fd0125000e0018067041e072c0008163122d000e0018a0100ce080c0838125016603fc0e580d7039e11bc1498d171f660164122400380ce024404b8107024a02cc0e584c5098e000409a80d708de07340978c6100fa06cc001885903721fda048c0ff0166041c04b406780ce021607f812101b202cc083820a80cf245c03381250416071403381110a7214dc042839d01bd019e06f81d702ce0054048814108de0a3c0338b7482832dcc5bc8167028200540e880d5010a3e5414a80351f1204e2048c1d702ce00540a081d903a206bc6cc8f95052a00d404880d504222ebc5cf8aeb17760d3c09c4211808e3dac74e40919d8211ba03dc001012201ec2148d5c810b056c1328084841f0364090420d94ea16cc5ba420b860e07f40024209914636fc40b420387762ee2033c0d500cd07fe11780ac83fb07f401b82b514e507f65d282b114f103f607e8a75019e2e8207ec0fd074629ca0dcc4cd0271048e0fe81ff02460a7c0dc42018eb609ea0ffc0fd019e299a0feca6517060e8c5c241f981ae1e820f8c28d01e107be0a280a302b1064e2c780e680833e3414a40038326000a013c041004d015e0208056811b010404641eb80821ee20f4c48700050796258800283c7083c00141238246000a0eec32500050756020838c838b0d7c00141bf84ae000a0dcc29b000506de12680028363330400141af80823e620d6c801000506ae1b58002835301040e241a786f6000a0d2c2670005068e0208a56834301040db41918082351a0c7c1f9000506360208d10830f01047b24185808220520bcc0410ee505de020875482eb391c00141718eda000a0b6cf83000505a671b800282c301047b4415f808217aa0acc0410f7d055602087c082a701043ac414580821e4a09dcdff000504e60208de2826b01046b541338d4a000a098ceb5000504be7138002825b32c40014129939e000a092c515000504864e28002823f010409641158702000a089c37f0005044660d8002821b143400141098a0e000a083c54b00050416281800281ff13d400140f380822042076c0410dd503ae020870481d3010411c40e7808220b2072c041106d0376020883281b7118c00140d988ce000a06bc04103c90356234800281a7142c00140c18a1e000a05bc513000502ce2888002816301043af40ad8082209a055c041107902a6282800281431424001409f86e2000a04ec0410f89016e02081e502b62c4a01dc041029e295a018c003008206aa017cdf90005006e0208818802f000c2a58f7107bd0016001809d003611a400b8b1d000a053c4864005802e2c740a780030082027400d846908ce005c58e802f176e011c0a5882d0f4600c45bb8c4f02d20014000822d03ae2e5a018c003013a006c23484671202072c06f402f802e2c740e78b7702d20764000401b80362ed200bc003013a3abc00b8cd50006027400d8bb508d236fc0008ae915160e045d8829517520d3c0b188b88037000c04e844d0c96027a00bc003013a3abc00b8bb5003636fc000802f02e22dda017c003008202747578381002e006c6df80010a26132c5da81e5039e06bc5db8219039a108c3e08b968037005c5da8b1d02ee05b433e8b76802f000c020809d08d2005c58e801b03ca1d645bb814f1a41006e00b801b0b46000200dc0030082005c04e838117623abc00d8583043a075c0b38035172e00545748de3052a3e1a00dc003002e2c7404e84691d5e12842578bb7029e011a00bc003013a11a45458dc102b600bc00b812f027604e45b4819f013a2bcc53b8e9916ee06d40e68abb172e016c00d8187130e00ea017c003013a0e045d88af3005e00c453b8ba3157603b456c805b1e710276001809d06fe027e1dd8bb2813b2ec453b80cf1745025e47e82a91189016604b805900060dc42a5809d12fe043a04ec1a7000501660018371013a0f1c02c409d80060dc42a58e25013702d41a540998576245a04bc03900ea0d0a045c0150115025615b890c81173b540c88f94810b01047cc861e81072cd452783a3165901e6020815b04ca3e640f2816100d101d61bc800280e301040ad82651f3207944d640698082056c1328f9903ca2c52033c281118901761688beb05410166673800280ab226c025c0410b1e2042024ca870083000c0fe80030092012c020825900e6019c050835501be22e402a8e6911010126001804b00ce02846df81cb04aa02dc02440558096010402a85b70b7e2fe4303898d00b2226c10d8e630fa901560f7804b8006017402a822100ce012c2a6855b01be1ce202ec08f00aa088402cc00300ce0104447854d0349015600180590082019c2a6807100aa023c02e821b0ab6037c44740558006016412c8069008201cc02580550de61c4418580df1892))) (q (ReplayFast.packedGroup 6 0x14ac19f80130df603ac5b18742803f006408f4017800200540018109002e01f4001807301b2036c226801f00aa1bcc0cd806b0f45007e000800301b6003c06c80d300f2000403980db01b20424069844d0a320154212801d0062028c61140178002000c06c8015001e036c08480d3089a046c03e80790022007c00b401d82b6035c00e805a803f015401180a30932053200bc00101a6113400b80550762066c0358022802f005c076401d827a05a200cc0010006034c06c800f01e2042407f802f01c2059200ac0010006034c04d400f800603641838001001e02d4453400f8002000c06c810901fe003c00a807d0b5a059200ac001000633c406c80db01a6005400c815b084a2c540678a488033000400a800319e2036c0ad80191622052c3d140198002000c06d801502b633c40a78b10802b0124000800301b2042406980310146306400a8190801f000405a800301b2306406d810901a6003c00c807d01d200940f7815f028a023c56e40198002000c06c8c190212034c2268cf1024600c40248191014600562668bd4801f000c06c8127060d000e00080bb0005002e73081b0800703fc0868107023e000400180ff021a14e405a80af020e002c0ef81cd0396072400781cf00da134c1fb83ed088a3e540398015019203e427281470032056400e801f022e075200fce7f030d00763fe8f6b1aed00667ca80ff021a041c00c8655021a041c039852f01960b3c17d87dd0faa02fc3fe401982ee19543f2401582160134043400b8006014c07f810d0a72000c29b81c303a20c641fb80ff021a14e429b8003038e041c0e181d10306051c0e98235011a002c00a814510c100561ab801c801704e44304003800a0054167801501fe0434083811b05f6047c695815b01ae03fc086810700e614dc52081d103b2000c71a82010c921fe42e98ce10bb6015c1ab800b1189005607f810d020e0c1c07f810d020e046c06b8015003e012400c836300420abc2098a8c8043000408681e505622f5a00fc0d7002a015400c836317ce05ec54c40198f360c6c0564015802a00645c682ad14d1006615a82b914dd00565358b8b08262e3a009c0a307e1004669e8152801b044c0f8400582620014008800d03c2052c18d8e7f023a1d0a006c075003603ac0558ead075e14642db8c370bfe185c249818d1fbe01740068c5e8023001400980ad1d5a041c2de8633002204a40b880dd1b86039a008c01300220adc20e80e6802300140098ead0b6e185c05680ab01d6006c1448011004605e47478e9d01ca127c0cb80dc80230a24008800d01de31e439f82a307560172009c00503c2052c03a8e7f11fa0024009841d0129004e75685bd097a07840a58e7f03022fa448b81e300d2243406783ca800b02c42c787b4800714e429b8e3503820332000c003022a00140018113022a0054000830703e900060008003022a004c05340158002029c37a8003022a044c000807f010204fc014401380260a32002c00302260012005c5191162006c3c284991fed0006001811500320004005803d000601d4440807306aa23a400a88ac8033009c00f80010032002c183802b000601d40398355005a00846c080d7084a2c340f08d210eea00540c8402d83ba038c774859c805700f418380211b0207e2010cd8102b5007e001801f00ea03ca00fc001004e007c01e802101cd007e001801b075a0d5406d80e7002b028c0a785548003000c08a80190016000c00080e100be02a451e801f087e0a3a000c019001600040b380150055000637a80030002019407180a9147a007c545828e8003000407480d700ce0a1200cc00300ea006401e800b004e0016183800505260662015c29100530c1c1804019801601cc00c8027005201540018355005a39ac028802a805b22e401682bb00d622d2016c01b014a22e2014c0890016047c05e4027822a000a00cc003022a0062010c0a3056e2e9a00cc003001600640548021056e053c5918a8b060e013a010c07300060d5402a8021005200ac4868f5901cd006607f800b00e6000c1aa80c1089a036400c802700aa00ac73588b0805739a445540298e2e39ac393402780e601ac02a401981fe030406c802b0006002c039835500aa028c04780190c621822005c1130007002c02c8029024a03540ad80030586009c0428425041200b43d08b1b006a0d3c570402980520162013c00b01ad000e042800503fa002c00180d70052049406a815b0046053c58680271d3a005c0bc402d8016056c06b810303222c32014c1c50016056c0018023029e0eec59040238346359c073400b805a00a40118085008201ec0e780a700260a5400580010fee09a40aa400b810a00a402c807b014e004c14a800b0022073c020802d004606840d9815d00de0354045407b8052016401187a10e56035407d4041805a00a466a821d1dfe0852016c02919aa3bfc07481d3043100a602c8085004600a40ed81cd0002228c048829500f600b445c816f1f1100a60428029008212bc0e784a90046000400180c3018a022404987a1050a051c09c84490cfe3712049c7010202047a020c029010a12bc0e780c30276041c05984c900b2049406a80230f42370468a8ce880530164042802900820a5404981250586030c0178f6e812700a4042826b018e25e408f40918e561e8406a8a8a8053) (q (ReplayFast.packedGroup 6 0x3c0028015001a000c0098d230112163c1a287b4802f14ac0a640158046163c0074011802a05ca003c01501a10016002800700aa004426688b080230014399805516fa16fc303808f0762166c19e4007800211340078007014615742c78742801f039c0078001000a00540a780f3089a0364051855d01d63a3c0a680e502e605e2007c0dd0013004400e80e7002e038c00f8017003a008400280190002003c004816301e6107c012812b06a612bc00d8b60804b00140b184f101e603ac0ea819c80430074055401f8022039c00ec01d003e1ddc3a1401d802e038c00e401f802e00740028055011e13c40b18b7d0d0e16042db802106a6246c7ed83eb081239d200ec7770022243200bc01d003e005c075401f800a00940a58001089a004402a808f03e616f425e801f0346058c435401f801200140128055003e052c04781f30b7a18ec000844d09d200640b185fd02fe10c425b829f07e1009600b80b08037133400d40178002113420f8777002d007600e801f8002113420f8016803b006400881631992039c00a801d0032058c6648001089a007c2fe83eb0042039424e8060803f00640b18cc90161007600c81631992310c2e28c5d1d5a02c2008c011000d005600a800080230f8c229814f003a165c185830f0622058c0a7845309e20f8c13c833103e605fc22485b70066169c2e2863902fa310c6dd81fb03761df46b780630b0e046409b82f91dc50036237800080170364000400981aa000600280010096002c004801f000214642c780ad035a006c07f830b1c060372005c0010012007c28c858f003600341858e0301ba000c7118e6a801300440ad80d70946002400581e903c603a40108dbf10c1002e0028011028e056c0f685b717f201cc0008519001627ec012400b8022051c0008e7f0f220642004c009001600440a3800103fe02b42d08676801300140088f4b00aa056c06b81e302920a4c6df8009011e28da00fc005004e00a402a84a7002210fc0a3801f01d607b404785b717f2313401f80050022055c558800101ba059c00c8163167e33cc04e8229043a3b6c0218daf15a1009e00881470002038c40f80e6802300140138011056e00b409983bb022a053c00f80f3015a006c1ab8b32805b114c000802b8b1e0372013c02719a600a60c98000804f009c0008d63160e2402013c0270052358c0734029800a009c00880010a320ffc0108d7d056e114c61b80dd026601cc2ff8161155605e2013c22f0001004601480210022041c03e8029004e004406b81ad01fe044c0008a41034e357c041822f02a500a6013801100560734014402b835a131c07f8b270056053c37781d103b23e9c0238bc48057035c593803b170100a64398a4c804f00440838113094604b2008c027003e00140088073000214640738f45030e2d0c0bc4027800a01cc000851913ae007c012818915620374257816702c600645b24025831a16ec058401f8b1e0002008c0050002002c44080ad07a21ca2005c0010b1e0032000c001001627ec7ed400b800201c428f8527121a3f6c3fe8e9d132e245a000c005113600140058073000202ac47e890d1afa053c69185bf18ba259c3da85990bb63dac008874300a608ac3fe801f039e1c02008c00500e604746fb808f047e03d40ef8021008a1c02005c005113606b407f8001118a245c486830b1c050006000800b035a131c705400b91fa002c01188c51f5a1d0a005c0e3000300140008011001601cc01281b70a6e00fa012c0990f6a16ec0b68ecc8017078c000801100160262008c01103c6005e055891716821ed2008c0d7035e00045c780970017398469580768003045408988fd1cc2002c14880990002035c0d781ab17120a941838b8c8003001408a8e6100160a4400b801100022ac4122816702c606fc5678afd0502061408e871c8047001444d402183aa08bc3b54013856e01aa006c00500aa006c7d680ea80131c6439c828114a9001e02a8005800e003403e8004800f002403a800d004a004c00383bf01d20d0c26784d5007210f4010813905522a745ea829f01962f7a003c02302ee001c006809f0686043c01c40078012008c0bb8027000e05d2013c007000600140a1846e804700240118075001a00961e3810c804703a400780130686133c26a802181960092006c0090042005400682b28043041c183401f9b32128410e8195190e07347ee401d9e6207b200cc1630032007401180f7003e0f8c25584e90952006c140842f0c7a158401081f6804700741f184e90a32008c0fb85c50ca20024079830b0035008e00f84ab0952008611480e50162321c0ea401f803a146468e849902a216f42db8c370c66313454d8421199e0c2421180f7185e17fc1968ceb01e5007600f80e7003e00740cf84ab0952039464d82d11d5a16dc30b800501e6106c150401f845e2c1400ec4ab0952163c07380e5016234a41a9818303aa02741028cfb18850066117878c80032c7c00040178176000200ac1090001004e0828000802302e4000400f81a60002006c0a10001001e05a800080070004007800301b2034c0068007191e00dc4a0400d8006005400c8017003e003c06c80ff0236004425382e703160032008c00101b6015406c810901a6113403c8011002600c400e4013814607b42de85bf0c66181c2068411096e) (ReplayFast.packedGroup 2 0x1001600240024001800e000c00080db0013002401540078006000406d80058012245a001c0050006146403880111fb5000e0018005001e24340038d210019001e00382070fd10036486800f084a39fa001c001089a0054051814f002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22589 : (runProg 6 (evenMask 217) (s22589,get4 s22589 0) p22589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h26 h27 h28 h30 h47 h56 h64 h68 h76 h84 h87 h90 h91 h98 h102 h107 h110 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s22589 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5588,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1447,(R Z6556 u28 28),Z1447,Z1447⟩,Z2564,Z3707⟩,⟨⟨(R u65 Z428 65),(R (R Z5771 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1773,(R Z6849 u68 68),Z1773,Z1773⟩,Z2744,Z3883⟩,⟨⟨Z689,(R (R Z5854 u56 56) u120 120),Z689,Z689⟩,⟨(R Z2052 u38 38),(R Z7451 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),Z4984⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z6206,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u76 Z2288 76),Z7703,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3415,(R Z5280 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5632,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u126 Z1541 126),(R Z6678 u47 47),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2619,Z3742⟩,⟨⟨(R Z491 u90 90),(R Z5790 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1823,(R (R Z6881 u47 47) u68 68),Z1823,Z1823⟩,(R u126 Z2807 126),Z4227⟩,⟨⟨(R Z780 u12 12),(R Z5875 u68 68),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u121 Z2119 121),(R (R Z7528 u28 28) u47 47),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R u121 Z3155 121) 126),Z5030⟩,⟨⟨Z1079,Z6306,Z1079,Z1079⟩,⟨(R Z2344 u110 110),(R (R Z7741 u28 28) u98 98),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3471,Z5299⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5666,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6757 u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2660,Z3803⟩,⟨⟨(R u76 Z595 76),(R (R Z5813 u107 107) u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1849,Z7018,Z1849,Z1849⟩,(R u121 Z2952 121),Z4483⟩,⟨⟨(R u65 Z851 65),(R (R Z6000 u68 68) u98 98),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2162 u58 58),Z7581,(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u126 (R Z3210 u110 110) 126),(R (R Z5054 u56 56) u120 120)⟩,⟨⟨Z1125,Z6404,Z1125,Z1125⟩,⟨Z2472,(R Z7772 u98 98),Z2472,Z2472⟩,Z3570,Z5516⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5703,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1659,(R (R Z6829 u28 28) u68 68),Z1659,Z1659⟩,(R u20 Z2686 20),Z3861⟩,⟨⟨(R Z650 u69 69),(R Z5834 u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u102 Z1954 102),(R Z7205 u28 28),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u57 Z3019 57),(R (R Z4683 u56 56) u120 120)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6102,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2250,Z7629,Z2250,Z2250⟩,Z3339,Z5245⟩,⟨⟨(R u20 Z1193 20),(R Z6484 u47 47),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2507,Z7828,Z2507,Z2507⟩,Z3620,Z5566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5597 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1471 u30 30),(R Z6592 u47 47),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R Z2581 u58 58),Z3715⟩,⟨⟨Z440,(R (R Z5776 u56 56) u120 120),Z440,Z440⟩,⟨Z1788,(R (R Z6856 u68 68) u98 98),Z1788,Z1788⟩,Z2766,Z4071⟩,⟨⟨(R Z702 u110 110),(R Z5859 u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z2083,Z7499,Z2083,Z2083⟩,Z3116,(R (R Z4999 u56 56) u120 120)⟩,⟨⟨(R Z1049 u23 23),Z6226,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2302,Z7716,Z2302,Z2302⟩,Z3427,(R (R Z5284 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5637 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1553,(R Z6690 u47 47),Z1553,Z1553⟩,Z2632,Z3760⟩,⟨⟨(R u76 Z573 76),(R (R Z5795 u107 107) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1827,(R Z6929 u47 47),Z1827,Z1827⟩,Z2825,(R Z4251 u127 127)⟩,⟨⟨Z800,(R Z5964 u68 68),Z800,Z800⟩,⟨Z2136,(R (R Z7543 u47 47) u98 98),Z2136,Z2136⟩,(R u62 Z3182 62),(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R Z1098 u30 30),Z6350,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u62 Z2354 62),(R Z7749 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3512,(R (R Z5304 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5674 u107 107),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1641,(R Z6795 u68 68),Z1641,Z1641⟩,Z2664,Z3810⟩,⟨⟨Z599,Z5817,Z599,Z599⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z7085 u28 28),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,(R u121 Z2956 121),(R (R Z4579 u56 56) u120 120)⟩,⟨⟨(R u26 Z873 26),(R Z6016 u68 68),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R Z2187 u98 98) u110 110),(R Z7588 u28 28),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,(R Z3237 u47 47),Z5229⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R Z6412 u28 28),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2485,(R Z7799 u98 98),Z2485,Z2485⟩,Z3579,Z5527⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z5755 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1672 1),(R Z6834 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2706,Z3866⟩,⟨⟨Z654,(R (R Z5840 u56 56) u120 120),Z654,Z654⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u110 110),(R Z7252 u28 28),(R (R u102 (R Z1972 u98 98) 102) u110 110),(R (R u102 (R Z1972 u98 98) 102) u110 110)⟩,(R u57 Z3029 57),(R (R (R Z4727 u56 56) u120 120) u127 127)⟩,⟨⟨(R u20 Z971 20),Z6126,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2259,(R Z7647 u28 28),Z2259,Z2259⟩,Z3353,(R Z5268 u107 107)⟩,⟨⟨(R u121 Z1280 121),(R Z6502 u98 98),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u57 Z2516 57),Z3642,(R (R Z5574 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5614 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1490,(R (R Z6620 u47 47) u98 98),Z1490,Z1490⟩,(R Z2586 u58 58),Z3722⟩,⟨⟨(R Z462 u12 12),(R Z5782 u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z6864 u68 68),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,Z2771,Z4099⟩,⟨⟨(R u7 Z710 7),(R (R Z5863 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u57 Z2093 57),(R Z7514 u98 98),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3120,(R (R Z5018 u56 56) u120 120)⟩,⟨⟨Z1054,(R Z6256 u28 28),Z1054,Z1054⟩,⟨(R Z2318 u47 47),(R Z7730 u47 47),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3446,Z5290⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5643,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z1565 27),Z6710,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2638,Z3778⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1831,(R Z6972 u28 28),Z1831,Z1831⟩,(R u57 Z2938 57),(R Z4387 u107 107)⟩,⟨⟨(R u1 Z814 1),(R Z5978 u68 68),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2145,Z7555,Z2145,Z2145⟩,(R u126 Z3197 126),Z5043⟩,⟨⟨Z1108,(R Z6363 u28 28),Z1108,Z1108⟩,⟨(R u62 Z2367 62),(R Z7759 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3524,(R Z5309 u127 127)⟩⟩,⟨⟨⟨(R u102 Z292 102),Z5689,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1650,(R Z6807 u68 68),Z1650,Z1650⟩,Z2669,Z3835⟩,⟨⟨Z625,Z5824,Z625,Z625⟩,⟨Z1871,Z7106,Z1871,Z1871⟩,(R u121 Z2961 121),(R (R (R Z4611 u56 56) u107 107) u120 120)⟩,⟨⟨(R u26 Z882 26),(R Z6024 u68 68),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z2210 u47 47),(R Z7592 u28 28),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R (R Z3315 u120 120) u127 127),(R Z5234 u127 127)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z6428,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2497,(R Z7808 u98 98),Z2497,Z2497⟩,Z3594,Z5545⟩⟩,⟨⟨⟨(R u1 Z396 1),(R (R Z5760 u107 107) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u65 Z1703 65),(R (R Z6839 u28 28) u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2717 u84 84) u120 120),Z3875⟩,⟨⟨(R Z676 u30 30),(R (R Z5844 u56 56) u120 120),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u7 Z1984 7),(R Z7322 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 (R u27 Z3033 27) 57),Z4933⟩,⟨⟨(R u20 Z977 20),(R Z6158 u47 47),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2280,Z7680,Z2280,Z2280⟩,Z3375,Z5272⟩,⟨⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z6522 u47 47),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,(R u121 Z2541 121),Z3663,(R (R Z5578 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z5622 u56 56) u107 107) u120 120),Z35,Z35⟩,⟨Z1498,(R Z6642 u47 47),Z1498,Z1498⟩,(R Z2610 u98 98),Z3735⟩,⟨⟨(R u76 Z477 76),(R (R Z5786 u56 56) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1819,(R Z6874 u68 68),Z1819,Z1819⟩,(R u62 Z2790 62),Z4199⟩,⟨⟨(R u7 Z722 7),(R (R Z5869 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u57 Z2102 57),(R Z7522 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u62 (R u57 Z3125 57) 62),(R (R (R Z5026 u56 56) u107 107) u120 120)⟩,⟨⟨(R u87 Z1064 87),(R Z6284 u47 47),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2334,(R Z7737 u28 28),Z2334,Z2334⟩,Z3456,Z5294⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5649 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),(R Z6737 u68 68),(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,Z2647,Z3786⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1835,(R (R Z6993 u28 28) u98 98),Z1835,Z1835⟩,(R (R u57 (R Z2948 u25 25) 57) u58 58),Z4431⟩,⟨⟨(R u65 Z840 65),(R (R Z5990 u28 28) u68 68),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2154,Z7566,Z2154,Z2154⟩,(R u126 Z3203 126),(R (R Z5048 u56 56) u120 120)⟩,⟨⟨Z1119,Z6386,Z1119,Z1119⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R Z7763 u28 28) u47 47),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3564,Z5509⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),Z5696,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1655,(R Z6814 u68 68),Z1655,Z1655⟩,(R u20 Z2676 20),Z3854⟩,⟨⟨Z644,(R (R Z5829 u56 56) u120 120),Z644,Z644⟩,⟨(R u102 Z1902 102),(R Z7132 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4647 u127 127)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6058,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2244,(R Z7596 u28 28),Z2244,Z2244⟩,Z3325,Z5241⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z6442,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R Z2502 u110 110),(R Z7820 u47 47),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3614,(R Z5554 u107 107)⟩⟩,⟨⟨⟨(R u65 Z421 65),Z5766,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1732,(R (R Z6844 u28 28) u68 68),Z1732,Z1732⟩,Z2726,Z3879⟩,⟨⟨Z680,(R Z5849 u127 127),Z680,Z680⟩,⟨(R u7 Z1996 7),(R Z7408 u47 47),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3071,Z4975⟩,⟨⟨(R u20 Z986 20),Z6184,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u76 Z2284 76),(R Z7693 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3384,(R Z5276 u127 127)⟩,⟨⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),(R Z6534 u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,(R u121 Z2548 121),Z3690,(R Z5583 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5589 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1461,(R Z6562 u28 28),Z1461,Z1461⟩,Z2566,Z3708⟩,⟨⟨(R u65 Z430 65),Z5772,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1779,(R Z6852 u68 68),Z1779,Z1779⟩,Z2745,Z3884⟩,⟨⟨Z692,(R Z5856 u127 127),Z692,Z692⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z7466 u98 98),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,Z3106,Z4985⟩,⟨⟨Z1023,Z6218,Z1023,Z1023⟩,⟨(R Z2289 u107 107),(R Z7705 u98 98),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3417,(R Z5281 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5633,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u126 Z1542 126),(R Z6680 u47 47),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2620,Z3756⟩,⟨⟨Z493,(R Z5792 u107 107),Z493,Z493⟩,⟨Z1824,Z6920,Z1824,Z1824⟩,(R u126 (R u102 Z2815 102) 126),Z4237⟩,⟨⟨(R Z783 u12 12),(R Z5954 u68 68),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u121 Z2126 121),(R Z7529 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5033 u56 56) u120 120)⟩,⟨⟨Z1080,Z6330,Z1080,Z1080⟩,⟨(R Z2345 u110 110),(R (R Z7743 u28 28) u98 98),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3472,(R (R Z5300 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5667,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1638,(R (R Z6761 u47 47) u68 68),Z1638,Z1638⟩,Z2661,Z3806⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1850,(R Z7019 u47 47),Z1850,Z1850⟩,(R u121 Z2953 121),(R Z4511 u127 127)⟩,⟨⟨(R u65 Z853 65),(R Z6002 u68 68),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z2183 u98 98) u110 110),Z7584,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,(R (R Z3232 u47 47) u64 64),(R (R (R Z5055 u56 56) u120 120) u127 127)⟩,⟨⟨Z1126,Z6406,Z1126,Z1126⟩,⟨(R (R Z2475 u47 47) u64 64),Z7778,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3572,Z5517⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5705 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1663 1),(R Z6830 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2694,Z3862⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5835 u56 56) u120 120),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u102 Z1960 102),(R Z7217 u28 28),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u57 Z3020 57),(R (R Z4699 u56 56) u120 120)⟩,⟨⟨(R u27 (R u20 Z926 20) 27),Z6108,(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z2253,(R Z7630 u47 47),Z2253,Z2253⟩,Z3341,(R Z5249 u107 107)⟩,⟨⟨(R u87 Z1210 87),(R Z6494 u28 28),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u57 Z2509 57),(R Z7830 u47 47),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3633,Z5568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5608 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1472 u25 25) u30 30),(R Z6602 u98 98),(R (R Z1472 u25 25) u30 30),(R (R Z1472 u25 25) u30 30)⟩,(R Z2582 u58 58),Z3716⟩,⟨⟨(R u26 Z446 26),Z5777,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1789,(R (R Z6858 u68 68) u98 98),Z1789,Z1789⟩,Z2767,Z4075⟩,⟨⟨(R Z703 u110 110),(R (R Z5860 u56 56) u120 120),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u57 Z2086 57),(R Z7502 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3117,(R Z5012 u107 107)⟩,⟨⟨(R u87 Z1050 87),Z6244,(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨Z2304,Z7723,Z2304,Z2304⟩,Z3441,Z5286⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5638,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z1554 27),Z6694,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2634,Z3762⟩,⟨⟨(R u76 Z575 76),(R Z5796 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1828,(R Z6936 u28 28),Z1828,Z1828⟩,Z2836,Z4371⟩,⟨⟨(R u76 Z803 76),(R Z5966 u68 68),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z2140,(R Z7549 u47 47),Z2140,Z2140⟩,(R u62 Z3191 62),Z5040⟩,⟨⟨(R Z1101 u30 30),Z6358,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u62 Z2358 62),(R Z7750 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3517,(R Z5306 u127 127)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R (R Z5677 u56 56) u107 107) u120 120),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1643,(R (R Z6796 u28 28) u68 68),Z1643,Z1643⟩,Z2665,Z3823⟩,⟨⟨Z609,Z5819,Z609,Z609⟩,⟨(R (R Z1867 u68 68) u98 98),Z7096,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,(R u121 Z2957 121),(R Z4587 u127 127)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R Z6018 u47 47) u68 68),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R (R Z2188 u98 98) u110 110),(R (R Z7589 u28 28) u98 98),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,(R u126 Z3302 126),Z5231⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R Z6418 u98 98),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2487,(R Z7801 u98 98),Z2487,Z2487⟩,Z3589,Z5528⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z5757 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1698 65),(R Z6835 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2713 u120 120),Z3868⟩,⟨⟨Z656,Z5841,Z656,Z656⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),(R Z7256 u28 28),(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,(R u57 Z3030 57),Z4924⟩,⟨⟨(R u20 Z973 20),(R Z6130 u28 28),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2264 u12 12),(R Z7651 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3355,Z5269⟩,⟨⟨(R (R Z1282 u90 90) u91 91),Z6506,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R u57 Z2518 57),Z3645,Z5575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5615,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1495,(R Z6622 u98 98),Z1495,Z1495⟩,Z2590,Z3725⟩,⟨⟨(R u76 Z467 76),(R (R Z5783 u56 56) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R Z6865 u68 68),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,Z2772,(R (R Z4109 u56 56) u120 120)⟩,⟨⟨(R u7 Z713 7),(R Z5865 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u57 Z2095 57),Z7517,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3121,(R Z5020 u127 127)⟩,⟨⟨Z1056,Z6260,Z1056,Z1056⟩,⟨(R Z2319 u47 47),(R (R Z7733 u28 28) u98 98),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3451,(R Z5291 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5644 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z1566 27),Z6712,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2642,Z3780⟩,⟨⟨(R u76 Z582 76),(R Z5805 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1832,(R Z6979 u47 47),Z1832,Z1832⟩,(R u57 Z2939 57),Z4391⟩,⟨⟨(R u1 Z817 1),(R Z5980 u68 68),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2147,(R Z7561 u47 47),Z2147,Z2147⟩,(R u126 Z3199 126),(R (R Z5044 u56 56) u120 120)⟩,⟨⟨Z1113,(R Z6364 u28 28),Z1113,Z1113⟩,⟨(R Z2370 u38 38),(R (R Z7760 u28 28) u47 47),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3531,(R (R Z5310 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z5690 u56 56) u120 120),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1652,(R (R Z6808 u28 28) u68 68),Z1652,Z1652⟩,(R u20 Z2670 20),Z3837⟩,⟨⟨Z631,(R (R Z5825 u56 56) u120 120),Z631,Z631⟩,⟨Z1888,(R Z7115 u47 47),Z1888,Z1888⟩,(R u121 Z2962 121),(R (R Z4619 u107 107) u127 127)⟩,⟨⟨(R u26 Z884 26),(R Z6026 u68 68),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z2212 u47 47),(R Z7593 u28 28),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3318,Z5237⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z6430,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2498,(R Z7810 u98 98),Z2498,Z2498⟩,Z3595,Z5547⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5762,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1704 65),(R (R (R Z6840 u28 28) u68 68) u98 98),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2718 u84 84) u120 120),Z3876⟩,⟨⟨(R Z677 u30 30),(R Z5846 u127 127),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u7 Z1987 7),(R Z7357 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 (R u27 Z3034 27) 57),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R u20 Z980 20),Z6162,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u76 Z2281 76),(R Z7688 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3376,Z5273⟩,⟨⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6524 u47 47),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2542 121),Z3665,(R Z5580 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5624 u107 107) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u126 Z1530 126),(R Z6644 u47 47),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2611 u98 98),Z3737⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1820,(R Z6876 u68 68),Z1820,Z1820⟩,(R (R Z2795 u38 38) u56 56),Z4203⟩,⟨⟨Z758,(R (R (R Z5870 u56 56) u120 120) u127 127),Z758,Z758⟩,⟨Z2105,(R Z7524 u28 28),Z2105,Z2105⟩,(R u62 (R u57 Z3129 57) 62),(R Z5027 u107 107)⟩,⟨⟨Z1067,Z6286,Z1067,Z1067⟩,⟨Z2336,(R (R Z7738 u28 28) u47 47),Z2336,Z2336⟩,Z3458,(R (R Z5295 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5650 u56 56) u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1606,(R (R Z6738 u28 28) u68 68),Z1606,Z1606⟩,Z2649,Z3789⟩,⟨⟨(R u76 Z591 76),(R (R Z5810 u107 107) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1836,(R Z6996 u28 28),Z1836,Z1836⟩,(R u121 Z2949 121),Z4439⟩,⟨⟨(R u65 Z843 65),(R (R Z5992 u28 28) u68 68),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2157 u58 58),(R Z7568 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R u126 Z3204 126),(R Z5050 u127 127)⟩,⟨⟨Z1121,Z6394,Z1121,Z1121⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R Z7765 u28 28),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127)⟩,Z3566,Z5511⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5699 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1656,(R (R Z6815 u47 47) u68 68),Z1656,Z1656⟩,Z2680,Z3858⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5831 u127 127),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u102 Z1903 102),(R (R Z7134 u28 28) u47 47),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4663 u56 56) u120 120)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6062 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2245,Z7603,Z2245,Z2245⟩,Z3327,Z5242⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z6446,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R Z2503 u110 110),Z7823,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3615,(R Z5555 u107 107)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z5767 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1734 u38 38),(R (R Z6846 u28 28) u68 68),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2731,Z3880⟩,⟨⟨Z683,(R (R Z5850 u56 56) u120 120),Z683,Z683⟩,⟨Z2030,(R Z7413 u28 28),Z2030,Z2030⟩,(R (R Z3092 u58 58) u64 64),(R (R Z4976 u56 56) u120 120)⟩,⟨⟨(R u20 Z989 20),Z6190,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2285,(R (R Z7694 u28 28) u47 47),Z2285,Z2285⟩,Z3385,(R Z5277 u107 107)⟩,⟨⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),(R Z6536 u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,(R u121 Z2550 121),Z3691,(R (R Z5584 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5591,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1469 u25 25) u30 30),(R Z6566 u28 28),(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,Z2573,Z3710⟩,⟨⟨(R u65 Z431 65),Z5774,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1782,(R (R Z6853 u47 47) u68 68),Z1782,Z1782⟩,Z2757,Z3885⟩,⟨⟨Z695,(R (R Z5857 u56 56) u120 120),Z695,Z695⟩,⟨(R u102 Z2067 102),Z7490,(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3114,(R (R Z4988 u56 56) u120 120)⟩,⟨⟨Z1032,(R Z6222 u47 47),Z1032,Z1032⟩,⟨Z2295,(R Z7708 u98 98),Z2295,Z2295⟩,Z3422,(R (R (R Z5282 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5634,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u126 Z1546 126),Z6682,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2623,Z3758⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5793 u56 56) u107 107) u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1825,(R Z6922 u28 28),Z1825,Z1825⟩,(R u126 Z2816 126),Z4239⟩,⟨⟨(R u76 Z796 76),(R Z5958 u68 68),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u121 Z2128 121),(R Z7530 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u121 Z3157 121) 126),Z5034⟩,⟨⟨Z1088,(R Z6338 u47 47),Z1088,Z1088⟩,⟨(R Z2346 u110 110),(R (R Z7744 u28 28) u98 98),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3477,Z5301⟩⟩,⟨⟨⟨Z247,Z5668,Z247,Z247⟩,⟨Z1639,(R (R Z6790 u47 47) u68 68),Z1639,Z1639⟩,Z2662,Z3808⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1852,(R Z7024 u47 47),Z1852,Z1852⟩,(R u121 Z2954 121),(R Z4555 u107 107)⟩,⟨⟨Z859,(R Z6010 u68 68),Z859,Z859⟩,⟨(R Z2185 u110 110),(R Z7585 u47 47),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R Z3233 u64 64),Z5222⟩,⟨⟨Z1127,Z6408,Z1127,Z1127⟩,⟨(R (R Z2477 u47 47) u64 64),Z7796,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3574,(R (R Z5518 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1666 1),(R (R Z6831 u68 68) u98 98),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2695,Z3863⟩,⟨⟨Z652,(R (R (R Z5836 u56 56) u120 120) u127 127),Z652,Z652⟩,⟨(R u102 Z1966 102),(R Z7238 u28 28),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u57 Z3021 57),(R (R Z4711 u56 56) u120 120)⟩,⟨⟨(R u87 Z956 87),Z6118,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z2254,Z7632,Z2254,Z2254⟩,Z3351,Z5254⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z6496 u28 28),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u57 Z2512 57),(R Z7831 u47 47),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3635,(R (R Z5569 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5610,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1476,(R Z6610 u98 98),Z1476,Z1476⟩,(R Z2584 u58 58),Z3718⟩,⟨⟨(R u26 Z450 26),(R Z5778 u127 127),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R Z6859 u68 68) u98 98),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,Z2769,(R Z4087 u107 107)⟩,⟨⟨(R Z704 u110 110),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u57 Z2089 57),(R Z7512 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3118,Z5015⟩,⟨⟨(R u87 Z1051 87),Z6248,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2313,Z7725,Z2313,Z2313⟩,Z3443,Z5288⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5640 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1557,(R Z6702 u47 47),Z1557,Z1557⟩,Z2635,Z3763⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1829,(R Z6961 u28 28),Z1829,Z1829⟩,(R u87 Z2864 87),Z4375⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5970 u68 68),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z2141,Z7550,Z2141,Z2141⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z5041 u127 127)⟩,⟨⟨(R Z1102 u30 30),Z6359,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u62 Z2360 62),(R Z7752 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3519,(R (R Z5307 u56 56) u120 120)⟩⟩,⟨⟨⟨Z290,(R (R Z5684 u56 56) u120 120),Z290,Z290⟩,⟨Z1646,(R Z6797 u68 68),Z1646,Z1646⟩,Z2666,Z3830⟩,⟨⟨Z620,(R (R Z5820 u56 56) u120 120),Z620,Z620⟩,⟨(R (R Z1868 u68 68) u98 98),(R Z7097 u28 28),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,(R u121 Z2958 121),(R Z4591 u107 107)⟩,⟨⟨(R u20 Z877 20),(R (R Z6020 u47 47) u68 68),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2191,(R Z7590 u28 28),Z2191,Z2191⟩,(R u126 Z3303 126),(R (R Z5232 u56 56) u120 120)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z6422,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2489,(R (R Z7805 u47 47) u98 98),Z2489,Z2489⟩,Z3591,(R (R Z5529 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1700 65),(R (R Z6836 u47 47) u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2714 u84 84) u120 120),Z3873⟩,⟨⟨Z657,(R Z5842 u127 127),Z657,Z657⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u110 110),(R Z7262 u47 47),(R (R u102 (R Z1976 u98 98) 102) u110 110),(R (R u102 (R Z1976 u98 98) 102) u110 110)⟩,(R u57 (R u27 Z3031 27) 57),Z4927⟩,⟨⟨(R u20 Z974 20),(R Z6132 u28 28),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2268 u12 12),(R Z7665 u98 98),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3359,Z5270⟩,⟨⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z6514,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2535 121),Z3647,(R Z5576 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5616 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1496,Z6634,Z1496,Z1496⟩,(R Z2607 u98 98),Z3729⟩,⟨⟨(R u76 Z470 76),Z5784,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R Z6866 u47 47) u68 68),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R u62 Z2777 62),(R (R Z4111 u56 56) u120 120)⟩,⟨⟨(R u7 Z716 7),(R (R Z5866 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u57 Z2097 57),Z7518,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3123,(R Z5021 u107 107)⟩,⟨⟨Z1058,Z6268,Z1058,Z1058⟩,⟨Z2320,(R Z7734 u28 28),Z2320,Z2320⟩,Z3452,Z5292⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5646 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z1572 27),(R (R Z6728 u47 47) u68 68),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2645,Z3783⟩,⟨⟨(R u76 Z584 76),(R (R Z5806 u107 107) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1833,(R Z6989 u47 47),Z1833,Z1833⟩,(R u57 Z2940 57),Z4399⟩,⟨⟨(R u1 Z823 1),(R Z5982 u68 68),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2149,Z7562,Z2149,Z2149⟩,(R u126 Z3200 126),Z5045⟩,⟨⟨Z1114,(R Z6370 u98 98),Z1114,Z1114⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),(R Z7761 u28 28),(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,Z3534,(R (R (R Z5311 u56 56) u120 120) u127 127)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5693,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1653,(R Z6809 u68 68),Z1653,Z1653⟩,Z2674,Z3840⟩,⟨⟨Z632,Z5826,Z632,Z632⟩,⟨(R Z1893 u38 38),(R Z7118 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u121 Z2963 121),Z4635⟩,⟨⟨Z897,Z6050,Z897,Z897⟩,⟨Z2242,(R (R Z7594 u28 28) u47 47),Z2242,Z2242⟩,Z3321,(R Z5238 u107 107)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z6434,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2500,(R (R Z7812 u47 47) u98 98),Z2500,Z2500⟩,Z3596,(R (R Z5548 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z415 65),Z5764,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1706 u98 98),(R (R Z6841 u28 28) u68 68),(R Z1706 u98 98),(R Z1706 u98 98)⟩,Z2719,Z3877⟩,⟨⟨(R Z678 u30 30),(R (R Z5847 u56 56) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u7 Z1990 7),(R Z7367 u47 47),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3046 121),Z4966⟩,⟨⟨(R u20 Z982 20),Z6164,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2282,(R Z7690 u28 28),Z2282,Z2282⟩,Z3380,(R (R Z5274 u56 56) u120 120)⟩,⟨⟨(R u27 Z1358 27),Z6526,(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R u121 Z2544 121),Z3670,(R (R Z5581 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5629 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u126 Z1535 126),Z6646,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2612 u98 98),Z3739⟩,⟨⟨(R u76 Z481 76),(R Z5788 u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1821,(R (R Z6878 u47 47) u68 68),Z1821,Z1821⟩,(R u126 Z2803 126),(R Z4219 u107 107)⟩,⟨⟨Z774,(R Z5871 u127 127),Z774,Z774⟩,⟨(R u121 Z2115 121),(R Z7526 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z5028 u107 107) u127 127)⟩,⟨⟨(R Z1074 u69 69),Z6292,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2339,(R Z7739 u28 28),Z2339,Z2339⟩,Z3469,Z5296⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6746 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2651,Z3792⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R (R Z5811 u56 56) u107 107) u120 120),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1837,(R Z6999 u28 28),Z1837,Z1837⟩,(R u121 Z2950 121),Z4443⟩,⟨⟨(R u65 Z845 65),(R Z5994 u68 68),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2159 u58 58),(R Z7578 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u126 Z3206 126),(R (R Z5051 u56 56) u120 120)⟩,⟨⟨Z1123,Z6395,Z1123,Z1123⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R Z7768 u28 28),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127)⟩,Z3568,Z5514⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5701 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1657,(R Z6816 u68 68),Z1657,Z1657⟩,(R u20 Z2681 20),Z3859⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5832 u56 56) u120 120),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u102 Z1905 102),(R (R Z7149 u47 47) u98 98),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4671 u127 127)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6080,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2247,Z7616,Z2247,Z2247⟩,Z3331,Z5243⟩,⟨⟨(R u87 Z1177 87),Z6450,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2504 u110 110),Z7825,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3616,(R (R (R Z5556 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z424 65),Z5768,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1735 u38 38),(R (R Z6847 u28 28) u68 68),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2735,Z3881⟩,⟨⟨Z684,(R (R (R Z5851 u56 56) u120 120) u127 127),Z684,Z684⟩,⟨Z2035,Z7421,Z2035,Z2035⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4978 u127 127)⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z6196 u28 28),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u76 Z2286 76),(R Z7695 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3386,(R Z5278 u107 107)⟩,⟨⟨(R u76 Z1439 76),(R (R Z6538 u28 28) u98 98),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u121 Z2551 121),Z3696,(R (R (R Z5585 u56 56) u120 120) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5595 u56 56) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1470 u25 25) u30 30),Z6588,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,Z2576,Z3713⟩,⟨⟨Z436,Z5775,Z436,Z436⟩,⟨Z1787,(R Z6854 u68 68),Z1787,Z1787⟩,Z2764,Z3886⟩,⟨⟨(R Z701 u110 110),Z5858,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z7491 u28 28),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3115,(R Z4990 u127 127)⟩,⟨⟨(R Z1044 u23 23),(R Z6224 u47 47),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2300,Z7714,Z2300,Z2300⟩,Z3425,(R Z5283 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5635 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1547 u90 90),Z6686,(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2629,Z3759⟩,⟨⟨(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),(R Z5794 u107 107),(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107)⟩,⟨Z1826,Z6923,Z1826,Z1826⟩,(R u126 (R u102 Z2818 102) 126),(R (R Z4243 u56 56) u120 120)⟩,⟨⟨(R u76 Z797 76),(R Z5962 u68 68),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z2131 u107 107),Z7537,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u62 Z3181 62),Z5036⟩,⟨⟨(R Z1097 u30 30),Z6342,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u62 Z2351 62),(R (R Z7746 u28 28) u98 98),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3509,(R Z5302 u127 127)⟩⟩,⟨⟨⟨Z268,(R (R Z5669 u56 56) u120 120),Z268,Z268⟩,⟨Z1640,(R Z6793 u68 68),Z1640,Z1640⟩,Z2663,Z3809⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z5816 u107 107) u127 127),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1861,(R Z7035 u47 47),Z1861,Z1861⟩,(R u121 Z2955 121),Z4559⟩,⟨⟨Z864,(R Z6014 u68 68),Z864,Z864⟩,⟨(R Z2186 u98 98),Z7586,(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R (R Z3234 u47 47) u64 64),Z5225⟩,⟨⟨Z1128,(R Z6410 u28 28),Z1128,Z1128⟩,⟨(R Z2480 u64 64),(R Z7798 u98 98),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3575,Z5519⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z5753 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1668 1),(R Z6832 u68 68),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2700,Z3864⟩,⟨⟨Z653,Z5838,Z653,Z653⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u110 110),(R Z7248 u28 28),(R (R u102 (R Z1971 u98 98) 102) u110 110),(R (R u102 (R Z1971 u98 98) 102) u110 110)⟩,(R u57 (R u27 Z3022 27) 57),(R (R Z4723 u56 56) u120 120)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z6120,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z2256,(R Z7633 u28 28),Z2256,Z2256⟩,Z3352,(R (R Z5255 u56 56) u120 120)⟩,⟨⟨(R u121 Z1279 121),Z6498,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2515 57),Z7844,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3641,(R Z5571 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5611,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1487,(R Z6614 u98 98),Z1487,Z1487⟩,(R Z2585 u58 58),Z3719⟩,⟨⟨(R u26 Z459 26),(R (R Z5780 u56 56) u120 120),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z6861 u68 68) u98 98),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,Z2770,Z4091⟩,⟨⟨(R u7 Z707 7),(R Z5862 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u57 Z2091 57),Z7513,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3119,Z5017⟩,⟨⟨(R u87 Z1053 87),(R Z6254 u28 28),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R Z2316 u47 47),Z7728,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3445,(R (R Z5289 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5642 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u27 Z1560 27),(R Z6708 u47 47),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2637,Z3776⟩,⟨⟨(R u76 Z578 76),(R Z5803 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1830,(R Z6968 u47 47),Z1830,Z1830⟩,(R (R (R Z2872 u103 103) u120 120) u127 127),Z4383⟩,⟨⟨Z811,(R Z5974 u68 68),Z811,Z811⟩,⟨Z2143,(R Z7554 u47 47),Z2143,Z2143⟩,(R u126 Z3195 126),Z5042⟩,⟨⟨Z1103,(R Z6362 u28 28),Z1103,Z1103⟩,⟨(R u62 Z2364 62),(R Z7753 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3521,Z5308⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z5686 u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1649,(R Z6804 u68 68),Z1649,Z1649⟩,Z2668,Z3833⟩,⟨⟨Z621,Z5821,Z621,Z621⟩,⟨(R (R Z1870 u68 68) u98 98),Z7105,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,(R u121 Z2959 121),(R Z4607 u107 107)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z6022 u68 68),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z2198,(R Z7591 u28 28),Z2198,Z2198⟩,(R u126 Z3306 126),Z5233⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z6424,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2490,(R Z7806 u98 98),Z2490,Z2490⟩,Z3593,(R Z5531 u127 127)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5759 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1701 65),(R Z6837 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2715 u84 84) u120 120),Z3874⟩,⟨⟨Z663,Z5843,Z663,Z663⟩,⟨(R u7 Z1981 7),(R Z7270 u98 98),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3032 57),Z4931⟩,⟨⟨(R u20 Z976 20),Z6142,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2279,Z7676,Z2279,Z2279⟩,Z3373,Z5271⟩,⟨⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z6518,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2538 121),Z3651,Z5577⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5618 u107 107),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1497,Z6638,Z1497,Z1497⟩,Z2608,Z3733⟩,⟨⟨Z473,(R Z5785 u127 127),Z473,Z473⟩,⟨Z1818,(R Z6867 u68 68),Z1818,Z1818⟩,(R u62 Z2781 62),(R Z4119 u127 127)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u57 Z2099 57),Z7520,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3124,(R Z5023 u107 107)⟩,⟨⟨(R u87 Z1062 87),Z6272,(R u87 Z1062 87),(R u87 Z1062 87)⟩,⟨(R Z2321 u47 47),(R Z7736 u28 28),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3455,Z5293⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5647 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u87 Z1581 87),(R Z6735 u68 68),(R u87 Z1581 87),(R u87 Z1581 87)⟩,Z2646,Z3784⟩,⟨⟨(R u76 Z585 76),(R Z5807 u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1834,(R Z6992 u28 28),Z1834,Z1834⟩,(R u57 Z2945 57),(R (R Z4411 u56 56) u120 120)⟩,⟨⟨(R Z833 u25 25),(R Z5986 u68 68),(R Z833 u25 25),(R Z833 u25 25)⟩,⟨Z2151,(R Z7564 u47 47),Z2151,Z2151⟩,(R u126 Z3201 126),(R Z5046 u127 127)⟩,⟨⟨Z1115,Z6374,Z1115,Z1115⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z7762 u28 28),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,Z3563,(R Z5312 u127 127)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5695 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1654,(R Z6811 u68 68),Z1654,Z1654⟩,(R u20 Z2675 20),Z3841⟩,⟨⟨Z635,(R Z5827 u127 127),Z635,Z635⟩,⟨(R Z1894 u38 38),Z7126,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u121 Z2964 121),(R (R Z4639 u56 56) u120 120)⟩,⟨⟨Z909,Z6052,Z909,Z909⟩,⟨Z2243,(R Z7595 u28 28),Z2243,Z2243⟩,Z3323,Z5240⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R Z6440 u47 47),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R Z2501 u110 110),(R Z7813 u98 98),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3613,(R Z5550 u127 127)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R (R Z5765 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1726,(R (R Z6843 u28 28) u68 68),Z1726,Z1726⟩,Z2723,Z3878⟩,⟨⟨Z679,Z5848,Z679,Z679⟩,⟨(R u7 Z1993 7),Z7379,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3069 u91 91) u107 107) u127 127),Z4973⟩,⟨⟨(R u20 Z983 20),Z6172,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u76 Z2283 76),(R Z7692 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3382,Z5275⟩,⟨⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),Z6530,(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,(R u121 Z2547 121),Z3689,Z5582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5631 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u126 Z1536 126),(R Z6664 u47 47),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2613,Z3741⟩,⟨⟨Z484,(R Z5789 u107 107),Z484,Z484⟩,⟨Z1822,(R Z6879 u68 68),Z1822,Z1822⟩,(R u126 (R u102 Z2806 102) 126),Z4223⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5872 u56 56) u120 120) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u121 Z2117 121),(R Z7527 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z3131 57) 62),Z5029⟩,⟨⟨Z1076,Z6300,Z1076,Z1076⟩,⟨(R Z2342 u110 110),(R Z7740 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3470,Z5298⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5652 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6754 u28 28) u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2656,Z3801⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z5812 u107 107),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1838,(R Z7000 u28 28),Z1838,Z1838⟩,(R u121 Z2951 121),(R (R Z4459 u56 56) u120 120)⟩,⟨⟨(R u65 Z847 65),(R (R Z5998 u68 68) u98 98),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z2161 u58 58),Z7579,(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R u126 Z3208 126),Z5052⟩,⟨⟨Z1124,Z6398,Z1124,Z1124⟩,⟨Z2454,(R Z7769 u98 98),Z2454,Z2454⟩,Z3569,Z5515⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5702 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1658,(R Z6827 u68 68),Z1658,Z1658⟩,(R u20 Z2682 20),Z3860⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5833,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z7185 u47 47),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,Z3018,(R (R Z4681 u56 56) u120 120)⟩,⟨⟨(R Z915 u90 90),(R Z6092 u47 47),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2248,Z7628,Z2248,Z2248⟩,Z3333,(R (R Z5244 u56 56) u120 120)⟩,⟨⟨Z1182,Z6472,Z1182,Z1182⟩,⟨(R Z2506 u110 110),(R Z7827 u47 47),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3619,Z5562⟩⟩,⟨⟨⟨(R u65 Z427 65),Z5770,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1765,(R (R Z6848 u68 68) u98 98),Z1765,Z1765⟩,Z2741,Z3882⟩,⟨⟨Z686,Z5853,Z686,Z686⟩,⟨Z2048,(R Z7441 u47 47),Z2048,Z2048⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4981⟩,⟨⟨(R (R u20 Z994 20) u28 28),Z6200,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u76 Z2287 76),(R Z7696 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3413,(R Z5279 u107 107)⟩,⟨⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z6542 u28 28),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,Z2560,Z3703,(R Z5586 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22589 ok22589)
