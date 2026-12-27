import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s34684 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10470088732) (lf 1071984269562069086) (lf 90117)) (node (lf 125905692565637) (lf 85769021095964) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 126450951569480) (lf 1663051) (lf 1663051)) (node (lf 202317522370608) (lf 1044923084412551188) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1400971) (lf 100059182432267) (lf 1400971) (lf 1400971)) (node (lf 103915460010125) (lf 123152416636968) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564352197) (lf 909804095508938760) (lf 14564352197) (lf 14564352197)) (node (lf 210014640652382) (lf 7305766419586253045782) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12013707411) (lf 105563585773596) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 100061329932340) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 105784551419033653416149022) (lf 107764488110088) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227943) (lf 1044957170078826528) (lf 3227943) (lf 3227943))) (node (node (lf 2214846491) (lf 16643981384) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744801) (lf 1035927976699150390) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407277777095) (lf 7305631306099873546252) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440987) (lf 8781559999676346351658) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1138823) (lf 13691314252) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 8412724189696705167388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249124504285601153092) (lf 1026932872340865100) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1859795) (lf 1044939577087213588) (lf 1859795) (lf 1859795))) (node (node (lf 7527046280383705464964) (lf 1116992771199516683) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 8412535047308448284716) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151126) (lf 693636807732150280) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3449251) (lf 7305631313796454940698) (lf 3449251) (lf 3449251))) (node (node (lf 47832447049751) (lf 14630469672) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 125351037042740) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457348640) (lf 127556905418760) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3178801) (lf 891813892295540772) (lf 3178801) (lf 3178801))) (node (node (lf 14966579355) (lf 136354072559706) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 105558888218688) (lf 5033746499) (lf 5033746499)) (node (lf 136904835916005) (lf 828759097855049740) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539301) (lf 8781650074967428808752) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1409392645) (lf 85766739034123) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 94565113888808) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 8486511200076538052698) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 7305604289999667413014) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302667) (lf 112157300195339) (lf 1302667) (lf 1302667)) (node (lf 4362477615) (lf 1035922479140896812) (lf 4362477615) (lf 4362477615)) (node (lf 52232909905995) (lf 738678302235164680) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211535) (lf 6125057710773940551712) (lf 3211535) (lf 3211535))) (node (node (lf 10537361555) (lf 589876) (lf 10537361555) (lf 10537361555)) (node (lf 104466222497946) (lf 1026940568519524404) (lf 104466222497946) (lf 104466222497946)) (node (lf 7181459523) (lf 7453151215494289850380) (lf 7181459523) (lf 7181459523)) (node (lf 3408193) (lf 828759099599880230) (lf 3408193) (lf 3408193))) (node (node (lf 123708011454609) (lf 1026906483658653724) (lf 123708011454609) (lf 123708011454609)) (node (lf 55530505150531) (lf 1035933474257289280) (lf 55530505150531) (lf 55530505150531)) (node (lf 7315742797) (lf 8191246158425383026700) (lf 7315742797) (lf 7315742797)) (node (lf 3482023) (lf 127556906319946) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581639) (lf 119852807553035) (lf 581639) (lf 581639)) (node (lf 11068532859376786292748) (lf 7114129448) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 15101190349) (lf 15570214920) (lf 15101190349) (lf 15101190349)) (node (lf 141303956185305) (lf 7969732112650693017622) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3288604689) (lf 119853881704459) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 8265123224305089069100) (lf 3691421747) (lf 3691421747)) (node (lf 999919527894007962) (lf 882796790993436680) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195163) (lf 882806692772347936) (lf 3195163) (lf 3195163))) (node (node (lf 10478164982626875817996) (lf 136351656640566) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12953575583) (lf 9150449851752004452406) (lf 12953575583) (lf 12953575583)) (node (lf 130307766132901) (lf 6051225687487578062860) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195211) (lf 7969885243834116915238) (lf 3195211) (lf 3195211))) (node (node (lf 15235063971) (lf 819740898920677404) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 981896874993221704) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909415) (lf 7969669061156398088212) (lf 909415) (lf 909415)) (node (lf 3375485) (lf 8781541999571487998020) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 155659) (lf 1138728) (lf 155659) (lf 155659)) (node (lf 125355399856260) (lf 8412634117704157593628) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385788735498) (lf 1026932871938097228) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958563) (lf 828753600833699860) (lf 958563) (lf 958563))) (node (node (lf 80999653353768227677749252) (lf 112155286732811) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 94562832252972) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14497235140) (lf 675621309442588680) (lf 14497235140) (lf 14497235140)) (node (lf 1720439936224313406) (lf 8191237156723686408214) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 14161207443) (lf 119857237147676) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 100062672109620) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008928926708908190) (lf 15570763784) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424553) (lf 1044926384021225508) (lf 3424553) (lf 3424553))) (node (node (lf 2080595991) (lf 13691076684) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 8412697182392592056374) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608413863) (lf 7453223273088327909388) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211615) (lf 999900284157935664) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1204363) (lf 14630469639) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 1035913683316555804) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12249124504285601103884) (lf 1026940568519524438) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 991349) (lf 7969885233938512265236) (lf 991349) (lf 991349))) (node (node (lf 385041) (lf 1008911876090232843) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 7527136367765052981292) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882121) (lf 792716001010696200) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 1044925283838492698) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546408279781031942) (lf 868392) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136352328261814) (lf 981896874993221684) (lf 136352328261814) (lf 136352328261814)) (node (lf 17248821471) (lf 130857453862920) (lf 17248821471) (lf 17248821471)) (node (lf 3375413) (lf 127555698196516) (lf 3375413) (lf 3375413))) (node (node (lf 1318945) (lf 136354475212896) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 105560230395968) (lf 13356277955) (lf 13356277955)) (node (lf 16644907238) (lf 7969786150348663422988) (lf 16644907238) (lf 16644907238)) (node (lf 3457383) (lf 127556101013566) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630683653) (lf 1026906483658555403) (lf 4630683653) (lf 4630683653)) (node (lf 10994736874783047434250) (lf 112155286732840) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449731143) (lf 1026940568922259546) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 828750302432985110) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433735) (lf 123151745466379) (lf 1433735) (lf 1433735)) (node (lf 4362477609) (lf 8043699245025388494892) (lf 4362477609) (lf 4362477609)) (node (lf 12765570287955625000986) (lf 891800691847462920) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326223) (lf 1044925284241145888) (lf 3326223) (lf 3326223))) (node (node (lf 14698111123) (lf 15033172020) (lf 14698111123) (lf 14698111123)) (node (lf 1548461) (lf 1035951066443415604) (lf 1548461) (lf 1548461)) (node (lf 15369789603) (lf 8781316788803793485836) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 855785095410728998) (lf 3547567) (lf 3547567))) (node (node (lf 8265006124671624773776) (lf 7527046286976412385308) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907840311491) (lf 8412697187890150195264) (lf 125907840311491) (lf 125907840311491)) (node (lf 892973) (lf 8191264172823892541452) (lf 892973) (lf 892973)) (node (lf 3424627) (lf 1071978769453793374) (lf 3424627) (lf 3424627)))) (node (node (node (lf 40134926016521) (lf 136347495235595) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318390292621) (lf 1035940071326973992) (lf 97318390292621) (lf 97318390292621)) (node (lf 13826097296) (lf 101166881873968) (lf 13826097296) (lf 13826097296)) (node (lf 1153058410315186392) (lf 7231871356900223533078) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1187981) (lf 1117012563684425818) (lf 1187981) (lf 1187981)) (node (lf 12282388627) (lf 9150566939844758159404) (lf 12282388627) (lf 12282388627)) (node (lf 6510321741) (lf 127554489204744) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 127555698163744) (lf 3375389) (lf 3375389))) (node (node (lf 86322065875085) (lf 119859653066816) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 1008906378532159542) (lf 1581121) (lf 1581121)) (node (lf 1062977070778040484) (lf 7010456379322219577356) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3342667) (lf 1044953871946547238) (lf 3342667) (lf 3342667))) (node (node (lf 12013887651) (lf 8412535038512355262492) (lf 12013887651) (lf 12013887651)) (node (lf 113263053914246) (lf 123151745466440) (lf 113263053914246) (lf 113263053914246)) (node (lf 7449960551) (lf 6125012668180596998164) (lf 7449960551) (lf 7449960551)) (node (lf 3473789) (lf 1044957172494745668) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548883) (lf 1138740) (lf 548883) (lf 548883)) (node (lf 25841275035683) (lf 981870486714236956) (lf 25841275035683) (lf 25841275035683)) (node (lf 927853687049044106) (lf 8412697194487219961932) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974899) (lf 1044926382947483668) (lf 974899) (lf 974899))) (node (node (lf 112710479126669) (lf 123154631229492) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 1026915279751774252) (lf 1433647) (lf 1433647)) (node (lf 14497120404) (lf 747678904554258440) (lf 14497120404) (lf 14497120404)) (node (lf 141303889002688) (lf 8191246163922941165590) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1220629) (lf 136349911810076) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 981890277923356724) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610177917086) (lf 972885277557686280) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244331) (lf 828759099465662500) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 15301640278) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595545776) (lf 8412724203990356328502) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143297191) (lf 7305658327697637818380) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440993) (lf 7305793455477668479024) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597587) (lf 15436144742) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 864785690750451752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871749) (lf 1026943867054456918) (lf 130305886871749) (lf 130305886871749)) (node (lf 991351) (lf 1044946174157078548) (lf 991351) (lf 991351))) (node (node (lf 647199) (lf 9328836680) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 8412580083304722071596) (lf 12819226795) (lf 12819226795)) (node (lf 1549304248486510664) (lf 909809593067159560) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3326217) (lf 828759098794573850) (lf 3326217) (lf 3326217))) (node (node (lf 100065692762246) (lf 11543314476) (lf 100065692762246) (lf 100065692762246)) (node (lf 12819341483) (lf 112157300195380) (lf 12819341483) (lf 12819341483)) (node (lf 15101272225) (lf 6051198665889813790732) (lf 15101272225) (lf 15101272225)) (node (lf 3522869) (lf 7969885242734605287460) (lf 3522869) (lf 3522869))) (node (node (lf 10625612834976808796176) (lf 15435907174) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13624729795) (lf 8265060184905422045248) (lf 13624729795) (lf 13624729795)) (node (lf 58830516477995) (lf 972878683977744396) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457387) (lf 127556503666756) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221601413) (lf 94560953106443) (lf 13221601413) (lf 13221601413)) (node (lf 783720904639398026) (lf 918839882200645672) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1827023) (lf 1026943867457142880) (lf 1827023) (lf 1827023)) (node (lf 1693419988264583256) (lf 7969714098252183502870) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695919) (lf 136348502523990) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 918828889097732140) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245066955) (lf 765702099425329160) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277077) (lf 7305658338692754096160) (lf 3277077) (lf 3277077))) (node (node (lf 18143888236557) (lf 16643981364) (lf 18143888236557) (lf 18143888236557)) (node (lf 12684992669) (lf 125351439925300) (lf 12684992669) (lf 12684992669)) (node (lf 55531981545509) (lf 6493929530858903093260) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162439) (lf 972878685722574886) (lf 3162439) (lf 3162439))) (node (node (lf 2617548835) (lf 774704904928591900) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 8412724209487914467392) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676941) (lf 8781650055176219508748) (lf 15906676941) (lf 15906676941)) (node (lf 3408249) (lf 8191237178713918963774) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9740205152083120300038) (lf 918828887084204043) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 130303739125925) (lf 123151745466408) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 666609712007053320) (lf 1728595) (lf 1728595)) (node (lf 1153058409375531192) (lf 7305703369191469744150) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1204243) (lf 125351439925259) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703204) (lf 9150593961442522431532) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1826911) (lf 999892582073188360) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 8191237162221244547104) (lf 3522845) (lf 3522845))) (node (node (lf 103914654638221) (lf 136352327729216) (lf 103914654638221) (lf 103914654638221)) (node (lf 1441187619047604256) (lf 8043699250522946633782) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1892455) (lf 7969687071156861091852) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 7305703380186586021930) (lf 3490125) (lf 3490125))) (node (node (lf 55528894275619) (lf 8043645193033766928412) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035941177349128326) (lf 136347495612488) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040902830) (lf 8191048004439824875540) (lf 16040902830) (lf 16040902830)) (node (lf 3383707) (lf 8781623065464292442182) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 1105992) (lf 1138821) (lf 1138821)) (node (lf 30239724199971) (lf 8412697168098940895260) (lf 30239724199971) (lf 30239724199971)) (node (lf 1679437) (lf 8412724216084984234060) (lf 1679437) (lf 1679437)) (node (lf 13651122103079349665842) (lf 882806691967041556) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 112711552835717) (lf 100064618414134) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 7527091331768779194412) (lf 7449485359) (lf 7449485359)) (node (lf 47834326425623) (lf 891794094777597960) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 6051252716781923729434) (lf 3227907) (lf 3227907))) (node (node (lf 10537312403) (lf 12885426216) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 1116998268757737524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690018337) (lf 972886377069330440) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391789) (lf 8191147092427720228900) (lf 3391789) (lf 3391789))) (node (node (lf 12819112095) (lf 123159932829786) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 1026920777712959542) (lf 1597507) (lf 1597507)) (node (lf 8781695141208057757862) (lf 7453250294686092181516) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375461) (lf 8191246178216592326704) (lf 3375461) (lf 3375461)))) (node (node (node (lf 872488965) (lf 85764591550475) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 981879282806915112) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906480269) (lf 125351439925334) (lf 15906480269) (lf 15906480269)) (node (lf 974951) (lf 5903651740395191353366) (lf 974951) (lf 974951))) (node (node (lf 1187975) (lf 136348502523976) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 918828887084433452) (lf 16040583343) (lf 16040583343)) (node (lf 52233044189267) (lf 720660604922314760) (lf 52233044189267) (lf 52233044189267)) (node (lf 3260685) (lf 1044943975536443418) (lf 3260685) (lf 3260685))) (node (node (lf 10404098780955983101962) (lf 125355869110316) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819194011) (lf 125351037157428) (lf 12819194011) (lf 12819194011)) (node (lf 1859683) (lf 828743704692031500) (lf 1859683) (lf 1859683)) (node (lf 3244351) (lf 1044953871812329508) (lf 3244351) (lf 3244351))) (node (node (lf 123705863954589) (lf 85765396955164) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235375299) (lf 9150503900445091135552) (lf 15235375299) (lf 15235375299)) (node (lf 13355929156955920744490) (lf 7305793435686459179020) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3375473) (lf 999907981276201030) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1105927) (lf 9060286504) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 1026926274868150312) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 1117015860944126048) (lf 16040714443) (lf 16040714443)) (node (lf 141303956299961) (lf 6493992586751244533782) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2214731789) (lf 1026940570868416602) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 1026915279752052780) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122060489244874) (lf 891802890870751240) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277079) (lf 7231916398394055458848) (lf 3277079) (lf 3277079))) (node (node (lf 51129505521685) (lf 119858981978166) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362592287) (lf 8043645207327418089526) (lf 4362592287) (lf 4362592287)) (node (lf 13134604257418382180388) (lf 7453160222693544607756) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3293511) (lf 7969849215037097885734) (lf 3293511) (lf 3293511))) (node (node (lf 6644097059) (lf 981870486713958428) (lf 6644097059) (lf 6644097059)) (node (lf 47834058006599) (lf 1026926275271098432) (lf 47834058006599) (lf 47834058006599)) (node (lf 1957999) (lf 6493929535256949604372) (lf 1957999) (lf 1957999)) (node (lf 3506553) (lf 7453376426261984362564) (lf 3506553) (lf 3506553)))) (node (node (node (lf 352267) (lf 94565113888779) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 119853881704488) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 765688905285599240) (lf 1728707) (lf 1728707)) (node (lf 2105533) (lf 972878684648833046) (lf 2105533) (lf 2105533))) (node (node (lf 5570207763) (lf 10469310492) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 1035922479409578028) (lf 1499191) (lf 1499191)) (node (lf 6510338127) (lf 972874282441244680) (lf 6510338127) (lf 6510338127)) (node (lf 3277089) (lf 1044946174962384928) (lf 3277089) (lf 3277089))) (node (node (lf 846764701413228684) (lf 15033172040) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691389105) (lf 9150503894947532996662) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407277777123) (lf 6125039685380314759180) (lf 131407277777123) (lf 131407277777123)) (node (lf 3277145) (lf 972878685991010346) (lf 3277145) (lf 3277145))) (node (node (lf 55528894341157) (lf 9150449837458353291292) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166948361) (lf 119853881704520) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407076245678) (lf 7231844334202947633172) (lf 131407076245678) (lf 131407076245678)) (node (lf 3506559) (lf 1044953874362466378) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 155653) (lf 10470121500) (lf 155653) (lf 155653)) (node (lf 94569074278532) (lf 918820091662532636) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979623499) (lf 136347495776328) (lf 58829979623499) (lf 58829979623499)) (node (lf 24696963120) (lf 6125057704176870785044) (lf 24696963120) (lf 24696963120))) (node (node (lf 1663115) (lf 105557411659787) (lf 1663115) (lf 1663115)) (node (lf 130303739076749) (lf 1035953265466703912) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564352149) (lf 972854491231649800) (lf 14564352149) (lf 14564352149)) (node (lf 210014640652350) (lf 8191210135125922136086) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14161191059) (lf 10469572636) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 981884780365135924) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025195727) (lf 108863999754248) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260711) (lf 828753601907441700) (lf 3260711) (lf 3260711))) (node (node (lf 2214846487) (lf 13690912844) (lf 2214846487) (lf 2214846487)) (node (lf 106115557171377) (lf 100062672371766) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777063) (lf 7453205258689818394636) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473755) (lf 882806693846089776) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1204359) (lf 13690830859) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 1008892085552283676) (lf 100617059360931) (lf 100617059360931)) (node (lf 12249124496039062568972) (lf 1035940071595622476) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1859763) (lf 7305793440084505690132) (lf 1859763) (lf 1859763))) (node (node (lf 7527046286980976582794) (lf 918839882200645643) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 819749697295401004) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 720658405899026440) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 7969714100451206758426) (lf 3482023) (lf 3482023))) (node (node (lf 10256632915856606773254) (lf 15033172008) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136902151184567) (lf 126450682888244) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321433) (lf 999917870841004040) (lf 15101321433) (lf 15101321433)) (node (lf 3244337) (lf 909828290805055524) (lf 3244337) (lf 3244337))) (node (node (lf 12819095703) (lf 125359358771296) (lf 12819095703) (lf 12819095703)) (node (lf 5570617411) (lf 981890277923422272) (lf 5570617411) (lf 5570617411)) (node (lf 136355080093924) (lf 7231916387398939181068) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359079) (lf 1071984266475061296) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2483134469) (lf 918820090991050763) (lf 2483134469) (lf 2483134469)) (node (lf 10994466657705893576714) (lf 1116987273641295912) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989323) (lf 1008926170412744794) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 8191048005539336503318) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433739) (lf 1117004865827602443) (lf 1433739) (lf 1433739)) (node (lf 35737416605737) (lf 94565114118188) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232909840411) (lf 747685501624123400) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 6493992592248802672672) (lf 3244303) (lf 3244303))) (node (node (lf 120407060603027) (lf 13690830900) (lf 120407060603027) (lf 120407060603027)) (node (lf 103366039781530) (lf 119853881704500) (lf 103366039781530) (lf 103366039781530)) (node (lf 7181459491) (lf 7969660049559096819724) (lf 7181459491) (lf 7181459491)) (node (lf 3440961) (lf 7305703377987562766374) (lf 3440961) (lf 3440961))) (node (node (lf 864779649745649808) (lf 1035913683047612444) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55530505183301) (lf 105560230510656) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315742765) (lf 1044943974596919308) (lf 7315742765) (lf 7315742765)) (node (lf 3539313) (lf 999917876880851032) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1237127) (lf 7113867275) (lf 1237127) (lf 1237127)) (node (lf 11068532857727317475340) (lf 981896874993221672) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15101173905) (lf 666609718516678668) (lf 15101173905) (lf 15101173905)) (node (lf 141303956185273) (lf 1044925283570057238) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10035244966473436856328) (lf 1117012562409111559) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 3557187603) (lf 8412697176895033917484) (lf 3557187603) (lf 3557187603)) (node (lf 6510321755) (lf 891803990382395400) (lf 6510321755) (lf 6510321755)) (node (lf 3244315) (lf 891813892027105312) (lf 3244315) (lf 3244315))) (node (node (lf 10478164980977407000588) (lf 12885491776) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819292335) (lf 918834384642572342) (lf 12819292335) (lf 12819292335)) (node (lf 128108474179749) (lf 6125012663782550487052) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244363) (lf 8191246172719034187814) (lf 3244363) (lf 3244363))) (node (node (lf 11476983971) (lf 7527091322972686172188) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 1026932871938015304) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927727) (lf 8191029990041315360788) (lf 7449927727) (lf 7449927727)) (node (lf 3391869) (lf 7969903274725300846660) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286731) (lf 11543830572) (lf 286731) (lf 286731)) (node (lf 1026915284114751620) (lf 8486421093999130017820) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416455883) (lf 112157300277324) (lf 120410416455883) (lf 120410416455883)) (node (lf 958547) (lf 7305658332095684329492) (lf 958547) (lf 958547))) (node (node (lf 81000833945388945089052676) (lf 9060401204) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 918828887084269612) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14497235092) (lf 693635708220506120) (lf 14497235092) (lf 14497235092)) (node (lf 17249018081) (lf 1044942875756363798) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013756563) (lf 125354795368476) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 1116992771199516724) (lf 105015777091735) (lf 105015777091735)) (node (lf 123160269373598) (lf 130854232637448) (lf 123160269373598) (lf 123160269373598)) (node (lf 3457321) (lf 7305676355290286866468) (lf 3457321) (lf 3457321))) (node (node (lf 4228112411) (lf 136353133035596) (lf 4228112411) (lf 4228112411)) (node (lf 141300197695665) (lf 8486484158687564480566) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526599) (lf 7969732107153134878732) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277151) (lf 127555698294832) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335435) (lf 14630469643) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 1116978477548781596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980293) (lf 1035947767908483158) (lf 13758980293) (lf 13758980293)) (node (lf 958565) (lf 8191246162823429537812) (lf 958565) (lf 958565))) (node (node (lf 647185) (lf 1026926274868150283) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 864785692227010604) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769417) (lf 101165136265224) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 828753601236353050) (lf 3227913) (lf 3227913))) (node (node (lf 100615985488019) (lf 16643981352) (lf 100615985488019) (lf 100615985488019)) (node (lf 16644513974) (lf 1008918473160097844) (lf 16644513974) (lf 16644513974)) (node (lf 15101321377) (lf 5534689831825006821388) (lf 15101321377) (lf 15101321377)) (node (lf 3391797) (lf 7305766427282834440228) (lf 3391797) (lf 3391797))) (node (node (lf 35736342749213) (lf 126459138850916) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624713411) (lf 1116998268757803072) (lf 13624713411) (lf 13624713411)) (node (lf 16644907236) (lf 1044931879968833548) (lf 16644907236) (lf 16644907236)) (node (lf 3359083) (lf 891820490707484740) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630814725) (lf 85769020735499) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 119852807651368) (lf 11745468587) (lf 11745468587)) (node (lf 7449862223) (lf 9150612001129799385178) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 7010483406417541988374) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 125353386082390) (lf 1695879) (lf 1695879)) (node (lf 4362477585) (lf 8265060173910305767468) (lf 4362477585) (lf 4362477585)) (node (lf 12765570287955624935450) (lf 972865486348091400) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3457297) (lf 6494001599448057430048) (lf 3457297) (lf 3457297))) (node (node (lf 8043492070650799079562) (lf 15301640244) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548445) (lf 123152416636980) (lf 1548445) (lf 1548445)) (node (lf 15504007363) (lf 5903633720499123699724) (lf 15504007363) (lf 15504007363)) (node (lf 3195205) (lf 882806693175001126) (lf 3195205) (lf 3195205))) (node (node (lf 1008911880453079184) (lf 8043555121041219354652) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15369543875) (lf 8486484164185122619456) (lf 15369543875) (lf 15369543875)) (node (lf 7315693645) (lf 8781559983183671934988) (lf 7315693645) (lf 7315693645)) (node (lf 3539315) (lf 130857454469230) (lf 3539315) (lf 3539315)))) (node (node (node (lf 9740061023700435124228) (lf 94561490010123) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130304007577771) (lf 112157300195368) (lf 130304007577771) (lf 130304007577771)) (node (lf 123159128408208) (lf 127555160940592) (lf 123159128408208) (lf 123159128408208)) (node (lf 1153058410315186360) (lf 7305658333195195957270) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11879587985) (lf 123154362876000) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 8412724198492798189612) (lf 1466531) (lf 1466531)) (node (lf 6510321693) (lf 101166478606344) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 7305766425083811184672) (lf 3391773) (lf 3391773))) (node (node (lf 103914386186381) (lf 125357211287616) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356162593) (lf 1026920777310076982) (lf 35738356162593) (lf 35738356162593)) (node (lf 1044961022799544484) (lf 7231817308207136849932) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3375437) (lf 1044957170481479718) (lf 3375437) (lf 3375437))) (node (node (lf 15235113123) (lf 819740901202378780) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 125351037157448) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076833839) (lf 7231817312605183361044) (lf 61030076833839) (lf 61030076833839)) (node (lf 3506557) (lf 1044946177512521798) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548899) (lf 12214919222) (lf 548899) (lf 548899)) (node (lf 30239321546787) (lf 1008892084881113116) (lf 30239321546787) (lf 30239321546787)) (node (lf 981897982156300426) (lf 8486484170782192386124) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 811091) (lf 7305703368091958116372) (lf 811091) (lf 811091))) (node (node (lf 112711552868493) (lf 125351036878859) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 94565113954348) (lf 3288719403) (lf 3288719403)) (node (lf 52232775721031) (lf 792714901499052040) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162371) (lf 1044943975268007958) (lf 3162371) (lf 3162371))) (node (node (lf 29139004465171) (lf 11543085096) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015642742935) (lf 1008911876090232884) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843297) (lf 999906875724562440) (lf 1843297) (lf 1843297)) (node (lf 3260715) (lf 7231916400593078714404) (lf 3260715) (lf 3260715))) (node (node (lf 6375858207) (lf 15435874390) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933595545760) (lf 8486511180285328752694) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 135805189808295) (lf 7969741114352389636108) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490145) (lf 7969876242132420296752) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597603) (lf 15435874315) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 94562832187432) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713566560397) (lf 1035951066443415638) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 8191327227616722354196) (lf 8121147495) (lf 8121147495))) (node (node (lf 647215) (lf 119852807815179) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 8486367059599694495788) (lf 16040452267) (lf 16040452267)) (node (lf 16711950553) (lf 972859988789870600) (lf 16711950553) (lf 16711950553)) (node (lf 3178765) (lf 7305703371390492999706) (lf 3178765) (lf 3178765))) (node (node (lf 100066162565254) (lf 11543429164) (lf 100066162565254) (lf 100066162565254)) (node (lf 12819341467) (lf 1117004865827602484) (lf 12819341467) (lf 12819341467)) (node (lf 141302345441441) (lf 6124985642184786214924) (lf 141302345441441) (lf 141302345441441)) (node (lf 3359031) (lf 1044943976207532068) (lf 3359031) (lf 3359031))) (node (node (lf 10625756950164884652048) (lf 136354877866086) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161600707) (lf 8412634137495366893632) (lf 14161600707) (lf 14161600707)) (node (lf 13355938164705535475786) (lf 127555697999884) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3506539) (lf 1071964475802632260) (lf 3506539) (lf 3506539)))) (node (node (node (lf 11074183301) (lf 3489988619) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 105558888153128) (lf 1417261) (lf 1417261)) (node (lf 1958095) (lf 9150612004428334268512) (lf 1958095) (lf 1958095)) (node (lf 206716307144792) (lf 8191075027137100775446) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 7600842271574581133446) (lf 1008926169741606919) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 9150503889449974857772) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245066907) (lf 792723697592205320) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 7969741125347505913888) (lf 3162391) (lf 3162391))) (node (node (lf 15944730714125) (lf 105565330604086) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 1117018059967332404) (lf 1564735) (lf 1564735)) (node (lf 13134604257418382426180) (lf 828744804203675660) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3211591) (lf 999900283486847014) (lf 3211591) (lf 3211591))) (node (node (lf 2885984291) (lf 85766739230748) (lf 2885984291) (lf 2885984291)) (node (lf 15369543813) (lf 8486511185782886891584) (lf 15369543813) (lf 15369543813)) (node (lf 15906676909) (lf 5903633724897170210836) (lf 15906676909) (lf 15906676909)) (node (lf 3424633) (lf 7969885257028256448574) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1138699) (lf 94567060389932) (lf 1138699) (lf 1138699)) (node (lf 103915460059277) (lf 126450683002920) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107619411) (lf 675616911396012040) (lf 6107619411) (lf 6107619411)) (node (lf 893021) (lf 7969786155846221561878) (lf 893021) (lf 893021))) (node (node (lf 1543675923) (lf 1117018059967332363) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461703188) (lf 8486529189186280128556) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332690034775) (lf 101166881308680) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 1044942876427452448) (lf 3178785) (lf 3178785))) (node (node (lf 103914386137229) (lf 13690830920) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926222913568) (lf 8265060179407863906358) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808136231) (lf 8191048000041778364428) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277139) (lf 7969786166841337839658) (lf 3277139) (lf 3277139))) (node (node (lf 29140078370853) (lf 8265006121918684200988) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964805) (lf 1008926169741606984) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407076245678) (lf 1044919785877618708) (lf 131407076245678) (lf 131407076245678)) (node (lf 3408255) (lf 1044957172628963398) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204357) (lf 589835) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 8486484144393913319452) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132458688581) (lf 8486511192379956658252) (lf 51132458688581) (lf 51132458688581)) (node (lf 2023651) (lf 891813891221798932) (lf 2023651) (lf 2023651))) (node (node (lf 112711552966797) (lf 918834384642424843) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 819749695953223724) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 972858889278226440) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260675) (lf 6125039693076896153626) (lf 3260675) (lf 3260675))) (node (node (lf 10537312389) (lf 589864) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 5771952180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555800609) (lf 999907975236206600) (lf 53332555800609) (lf 53332555800609)) (node (lf 3440941) (lf 1044931881579446308) (lf 3440941) (lf 3440941))) (node (node (lf 14966595743) (lf 125358956118106) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 9150611981338590085174) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 7969759128750899150860) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391845) (lf 1044943977012838448) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409359877) (lf 774704900767711243) (lf 1409359877) (lf 1409359877)) (node (lf 1333091880732508196) (lf 1008900880973791272) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 130305886822541) (lf 1117018059967332438) (lf 130305886822541) (lf 130305886822541)) (node (lf 974935) (lf 828747003898052630) (lf 974935) (lf 974935))) (node (node (lf 1302673) (lf 112155958018059) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 94563771940908) (lf 1450033) (lf 1450033)) (node (lf 52233044189259) (lf 101165404733448) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293453) (lf 8781559990880253329434) (lf 3293453) (lf 3293453))) (node (node (lf 85232590831888008332066826) (lf 126455380754476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12013887643) (lf 7114244148) (lf 12013887643) (lf 12013887643)) (node (lf 6913040483) (lf 7010429357724455305228) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 1044957170347261988) (lf 3309887) (lf 3309887))) (node (node (lf 123708011454623) (lf 918820090991149084) (lf 123708011454623) (lf 123708011454623)) (node (lf 8338874188302428700867) (lf 981890277923536960) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941613) (lf 7969876222341210996748) (lf 1941613) (lf 1941613)) (node (lf 3408241) (lf 127556637884486) (lf 3408241) (lf 3408241)))) (node (node (node (lf 73735) (lf 9328721960) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 1035933474257109032) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 1117018059967381604) (lf 14966972615) (lf 14966972615)) (node (lf 136905775456473) (lf 828752501456273430) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3288473613) (lf 1026940568519524363) (lf 3288473613) (lf 3288473613)) (node (lf 105564995960976) (lf 1035922479141011500) (lf 105564995960976) (lf 105564995960976)) (node (lf 122060489244826) (lf 972867685371379720) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293463) (lf 7305703374689027883040) (lf 3293463) (lf 3293463))) (node (node (lf 51129505521677) (lf 123157516910646) (lf 51129505521677) (lf 51129505521677)) (node (lf 11732417495893667069982) (lf 8265006136212335362102) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 128108474425541) (lf 7969669056758351577100) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342663) (lf 7305793449980110340134) (lf 3342663) (lf 3342663))) (node (node (lf 11208532131) (lf 1008892084880834588) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 1035933474525855808) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449960551) (lf 828744804740546580) (lf 7449960551) (lf 7449960551)) (node (lf 3539321) (lf 7969885260326791331908) (lf 3539321) (lf 3539321)))) (node (node (node (lf 614411) (lf 94567328989228) (lf 614411) (lf 614411)) (node (lf 130304007577765) (lf 1117012562409111592) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728659) (lf 101164465094664) (lf 1728659) (lf 1728659)) (node (lf 1941693) (lf 999900282413105174) (lf 1941693) (lf 1941693))) (node (node (lf 1812127763) (lf 94568469331996) (lf 1812127763) (lf 1812127763)) (node (lf 30239992635415) (lf 1116987273641803820) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510338079) (lf 999895880608120840) (lf 6510338079) (lf 6510338079)) (node (lf 3195173) (lf 8191327234213792120864) (lf 3195173) (lf 3195173))) (node (node (lf 846763051944411276) (lf 15301640264) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691389089) (lf 981884780365398070) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108608643271) (lf 6272613637970259607564) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342681) (lf 127555698245674) (lf 3342681) (lf 3342681))) (node (node (lf 55528894275589) (lf 918820090991411228) (lf 55528894275589) (lf 55528894275589)) (node (lf 1477229061188665412) (lf 1035951066443415624) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 7449976881) (lf 7305631310497920057364) (lf 7449976881) (lf 7449976881)) (node (lf 3539327) (lf 8781650089261079969866) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 286725) (lf 1105960) (lf 286725) (lf 286725)) (node (lf 125355869642914) (lf 8043699236229295472668) (lf 125355869642914) (lf 125355869642914)) (node (lf 99739700883462732043010058) (lf 981896874993303628) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 24696946736) (lf 6493992585651732906004) (lf 24696946736) (lf 24696946736))) (node (node (lf 1155085) (lf 9060286516) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 819749693805723692) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14161584277) (lf 999876089398525960) (lf 14161584277) (lf 14161584277)) (node (lf 210014640521278) (lf 7305793441184017317910) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10403111059) (lf 112160655638556) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 1008906378532012084) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025195679) (lf 118759604551688) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309863) (lf 7305658340891777351716) (lf 3309863) (lf 3309863))) (node (node (lf 4228128799) (lf 119860458373196) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171361) (lf 1116992771199778870) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805324288199) (lf 7969714092754625363980) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490139) (lf 891813893100847152) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335431) (lf 1106006) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 9150593952646429409308) (lf 127005338427555) (lf 127005338427555)) (node (lf 12249124504285601153036) (lf 1117004865827848268) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1728691) (lf 8191237155624174780436) (lf 1728691) (lf 1728691))) (node (node (lf 139275) (lf 105562176667712) (lf 139275) (lf 139275)) (node (lf 7449600047) (lf 9150404810258172526636) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348809) (lf 738672804676943880) (lf 53332287348809) (lf 53332287348809)) (node (lf 3383707) (lf 1044923084815204378) (lf 3383707) (lf 3383707))) (node (node (lf 10256777031044682629126) (lf 15301640232) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12886417590) (lf 7114129460) (lf 12886417590) (lf 12886417590)) (node (lf 141302345490649) (lf 127557845057544) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260721) (lf 972878685588357156) (lf 3260721) (lf 3260721))) (node (node (lf 14966579351) (lf 126458870415456) (lf 14966579351) (lf 14966579351)) (node (lf 6644359235) (lf 1026926274868215872) (lf 6644359235) (lf 6644359235)) (node (lf 15638249700) (lf 7305703363693911605260) (lf 15638249700) (lf 15638249700)) (node (lf 3408231) (lf 972881985465417790) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630618117) (lf 85767678558219) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 105557411659816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 9150593986731289870426) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 6125039690877872898070) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695883) (lf 119855827861590) (lf 1695883) (lf 1695883)) (node (lf 3288703017) (lf 1116987273641525292) (lf 3288703017) (lf 3288703017)) (node (lf 50033349713947) (lf 792721498568917000) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260687) (lf 828752502127362080) (lf 3260687) (lf 3260687))) (node (node (lf 14698127515) (lf 704564) (lf 14698127515) (lf 14698127515)) (node (lf 104465551409306) (lf 1117012562409111604) (lf 104465551409306) (lf 104465551409306)) (node (lf 15504023779) (lf 8191020978444014092300) (lf 15504023779) (lf 15504023779)) (node (lf 3473729) (lf 7969786164642314584102) (lf 3473729) (lf 3473729))) (node (node (lf 1008894837821505680) (lf 85769020833820) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 11953832472922519257092) (lf 1116998268757917760) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 893029) (lf 8781541968785162420236) (lf 893029) (lf 893029)) (node (lf 3359091) (lf 127557845844056) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1368199) (lf 9329000488) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786243596) (lf 1008918473160097832) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15034073292) (lf 999887086058979360) (lf 15034073292) (lf 15034073292)) (node (lf 141303956054201) (lf 6494001593950499291158) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10805715085) (lf 1117012563415990362) (lf 10805715085) (lf 10805715085)) (node (lf 1499315) (lf 8486484153190006341676) (lf 1499315) (lf 1499315)) (node (lf 6241869901) (lf 972868784883023880) (lf 6241869901) (lf 6241869901)) (node (lf 3277083) (lf 972878685319921696) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397525) (lf 112163071557696) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819292319) (lf 100061330079798) (lf 12819292319) (lf 12819292319)) (node (lf 130307497435301) (lf 6272586616372495335436) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260747) (lf 1044943976341749798) (lf 3260747) (lf 3260747))) (node (node (lf 12013854883) (lf 8043600157037493141532) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 112157300195400) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909391) (lf 1044917586854330388) (lf 909391) (lf 909391)) (node (lf 3416479) (lf 8191327254005001420868) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 11543085067) (lf 548875) (lf 548875)) (node (lf 125355869642884) (lf 918820093004709916) (lf 125355869642884) (lf 125355869642884)) (node (lf 120410282221763) (lf 1117004865827684428) (lf 120410282221763) (lf 120410282221763)) (node (lf 974947) (lf 7969741118750436147220) (lf 974947) (lf 974947))) (node (node (lf 81000834017446539126980612) (lf 119852807651339) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 981879282806980652) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 118761350267028) (lf 720657306387382280) (lf 118761350267028) (lf 118761350267028)) (node (lf 17249018049) (lf 7453376400973216923670) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161240211) (lf 126454307012636) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 105557948629044) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008928926708908190) (lf 972881979022753800) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162411) (lf 7969759141945038684196) (lf 3162411) (lf 3162411))) (node (node (lf 6375596059) (lf 14630469718) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695649) (lf 981884781439172662) (lf 141300197695649) (lf 141300197695649)) (node (lf 127008828350631) (lf 1044925282898968588) (lf 127008828350631) (lf 127008828350631)) (node (lf 3318163) (lf 1071957878195994672) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 15033491552) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 94561490010152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906480331) (lf 119853881704534) (lf 15906480331) (lf 15906480331)) (node (lf 958517) (lf 1044943975133790228) (lf 958517) (lf 958517))) (node (node (lf 385035) (lf 105560230330379) (lf 385035) (lf 385035)) (node (lf 16040468655) (lf 8043645201829859950636) (lf 16040468655) (lf 16040468655)) (node (lf 1549291054346977352) (lf 882787994900283400) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3260681) (lf 7969741122048971030554) (lf 3260681) (lf 3260681))) (node (node (lf 819742003734659206) (lf 11543150636) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 1026932871938015284) (lf 136352328261814) (lf 136352328261814)) (node (lf 141302345490593) (lf 5682263784414951669772) (lf 141302345490593) (lf 141302345490593)) (node (lf 3424565) (lf 7305793448880598712356) (lf 3424565) (lf 3424565))) (node (node (lf 35736342732817) (lf 15301689444) (lf 35736342732817) (lf 35736342732817)) (node (lf 14161584323) (lf 918839882871832640) (lf 14161584323) (lf 14161584323)) (node (lf 61030076801099) (lf 8781442889593360089100) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391851) (lf 972885284000301124) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000375941) (lf 1116978477548142603) (lf 10000375941) (lf 10000375941)) (node (lf 11611234467) (lf 123151745187880) (lf 11611234467) (lf 11611234467)) (node (lf 1695947) (lf 1035947768177016922) (lf 1695947) (lf 1695947)) (node (lf 1693419988264583256) (lf 7231844335302459260950) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433759) (lf 125351037157387) (lf 1433759) (lf 1433759)) (node (lf 91880723694654925561987088) (lf 8412634126500250615852) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12765561280206010400794) (lf 999887084514967560) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3195157) (lf 828753601639006240) (lf 3195157) (lf 3195157))) (node (node (lf 1286173) (lf 15435874356) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 1117015860944044084) (lf 12953559213) (lf 12953559213)) (node (lf 15504007331) (lf 6124994649384040972300) (lf 15504007331) (lf 15504007331)) (node (lf 3227973) (lf 891813892429758502) (lf 3227973) (lf 3227973))) (node (node (lf 1008911880453062800) (lf 8264916049926136627228) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15369609413) (lf 981890278997311552) (lf 15369609413) (lf 15369609413)) (node (lf 7315693613) (lf 8191327223218675843084) (lf 7315693613) (lf 7315693613)) (node (lf 3252619) (lf 7305793463174249873470) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205138888510980100) (lf 864785695515344940) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915460059301) (lf 1117004865827602472) (lf 103915460059301) (lf 103915460059301)) (node (lf 15034073232) (lf 999906877268279364) (lf 15034073232) (lf 15034073232)) (node (lf 1153058410315055288) (lf 7969741119849947774998) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1319057) (lf 123152416636939) (lf 1319057) (lf 1319057)) (node (lf 1466515) (lf 8486511174787770613804) (lf 1466515) (lf 1466515)) (node (lf 6241755165) (lf 891806189405683720) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 7305793446681575456800) (lf 3473693) (lf 3473693))) (node (node (lf 88521223348365) (lf 126456722931776) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926223028272) (lf 100062672257078) (lf 175926223028272) (lf 175926223028272)) (node (lf 1062975421309026468) (lf 7305604284502109274124) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3391821) (lf 1071984265803972646) (lf 3391821) (lf 3391821))) (node (node (lf 8338730055520019054755) (lf 864776895194464284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126457193447558) (lf 126450683002952) (lf 126457193447558) (lf 126457193447558)) (node (lf 7449927759) (lf 7305604288900155785236) (lf 7449927759) (lf 7449927759)) (node (lf 3539325) (lf 8191327255104513048646) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12886007872) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 85769021210652) (lf 30239724216359) (lf 30239724216359)) (node (lf 981896882577490058) (lf 981896876067078220) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 811059) (lf 7453277320681902964756) (lf 811059) (lf 811059))) (node (node (lf 95118293049477) (lf 7113965579) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 1116987273641361452) (lf 3288719399) (lf 3288719399)) (node (lf 52232775720983) (lf 101165002031112) (lf 52232775720983) (lf 52232775720983)) (node (lf 3187075) (lf 8191327228716233981974) (lf 3187075) (lf 3187075))) (node (node (lf 29139004465157) (lf 426024) (lf 29139004465157) (lf 29139004465157)) (node (lf 135801968320663) (lf 1026926274868150324) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690051161) (lf 127556502716424) (lf 53332690051161) (lf 53332690051161)) (node (lf 3309867) (lf 7305703376888051138596) (lf 3309867) (lf 3309867))) (node (node (lf 10805829787) (lf 868438) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595480224) (lf 1008906379203444790) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870068535266394310) (lf 1044926382410612748) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3514795) (lf 8191237171017337569328) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 16644104312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 918828887084204072) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906480325) (lf 123152416637014) (lf 15906480325) (lf 15906480325)) (node (lf 8121147479) (lf 1044953870738587668) (lf 8121147479) (lf 8121147479))) (node (node (lf 81605370723245044590002182) (lf 9060565064) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 864785693569187884) (lf 12819226791) (lf 12819226791)) (node (lf 16644833497) (lf 999881586956746760) (lf 16644833497) (lf 16644833497)) (node (lf 3195149) (lf 7969786158045244817434) (lf 3195149) (lf 3195149))) (node (node (lf 819742003734659206) (lf 119858310889516) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12684976283) (lf 119852807929908) (lf 12684976283) (lf 12684976283)) (node (lf 17248821409) (lf 6272559594774731063308) (lf 17248821409) (lf 17248821409)) (node (lf 3424567) (lf 8781541981979301953572) (lf 3424567) (lf 3424567))) (node (node (lf 87046201075363972919820304) (lf 16643981418) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235342531) (lf 8486421113790339317824) (lf 15235342531) (lf 15235342531)) (node (lf 13355938164705535475754) (lf 7305766414088694906892) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3539307) (lf 909835988728627270) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13221666949) (lf 100059182333963) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 981890277923356712) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 1035951066711900256) (lf 13893198023) (lf 13893198023)) (node (lf 141303956300009) (lf 1044923084546768918) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1187857) (lf 1008926169741606923) (lf 1187857) (lf 1187857)) (node (lf 105564995961004) (lf 981879282807259180) (lf 105564995961004) (lf 105564995961004)) (node (lf 122610245001371) (lf 101166075904008) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 7305676353091263610912) (lf 3211543) (lf 3211543))) (node (node (lf 51129237069837) (lf 12214403126) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362592311) (lf 126450951569460) (lf 4362592311) (lf 4362592311)) (node (lf 13134604257418382426148) (lf 7231799293808627335180) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3227975) (lf 127555698212902) (lf 3227975) (lf 3227975))) (node (node (lf 2886000675) (lf 918820090991247388) (lf 2886000675) (lf 2886000675)) (node (lf 1026932878448541828) (lf 1008911876761583680) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906480301) (lf 6051207677487115059220) (lf 15906480301) (lf 15906480301)) (node (lf 3449251) (lf 1044943977952362558) (lf 3449251) (lf 3449251)))) (node (node (node (lf 106507) (lf 981879282806915083) (lf 106507) (lf 106507)) (node (lf 130303739125901) (lf 1008926169741606952) (lf 130303739125901) (lf 130303739125901)) (node (lf 12470404365078690807826) (lf 693631310173929480) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 208914994790492) (lf 882806692101259286) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1812111379) (lf 136348502524010) (lf 1812111379) (lf 1812111379)) (node (lf 11363716796102272647188) (lf 1026915280154820652) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510338139) (lf 882802288551657480) (lf 6510338139) (lf 6510338139)) (node (lf 3211553) (lf 7969885240535582031904) (lf 3211553) (lf 3211553))) (node (node (lf 720662262378037388) (lf 704584) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691421881) (lf 8412634131997808754742) (lf 106115691421881) (lf 106115691421881)) (node (lf 13208400242012121219142) (lf 8781343810401557757964) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359063) (lf 1044931881982099498) (lf 3359063) (lf 3359063))) (node (node (lf 55528357437477) (lf 8486367050803601473564) (lf 55528357437477) (lf 55528357437477)) (node (lf 40136939708425) (lf 1026940568519524424) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040706222) (lf 6051252713483388846100) (lf 16040706222) (lf 16040706222)) (node (lf 3441023) (lf 8781650087062056714310) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335429) (lf 1138760) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 981870487788011548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 1008918473831350348) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 127555698065428) (lf 2023635) (lf 2023635))) (node (node (lf 6346382602072256233604) (lf 1008906378532012043) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 8043600165833586163756) (lf 4228243499) (lf 4228243499)) (node (lf 65426780905495) (lf 999880487445102600) (lf 65426780905495) (lf 65426780905495)) (node (lf 3318163) (lf 828750302701420570) (lf 3318163) (lf 3318163))) (node (node (lf 85771907383428) (lf 13690830888) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076626847213796245654) (lf 119852807815220) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457348696) (lf 127556636950536) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457325) (lf 855785095276511268) (lf 3457325) (lf 3457325))) (node (node (lf 10671579287) (lf 126458467762266) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 1116992771199942710) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266164902) (lf 8191120057635816423436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424613) (lf 8191327243009885143088) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483101701) (lf 85765396856843) (lf 2483101701) (lf 2483101701)) (node (lf 1333088032240467976) (lf 1026915279751708712) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1062962225558880396) (lf 136347495776342) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974903) (lf 7010456384819777716246) (lf 974903) (lf 974903))) (node (node (lf 1433745) (lf 981896874993221643) (lf 1433745) (lf 1433745)) (node (lf 26941189365801) (lf 981879282807144492) (lf 26941189365801) (lf 26941189365801)) (node (lf 52233044189211) (lf 909811792090447880) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326221) (lf 1044953871141240858) (lf 3326221) (lf 3326221))) (node (node (lf 10404368998033136959498) (lf 11543593004) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 104466222563498) (lf 136347495612468) (lf 104466222563498) (lf 104466222563498)) (node (lf 7181475939) (lf 7231790286609372577804) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 1071984265669754916) (lf 3350935) (lf 3350935))) (node (node (lf 123705863938193) (lf 981870486713860124) (lf 123705863938193) (lf 123705863938193)) (node (lf 1613893) (lf 1008911876090413120) (lf 1613893) (lf 1613893)) (node (lf 893035) (lf 7453376395475658784780) (lf 893035) (lf 893035)) (node (lf 3441009) (lf 1071965575314260038) (lf 3441009) (lf 3441009)))) (node (node (node (lf 188423) (lf 112155286634507) (lf 188423) (lf 188423)) (node (lf 11068262641749675245580) (lf 1116998268757737512) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040714439) (lf 1117019159479009382) (lf 16040714439) (lf 16040714439)) (node (lf 136905775456441) (lf 7231862349700968775702) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214731785) (lf 1026940571136852058) (lf 2214731785) (lf 2214731785)) (node (lf 105564995944592) (lf 94565114232876) (lf 105564995944592) (lf 105564995944592)) (node (lf 122060489179290) (lf 127554354970632) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326231) (lf 7969786161343779700768) (lf 3326231) (lf 3326231))) (node (node (lf 51129237020685) (lf 125356540198966) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953575607) (lf 8486367065097252634678) (lf 12953575607) (lf 12953575607)) (node (lf 128108474425509) (lf 8191029985643268849676) (lf 128108474425509) (lf 128108474425509)) (node (lf 3457353) (lf 7969876236634862157862) (lf 3457353) (lf 3457353))) (node (node (lf 11476967587) (lf 1026906483658752028) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 1116998268758081600) (lf 56630687899719) (lf 56630687899719)) (node (lf 909419) (lf 7231799298206673846292) (lf 909419) (lf 909419)) (node (lf 3187075) (lf 8191246189211708604484) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1155211) (lf 1116987274648551468) (lf 1155211) (lf 1155211)) (node (lf 103915728511117) (lf 1026943867054456872) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569923) (lf 882782497342062600) (lf 14698569923) (lf 14698569923)) (node (lf 17181802684) (lf 127555698081814) (lf 17181802684) (lf 17181802684))) (node (node (lf 10134659219) (lf 10469408796) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 100060390408244) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087639) (lf 127555160375304) (lf 6376087639) (lf 6376087639)) (node (lf 3162407) (lf 1044953871543894048) (lf 3162407) (lf 3162407))) (node (node (lf 846764701413179532) (lf 15435874376) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691323553) (lf 1008906378532274230) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608643239) (lf 828750301761896460) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359067) (lf 7305793452179133595690) (lf 3359067) (lf 3359067))) (node (node (lf 88255274378863047984037892) (lf 85767678918684) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1477229061188665352) (lf 123152416637000) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 24696963180) (lf 7969714097152671875092) (lf 24696963180) (lf 24696963180)) (node (lf 1105931) (lf 1044957173836922968) (lf 1105931) (lf 1105931)))))) (node (node (node (node (node (lf 548869) (lf 327691) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 8265060165114212745244) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 1008918473160179788) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974965) (lf 6494001592850987663380) (lf 974965) (lf 974965))) (node (node (lf 42334217805837) (lf 4832264203) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 864785690750517292) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564237461) (lf 127552744161288) (lf 14564237461) (lf 14564237461)) (node (lf 210014103650366) (lf 7969876227838769135638) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 12013723795) (lf 10469687324) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 1026920777309929524) (lf 101717107957927) (lf 101717107957927)) (node (lf 123160269373646) (lf 122058139484168) (lf 123160269373646) (lf 123160269373646)) (node (lf 3326247) (lf 7969741127546529169444) (lf 3326247) (lf 3326247))) (node (node (lf 6375612447) (lf 125358016593996) (lf 6375612447) (lf 6375612447)) (node (lf 106115557105825) (lf 8265123229802647207990) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805324288167) (lf 1044923083875680268) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277149) (lf 972878686393663536) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1597575) (lf 1138774) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 1026906484061798428) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939107644646129676) (lf 1008926169741606998) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 135255098540210) (lf 7453376399873705295892) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 253969) (lf 105558888153099) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 864785691287486508) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769431) (lf 747680004065902600) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 7305649328194964455450) (lf 3178761) (lf 3178761))) (node (node (lf 10256777044239291965446) (lf 15435874344) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 136352328261814) (lf 136347495497780) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025179297) (lf 127558247759880) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309873) (lf 999900283352629284) (lf 3309873) (lf 3309873))) (node (node (lf 14966841503) (lf 15033253984) (lf 14966841503) (lf 14966841503)) (node (lf 5570650179) (lf 1035933474257174592) (lf 5570650179) (lf 5570650179)) (node (lf 136355080093924) (lf 7453277316283856453644) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424615) (lf 999903583229689918) (lf 3424615) (lf 3424615)))) (node (node (node (lf 2483200005) (lf 981870486713761803) (lf 2483200005) (lf 2483200005)) (node (lf 10994736874783114616842) (lf 4832264232) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6375989319) (lf 8486529214475047567450) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 6493974572352735019030) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302663) (lf 119852807929867) (lf 1302663) (lf 1302663)) (node (lf 4362477613) (lf 918828887755554860) (lf 4362477613) (lf 4362477613)) (node (lf 12765570287955625001034) (lf 101165807435784) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3293455) (lf 7305649331493499338784) (lf 3293455) (lf 3293455))) (node (node (lf 14698143899) (lf 14630469684) (lf 14698143899) (lf 14698143899)) (node (lf 1581245) (lf 1026943867054456884) (lf 1581245) (lf 1581245)) (node (lf 15369789635) (lf 1044916486805815308) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 1044931881713664038) (lf 3522881) (lf 3522881))) (node (node (lf 1008911880453079196) (lf 774704901304713244) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13758931139) (lf 8265123235300205346880) (lf 13758931139) (lf 13758931139)) (node (lf 893005) (lf 7969903243938975268876) (lf 893005) (lf 893005)) (node (lf 3391859) (lf 1071975470918910040) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1630343) (lf 136348502523944) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 1026932871938015272) (lf 97318390292645) (lf 97318390292645)) (node (lf 123159128408208) (lf 101166210785318) (lf 123159128408208) (lf 123159128408208)) (node (lf 136904835801273) (lf 828753600967917590) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11879456909) (lf 1117012562409111563) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 981879283881033772) (lf 12282388643) (lf 12282388643)) (node (lf 6241869853) (lf 999890383049900040) (lf 6241869853) (lf 6241869853)) (node (lf 3293467) (lf 999900283084193824) (lf 3293467) (lf 3293467))) (node (node (lf 88521223397517) (lf 12885606464) (lf 88521223397517) (lf 88521223397517)) (node (lf 864796144030826654) (lf 981884780365283382) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1062977070778040516) (lf 828747003226963980) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3293515) (lf 8191327237512327004198) (lf 3293515) (lf 3293515))) (node (node (lf 15235080355) (lf 8264961085922410414108) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 119852807929928) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 909359) (lf 6051225691885624573972) (lf 909359) (lf 909359)) (node (lf 3441021) (lf 1044953873959813188) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 286739) (lf 1105972) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 9150503880653881835548) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 8265123241897275113548) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974931) (lf 8191102047635353419796) (lf 974931) (lf 974931))) (node (node (lf 95118293082253) (lf 123151745187851) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 1008900880973856812) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14094467220) (lf 738671705165299720) (lf 14094467220) (lf 14094467220)) (node (lf 17248821441) (lf 7969885235038023893014) (lf 17248821441) (lf 17248821441))) (node (node (lf 7748434236364146507923) (lf 10469851164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 105558888153140) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160269275294) (lf 891820483057057800) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195179) (lf 1044928583044513828) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 15033172054) (lf 4228112407) (lf 4228112407)) (node (lf 141300197630113) (lf 9150566945342316298294) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805726941383) (lf 828753600296828940) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408225) (lf 7305766433879904206896) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335443) (lf 15033171979) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652230) (lf 819749693805658152) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13758980237) (lf 1117012562409111638) (lf 13758980237) (lf 13758980237)) (node (lf 2023543) (lf 8191264177221939052564) (lf 2023543) (lf 2023543))) (node (node (lf 385031) (lf 1116998269764829248) (lf 385031) (lf 385031)) (node (lf 11745452199) (lf 8265006130714777223212) (lf 11745452199) (lf 11745452199)) (node (lf 1549304248956297302) (lf 891795194289242120) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3293449) (lf 7453250302382673575962) (lf 3293449) (lf 3293449))) (node (node (lf 86871553228934) (lf 105564659515436) (lf 86871553228934) (lf 86871553228934)) (node (lf 16644571321) (lf 1035940071326974004) (lf 16644571321) (lf 16644571321)) (node (lf 17248821465) (lf 5903624713299868942348) (lf 17248821465) (lf 17248821465)) (node (lf 3473717) (lf 7969876235535350530084) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293661) (lf 136354743648356) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 8043699256020504772672) (lf 15235326147) (lf 15235326147)) (node (lf 61030076604459) (lf 891813890684928012) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441003) (lf 999906881764573252) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074117765) (lf 94567060045864) (lf 11074117765) (lf 11074117765)) (node (lf 11745452195) (lf 981884780365135912) (lf 11745452195) (lf 11745452195)) (node (lf 1695943) (lf 1117012562409242714) (lf 1695943) (lf 1695943)) (node (lf 206716307161204) (lf 7305631311597431685142) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695903) (lf 7114244107) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 8486421102795223040044) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765570287405265141786) (lf 127554086502408) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227925) (lf 7231871362397781671968) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236565) (lf 868404) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559197) (lf 1035953265466703924) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 6272568601973985820684) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 909828290939273254) (lf 3342661) (lf 3342661))) (node (node (lf 1335331) (lf 8412490002516081475612) (lf 1335331) (lf 1335331)) (node (lf 13758931077) (lf 9150566950839874437184) (lf 13758931077) (lf 13758931077)) (node (lf 7315497005) (lf 1044957168736649228) (lf 7315497005) (lf 7315497005)) (node (lf 3375481) (lf 7969876249829001691198) (lf 3375481) (lf 3375481)))) (node (node (node (lf 79791760605864921497911300) (lf 94567060275244) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95119232770189) (lf 119852807929896) (lf 95119232770189) (lf 95119232770189)) (node (lf 15034056848) (lf 1071978764957499486) (lf 15034056848) (lf 15034056848)) (node (lf 1121531562716496056) (lf 7231916392896497319958) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1450129) (lf 1117015860944044043) (lf 1450129) (lf 1450129)) (node (lf 1387137825643986964) (lf 1008900881645305900) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12839366271999406604316) (lf 972870983906312200) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3490077) (lf 7969876233336327274528) (lf 3490077) (lf 3490077))) (node (node (lf 103914654638229) (lf 12885770304) (lf 103914654638229) (lf 103914654638229)) (node (lf 175926223028256) (lf 918834385313693750) (lf 175926223028256) (lf 175926223028256)) (node (lf 1062977070777794724) (lf 7453178237092054122508) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3457357) (lf 828759099868315690) (lf 3457357) (lf 3457357))) (node (node (lf 1351717) (lf 864776896133988380) (lf 1351717) (lf 1351717)) (node (lf 126457663250566) (lf 7114244168) (lf 126457663250566) (lf 126457663250566)) (node (lf 16040902862) (lf 7969687075554907602964) (lf 16040902862) (lf 16040902862)) (node (lf 3359103) (lf 1044953874094030918) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1106053) (lf 12885426187) (lf 1106053) (lf 1106053)) (node (lf 56628540153895) (lf 8265123215508996046876) (lf 56628540153895) (lf 56628540153895)) (node (lf 981897982089117834) (lf 9150566957436944203852) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 679987) (lf 7969786154746709934100) (lf 679987) (lf 679987))) (node (node (lf 112710479093893) (lf 136347495333899) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 819749695013699628) (lf 4228259887) (lf 4228259887)) (node (lf 48934106488855) (lf 882786895388639240) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 1044953870872805398) (lf 3195139) (lf 3195139))) (node (node (lf 1243008891726479364) (lf 12214255656) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 7010591510958326464662) (lf 105560230330420) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690051105) (lf 909835981346619400) (lf 53332690051105) (lf 53332690051105)) (node (lf 3375405) (lf 7969786163542802956324) (lf 3375405) (lf 3375405))) (node (node (lf 10805829783) (lf 16643981398) (lf 10805829783) (lf 10805829783)) (node (lf 9445602263833815416992) (lf 9150593966940080570422) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076870068535266394278) (lf 828755799320117260) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539297) (lf 7969885249331675054128) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1089541) (lf 16643981323) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 94563771711528) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758931085) (lf 1117015860944044118) (lf 13758931085) (lf 13758931085)) (node (lf 8121147447) (lf 1044957169273520148) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187979) (lf 7114129419) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 9150449846254446313516) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 127553415331848) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 8191210137324945391642) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 123156845821996) (lf 1269787) (lf 1269787)) (node (lf 12819259547) (lf 123151745466420) (lf 12819259547) (lf 12819259547)) (node (lf 1153045214564909216) (lf 6493920523659648335884) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162431) (lf 8191327236412815376420) (lf 3162431) (lf 3162431))) (node (node (lf 10625756967207516225552) (lf 774704900767809564) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161633475) (lf 918839884214009920) (lf 14161633475) (lf 14161633475)) (node (lf 13355938164705535279146) (lf 7453340366678639755276) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3285391) (lf 972886383511928902) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 105562176487464) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 1008911876090232872) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 9150621011627589025888) (lf 14966972619) (lf 14966972619)) (node (lf 141303956299993) (lf 6125057705276382412822) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1140957193) (lf 1008926172627337306) (lf 1140957193) (lf 1140957193)) (node (lf 97318457409680) (lf 1008900880974135340) (lf 97318457409680) (lf 97318457409680)) (node (lf 120410684874907) (lf 882795691481792520) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227927) (lf 1044928582776078368) (lf 3227927) (lf 3227927))) (node (node (lf 18143888187405) (lf 12214517814) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592303) (lf 136347495776308) (lf 4362592303) (lf 4362592303)) (node (lf 107598678076771388835266596) (lf 7305586270103599759372) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260743) (lf 1071957877524906022) (lf 3260743) (lf 3260743))) (node (node (lf 3422871587) (lf 85767678754844) (lf 3422871587) (lf 3422871587)) (node (lf 47833655337027) (lf 9150593972437638709312) (lf 47833655337027) (lf 47833655337027)) (node (lf 130307430383788) (lf 6124994653782087483412) (lf 130307430383788) (lf 130307430383788)) (node (lf 3473785) (lf 1044953873557159998) (lf 3473785) (lf 3473785)))) (node (node (node (lf 221195) (lf 1026915279751708683) (lf 221195) (lf 221195)) (node (lf 103915728511141) (lf 1026940568519524392) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794259) (lf 720652908340805640) (lf 1794259) (lf 1794259)) (node (lf 2105581) (lf 891813891356016662) (lf 2105581) (lf 2105581))) (node (node (lf 3422724115) (lf 136347495776267) (lf 3422724115) (lf 3422724115)) (node (lf 1387172460461588500) (lf 9150611975841031946284) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510338135) (lf 891809487940616200) (lf 6510338135) (lf 6510338135)) (node (lf 3244321) (lf 1044943975939096608) (lf 3244321) (lf 3244321))) (node (node (lf 846764701413228692) (lf 14630469704) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691421873) (lf 918834386655871030) (lf 106115691421873) (lf 106115691421873)) (node (lf 13208400242012121219110) (lf 6051252709085342334988) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178841) (lf 891813892698193962) (lf 3178841) (lf 3178841))) (node (node (lf 55528894308389) (lf 864776897476165660) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166964745) (lf 1035947767908483144) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407076245678) (lf 6125039689778361270292) (lf 131407076245678) (lf 131407076245678)) (node (lf 3473791) (lf 8191327257303536304202) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1597573) (lf 13690830855) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 9150566931048665137180) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 51132458688525) (lf 9150593979034708475980) (lf 51132458688525) (lf 51132458688525)) (node (lf 2023603) (lf 7305766418486741418004) (lf 2023603) (lf 2023603))) (node (node (lf 7526974222789667537028) (lf 100062672109579) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 8264961094718503436332) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151174) (lf 127553281097736) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326211) (lf 7231844337501482516506) (lf 3326211) (lf 3326211))) (node (node (lf 1237015) (lf 704552) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 123151745351732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12986944728738600517664) (lf 999910174259494920) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522861) (lf 882806693040783396) (lf 3522861) (lf 3522861))) (node (node (lf 12819095707) (lf 14630600794) (lf 12819095707) (lf 12819095707)) (node (lf 5570601027) (lf 918839882200711232) (lf 5570601027) (lf 5570601027)) (node (lf 9076870067985174806694) (lf 1044928581433901068) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457381) (lf 1044953872617635888) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630585349) (lf 864776894657298443) (lf 4630585349) (lf 4630585349)) (node (lf 1333091880732491784) (lf 1035922479140667432) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1695823) (lf 8412724223781565628506) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 7231817313704694988822) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695889) (lf 1008918473160097803) (lf 1695889) (lf 1695889)) (node (lf 35737416622121) (lf 1026915279751938092) (lf 35737416622121) (lf 35737416622121)) (node (lf 51133398212635) (lf 127553683800072) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162383) (lf 8781650062872800903194) (lf 3162383) (lf 3162383))) (node (node (lf 10671595675) (lf 136350985551916) (lf 10671595675) (lf 10671595675)) (node (lf 104466222563482) (lf 1008926169741606964) (lf 104466222563482) (lf 104466222563482)) (node (lf 7181492323) (lf 7305577262904345001996) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 828755801064947750) (lf 3375425) (lf 3375425))) (node (node (lf 123708011454621) (lf 1008892084880736284) (lf 123708011454621) (lf 123708011454621)) (node (lf 42336097181763) (lf 1026926274868330560) (lf 42336097181763) (lf 42336097181763)) (node (lf 7315742821) (lf 7969885229540465754124) (lf 7315742821) (lf 7315742821)) (node (lf 3457393) (lf 972888582535184458) (lf 3457393) (lf 3457393)))) (node (node (node (lf 319495) (lf 9060401192) (lf 319495) (lf 319495)) (node (lf 11068532859376786292772) (lf 5771952168) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040845519) (lf 118755108257800) (lf 16040845519) (lf 16040845519)) (node (lf 136905775325369) (lf 7305649325995941199894) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288473609) (lf 119855827992666) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 1116987273641639980) (lf 1466419) (lf 1466419)) (node (lf 120410617757850) (lf 101166210138120) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162395) (lf 1044931881311010848) (lf 3162395) (lf 3162395))) (node (node (lf 10478164982626875818004) (lf 12214681654) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12953575599) (lf 864791191127326774) (lf 12953575599) (lf 12953575599)) (node (lf 130307766132933) (lf 1044917586317459468) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162443) (lf 8191237165519779430438) (lf 3162443) (lf 3162443))) (node (node (lf 12013838499) (lf 1035913683047710748) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 112155958018120) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960527) (lf 7305586274501646270484) (lf 7449960527) (lf 7449960527)) (node (lf 3219847) (lf 1044943978355015748) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1269899) (lf 1116987273641295883) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 1035951066443415592) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 891789696731021320) (lf 14698569875) (lf 14698569875)) (node (lf 7449862207) (lf 1071957876451164182) (lf 7449862207) (lf 7449862207))) (node (node (lf 10403094675) (lf 100066027552796) (lf 10403094675) (lf 10403094675)) (node (lf 65424633159703) (lf 918834384642424884) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376054863) (lf 104465953177608) (lf 6376054863) (lf 6376054863)) (node (lf 3211559) (lf 8781623044573571514400) (lf 3211559) (lf 3211559))) (node (node (lf 1302559) (lf 868424) (lf 1302559) (lf 1302559)) (node (lf 141300197744817) (lf 1026920777310191670) (lf 141300197744817) (lf 141300197744817)) (node (lf 135805726957799) (lf 7231844329804901122060) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391835) (lf 7969876238833885413418) (lf 3391835) (lf 3391835))) (node (node (lf 125905692565667) (lf 981870486714122268) (lf 125905692565667) (lf 125905692565667)) (node (lf 1477229061188648968) (lf 125351439925320) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 202317522370608) (lf 8191075026037589147668) (lf 202317522370608) (lf 202317522370608)) (node (lf 9060401163) (lf 8781650096957661364312) (lf 9060401163) (lf 9060401163)))))))
set_option maxRecDepth 524288 in
private def p34684 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x105a8c6c0650552034a8c5c0bf01a20b5a3d6c7ad0fca46263f98680a30f1144288518588a2148c286518385fa1c128c0c45f0a2145fe17e910aa2f345e420b517d807202328bdc0bf05b51b0e36180b4a2f3009c069517788b217d28bac2b30be91b0e36186ab00dd1b2636480b4a2e7016c09251718176033416b516f8b5e102235fc6bf016945b6106821c8f8f1f943e38618a2d714c4236516980a604728b3c05b046a00f403547238d561c8a8b2c0dd046e0a543825163819e0334869c5830bf11c1602d90f30f1a1c1410d800f000a434a879c05b0d5e1b6c87950e9a1d2087a8b0c0cd05b5457e12982d2a1b7005405a90db0d2d1c563c68714a2bb03f48ac413180c604c28adc0d108d9456603181a5025d454e03180fd22a51d363e6874ca2af0774145515580c6454e0cb812e8eb71cf43ad46958d2a02d28a8c04f04de453e0ee82028d831b0405a514da21a06c2870c1db21c1452e35586b6a29303ec091514789c611cc27984c8848701e41215145a24a08ec38587d6a24b18a4892514385860dca8a0c287051a039c89a513f80b603740c181b1024644f636b86f6a277199c197513981d60b6a1f4c067089e0ea41f451378e2a1e3435d513585520b6a899c7210e8544c61548228a25f193c896c6750fa21f943f1512b879a15b2894c72f0e171f04385512780c603f409851258c62193a891c5a10b2d44863f9877f8fca1dfa88fc5a10ad144762ec85968fa70b241b647218faa1f4a363c6c701691c3638687210599446e0df8394a23318ec27b8684a17f039485f511788a617d23f7c7f10fde429a88ac45301a5444e15c85f4a18b018c0d190c48bdb017c3628703016a17b411051118fba1c32887c1d50ae60882380c7cd0e01443637b86ab8f9a1aaa099c0630265441602f82372209442e02e80b521d604a2884c0ed0a62072a883c62d05e242943275105807601aa35ac7df0d6940a630c867520521f12881c6a50d09440631486a5214d43fe8078798a1ef01e402f81d521ee091437f870f8fbe1c3a874d0e90e0143f60df83968dfb017c87b469d8302054405a808b0d2b1afc3ee86b2800f1bf438286950d3a1a9c3ac8006a1f71b0c05a4007800e01ba3aac7cd0ea943e6382878d0eb143de0ea821ca1eb0e8424d83e6a1e701ac0018122a1e3020c877c44d01a543b687580b4a1cf439c05a46d78f9a1b5a875c6d721d31f3436150e78d8a41a409147278d3a1c9a003c00707c142fe03e816d217d1b4e3ee86d2a1cb017401e80dd21c701ac860c0b521821a9a870c2b500ca0c2411446e58f6e1b92867d0cf0df9437e0c48122a1bb1f7437e46e18fbe1b823a8c7dd0ea1436e3ef86c0a1b31b943db8764a1af1bcc0d950d581760b4a36cc6d90f6e1c0a869c12300d6434636990cf8fba1a9a866c7df0d9941660419058a1971a7438250c98fe6431e3f287aca18b0c2c096420d8e0a02d434e86c6840b081400e820ca187075410d50c18fba1afa85fc04d013942f603282b503b608a285dc065056a076c11547bf8bfe1a8e35187bea17318c43419011a022193285bc01f0066080a85ac6830d4b1fbc35287e18fc219d2859c933216312a449850af88b61442809c631202542b62558790a15707940f3862685df04440f782eea15318cc32650a78c621a12852c7d10e571f9439546a18fa61a843a1836ca14718fc1ee849ea14311dc24550978cea148484b87e2a13f191c34683230cd9427631e8684a1371cfc399c7f10e654266068850ea12f1f943c7472d8e5a0dbc3508742a12b1fbc3f88728a1270bcc82fc67520be1cb27f8c4a507ba3fc23e4c7c90c311df63f8877c8eeb1fc43ba5091867e0d041758250a11f1f54396508d812206f40bc508b855e0942844c4b30d1619a2843c681210b17f4841c7ef0fe21ee23c8c64d08df14743e987d50f21119623280bf08dd420631e83550601077e0ef81dd068541fe19f8343010207741588250a0fb040408e50498762412283dc08308aa0ec420b50798d1619c283bc11d005e0822390c7dd0e4141d61a48342a0e702ec05f85088e6f1f7439b5071869a19f2837c0bf019e0712836c06707d141ae3ab90698f6e1b621f5c3eb0af715ec2c28626a0cf03140658034a0cb1714831c62b0ab2418633a879d20bf1f543f3505d83be0784313505b80ce11541f4505988ae105a82bc45f01a541560cd8508839b191433741c7839a02ec0e350538a564146228846ca09f03340e4504d81d60e2416d504b855a17da824c08308aa103a823c5350cf94116294867ca0871a3c33e503981060eac81c5041889e142e03383a907d5141e28580cf0a0d40fe227846ca07b066c295903b88a2143281cc42b089a103a81bc44f07d140d633a836d0fc61f943a050338baa40c61a8867ca05f0d3c33e502d89ca100c2e0902b898e19d43be90298fe21f82813c5c1080616da812c6290c9e1554811c7d10f371f943cd502189ca173c80fc25f203b19d438e87c10fd1406e2ea867ca033189430e819d033e0c6a80bc4e50806133280ac4e30991404e327868320231f3c807c7f10fdd4036086814a8ca318a431b8650a01711e423d8034a01317241638604a00f078c1578230a00b138c2798473098d10862e384e908412da65b48b6509562df25b4c4a709522da2801c2c70b92097a326c6290c99) (ReplayFast.packedGroup 6 0x498622985f2a4bf175421e44d389a6403292ec0bf017a17d290ac089242a06ca92dc18f05fa048a92cc2d701a211a292bc1a3025d495607782d6a4a712dc28452518a46163e228850e8b17162c2c78626a49f12dc288524d88ee137a8b0d16103850ed61da83b30c4d492e85f816d04fe09f48238387038d49262988464871f0aac1bc924282e305c41c3c38f070e19f20b8c171208e0b6c16e80d1013611aa8f6c27f23d9491e1a882d2a48b144c23650cf83a2459c867821aa48703bc16d522581d64892920c7a7247f00bc08e523d870619f291dc2f9026548e68a5808aa46f069409a521f86ce0d2c90f5235855a0b4a919c2ad05ad46d603191b4a46303340e1522f8832022a916c0ef08d144e61be82ab227148ae14f90faa45303ac23452278a560722912c37d05b5488e0c58138a44309f418f521f85ca0d0a90ec36101a5486e15581a7235d415e0d39056a4330e6c1ef52178366022c90ac6b50de9453601c81512299484e22f91f6a0af0ae482b521188b60fba907c1a30fd9483688681b2a4170ea4904c45b20d9481e178872b0e820db2902c12520d21a6a18fc0e5063d480e3c284c6a4030a0c140867ca3ff0ea483651fd80660f5289ec519092a06cc89e8124a3f7126c09450d78d7e435a8fcc1df040547de15c85f6a3b7476c0d946d18da21a6a8fac025040547ce82e820aa3e31a7c39451efa08e072a8f6c439014147ae3a38674851306640e14285851219ec14251e98b8a1db28edd1650ded46f6366806ca367068c099517d8ac608128b9c0e9086e02828b7c71504891c3603c825503a61c328b6c6b722cb1b3c08b510f8cea43e63a3836e875f0ebc1d68626a1ef01ac86890dea1eb0ae41b350e989ca1db2872c7c520ef1e4c28e47f18ee21f123f6c0fd025d0c7e23691db08d10c5e18b861f063d1fae87c83e08e1b0a4c386469580ea1a523f4c05f22d91f9e02f90e88bdb0a8c2f6469d81b21a721f5c06707d5001e03080068fcb060c87247e380f645ba3efc061221d1f7622190f48fab014c83b47cd830646f23e5c06723651f260c191728f83060c8b247b780ea45f23d8c29b21ed1e9e029820280df016c037406b80b601aa036c05b00d901c602d80708aaf18ac2ab413980ee04e210dc05f0435023603a808c848b01e4122413b80ee04ea09ec07702790f8e03083e287c301841f0408980ea0222203c07b080d0f7e03083de87cf01841f343e580c20f92110c05f0441087602f821c843f017c10f412980ba04a2092c05d0249049e02e812682470174091440580f61012045c07501150bd631682f485e718b417942f78c5a0bda178c62d05e1092603c8248881301ec204464f8c52193a329c6290ca5091e03c82468ab318ac2ac45538c56154a2aac62b0aa91e763ea87c88f2b1f543d347358faa1cd2384c7d50e111e1e3ea879c8edb1f943c3475f8fca1db238cc7e50e311bae3f286ea8d331f3434c46cf8f9a1b3a35fc7dd0d7d1a4e3ee86928e931f743af47478e921d1a398c7490e611c7e3a4871e8de31d2437847938f2a1e4a3c2c7950f091dc63ca87708ddf1e5437740e38f82038a3d5c7c10f611ea63e087a88edf1f043b7475d8f821d723cfc7c10f3d1a7e3f8869e8f471fc43d5477b8fe21e8a39ec73d0ef51d3e39e874e89df1edc27744758f6e11d23c5c7b70f151de63db87788df31edc37c46978fbe1a5a3a5c7df0e951bee3ef86fa8ceb1fb433a47c58fd619d23c3c7e30ce91dce3f486748d971f9c33a46198f96186234fc7c50c3113be3c384ee88eb1dcc23a40e38d96038a00ac69f00291a6e34d80148d331a6400a46978d2e0052349c6930029453606e805b2299479e0c5829d06b5430e02f90c2a1bf03ec02e90dea3c706048f1519b889e466a898c0652261422e040908aa06f019c81b505381da414a207c083081d028603e80a08453019411444118106104220ac083082908c60328230845b0194116422b80ca08aa117c065045d09460408250826b018c09a409f80fa027a04ec07d0139028e03e80a2825f018c097500d80fe40320a5c07f02950fb603383ec87df019c1f7505b8762416a803c065200d1c3638682448d9b1aa43ef86cd022d47962e8867ca29b453403551e380ee03d40a78138a3c310dc23451df84c64776397871d8f821c72882c0df2209476e21c9046871b0e3433e85d1040d47660cb8132825b018c0cb812ca3af0a5c070836b0599475634791d3869a406a8e8c0bd0bed45260c5805f05fa45228e7c56307a9473629381c687e3019c1f851cb833614428e4c6670969471e29391c58336143a3c6c0ed08d11cee3c6873aa38713dc56a51c18bc231323b4c73d0ed11b7e3ee86dea37f01d406d825b008602228dec0f3024546ee14680e705b546e603f81a1235d46de0fb9024a36b065c06946c5817602fc28845f9856617e2262c4c5097e40a205ac6c5016946ce077844f01a546c6239902ca35f03bc8d6c45101a51a5634a808ca3570ab416d46d18f6e1b428d4c36b0361469e03c910aa34b13dc61551a38ea21a9a8d0c7c3233f1d243a38372a33b1b843a9519b80ca16241f75199883211a28cbd13d036d45be1d0916ea32b310c8c9c4f7185943a687480b4a1870a6c86151918ea61d863ef8760a31f020415380d28827020c20950eb816a43ac09244178106)) (q (ReplayFast.packedGroup 6 0x50d63cd943383f217342ac516da2da022aa18c013000a49daa03c34b280d4e2e2e6938aa71f191c191938ea40f0b84903542f85920dca72bc4971cad499e1cd9266a85b019c0328ce328573c1411c8f42a3e347c41785429846608d467c5427a7060bc2a12c39b0789508e1a98320a843490c7ce541fa4863e62a0ec06700c6348c65a84971a35506e16488a4a833088436c8128a82f072c1a781c4a82b1784340541386aa4274a08c36d281f1d1c3fd540d846633f2a05c5d3251d502600b80250ba2175410552f386a24bcaa03c14502ed501639582f2a807032405c82daa80320c440c83dd10494ffe0328cdf1e8208e478153fd846e08d478853fb846e20129fcc5450b354fde0338d0327eb08d479053f380ce340c9f8c2371f094fbe00b802504114fb606580b908d949be0c2926ea7d70a543f44007800e08729f4c6210c4a07b29f3c2e527cb0d2419f53e3833a04ba9f0c39b07e60f7a9efc1d127bb0a8c10e53db803e009c0168033201612329ecd06707e14f5e22e83f0a7ab16249a153d3819e02fc0e551d1817e47429e8c4330756103a9e7c29901b643ea9e6d0ab04514f2e1a5867ca793130c09e53c7831203ec09453c58772189a9e1c101003a04729e0c0b9016e0eac02a8034a77f135482453bd853608829ddc3d300a615b29dcc7ab0f054ede3d18728a76b04bc19052f7868e4bda9d9c065045600ac06953b18fa21e6c2a953a78b964e9a9d7c68f20e14eb632385a50cd14eae30a82f4a75314f42a953a78786154a9d2d3a50f3e155430686150c9e429417a53a58e5e1f5c17a86110c9d446e33d867722354e8e0cc93108f5b16f427a93a30c26183c3d685b2a74713d42de92fd27394e863dd8604a73f14bc24452d58b8a177429e92d50b654e7627184f5098d1fc627487f108414e6e2ed853f0b654e661a885d501360a2a9cbc35506dd4e5666f8f4b07ea3d329c9cf3f1e9e16bc7ab53918f0e1ef29c7c68d0cd54e36259866ca71707d42ac5389810601fc26e514d83024532917c02b0451147e917851ea70f403c341538585e61cc43ed864ca6c701f4040828b050a174c9b153838f3e1cba9c0c2e105e54dfe03e807f02f54de61a7807d00fe4de29becdf502a234c29bdc637225f18a48975379837e05e29bbc53d0aa94dd620184c6a6e704440bd5371810601fc926536f80fa01fc0bc536d803200ac101536b807201aa2bcc5790c4d4da63b986a30bf94d9e3d585b4a6cb0a2c06180b705b54d8e00c802b04114d8694885b4a6bf1efc3b9487b8b7a172443d535d84f60b5a9a8c73126a14d6e01c806d22961eda9acc5dd1f914d5e3ce87f4a6ab1a8c3b953538c524a129a8c7db0c9d4d3e0a98d84a69b0abc0f1822aa1a34344091534b85524d0a9a4c051014107a60f481eb0c4d4d1e31381eb06854d1603c82930d8d4d0e0ed822aa6834b141a8809e881311041d083e723221022349c05f03a21a4a99fc445074215cc1f3533d81f643aa99dc07b08861afa99cc6390d054cde075819901a54cd6218867ca6670e2416a533188ba0fba997c2a705ad4cb622784688fdf1fbc3e7532b8a7a4092994c559264f408c32753258a7a155a991c2c720694c8694385b4a63f17fc98ec6a30fad448689084c8a6371a2c98cc3250cd94c5e12a8242a62b130c202522f8f261f12913c0d70072489c2958467029a48ba989c049022d4c4604082b101a546f61fc91bca61f03cc07d8d2ca1d70174875530d80ae158c104530b80ae00d2984c1d304b2090a983c54b260b192431353038526074c12a8244a5b30674082813488ab115496c50ed830643b409353018b6a4bfe1a9824106794bf63c287f90f061eac2ee85b325f7183434052f9866e487a16ec0e701410b5616e80bd05a94bde1ae92f585ca0cf2979c09b02f94bc690d8396a5df14ec2aa52ed8f261fe2975c68d0cf94ba62ee8682a5cf17143f052e58c42159a971c2b106cd4b862818410a5bf11dc24452dd8966428296dc45f0bed4b661d883f0a5af174c33e52d58aa64b4e3c387aea5a34a249558422a59f18b43b952cda556109a965c42b08c94b263b986a30c094b1e3da871f20054b1607480a0a5870b8439882f0a5831f4489252bf8b7e4a2295ec4fd099d16de2de85b6a57711dc24752b98b8e1b2a95bc477256b0f34247430385c20d5418152b38ee61eac2dc52b18f461c5a2dbc5dd0b6d4abe0df8392a55b0d4c19f52ab8f461daa954c3bd09114a9e0a284daa54b152401a52a389ea132a212c5c708494a8608d848ea53f15242a3803482c313ac0b0529d88ee136294dc145253311dc26d5297858e098294ac3490cf94a4e38f8262a5231eac3b9528f868e19f2946c1dd04a14a2e03d807508494a2603d807925054a1e39087aea50b44b4326416180ee01d40d78160a50714f42dc52818ede1bb23acc05f0eb21d54865927fa1f6002c10e527d80f6111435f527b8036080a93cc051013d3ade02982089c7b38f40c492789c7b49ec71e81911d6d49ee0c7818b0326390a913c0ed244d49e60c6818b1d0549de1f091a300dd49d60cd80ed235949ce02e849b0fba41ac094527182ae0222937c29706d60d6a936c29706d61b1c39d835aa4d7036c20e8045011949a606d841d008a1a52933c03f07ea0f848d1806ca4cb498c7cb83f91f21498e1fa83f71f25) (q (ReplayFast.packedGroup 6 0x1be40d9834900ca3d147508da902a23ad419a8f7305364c2242bc2ff03ae339c40983f71a3e5184032802501be215c769944903063c1c01e823900d61ab437c81b3036e0dac7ac834906663a8475681511b25215e673881307ee075c17f8c9d083210ac42b843704a63334436807b1b8d215e673823705fe215c6dd4e25a706156242bce3310ad36ee11b884e999b0a5411b83f7004a1064215886d1b0a371ca2484410fca362a436c23701be00e47b1483190ce0fdc1fa80cb019202e4032806300b2009433e8c851fca3a1c7ae92630a5631b406f82951dde11a47f181830832175421c844104a236ec7128f7e9027075c033881310623fba37ec29b0df920c667381d700ce204c9f682ff199a14ac77a80dd00ca3d847db886728c203240128e951fb600fc418916700d63cc411b87a71d6e49942e98e2f0cf920c603180671d1e14ac77a818301ba01947b080c9018e1ab437c81b706d2490c7cb87c106d60be41b38fd290274fb417f81d719ce219c06580c900ce204c41284a9106a19b432285f7106217847de481399ce0fe49f682ff03ae3334295886700ce21b477b8fdf1fb2321433e806300ce3a4c0328f65102650e417e8fd4990b032c05c8c849fb3018c0338e9300ca3d9406580c90172008c00b82f90f823e6c23484350cfa0e0c923811c9f9b08d4867486d99ce0fe49f682ff03ae3334295886728c2032c06480b900ce11a474a8eed10da49949218f7d8706406c16b486d80ce018c742818301ba01947ad80b9019611a43e0823705f20bf47e6886d06d20dd40db867d0dee10e4355936b1b7121b603380651eb60a5405c80cb08d2106406480c700b2009487a8fe110da19f463685d508723f641288db9088a3df4712c0391c4921b6033834906623a844368f7d04ae36e274ac0b9019611a420c93ed05fe075c6738ccd0a56219c0129449086a10dc33e8e951c663bec7f683512275452e163880aa277213c42bc2c710ad3fb617f8fdd8046005c08e4fd19df6037c03380651e0a364401e825b1ec71edc8a5806a9df70aec11b942c9d2b19f4011801728ba019c03294031e863b6c6d28f1501ba00e48b386a90d6a1edc045825902a23dc419a8eb2999b219c06580b900ce3fb41fc8fdd0a6e347c66648678192019c34788671d2a14a4a0f4e958d1e03241fb85292841219e06580b900ca018c02c802501be219c1fa83f71ec608dc2948fe51d2a3ff4a24853508d23cdc77d8419086e00f40c183db1b993d8e2948f6690cf019c03288670a523d8a433c295046e3f4406f8867031e460a433c68b1f2a219a7e8c06700c614a47484faf84b6202a7cac7ef2249347e011801702de0472673c0cb0172339c2344d1580ce33ee68e83f31a29339e0eb8ce719f6347a1edc29503a2096c1ed4ea18172005c9f743db8d2a02341ed86b70e020872719c023002e5172717c383248538ae11993ea9a3f032c0638d13891211dc2884cfb85fe4fb40eb8ce7086a388c822486d90da0b244274cd184ae096c6684cf1914a0b1c4394ce7a83a2092666c67d190b10d423441d7a7da0bfc0eb85230a6214bc6838ccd1a4e03243338c8519f6490ca2a923c990b018c65a8183019602e4011801701c244ec23484871a26517c20c806519ce0a540338d1b019201640128c6d0baa10e468f8251190a110467880451c4b095c34a4e238046005c0ec4e0f819202e416b449f828a0b9419f41d7a7da075c1fa84b30946127a636c0cb017210b423441d7a7da518417f852303ad126633e81d9869604720ebc1d7090e14c477841d780ce075c2438fdc83af0374251806500c601642598487104a1ff441a8e8918da3ebc7af83dd07b218d424c864d0f9e075c0ec82a1052a37fe7e8838f1f2937c623485d10b55378e2918fae874b1844179432d8fa21cac9c042ff80ce0bfc64c8e2b019602e49f685230a5638a41fc8e23104a12a441a92dd1bc647840338ded1bf605d41968d3e85ff4fb417f83f507ee0e9406580c70a4642842884de38196031c05c802302960d2c8f0817c874b019403180591c66383c6f18e250a6214bc6ff8c9d086a10ac1d28df12876120426c4c9d819602e423443a581f6060c06e8419085610dc7178d4508820e8e0a88ea0865b054440042ff993a4fb40318c8928ca148c64d41d9830602d436386f92196060c11082f9065a0da40db41d783b2075c34f42fb8ae60a8c87d875507ce00441d283a322160bfc17d94678c9a1a7c3e75465892e2092a31c7570eaa41a487d80090249518628993eca8bf19f4a2ec34f0239514ea29867ca8b714f42df8554a8b315142b4540da81a33a2a2bc5ab0b5215142b65455819202e42d585d305ad1a7603b869ca8a70474a28c34f065d513e3b086fea89b14ec2a9544b8542460aa24c5631d6d167639582f68b33167430d8598a88f3f14a22c3f71f754ffe9fe93fea7df05cc04e516d8ac64fba750c0750072022c35b86b30d561b5c35f806b042a048a6b6c15722d9203e4078ea102a63602407c157029e35b224fc835104a18d432987d10f9e1cac3ba880f05e6185c24f54438abe19f2a20c6310d0150fe17e82a121d950f61d08404a67b062499e543b818e008c9e5814aa8730324063837506cd50de3e88cb98e560bc2645cc77191a31c40a88c8a98ef50dc63b8153197150de0ab814f18e9) (ReplayFast.packedGroup 6 0x19c0118017093237ea6f8c2fd0f813796906806a9bbb199ca2b4c6d8cce009419787a7275e12d2402c80507f600fc38282ff03ae032c06480b900ce018c02c80251cee31b46ea819108d23ed477184190baa10e422180dd04a236bc7bb829b0d2a095c16b8f84900b1c146ee80c90172019c4028237046a3e6c9ae8f329bbb0bfc6edc6671bb3032c05c8df09baf096c0464dd58a624fb26e9c5450acd0fee1c6870500ce0bfc7d584a31fbe0fec333875d8eba20d4410c7d70ca51c160eb82ff071a0fd464e8867019602e403280630046005c6ee8e6908da144c298852f1c9a03740c3811d029a06cc37b834b0d5619f48b394091cb90ffe2988ee0871b327417f848707190f6e03181870322328a1c6c41903ae2084223870505fe019402c93ed07b6064424d83ff193e3844642842b086e14c42978e311a8e380433e807b01ae0e34a1f8df3066638821ffc1d710420bfc38293ed07b6126c1de84a30cce374c1ff875d0fae194c4684dd385fe1c1433381d710424fb41ed849b0322111c7068dd3086e019402c8d331a6e10ac6a0807b1925374e1ed86671c1a10ac06b80750936064422385ab0b52158c2b88dd300ca01646498e030472217a6e9c06500b2381c70a8e050fba468c8b343db8832111c0648063190a10dc298852f1a56374c33e818707b638bc6ec43db80c6322406b80391bca01946eb8059002e009411b829507b61a546ed8dd49c1b51546f0d40307170e2c91e4ddb84a636ee2b182069ab701940338e0b052a0a847098e1f1a3f0de4a014d158bc215d2452c5e106aa4ce2410c70505fe075c9f6848700ce3214297867d0a6202e400b8dfb114a4d0469f84b31042514440080870692202a64bc0c70046317e1a5814a914b019c64c80631bbe06440328e0b00b2106421584371c4e34fc03d8443071a37b40338c9901ba018c6ef80651c16032405c8059068e0d2419982d91c3e384c17e926c871b03741c648158e620bda382c2ff03ae019c03184871c36219c6ed43a38746340c1fc8faa87470fdc1f98d00871b03ec1d142ff85fe075c27880cb0172018c02c8025071a22949f6870507ea0fdc40a8c5f1bc239cc7438e97192e037c11b8c852892411c73084691ca200f420c8437030e0f6c6ad4c5f83ae0bfc1c688a527da1c141fa83f7102a317c63e8f9e98bf075c382849b05fe0e3445293ed07ea0fdc40a8d1518be385a68ac49b09e2032c05c8c9708d2347c62f9262902b13c406580b900ca018c7068e6d1eba3da464b849b10291c160eb82ff071a22949f684f1019602e4033806500c61c147b08e0b1cd60fe424a8c971eb620547b2470583ae0bfc1c693ed09e2032c05c806700c6016401287051d1e377c73883f9192e037c11b82951d0a3a4c6429449208e11a472f8e4f085600f40c38e8d00d64cec353470583ae0bfc1c688a527da13c406580b900ce1c1470992651f2e325c24a8f9b102b347c2344705852a0e3411b80df03ae064445293ed09e21c148c182f90ffe2052678c64f214a0bca40ac0671c523f4c64b8cf10a6e19f41bd8815019602e423485d5229533c606480c70d1e0d9a649c0df046e0a5435f90eb0d4e000c03548a5871a019c17f81d700ca018c4528fb71cf23d447c38c7d8936317e11b885e914b019c0eb806500c60fdc73b8f4d27e61ffe24a885e871b019c0318dbb27da324c17f81d709e2032c06480b900ce018c00b8025192e31f467c8d191966111c0c8849b1a2a11a43ff86770baa10e429b8cf110e609441c68c828fff1ffc62f806519ca018c65980671a32016433e8dc7208e198c4528ccb11a20b2c1b582fb217134566928c7d83ae13c464982ff18fa33f468a8c8519a2124c6e38e9499a3019c68e4c7d89e2325c06580c90172019c0318017004a11a463e8cf7195e1254668867d0a6e175421c887319e209441c68c7e98fb02e4065846909e2325c24983f31a3e33d463e8cd18d1e3a5263ec0c9002e009433e85370baa10e44398cf104a231f41c6c38d19a1347e0128c85289210dc14788730cfa198c34788d1114a402464dd31d2249325e33c8d1f0a6d324e17f81d709e2019c0318c93193232546448c9b09360fcc64b8c851c663a56a0d885e9c67032c05c846d1b8f1a3c33e83850a6d333623693af05ad0bfe0eb82ff0cf219ec27880cb019202e42368537070e490a17fc1d700ce018c17f8ccd1b77340c65594651a0933360338063199a3edc73b8ce7892a2092666c06307ee39e4433c49b10490bfe0eb82ff0716500a418cfdf07f23fba409c3f507ee3f9a17fc4f105fe14dc9f642ff8cfa032c06480b9071248a42ea82d883af0bfc9f681d719ce204c41883f507ee219c06480b90046005c4278c850cfa21b4a2e82d8909f032c06480b91f5a490c7be846890630bfc9f681d719ce204c41883f707ea01940318d1f109e3bbc7d68e871eba498c06e81830f8208dc14a918305f250e47e7485783aa1fa2427c2ff27da075c673881307ee20c468f806700ca018c42794471dfa3da474b8f9f01ba060c3e08237052a460c17c94391fad213e17f93ed03ae339c40983f710620194031802510ae39cc7369449046e39844368ea11ab6096c427486d8046005c1a8811c90af0bfc0eb8ce710260fdc68f946100ca009442b8f451dba512406e81831e2e459c35386ad2222)))) (q (q (ReplayFast.packedGroup 6 0x60c1eb849b07b21a5c7a9821984321afa18fc6a70da60bfc1fa83f703ae018c7d68e7501e64fb42988de31dc2126c3e442ff8f6e018c03382ff1cee0efc7db93ed0a56339c7dc42ff877e0bfc0eb80cb0172019c0318027002e1adc35d87b70e0a3e5c7388f9b063e119c1ea852b0ac63e6463d87fe863f019c18f8da501ae01947a1841918c21aa48b3916d1e29318606b806700c639c40328f4300761ad4045808d22da054c63d8f151d6609646308f71219e0ce417e8f8e8e0b1edc35d83bf03ae0bfc18f8c8d01e6037c08880cb018e02e4033806500b21c146e18c911eca3fac14a91050d4e1aa436986b524b63f541bd9227191e3fca648d0a120711c1664686b7019602e4234870522da31ea382c42b0832037c01d806b0d4e1aa436986b522da3f4414a870520a63242382c067011602340a98dd704ae1c1475383391e15324603380591b8236f4647c1912675323606f803b00ce01940318017004a39ac11b806b1d261aa435a831f1aae327420c808d04a6096c6dd8e5e863f032c05c8017063e10dc9a04c6d84b602223dbcdd5077d1c1603380631cbe3cac079925a8d770efc35d81d68d9b0b1c1b946bb8222375424846b78712500a1dfc2ff03ae019c3828ee318da3b6c1df8e0f04fe37821dfc06700c6393c07980651da200ec6c080d7077e1aec35b808904a6322476386cd22cd1aee1df806700c6393c079803b22c90efe0338d8101ae018c72780f300ca3b4401d80c90172203c35d8eeb031e0a8417e925b23061b6c11a873b1d8e0d6c1b482d304a6099c1df8ed48d77032405c806706f20ce476a915f077f01940338ed103aa0a6c06b807500b2009c00b82430e221c5435586990d76459c3db8ec708320efc77b91cf1dd931b617f870500ce01949fd8ed098c3019c14a82a105363e3c19c8f708d2b441414a90c082d702e400b816b0d291c1603380630e0a060c0c081851c823a0419987050306018c03381871d22075c08893ed208a31b4630817d10011c1606580b90e0a11b263fc6d701e61f34109869898f73bec033942d100b08d478a470585fe075c06e803b022202e400b8c7f0dee1aac03588050e0a31ec9a08801019202e40338017004a4bcc16b8203191931ee38286ab0076019c032806318f639ac079916498f71c1408880cb01724414436880108d2032405c806725e610dc16b9264900b075c088880502fa31b4400480585fe075c06e803b0dee1aac37a86b5019602e463d88052332022a646cefb285a459c78a4c89802e47d2402c67b00ce03240328daf1b2244144028da498f7032405c806700ca055c6c89105068e0d2463d4c7f8a260bfc0eb80dd019202e403381b3036e055c1b48705101e31b41a483331b6a0dac63dc2d31b4931b603381d705fe1c140ab8daf18da32146dc83f91b7e376c6e14c6d80c6019c6ab90450cfa37042978ce71b7d1c160a687050172005c04f8437022221b424842ff85fe2092465c1571195234603c81d50d2d232e06c808a9017428464b475d8d9e1b8a382c0b9002e053434ac34901390ff60ab921685ff0bfc66843758c3a122a17fc1d700ce018c65793ed05fe33240798111019602e4234841906ea124421b8c7f071b010406c8d6c86eb019c68184a30cce1d741fe42ff80ce018c657852b0a62346c24a8d1885f7159c0ecc621091d075e06580b908da0dd417f81d700ce076417d838d0a6233221c6c531199e199c1c68e0d19890fee6ec838a871b018c2988ca30936323466786670a5e376433e8c6d10160fec38242fb83b20dd417f8531198d07660ec8375071a0bfc0eb8067030e0bec64a8d031a02111c1cd869511a2232c63d48d18d7a032c05c805900ea036402286c905420a6c2348cff19d610640458151067232ea34ac0671a06018c655849b088e032c064875b07ce15c42b985f71a150bee0ec8375071a0bfc0eb806705f6326471180671a1e232c63f804501b2061c29786950cf9232e405886d8a5e318433e480b90da3a8234ac0cb019202e40338059004a11a420c85d5085a094468b8ced08860a6c34a825705ae33da17dc2ff06ea0e340eb88cb18c2202c0c3806311a232dc64380d905f5318606580b9087211a2468c2ff09663764465c1d705fe0e341ba880b111714bc33e42fb80ea0bfc1ba81d7093612cc22381d909460164630852f0cfa16ec46882fb0ca621ce98e85fc8933018c65b852f0cce1262405c0631016322465b8fdd0cce5142405c80b10e6388c64f48738cf6005c012866704064ebc197480b893619ec6ee867b193e33742b7886d10e6222c0fc88ca900b0e2c9214705869221ca1fdc34b1fba323c12d8c7083b30dd417f80650046005c66f8c9119d214bc33381d909310dd617f806700ca1c141ba8f4d1c163d9433391c90a5e0fec24ccdd90cf90fee03280670cf621b46368ea11c1e202c7828d9104b63d0a1bac3fb007e1c1417f81d700ce20149f685130a6214bc24c818706ea386c33e8fdd01ba005c012814d06a2379410193f686eb14bc0338023002e0dd4716867d023a12cca28437581ba14bc28980c900ce018c6f98ddf0cfa0d241ba92431c2608dc6f2814d1ab50dd61c583751c2637c470f4d5b80ce02e400b809d1a7e018c6ef8d5b01ba03249218e13046e37948c181511c3e0ccc6f64df38cce008c00b94528933) (ReplayFast.packedGroup 6 0xaa41174825805e006c104480b860e08b2402c1db045920062e285528fff181498e86528ffb037c00347cd87360f8a051c0e9014517e622c85f8800f50c400347b783aa4ef237dcfc11f9616bc7bd46978b7a171c2e28c208d2b1a5c9a78ea28be317842ee8c008bdf0d0c133907e8b334e442ff453583a20a8410d449d8c4e0ebc24cc54d00690ff631887cc87f70d9c1a3834287b716049eb43d983c6422a136c56300ae081c2d5826d04e2198433e43bfa85608dc402433388ae135428642ff820a4312169c5ef01a217c210cc5e10d061fd439a8795060218542bb4211855208aa0ebc6fb0dfd05d62e5855282d718cc29d93b10c9d04862e5902480c715cc9ee401780c6005c032812105fe075c0b583f71cda0fd474382d327f639ca0b5c06300ca32cc65383f3195a32dc642821905a631cc65493ed02d632d4249916d194a08cc42f416b80c614ac8228ca322da055c65287b71001005e00b93ec80b3055c63640178242084417f81d7002e0fd402c803b0a4614bc298851300c6032c05c867d10da32147268e891aaa03740c3919907f90166291853100c601640b58181030a061c72183331d0505ae0318e53031a064c71c83331c9501661fa803b0a4614c4031806500b205ac7268e451caa394c10c83fb088e352c723807501ae08dc14a90e282d70fd4291806500c6016406e8175193a0efc7448e691d16355422383fb02d639bc71f8295220a01dc86043bf80c6019402c82190856357c6a68d5d1ab20fec223807b0d2a35420bac0dd0076144c1fe84191939005e291853100c6048410882ff03ae328c65a83db02ea222c00b8535077e31ca00bc44700c602e400b8219268205ac6568419085e32841cd8cb101ea053c261840521b204ea1dfc06302420bfc10885310a4632d41ed84471946075c02080d902ae32dc0318065194e01641fd8ca9052a1b0435a8c6d011232941298c8882eb19ec24c4121824237549f681d7093a1ff417f83f50b32048407982110192019402c85130a5e148c3ff80dd10163d7c0ba83d9077d202e43382fe8fff019402c8ef11d9e3bcc0c8844709360fec6498ed8893b4fb4090821105fe127441a8667104a148c24d8d26893b166409084a305fe075c088806700ca2094a00849b093a123c326861d0c421f3c2cf900f0bb21a022ccc1210422166433385ab079a32722ccd461105a048425182ff00ce01942598825280220d424d849d0b3217643e6d0110d011f260e88e2a8f6f0d447d747058a46494a35dc4d502951ade445846c8d27060c07090ea8a6b01dc03a80790a6a31d419a8c788a6b01dc03d80b9002e05ac9a0842f197914a6121871526890fee064866707f6490a1dfc18301e60efc36b86f7036606dc0ab83692486368a1ecc5130306037406480b9002e08641df86d720d21bdc35681b3036e459c0a68369013a0b6c9008f12877f0f5c92d8dfe82eb060c06e80f3220a08dc14a86a70d561b4c86e87c907ba0f6493f4121904a4fb40eb80f3077e0bfc29a88670d2614a43fe83f507ee019402c83d902423d744278eef24c603740c1869482430bfc1ec83dd27da075c07983bf0a6a219c34985290ffa0fdc064806500b208646429045251e05d46c28ed301ae490c76e9105046e0a5435390dd0d7e048410f41758222202c088817510021a5e0ab814f1ae11a4e17f83f707ea08440eb81111fca324410c8c851b8e1a4a29ad3ed05fe0efc0eb80f3042204442958535192208646428dc7104a126c3494535a7da14ac29a83bf05fe0fd41fb80651eba3f944278c7d24c51a4e17f81d700760fdc06480651ffa3d9c6e68ff7284201d41d091050d4e1a4c8b68f36877f0efca3282fe877f0bfc1df83d910490efe0eb86970ffa332c0328ce504220bfc35b82f905fa34340c1806519ca032c05c8059071e33e414a80e1016a1be423680c9018e144c1df46b78ffa060c0328ce501e6032405c80590f9a1b5435b90e701b203846418cf9043234441cd804911a233bc13482d68d6f01946728295054233e468f8d0c8d2f0bfc06580b908da14ac4338d2287ff18743128320877f06dc1b483668423032c05c846d00c6084465582ff28ca2094682849b0a46341a10cc0cb01724782108c21101ba035c17f83f507ee032c05c846908da086421b83ff1f5908666be85311b6108460eb821905fe0fd406580c9017201941088f4b22ce441478f8f8305ae490c13d93af08d908460eb803b043201ac10882d322da4ffa169cc850196032405c8ccd2485084606580b904223f0410ac42b08d1084617f821903ae01947aa91051f16459c79480631cfa03cc0339447007601ac02c807b08820e8410886d51baa3ba43e6818318fe085487d421180c639f40328f55019202e402c869711a2084c1088f7b21ce099c0c1818f05a63ba41be8fa8863f0e049474219863e086417f83f7019602e403183bf22d639e21dfc2ff07ee032c05c916b05fe4fb429588671f85086635386d30d52075c01d82ff07ee0444032806300b21ff41df8ee51cf23d4464887cd030603cc7df84410742086434b43bf990a4fb435686f903ae018c289852f0a4619f41df8e491cf6061c0d98157029e354c0b58e3a877f075c3fe86a70da60bfc07983bf1dce0f5e0c8849b02490efe0eb80f30d4e1b4c354803b05fe019402c87c90f9a)) (q (ReplayFast.packedGroup 6 0x26fa60ccc1909da28827efc1af272d3f767ee8b2b09da276a7eec4e909d627524eecb2d09da27727edc4771fb3015c029848e9faf429c09b92ac9d2f18b474b4fd386aa40d27e8c5e92736432499c4fcf89fa3e7a7e0c2e50c8e189a6adcd5b04a11a86350864e88df11bc3294fb585ca0d127d7c5bf264e4ea27cfd39b21923dea7ccc5cd0ed93e560fc8aa29f1f07dc9034a3183f207dc5184f7fa0c24ea26adc5491ab53d7e3988f5e9efb170c3e24f7b8bd218e43404f7785be4bfa7b8c2e128cd3da627e8c309ec707d48124f5f8c220bc27acc0d11e8700cc1284dc1835e3702795c13706813c7e072809c9e274edc1784f0b9a7e126c6a24f0584824bda77ec2e525ee0d74323832307b20c6277dc36526213bc627b86809ddf0f74254864d0fae1ea42ba4eed8a7618cc8124e418e56431c72082f29abf14fc2f48d5e9dd715bc2b483d125493b769c182f69db750446f14ed985ca192418e4e5d86a6440a328c1f91cba194276ac1f905c250dc3264ed187b2213a767d2ff0d053b1e0d789489d6b07e4759c2e105e131861a58c609d4f0edc9e2481583f2205433a4ea38ee61eac9cd4ea1868e4baa746c5bf1d193a5e96186749d2b07e46ef4e91868e0b941ae833e9d1f3a3c2e685cb15a13a3e57a85cf18413a362e185c115993a2e0d7910e9d130d548874e87a7060bd26e0c3551b813a160f782f09d0711fc0a484da9d0311342084e7b8c5a4a1273ac2e5260d39cea1b91249ce303441b34e6fa1f21fea736c2e506ca0cf2734c63b2205398629e85bf1cbf41842aa4e5d85c250da72ac3b7021a419c20b4e5388561134244847908ee105a728c4a912f5393e254864c9c9b11342364e4b8c8a167a723c1af1345391633084b49c8736043264e418c2a16e271fc0832016122424583ab1c77046401a4e39a14a194a719c63b09fa440a718d2ed0a3938b622684169c57268c714c4ab12f5389e06783669c47177427e83fc9c4313dc6144e1f879e4a8270bc34d25d5385625192a89c27123c708c0ff0239383e25584a9186922e600b88b8916b005c45a4e0da8ae15ba666c6351999382e2e28cd09c0f17846c84e0582220bca701c83114a9377e17082f4804f009c6ef4dff8d1619f26f9c5bf250536fe6df8b4c9bcb1e8c3dc4de38c7a0d543414ddf8196105a6eec3b9082d31b61ee84f71fe9182e63686090c1616e49dc84cc98db1f84959877d18d9376e6d88d4b9a961fd26ecc31b1baf0674082814a9ba70d545844dcd81da11b26e1d4370ca5370639693809b7f1eb45a24dbd8b4215146d24dbb8b42374a6dcd0c71b6b1eec2fe4cc78cce331a6c8c4fd1b2136c631c94149b5f14f44184da58c8a16526d1c5e117b536461ee8ff49b0b423c17b4d818b3a1f426b8d00f18fd35b600f82088fdf1fbc3264d5f87ba15d26aec5dd07f9356e0ee856c9ab341b42cf4d578bba42e2196c32d0ca1355688c8b3a9aa716dc2ee87ab0fee1a0a6a8c3d11a9b08042b64d4b8e42449268fd08f05e5346e2f093389a3307bc17b4d178eda4b0268ac05d21d934465158a29142a13dc2f083fc910b005c4424d0f8c6244ba686c5b70b7a4a4267fc2a705b533be94385b699d318ac6744ced835e057a674c5bf19d133ae30b82f299d314f49594ce78b8a316a668d12d0ca533362539284999317142de8b50997b036490a4cbb830e44f202cc0e100b132de31c8d14996b01d49e74cb38b8a4e92658c0dd036520f60c892729063171441e40438086375a409c81310611eb62ee87ac995f06349e44cad8b7a4bf2651c0ef265932861559336993f01049384c9d88e64af264cc4e32545325e2e3928a991f0a7412147e388821f8a3efc29f0fbd1f7603087dc991b18a4809480b83ca202a199c1a106651aee0d086ba919701044654c898b7e4c92642c10527c5320e2de939a98ff0d5484e4c7d834e43d263dc0e92681214e07491ec89a70684269484980ea01e4425883b10a6212263cc413082211dc63ac3ab091d31ce2b9800698db184c26644dd828a1372630c14509b618941a148d188be0acc06948958222123a428c8510845224e03d88cf200a2382428c5bb10a24a2c3b7862d0b761dca447c2bb072922260fc8262910f21e42e988f09103044417b486b83b608a2428c62d0b7601ec03c88510ba2230494885b690cf4074130485190a218b42dd88f12522217603d80790b6d214e94481f925261ed2428c5bb10a621442ea88c1251214f43d78787107a2172429c5bb00f201d40fc82630e3e18b433a48518b7621e4944853d0f5e1e1c41e8850909f0b9418c483d83ee1552211c84f10a6108c44385bb00f601d42e985d51126225444483c3259a4a22211c887109e16ec03d807510ce22242118883058e21ac2e98893112a0f0c9684423909e0aec433888909da20f4468888f22360d4c272888d0846225c7ca84f12535108e433888909da20f4468888f109e0aec88d83530cee19ec0df839709ca223423b85bb00f601d42598323091214dc44083bd09e2108c84e900f0ed5219e433884e9803122430e866c91a316ec27488890ba2224c44a9289218e1eec436c5dd0bf9219e2ea885390d60b14429485f8c761a02427c8950bba213c43585bb00f601d403c82610e2e1e8c2db484f8b76174c44988952512431c3dd85fe906b07d42e692ee905b) (q (ReplayFast.packedGroup 6 0xb6471f848f1c8236b4251811104b2390a709c62d0d961dcc847871d05ea098c042937299d73acc5c649f783e63aca475c6371cf520563b6874106e5147e2e48afa891b0cfc19e813f02824722213c03505d61272210c48d253611dc26d81370c5a100447584272542269c40a83bd13ee175c6758e130f8a1dc4210851f1849384e3f88a0c93ef0ef4950843113ee13ac709851f9d42147a709d2a115f6316c0fc906293ef27445158a2728661e6c3dd90091d4227da40ac48d08ee123c08889a7084e4a8447584db026e384c40a851f1dfa24f4275862d0d96423c4d68e9512bd205627592a10c5a2bec40a8c5a9da34bdc1ae8ed09c27123494d890e884f109c636c3cd08c9109e246929b08ee136c4758427026e18b4200848918da33ac6c887c50dde1dc43c98e1313123fbc49e4e1399d6128c28e84f7142931b62e8848d08ee4a6c26d88eb084e384c2e48afb1b762b0c1698af908aa2b742f08c6c9c2711dc244912d0946123c08881370c5a1b2c3e287950dde1e4c70981630a3a13dc56e8477091e044431686cb211e4b2412d82f69c2717442478a2b1c2636ec50093bb1452285429c83dd196d44b62e8867309d628ac6dd8a29142a3cd631c85e11a2313dc8434427826e11dc316840115de316421385d1079a2ff47098dbb1fb631541698455186a17841ee8f35144707cc54048eb891a4a6c23b88eb245234441de92a1144613ac316921519a1288e4e88a2714462802688d2a1091e122468884a30222192c89650ad83f23fc6318925a91d7123494d847709b604dc741862d080223ac2138d911fe20ef46758cd10fe212ac5f24ff1891a4a6c741847709b604dc4758d91080218b421383a519d713ac2748a0c884f364421348eb810610344758ceb0ce617243188ac3215a13dc56e4ceb88ee0f3424484a3091e04446758d1189d60e92675c3cd0ba2192c688854524c523ae23b83cd0912128c24781110ba223ac57785c90c6233ac01a93bb0a8a31543278fe38bc221ca675c3cd0ba21524931448da072123467589a71fc612244cf84a3254213d431684e321c93f8e9508401133e11c431684e3252533ae67583cd07561052675cceb1c0f11342094d918b8e17245684ceb9b223f8c2e8862d19d6313c5738dbb0b9231343f086390bc2403c8c9868099d73f8c2e8907b24fe123c0888e070b9233aa703cafb1b760b4c57c8ac31c0e2b72675c62d0fc21df4365908f080233ac9ce4fe38ba241ec2718fe3189e4f2c6dd8c4d05a617849518dbb189a18842b38c2d0cc23fc45fc4d918c5a10046218aef18b217246c88c1d09ca30d423987c509fa480a6c8c5d11b763154621907b05a617846c852a389124a0c938c6610acd36466dd8c55186a36445fe524789562ffa511c4ab1446194a246c48d24e2491a950c5c90b8a2bd2949c7c50f0a4e72923d2a1077a491c27192152525491e573924718914a86316927f091e122408884a32542138c68f8e0b0b922bd2950cae7189207e465952938c5a382c57a8c390b924a4631a8e7aa5172f345738c49171a4a26163920783f2481a941c3b91c5949fe23c8e2ca4e312349388415242e0edc1dc83ab24e7123c24481110946498c2dd8d1ea4c7498c2b652718ba20f342268417076e0ee424784890ada0444251926383de489a246c48d2451496e89290250fa2185465c522995de31440fc85c91966044492383bd2451491e0fc85c9265250cc3089426a45312442518c351b8618d430a9024891b2bbc2e48c430c5a48a49238413082a30740688033076e0eac27282510d964bdc8478b9505c218dc17992850222128c24652478ba2113420b8033003e0ee4101912aa47b013404e4e7385c2174489581ef1ce548a657785c9188648a420a8c1d076e0eac27283a4a4532bbc5ea82c70b92394c25187fea44f3604329521789d2138c60a4fe389d6138c50e4ceda23230b2511d4350fa1147e275862d0f8a1bbc4b78ced1fc613ac31681af0a3e13dc4ca4427983a288c2138aee99db13ac6765215894e12ac5f7520d944e17344e8512d944e27448968a2aa14b07e48524e2189ea38828fac4e909c630428f6c1f903ee28ea8f0c4f71f3d307e8f084e509c6307a8f0cc4509d2305a1c9c32b0725473e5c78355179d47261ec93b4a33310cc24851838c9215343134c539896138c629516d83f207dc521516589fa13d461b4a25a2ca31142738a24a2cb138c2758a1ea2bf2cac2728b3ea2970f6419e50ed8c421874876513d86860cfc1588250a2772d042718b4693b744ec4ed84e7167d44ee27184eb13b1347e3148d1ea26f2e442718b88a25b18c40fc8e429763446c5d884e5178d446e27184e9175d44160fc8a38a1f3185c44a50f589c626f24f9c9f109c627ca720c6730912123c25181110c9a39043e850ed844e167a86cc64d091e1f440889404a19f04dc862c35306810e9631486cb211e122424784a302220e9473d442789da109a852c6cb112b423c3c382f5112a155a845c47709124284830c3ab202701541ea4d1f9cf61b2c3088d1ea02344dc0464ff783e629f276ecedd19113fd60fa8a4c939f16fc2e189ce884f1f1404386ef0ee2109a7f7c087084f109c0b18895877a22527f6c2e506c60cf27f1c4a31fc53f9e9cd8c569fcb03843e44c19983213a42758a089fc704448504fe189da) (ReplayFast.packedGroup 6 0x38ee09b833e96d30b8431b8b68897b12f44cc4dd18c3a12043344bb1a8221a0a511c35d05ca4ed23fdc6210a92151c71d848e897b12f41e68a23171616f4316834b0bba3a142ee83cd09ca307c5658c070ff613f431d8bb10d023bf43f98dd10e560b845328c1b83e60bc23fdcc0709fa1fea25eca231716009c25e85bd0c5a0d2c2ee8c1b1d0b1dcc3f087ab201e1df47428c0710bf13f442f4e858bba100c8138dad0b6609041a98613068204dc80b4c1b8bba18b42728c1f180e13f431d84730d021fcc3fa872b0ff62ec477e8b7305c21e7429c853f18361684742856a8ff7301c31d86810ff61d1c56582c706da504c1a9920316e512f631685d1087a03a46ad84210b7a177425e8169218a3f3c31d8c36897b12f49b44d5b88a611b225fc07d1d224bdc0b48d5b091e093c80544bd897e3fec25e8eba897f12ec25f8ebea18b1244247866125c93f9e20184e51a1a1dcc3f082410f56403c7f3833c9fdf11c42444fd18bba1f443e790c7201e16dc25d94409eb318c432787d71d2b1a8c4364c5589fa51025ead31f2249288e013862d15de310c2e48e9518b231541e68c1d09ca1dcc33a86a30e6240245ea8efd172a0b8451182f098ab2bbc2e4862d069630d427e863b08e63d645ea8efd0d1a2e5421082e1183a13943f091032052403c3be83530a7236c434084c918aa176409b85a10c8a165c1ec83409eb330d431d84fd15de17241a58f59183a13943f0900f18fe440c16c8b949eb30b1c2e485d1087a36ec0428c550bc218043dd87b90e32403c1308d1b1bc609041a992f517293a5657785c90c5a3a541e68f589d2b2bbc2e48fd10c5a3a547ac4fd18c9618b434884211eb330742728d169a33044468c4e958c62174421e864f0fae1a8c71f8c550a8a44ac7398b9522a24bda71fc5e10bf934461138bd38b36165c22e906c804f0d2c041802708ae0ccc28684c7819a069c84844218ba24f2a16cc3532405009e2108401253641ec263802705b2133420984591b7a1eb456a8ae50b7a478216cc027098e4a6c21082d915d22e2e2ee85bd099f21cc89242d988021eb2013c4c7253641ec1a584210c5a10042e182d9004e133420984591b7a0ff426784e90ee61f843d5900f27362e2c61585dd0c7a3bc2267cc0523c2304a266c34b0ba20f34941867d0ace198472943fd89c61332013c421098e0b6494d85c3069618b420080270ee619d43d586a30e6213342ee8d0d07fa16cc20a8615076e0eac247811105ea09542ff44cd8fc21df43b987ab09ea32649ce81370c26183c2dc910304824312013c02709d2138c1fe8415183e2dc4019801f076e0eac31882e11c7e123c251811127090ff62ee83fd0c7a3fbc6888c2e87fb2e3c5bd84f7094e0ff216cc5c3253618b42008f5905b2480c1a9836322ee13343b987e10f563a52266c4e320f636f42e184011fa230ac5e584f70bba0b1c16a8fa085b33d6417285c3069618b420086910cfa1744209841501a200cc1db83b904a239d4313833d0c5e0d4c16c8fd1220613d48d244c7a5360d2c210840117a63d642668a9f15c2133c56b847309fa32b426344cf95c2139456585d11fde4bac57844cda53610845e98f590b86133c2664e4189fa1a0263ac6370c9d133631687e10efa403c33a87310ee61eac1a58401099a0b847208c74a20f38142474e4185c217441e692831d0a15b2266c4cd170d133e210929b17a60d2c26792eb0ba2381a6e8cb8709ca2dca5b4c1ef220d133e26781f3253629d426784212536177420084e516d2104c20a8c1f180e02fc22c801f076e0eac31884fd0142390412c8dd09973417410144cfa5362664210929b17a617747ac834b010610042728cb906a62da42098c0701a211cc27e9091195a04dc2674b6988424a6c5e985dd0b863d645b4863d250639cc7e7d165210d2da65cb8b7d0c6213f4a2087f50e422da43264cb99f9e0b8431e868319721fca7e7cb9716d242e27acd2f71f9e104c7ac84149fdf4a0c7394fcf879a174497b8d5b186702f48ad4bd3a5360d2c316840117a62b8455785bd1f9e105456583b7077213943b987e118661eac807877d1f8244b27e7c5bd0ba20f3433e86911b762b5c7e78aec97a74a6c1a5862d0802170c5e987730fc21eac807877d1fde2f1c266c5dd0b6e36b42d9824106a6184c1a0813709993fbe200862d0b862f4c3b987ab25361f843be900f069630cc7f7912d8b6e36b41208353232530ce31686750e621a44619867d05c2174463ac2f3082a04441db8c749fdf10049018fe786a636b2619c62d0ee61eac20086910cfa174420a83b707560e947f38e75172d2f4e2e1929b0696100416c8bd3058e30cc7f7835522593fbe7f7836c98670b1c94d907b1866480e32382e5091b0d2c2464c3388020d4c1b1836d22ee1d0439f8dbd218e403c6418c332393177431d86829f3f0d2c38d874306da0dcc1a981a9067a05f4120808504c12f4e5e38bb1177a17441e684fd1b763e7c5e95193868204dc1aa8b87193a2df2896cb8709ca2dcc2e883cd1b762df47e78b92a0c717441e68dba9b0b361438d4fef8e821cfc8638e95a01e36b62ee85b30c1a1a0a1b8c2c706961c6c3a1900304ca0904042833d02fa0d4c0d4837085b3009c20086910cfa174460f8413082a2ec431880d1017e1164019801f076e0eac2ee82c70142))))) (q (q (q (ReplayFast.packedGroup 6 0x18ac2668d550bba400279bc0272876009ca1f850706960cfc1a992c1227a00cc241862b0c3a121479b8fff02220d0c1208f67275a19dc71680851b0a51443f9876d09c624d27b3c34b067e0d4c1a18241287e4b8c0cc8179010a3d9a7ffc2d3012233242668d550bba3ffa79bd2c102220d2c19f8353227a0d0c0f583d9048200cc017907f287e141c5e98d231e6e02fc06792e3025e072c18e81790cc6021433e85bb1ecf361446f85dd1ece3e7246fc8df15cd3e7629e85b49ecf1ebc3d5908f0fee4c241794f37a2ea3562691c2d5012213346918f9d1e6e3d9c11a8a45058e28b2a04c62d220618448494e698a7a5122583ce6928112a4658a8a91160e1334a29c2c7282535565a18d5509c61a92a28d1191a362b6a6c2c1f91b0a098aa24c5dd0b69511e0fb9430a68f4d1c89e543f88ee1fee0a2834b254e137c26387faa54316f4950543b8b7e4a82a1cc40d2349219e1638866a86f07d448a54359c3e0f1c8d254319d664e0e9c1937699d707e480487bb0f361cac9bb8ceaa85b0b84a15c1f92843509c9bb51a1a3421812a0fc2c7283b4024a0dd3ff06d94d9e3b9853d26cd19066248ae70ab21e1c1b845778a7e19042ed82170aed505622b8508a8132efc9918ad8a80b2b4475a8b769d1f05149264e8d9d1a3a3aa01c77d0f3150061da83f0a5a318d496853ff8d461d123ffc2c90ffd2a9e1648aa6a7f70b1c1628a54a7db17fc3dd93ed0f714fde16285fea7e70b143ff53ef8bba2f52866d0cd0ea54fb6863900f03bd4d7e163935ea7c71df426453dd859228e29e7c5dd1bc54f261ec93c586120cf29dec7fb09bd4b8e1a192e3067d4eee31c8beca7730b1c2ff53b78ef61ee252bca57155e0b2451d4a57858e0b1452b53018f761ee4863900f0d021a1c3069300a76b1eec3dc90c7201e16dc97f8daca763177431e8680a74b18f49cec5dd23131db48c4538586ce42429b9c45708214dbe71f931d21514d7675981f314f54d3e15b82288e23074c34c871104854d1631884f5097d4c162a29304a68319d439882f10c224a12990d3210c9d477e8ef82f0a673174400f809707a238b299bc2c504bd086631e8218a64f1774646532585c218dc18053098c221a0a97ec2c306d94ab618492ac898f030426352f5816e031423652d18a7e176c7774819802e2062010c07f00424a0a956c06507b24a968d2833ca52700940f6824f01a5457e03f80c101860d9c94150c580fe00ac89e402798da009a795c119091d36fe29f85db0b69009e1a58f2b004d1fee22b850e812325042528944804f009c0488464899b13dc27a8b348123174421084cd218a10f408d92a501221224236866101961fec2b34027804e4ab475f8dbf259a4a4c314915f19a14b364a492c3894e2512960c34b01ca0cfc95ec19902ed36fe5ab8b451666100c6df5293a5264ace3148cd0a55b4a8c95292a9896a1222952c5d1069618843128479225641fc0b48e2ca54712d4248529389d2138c5945283867e0d0404091a4a4ff01fc04083408957129c2558974a4e702dc06081cb26dd49c61a591a5006a498e0a0913ca3f325e4254898ea3c32ba48a38ade9f3f0b1c7cf51a585d60bb401a51938a9207b28bbc4e90a39456e164892a8ff717442a387fb00fa38b2849c62d212503960bb817b01ca072a896c2c715d138b6716843ca20f10f4880c0e908d942fe163836ca12f0a9c12850778c6a18dc5be5027a2960c8279ac7e10efa405a013c34b004e3cae23b93712536051426f8457098e143a77fc4e921c93aee1d584109b2342541794c4d8c624e12013c507004d0ff620183fc918b100c3d6402798da009a43dc4f70a3f18ec25fc5dd0d0112f63e284f7094a41da1d2c5dd2881077e29f85e926024ce2013c4bd004e0e9425f851503be16f42e48ae683bf16ec1a5867d218a046c43d867309ea4fb43fd85670ada1984101848905d6077c0ee8471026e05a419e84c9087a0d4c3c28d910ff217042e19119158d14562de851e897f3aec1d284bd0c5a12fc28a85dd118a13dc31d86810fe61fdc3b686a30c0213a456482c514c5231631685150bba301456a84e90ee61a8c30082c514dd145662792170fc21f14616900f0f2613dc6d8851d189a128c2d086451b7619dc33444bf804e0d2c2e88421087a01f404b8f2b0bba145425f93ed1e6912fe34888e5097e2e3c31e90868a2b18b42e88f2b0bba13dc9b480270ba210f40488d5b012e01f421085150a2e30bc86288c5217e1fec9388efe9e6b1fec862912b02d247e2795cc4f1b7630b479a8c4c9d77237c25e4e738c1e0d4c2da901504823caa72ec5a10cdd237e271862d0fc21df427a86750e623aec80a81370f8a1e4c1a590970a3a06a425181770912044431282f3067e184472e43a5897a009c1a5864b074a16ec33e86911ce6237c75fc5bd1b21237e2dd843d0b7a237a739c6731d7d0e9625e8e73074a18c4316899f0bba3f3ca2087f30fea1db439084e90c9a129c6024fcf89ee26321d2c4f509c618b41a586750fc24404398877d06a6138c1d28ebb0c4a38ec80a4e73804e12f432585d1084210f43488fcf1eb2237e04b807d0ba2237c25f87fb1ce62e327fdc5e1210d3f3e2718ebf869613d4318864f0fa21f3c395877f201e1a141a98ebb202a04dc19f86250c4649ca75dc4710c2e441a742c4f71775) (ReplayFast.packedGroup 6 0x2a3a277c2d910be3bf429e84ef16fa2cdc17081f905e21cbc3cf883114e113be16c943f10be3bf420c85bf074e18ec27e8e8505b250fc42f8efd08320e9c7fa878e874f14f42df862b029a2cfc5708c27170e07e431d82e10bba2a442778e730eca1ebc3fa85b327620bc427f8729080a0e9c34f4a918c5639cc36548c595ae231454f478f8b7e2cdc548878e96b718ec23984fd22421a12557c1df1881217e16c943f0a7a217c901835316b62abc6048d911e262b5c31d84fd0d0a1fcc3cd883114753c4e0fc85bf058e177470186870d0612ec3088f131b5936465478d91058e50425dec34b005e498a557c5bf155e2f1c5de8b1303f218ec3c7c4fd0f1d2d6e2df862b16b630247198ad70b7e18ac9914d91a3922cda604cae11b220b1c2ee8e0296b72f1c7198bbc90bf14f43158b5b10be2a3c5708ad7153e17742398de318121fd242fc2c71f4217747018de310be2df2701c5bf1c053e8659f8b871b0a481a5adcbc7177a2c4c5ad88c58c7611cc27e88c49b2347246134d8586aa2e1a5ecc4fd1b092dde60783c317e529be04b817c897f020c8bc42d9804e12fc4d6802705b23bf425f943f12961a347d08a6f09c6266a537c62d1b2238849ce44bf85b22f64a1f8b7709c6267c16c8bd9287e2ddc2718efd0a7a12fc56a8b7b03f20b84178872f0f3e20c453744bf89ee18ec5bb84e30ce63bf425f8a9d1d0b07e43c744bf96ee138c7d384f70a7a2ddc27186731ce61fd425f4e7385c218ac6048bbf88e222525bbc62b1dfa1a3494785bb0d96423c5df8e8516ee2b7475a8b8296ef18ac3f0877d0eda1fcc1a59147200a2ddc09b84c5048218546aa893c977f1a3494785bb06962efc315868d251e16ec365908f1dfa39cc56a8eb516f539ce315868d251e16ec3b687f31ce53e9e0fb91049f4316ec9e54e85971a3ad45734e7389ee12fa604c2e10c861e725ecc2d9004e50fc266868d251e16ec5ec84e3168612fc2ee908497b33bf4548862b25421db43f98681176717744a748c585c24d5c9d8478f8bba1a0428fd0ff26ed12fe9d88fce87fb4bec2da42d9a87e009c25f82d923ea3a3428f878f1c422ecc1fe862d118a2d421fec34b0eda0ff43f98c3918fe44dc88c4bb39d1a3024596863b0c5a440c1a9835524062dd23c7cc291c4218ec5a0862d22060d4c1aa92031711147e5ec8bb3118a2f22262c4e30fc21df43b687f30c7644648a384c506a604dc16f833e85b3009c25f8e8d287e147c16c878e9c2713d4271833d06860d4c09b91030c1f183c80a42d989c618ac1a584f505b22efc56e863b22060d4c1aa8fa685b313d4271862b06960b1c5df876d0fc21fcc3be8c7f05b2253c0fc9021048226545bbd147219e446216ccc0b16ee0b6488c478f804e50fc25f851f1d1a1e3c2749217180a2b242ee863b09ee0b1c7ff478f8c561e3c6918ad51f422b9a3c7c62b0eda1fcc9af85dd168630b40fc84f71d2e3f3a28fce8d0696446c3158e850a3e18ac5df8bc30eda1e3c28e84a5175112fe01392a1097d2efe271862b0eda1f843f9877d0f4613d429e85dd0d0e39cc34047f9859217fa32bc76d0c031d0436644bf897e009ca1f8657026e38845df86010ff2400456c47f98c02138c0138e210ff230e459c85dd0c5a384c3b692030fe642423fcc4e30c76451c3c287f90f8a1a0431685dd16a118060138e2106962b8c6248b41058e177470982e5260218025dfcb150c5a2efa89bc35324062e6284ac3bd0aad3f3e7e78c2d16f61774901909186a61a1a7e7c63b22321a041a985dd24062e3228fc6a51f9d12fe32b8137287e12fc28f8d23126a24cc800c63b228e1e143fc8c7f22321a041a985dd1f4f480c551451f9a462aac7d38aac897f18ac32b8137287e12fc28f84e3131a3d9c16384e30c76267c2ee8fff8d02380e3df87f68a3f1f843be876d0fe63d9c63f851f228e405430791030d020d4c2ee92031705147e3b687f3131a147c4cf44bf9d0a12fc2718bcd1f9e14f43f9879b1c062c4225fce850c561db43f087f30efa3f3c7d390151786183c25f4fcf9776147c5e64fa78c76451c3c287f90d0217744b74fa18bba18ec8c44e138c5a38846c8939d28a644da6c8c63b0c7a2dfa5dfce2117b22efc5e4863b0bba138c8c44d5583f2384a691c4f5238533ae63f8b07a12a3aca548c63b0c7a2c0246fc1f923bd195e01392a1004e237ca1f865705ca0d2c9398d551521237e013943b069649cc6aa8d23287e195c172834b24e6237c08882df004e2c1c84984e319d624d2583ce85160e17746c886869ecf13d47e74b07960e4a2a742c4f51d09348e1a592731a4635561a98c332121348ea1f86570c563554172834b24e6348c79bc0bb019e11b26c2c5dd058e3e82691c4cd0a0e4e1469183251f4d348e15c832526b1237e1a5817711be0392583c4e32125237e06681992121195e01392a10cae0d2c19f8353287e009c46f86471521237e32b92c102220d2ca1f8507004e4d1c24188de95232a44316899b1c42138c58348df867e0d4c1a183d920fe348c710940909c62f24a0f8ae28caf009ca1d834b067e44f41a181eb1e6e3f04971819902f2195c21b84888caf0d2c19f913d068607ac79b8fc125c606640bc8085268e1914960811106a60904a1f85070cb6195c33e843b1ece3614a2887f3218e39a446f4f6785a6)) (q (ReplayFast.packedGroup 6 0x388432684730fa21f3c3bf90c70f8e403c80285b10b5a0ff22abc433287e009c2ab84e3099230a42538e211ab91e3e59c8b7e8d132b8c2e18b8911d62d022abc4c90866009c1a5943f0aae170c56c8ae31a4618c42538f708aaf50fc26486290866009c3b687f30aae4d146144643878e436230bc1110915155e3148ccc89ff02140be44c9804e10cc16c8af716a618b42e184c90c4a0b945cd87fb1896314c27a93a4899310cc16c802715ee2d4c31685c3069650fc6258c5309ea128461d44c5a86a123a219c2d9098a0b7c172843309922d2c62c8aef172a07e417887310fb631d2264c433098a0b7c31284c90946122c2448111077a13fc30b893689ff10cc4a444c98aae13fc29e8433098a0b9431584c90c862a7c5708b7308e62b5a321c5bf03f21a222abc4ff08661e3a27fc2d9086613145a686250b7e2bc41728b970c7a132427f443385b2155c2199215136910ce2ab84c505ca190c44a84331596138c5bdcb8d0ca22b9a565c4c50aae190c44a82e505be009c950862b0cea1cc417881f9200110ce16f86250696051495384df08ae10cc0888c4c912b190c2ab84c50c4a0b646188afb0992313c2718d548c87155c31582d916ae2a4c2e684c91e262d0a30bc1f91d0e32222abc6170b7e131417282df0c4a1fec44a85570c8640547d0464395aa129c76a45578a7a16fc32184e31cc2155c56584a716f5225626286250ff6133430b92c31ab9190e31590a48c2f0b6449f82d90c56131416f853d0c4a1fec4a885bf05da0bac0fc88950d9607e42df84e3183e23a44728e1f006a0f1c247811127060bd2264cc51098910ce247817b086631e2262c617098a2f5c321853d098a1324a1f80272542185c5de8c3725ee3a4412083d9027e288c317864918ae2b5c5708aed09fa17a4603868098af009c26492a10c86185c2628c3725ee0f645de8e91027e288c30e824103f214f42ee85b50c261eba61bc53d20ee46dc51d81f920ee4caa27fc1f9188a14f417084ff177e355425c93b08c87185c26282d915e207e4a1f8c45186e11cc62b8b970c8613fa62bc4c505b21324a1f8c450c2e2bc40fc802725422ef497b8e9107b204fc51191650c92315c97790ff1ef513fe29e862b09fd132630b84c509922f5e16c8c59004e48a22a5c4e51e6913262648617098a16fc29e8631236e28ec26486310c2e07e42df932a8933152c24c44c9898a0b64a1f8c4515e22f5c61b91650c76132228fc5bf0a3d13262ee82c71c061a02250c4730f8a38cc3c283531c76132208fc775201e11cc27e84a10d0a047ca114fd7828a0cfa7bec4fd1fad39ce1de8fee8c2f39cc96686169ce713145a58617098a1e3e5478b370c6a1e3a5e8c3c7091d185e26282d9169913161a584c51ce6138c7be8bd1094e3ffc27a8add0c6218ac2e68616a043352c1d25015894e24ca30bc1f922061b2c3e28353211e1e1419f82f1026e185c2644fff898a2f442538f7d1ce6138c49985bf094618ac0fc86cb211e1e1c17b8c8902223a127b8c4731ffd2f467b88f7d1ce613140138bd0a00323ac5514bd189c62f4456e92a125212f4631585cd17a13ffe3268fd78fa21f3c3bf900f1fae13227fac48b02ca4d1a7e7c241218e3e727d0c4f51ab93d8e29e85bf1ec53df626292c31ce613143158f711526173478947ef8c621fba7b8ce73098a16fc3158f1389c63342410c8210aa93b6e59493a716393b563188ed50c623b6a76acae71daa2e3276dc53d236e2b2c51c4e73898a39cc318943f1e262b9c2df853d1db53c4e73981f90b9a3fc42624edba36e28e2739d43f128d3856983918324e1155e0fc85cd0c5613fc23881f90c6e0b84178872f0e621e7c3ed85571c2a1932709c48f077a509c6444d558c5607e436586138f0e423c17b82f10222185484a848e898b39cc27184b705b230c4315834b098a1b2c3f0877d09ea384c1208d55026e478480a81f908e2184c87c4d558c561db43f9834b067e0d4c719868515be18446aa4e85877a1242262c4e3186218ac5ab8a95167a14f47be8785098a40125dfc62b0fe61fd45df87c69ce70b64a1f89a09cc318d431b8b7a9c170ef43c3855696b704bc5e28b5b06a6409a6c8c05723e51e76170863d0f39314631287fa986317342df8afa981317749d88c07a19216d259cc8eb16712f460fc934096fb1d2435948218f3e20825bbc5cd0c561db43f08e610f761e8c2ff88c584aa3e72344c6890ca514a614985288f1f16fc3c788c496e718dc7b84acb83f22312548ca87162e2c3c522863503ea2312538c62b1c1523163268689a0464dda1d3d40319110b661d382d9004e1a245a3943f187e3bf45c882e115d6314461886430bba13f434087f30e56306c53e468985b2009c1d38bd1287e30fc46286891721269e9c387b88d130e9c16c802718a2177457582c71862480c27e863b06a6504434448c5874e0b640138bd115d60b1c628885f86aa177476d43a785b20e9c4d3478b816a1e2c280478f83f23fd23b2c2e52296213a277c5bf059216649bb43a7a87e14f42df862b05b2217c77e83a709de1d9456b8b7d166e301c0fc863d05c213943658bbf20511d9629e862b0c7611cc27e902d16562b2c5b981f909ff0b848f844ef967e2b845c381f905c20bc4397879f16ee32221d3d43f10be3bf429e862b05b210641d384ef118a) (q (ReplayFast.packedGroup 6 0xd2c4b88895127d152e33b87fb16f514b6013834b028a4a6c19f913d068642342638503004a4c42282cb451fce2cca260c34b0372059497143378696028495081eb0982175c33e83bb0c5614b431282df0a0a122c244833702220ef456b8edd21261394475452d804e0d2c05092a103d613042eb867d077618ac56f833715ae314429683291e4a41fc09f854b0a22034422f8457251a301a2a5cfc30a9612440be80e92691152e792811102360bdc1058731006619d420a84bb1f7d14b61a581b90a5a0ca49718fc3026e059424584710a9613f460644c1804e22bc56f84c1098e1fea260c3bb004e22bc56f88d9064e155c29e862b0696394c23088f511be4b647e18fbf09821e748368aef88f20f1c244479d9cf23f0c7df8fb70976126c365879d1709237e1a5834302f2090404288df127d2b7e1a581452536131c9714557915e155c1dd48af869618942448e1f078e22e48af91a48aaf0d2c01381b925c6051446c89970a3e24fa0f5c0a1004e1a2c0f5861f05ca4c620f5c027069637fc2eb868b014222bc102920306ca0d8c2ab8adf004e0d2c6ff85d724060d8c1b285570d16191c3368309037a07ac288845f1fea1a2c31093ad215e392a0f5c02706962dec23081ea95bf1fec29b4acb910a0b62457c0270d160d2c6ff80a10bae2bc45bd8145027e1fea292c9a109ca262a1d3c3a7202d0cde59e8b4509fa2cf45a291b116650bae94d92e109bd0286013834b01420bac19b85d70cfa1494299817d115e0b94246833d0c3a2f5c24748af804e0d2c0be8085253612cc61883bb12a22b5c49f81f9115e189416f8e12915f0cf412088de866f0bac01384b3066e22e426243378696009c05084b3177a0cfc19e813f07b204bc457802709660cdc1dd4097812e44240be43bb973a2f741aa8c36866f009c259834b01420cfc0a283bb15ae0cf412082eb186214f419b817d010a237c56f8aa509fa302246fc8df05c2147c5c243378696028460f833e85d7009c2598c310696044419b82df05ca26d429e82eb0bae19f428283bb21262b5c2728aef15a50eee58c8a95167a2c2c5658b4485d7009c259811b066e0bac105834b05ca0ca44da853d05be04440508c3107760514472867d0a4610b44a8909315ae24fc0fc8f2709763c8a1ddc027096622e408d82eb0c46187c16f811106960d0462b824101020f6412880cd01a20acc153851117b216ac17985970e5e0fbc3d583bb10fb10042dc43378222028401384b3186218ac1a5833f028a0cdc62684a0866f0d2c01384b301420cfc0a2887d023204fc097833d07b20594862811b08c6118416c918f049e082c19b88af865e0c5a19bc34b067a0f6419f814518620ca44da8b9722da23d2050c02709660d2c457862505ca0cdc45c8c5b0142131461d817a814322bc1728c5b066e009c1a5811b18b2175c050867d0a6605e262dc0bd01760d9a62cc8af004e0d2c19b8c5902f22b662978ad897b32c6454a8b3d17b22d1262cc1b92211315e31293712872137a457c0270a5e22ba250cc4f187a12846124c4d91ea31446264c538696431470a4c518c5623ac0fc8adf09422ba2626d38305ed30ee9a4848e91eb2c6454a8895168923962418487273d22be1a590c5004e12cc33e85d718760d941b1855705b221f661888e511ea22bc44a887c9877009c1a5867d0bae0d4c259832915e204fc19c8367057230dc259842d0df530de57d8b57173a4a245ee4af1804e0d2c97181b915e11bee2d586fa983f04fc8844c0786523f1c7df8f790b5e26d25bdcb7b02ca14da1ddc6230c4a046c24383bb23492f5e028934907aa02f47a148eb91d62b4a5cdc53d0b651316312834b26fe13125cbccd51cb63c0c7888f1d1be23b1208fcc0d0c76047a5adcbb9179e13945ad4b7f979e0dc45744b7b886a1242447c5bf1aae2bdc1a9888e96f32c5c55a865116bd2dde282867c96a713949424b5196f62d0a5a5cdc30c2a208259cc5dd2172194c1a987d11f9e0cf257bc5dd263e194a578cad902f12bbe5bc84b917711416013868f05ca18941a58145254e137c28285030a5a020c2088179270a007c05e80a095b310e433e4ad7979e2ba45c791cf25112b2e27e9452953f2f345c68355251523ae0fa8a6c918b1e6c6da46198c7a0d5446244b983f218ac31e8e971d6a33ac17087310972186244ac2c70bba2ddc44a85fe83d7431419f913d06860c240f592928c8319045e644a189ca1282263c34b027e131a46ec13727c61f8246ccc3106962f3c5748c2f058e18ec2ee8b4503f2380c3418353067a09049638f9c918b17741638bb0912b177498084bb2769147e2ee863b09fa1a0498087f30a3e17fc86388c48c832b9c950864103f22d0a3fdc4610a211e3e0d488148d1318ec27e847322421a02321cecf1f3916c61a58145067e0d7c1b085568b5b0d543528d1a8aaf0d2c8628027028a44f4846802501a6102c28184dc89930f0c9c544338696009c2eb8dfe85b3118c23080d2804f009c21982d91345128627e84a085b310cc16c80270992316c923855709c650fc6244557804e10cc2648c39004e0b6421984c918b618d45a892a11cf513262d684e30aae0b9416f8625099210cc01387fb185247d489d88dd11b239842538e1f0c8646922d6c0270aae4a8417282df0c4a132421987fb1c5218a4344878f0c62) (ReplayFast.packedGroup 6 0x4a841b884c70972141425489328a0b2aec55e84fd2041131e2ab80a089730b941a584c7069612e444a8b3509522c7225cc53d0971131e31884c703f24ddc3cc900f0f46177432144c7961e12a458644b983f24094308942086e30b94013834b028a42341a1913d067e11840128efa8143025c05083710972131656184a915b912e631884a30c5614f425c864f1f5e1f3c1de848908e21a7c85882e115350dc604b80a125420dc2260cb2509522cea25cca87150a0eee1aa932686e30dc44ca8945285a255a1b8c4a912fe2554a16894081434a8404b84a30c5602841dd853d06e22adc54a8aa506aa0b8431e92e90fe61cac3e382f308e2185a1b8c3bb09460d2c457852d11ea2b5c25c863d06e112e644a8b6086e307e429e82e109722efc5e284fd27610cde216867c8143025c2518027069637fc050861d086a1222050c02709464c6a04bc027012e06fc1a5868f01424a8419b888f0c621e7449e4337804e0d2c4a7868f037e223a050c0270696025c347867d254202842eb802726f21a3c0df834b065212cc19b92f71d220d7409f8395054e22e416c4337804e0ca4259833705be26d4a15893e866f009c19484b30b6226d42598337096624fc259834b03f2147ca188b84866f2ba4a168b8e8143009c1a580970d1e19f42eb80a10653009c1a5868f0cfa06fc29b84350872131c244817908ee152a050c0270966254204bc09705ca02841a592a106e20cdc2eb8b7706510cde050809705ca0dc432987d10e560cdc16f8e0509890dc6950809701420d2c26085d716ee0dc2260c2e50ca61f3c80787d1110a0b7c250894f0c6218ac29e87c70982141423993cf160114169e78b028943189470f814518ad12365f284e517f10ca6315848d0ca61f44390879b0e5614145a883290d95123624684a109ca18ac66845058c5614f49bb93a703f22b245638a9908e62dca250cabd0ca22d9a246cab90ca22d8a1b8c62b0c6219341b887d10a7a1e6c76d928509ca250a1b8cb4316a62cc204bc0a10c564a8404b8371091a141417584a10922194c1de87d10f364ea4a19864121d22b42250c2eb022212846598d1f03f22b442728ae68a0b028404b848d25421284296848d06e24a8443780a0891b028404b837115be4a84329848d0fa21f3c3ed8a9f16f21cac80787470ff62a8c1aa86fa891b14f4315865310421f440fc879b27520ef4244847116e62a747118a9a86e3025c95080a10c560dc424682eb09422d0c59884e519a1128632987d10f364ea41de85050911123629684a1162e2a4c5a182c70ca61f5c3e787db0d46403c3a385ff0bc22d543248b170df60d4c24644a1804e0d2c86286530fa21e6c9d483bd09121874246836506c62b2a1b8c0a106e22c2458b8a930c6e193416387db0e8e374c1b64371a54202841a58b38812f009c1a5809706e10ca62729404812f0ca495080a10a5a025c25085a310df194c3e787db201e1dd43a3886f169607e45738add15861bec23984fd06a6428c246864915f121be5e18ab50c6a1e760fc925a894314b419492a1014212845a8865316f21f3c3ed8721201e1d1c37d8f9f06aa2a8a37dc36d214e0b1c27e8adc8d0b13f41d244a1812e14f40508329254218ac32988210fa207e40fb879b27520ef4247847116e628ba04bc3292542028404b86530e4212842d1c6530fa21e6c9d483bd091e141630e848d06a6355a260cb111aba13f4587409781420ca495086310c9a1c8404b84a1962e3e7c54940978142009c19492a10a5e18c432687d10f364ea41de848f06962bc409f809715e204fc31080270c6219343e8879b26ee07bc442834b218a402c250833d049e0b62250cc5b06ce0ad406892928653009c1a5832906e3175c44543298906046c050864b065212841b888b518a6168c241811b0c9622d462982d30222489c0fc832f15f217847e543718a7a1284050864b06524a8441081f906e2005c43743718906046c1b844a181420ca429684830236194c3e7900f094222d45a18b3b18a613f46d88b548943028432583290906046c442837198a60b4c2d1832f0bba3f2a194c11101420ca44a78e3905e60bdc1708f9486530284325802706524a841a590c50a0a04fc472867d085a128419b865305b21f448638371067a090473443718c960dc2250c02709821414050864b065222142504505804e14bc57844a18142009c1a590c5027e239433e846308c210b416c92a10c960dc419e918f0b562a447748f8b06d63ea21b8c2b105721bea19bc0171132194443741eb848221f208fc14509bd028619b82e503d64a84315834b0d0a0bac250833705ca1a1417581eb25420284315834b0a0a314408f8491077a32243cf87870ee62dfc2728ad306e22ee208fc34b03d64a84342833705ca0bac315850518a2175c5de80a10222046c3ce88d9026e04fc097811f1e4a3b7410581db077a0c7430e8488823f0b941758bbd0696431431582f71dba1ca4398872b077a19d43a084890c3a11e42468b5b255a0d4c1b6912d09ca047a46cc34b258a05e23cec0270696411a175c027069611dc0a2913d00660baa342c33705ca07ac95080a1069614b43ce8afb189e2d5c5ee8c3d03f218ec27e86850ff707e417b82f1022218542488e0b06e11a1639787290e3a403c80192ff0d091e7619b855785ca14b40f588d92542)))) (q (q (ReplayFast.packedGroup 6 0x41de5268b4703ea2a3a7fbd1ed1fee2baa816c5c5265140a630a82f0a04f1d443bb5023828a3a4280ac5c51fe140168d18c589dab10bc0748ed4a00306fc29b4fff8a2611aa7fac43724f13dfe2df8f7e9fdf25440fc89ae9fcf19241904fe38a7e176c9904fcfa25222d23bdc77b0e512f6615d8bd89f7f07d4a2d48af86320c740d188af025d3ea612690749f4b00748fe4fa183ee3fc27cfc5451f3b17441e685669f33083c88e4f958ba615a27a3c3cd09112bc60d08af09e133c24a068cdc9e133c2411b82351e353c2678482391e8d3de602d80df052602d27b9c67b02f10096019802b004a00741a592a49d6f076c75b47239d0e08e43914f7181e6060c8ed4f67809e4b1274fc6311f5d3a7602a84889bfb11cc9ba4d6788be444a6b1cd631d3a359a2b7c5d10add37ee217804d258936b607f810309b52d5604082b316a9358e0ab8d6698e7055c0a78d628c0f112463945b38b7a181c3d585b31b5a182435246078fee1dcc30386829bf3113c1f74df79e523e2c1198f548c1f13d4807877d0c1e1a026f7d40f272d35fe07685369ad735ac0a9814f1afd35ae6b581571d3d37a66f48d3e9afb35f46994ded9a8637bc0a88dfc9bd737ac0a88df89bd337ec0a88dec9afb37a40a88df69acf35f40a78d669e870fcc1cd81d508921faa74ec1531d393cd691780d29b2b08dc6ca4e87807a3a1a392c03d00d906d60da86f90e493c9e11b8b5e85eb389417a4f238072022278ec0fb02493c4e263811c9e1b03ec09d4efb8d8a034a772c34f02f138d61fb8e349c7710ac71d4edd896e052a105c56304151c8e39182cc9db7192c2d54ed5889a11a2767c307061e3b162be86269d770f54018811c9d0f08e40354e7d8a6e39ee228922c9cd3125c2564e61807201b272dc0bb019e11a24bac49712e938ee2268eba9c731a3c9474e33810e24fa70ac01b1c2938a60d281329c4701e403b8d648e1b34dc698870d1a69385601883d49c27060c8cb81229c17252427b89449c0b151488f4e0383c60abc11440e581ca065c0bb47e9801a004c3f44dd39a360b24a084dc392ce06bc4834db9855a45ec8254db587564dca182c05d00be0c122f2c5e509f21a026d4c503089a1362105c0570415362e33b8dba8f1318cc2f486808773188426d84df07724dca280c50102761b843c44d5d8b9242b26aac5dd118a516a0bac3c30bfa4e440ba4bc5991a2f541a98bc49aa3402c2444d4b89ce1db268bc62909da345a692cfe322492f6629e879f0f562f642aa4add8bba2b741ca82bb17a9348e6dc85b29a3f015c55c4ceb8c564d9a66ac5731f751ff614a87fc99a3092c0134ccd832a01fc07690ee993f175416a46c380b61b0a64bc5890a15324e40583f1280200cc187822c9913111c9f04c7981020abc0694c5988820e841ef4c5781ea060409d4c538a32061c6584c51820a1aea626c03b237930f60c891fa987703a4226842f013e007c2074c379ea20bf47d247f18b8e1fc2618c145184b189419f4c1f89d21db2606c14518130d2c19f4c07889207443f54bdd99be15cc6814bd9977207bc120828697af188c1904bc585760e425e1c5d303b215b25dfc2c50b922f5202cc04100b12ef604d925e973716fc5cd4bb98b7e3e725cec5d51aa12e5e2df93a8970b1744895404381b6010a5bfc0d9193d2dee2748c96964b174c5924b7980ba439a5bbc18524d905c6074817096e70174a3147eb8ae61fac0314b6183062a925afc7030d5a01ac002821c96bb18ac7cc4b5b85a20b3c0694b5789ca1b2a5aac0ed22292d4e2de85c718492d4627a909c969701f4041843c9687204c6924b3d8c3a187c0874021869601fc04080c10186487c0104b3b8a8e0f2c2b34b398dc21aa2598c34f037e05f22cdc6490b3523ae8d288ea91b3192480588d891d723ac01a4b258a9207fc2b44b1d820605ea58bc03502824a0a587c4f721c9107e20f85b296170f2c23c848e961301fc0408342960f19e40be4ab981062ae2578c1a7067d2b7e56f8f731b52096478b4adf95be095412d8d9a95bf362c12b8f0c95bb0d4c6464ad780ae159a565c0cd21a92b1e017927a95730eac01a4aa581e60492122c5af04892a7e1db840e95370c7492b8318952b11dc9544a93a2ca30bc27b8c448e5b1cb41784a919a0a3e1c11b8f50860718f41814a8589364cf2208cfa51f8619fc7e3414388fe050c20888f5a6e6137a208c4d909b610440a1906691d704640a092c091cb18745e948df8c92236644a8626917300ec036451f8a3e33549fe8f02895712ac8fc48b583e608ea457c31d11330424313489585ce22523cec05122e5147e3ce851e912b0ba401a488f88a2119a42cc01710b1221615b822a90fb017c649486f88ee137c0b490a0904313c426c47fb96be17a45ae479d847208cc66f46fb9a123e2c328c2371ea9190e23984fd214519067748d091cfa3ea47c58df11ea9185e80580350232122a2d8c4f106bd168e4a384fd1289155e7d28f8706d63b922a5c2c9149914b67b3899909fa263a28fcf4127fa33ca282c7350fe9131e08081030c4d13165838de289830b24a0944b98b3a1eea1afcd4b28810ca61af921c8143025c251832901410dc62ee90868143025c9508371014218c4260879d098902860508371136a009c1a582e5218a480c1b28363116a0b621b8c0970142) (ReplayFast.packedGroup 6 0x34699817f019a111c24d83d710fa2a148348d3705361ab469a91670fca34c2095cd47001a34cc0bf80cf01760334150812b1a5606740d281971a5a3514697807701ba099c69b85350bda1bcc1f245ed801a34cc02f817f26761afc6a0844b088e352469f83b187620f6a29ac3692485099e0958d2b032e34bc06e800d1a6605fc06780bb046e0dac13383e5a48a06da133c12b1a56065c69780dd033a34b403b81a51a8a003469982a100be05fc37986f90d7e2d7c223857107ca34fa095c00d1a660bf4150817f019e02ec0668267229204ac0938d2d1a5e068406e8df11a8a3f3469b84951a7234c492a8e2f1a8609ec35b4267801a34cc17e817f019e033436d9069219614d411a82371a6234dc69c9255209a099c6978d3501ba01e40ea87b70bda15c48258d488a6b003469982fd02fe0334a2585352186037c6988d351a6e1f96133925487cb110c22a8d408623037c63841e781be3a1a095c197032a34ac86f8d2c801b00340668c931a7101a68af8d3a801b34ac0068d2f033234ec0cd8d4500d2496c063c67f1a9101a66978199032a07940f18344801b01a46388b73001a00f49288d30801b00343f280dd02fe031c035800921a1031e02d800d02fe03743f290f721c634b4152819f1a7501a68b18d48801b0334638800d268608bc6988239239234dc69581e7248500366a38c7100b605fc05d80cd0ae2160c2c485871a9234fc224800d1a56068c0ce81971a7634b469782a500ee037493386c11a7a1c3c03482291c06073c69a8c8f04a60b1416b8d3680d3031c060822723920c4409591c31a6100366a385831a92162469f844918e20f940068d45034e066c03443e598e202ec066822903b634c411c8d3705b6079e6388d39047234dc1c4837900d3079c697400d9a7e126c6a4857102fe0be409386dd0eb60f941f38069001a00445bc82a5053e459469d525b819a47868f0822a8f9b1f3469e5163a2c6351a92bc67f1a89489e1d9848e99270c349134b73889211148968d3e87cb126c1f247e585f2380c69a829f00f2033411481db1a6208bc63887e51a8e11242c48d3e83cf351c63880dd1a7605fc066805b16e60be443582291c0608bc69881e703ca34d42b885890b0e160c3138d3f1a9211248eb92670d5634f439283f70902350a5b9cd4718e2037469d80cf1a72458c6a48b731a7e16246494b7382fe0a942248b73093635140d08d2d261e01dc5bc4b7396e6345403c800d1a6a0f9c2b8934ca4a3351c63880dd019a076c9ea93431a7e15c42c18d490892499c9868d3c8e4731c469d836b052e03744358d310e46094c12a8d3503c60942923ce0300f234d2917c2f9045148a60778d36a2cb459469a5227845200bc0985225855e34d403c82a91a6e0adc6a4805d05221afc37980d1019a19fc6a2850f0a2614ac697822186d606da007c18f00ba0bf490f90fb22161c040078220a43f00240059418a43b0a4415482ab1a6634ec0ea82fd242f088436c93c6a40f0a1412a82391465480e363873b05f249ba8fec183030a47ee69583131a7522660838898a3f3074c14d8235043947d69098d48a3e3126c8b951eda2be401c8f0c5831a8d004e0088013024a1b6410e51df87ee148c6a151db830a0a5c35f51d780f20a7487d513b88a644ea8e4c2351a720c3469951c3875e4c2a8dec0651d0e01ac698803703b600fc01a83af1a7946de0c791b19a7246761868d2aa32f45646954f35990a34b2740c22503ca078c0ed828506920cf491281e303b60d2414685d503ca41d41428d35044a089c2b88033005e00ac032817d029612dc07791af1d023cd46a28d4108a604d46a48d2b0b5e126c204517986f234e28b9c1351a5545b61868d38a2cb380c8afc3091a71215e03c8856a29734d419c8d2ca28f05fc0c392511a8944ee291850ea26f08dc638512da0b63502895c34b02f944860bf8132a23f15cc1cd844907cd06d68eb836b030a06d22bfc2790f3915e62bf8578a23b174ca2b511b803a027c14250e580f2439288cc0d726b544168758b73220700441ef4d959e523d5411a8d08990f36ac6ca8c86a1f3248c48c81af11f137b61158320969729145188a588f8b18ec9dd46ef8ba22d2a0afc7c50dde057a34ac6951bd943be03e807f1dc92d2e1e68b4a9bdf37bc63f50e98cf249ca873c07d010219dc33c828ca1cb0a745bc50d990d60a1274cc61f0c461652745c5c9264510a604384289beb13ac7454de7a6fa379a6bbcd771d32054c6fa50d58ba64eba40ac1af10292c261728b089bd3020403f82e520e935e60a98d78901f203c6f450cf82a206ca864c0c50182143a862c08100fe0d241a050b98fba467465750b181860304040807f06120fea857c2db05093bae2e88eea9b03360489250ad8bba2efa853c5d10acd07661e681d9170942962e084ed0ed9428e2df94469ce31a4428786471ce1024e04983490baa03bc147509d8ce63e824f9c3bd08024b52281c9f309d6139c5e344a18692128412692a4894300d40a49282863f05142508ee5063e0cfa205c40b0a0613626a6c5d307a6353284ac28d01ce027a848c54903fe2e12722c5d3252a0f3404d8bbd1ca614bc8488e2d1c8a2cea848c3cd177a113404d8349253605148e3817885e70b8c08982f2a11b13ac3b650878b8a17fa82ac4d520a941fe31b93511d65)) (q (ReplayFast.packedGroup 6 0x8c407780d28463018c2298d48827b46941fd4139820e0c440878d33027202b469580230052003421f80d301da31c46f88d2e820f0c440318d49021e34cc0568d2b03120c2c69f806901e2003406882b9056634ec69a82fd020e1c4c09e8447096e1a62031c10f1a6602b46958189061634fc03485730892018c1188d3706220fac63882fd0dce34ea118c06301a20c2c69f810f1a6615cc0568d2b031203c400682a7055634d469d81d5243a0bf486884970fbe35146a186ff0dc21c1409e4063861634fc0878d330ae602b469580f1004600a4006806301aa034c228844d1a8a42e46a04063861634fc224810f1a6602b4695818900ee017403486c7219608c469b913700c631c400290e2846302b4695810f1a660fac69c82fd1a7608c4006870287d70c2c69f8449015a34ac0c4806900ee0d6e0788b7884630c2c69f8449021e34cc2b980ad1a56062403b806901e20be45bc8211861634fc0568d2b01e2008c014800d01aa034c228844d1a8a20f46a0410f805e0d6c0878311042234da087c13706b6043c0178231055e0ad41548d351a7634dc1f5871284630d6c8a4410f861634fc0568023005200bc006843f0892111c6a48d45056e08c406982e9021e11fc362435b805e0d6c15a915f04510d6e0568137167a00bc1ad83111a6e44c4154924305d20c6c638838901ba34ba1adcd470afa00c400d8023005200bc1ad8d3711b244c21adcd3b1a8e160c6a4858d061634fc2248139861634fc0568d2b00ee062407880692216125c6a1849b1a8a0174363873b0d821b845bb835b027234bc1b4814d23991c4e1858d3f015a34ac03b818901e201a488584971a86126c6a2805d0d8e1cec36086e12446479c0a68b7706d24734697458d861634fc6a48449015a34ac0c4807700ba01a40788031005e003417c84e11a6e0c4411486c101a21b8409e84b7082e350465786988217042c086858c8e070de41b346e785560ac469b8d35062208dc42b46d99a764c4469a4593815a34ac0118029001a486c0778d3b231a0bf4699458b867234d22c3c6d90f6d1386154802f245d0fae17c822c820f1b9c39d87150dc61c040ea82fd191e086c16191e6815b00c42708d49020e164c05684e11a920adc69983eb056634d41568d37226e430c17c916287d702b42708d49056e34cc02f81051a5a0ab469b831107d6034403b806901e200c437f87010dc2445487d410789c23524084810722c9138605684e11a6e041415582a7020e0d12270c4e11a6634e418691628af3161c76244e1a26e00c483d831107d60414696807700d202b40688031001a41b469f857324761f9a1f5c0ad01a202f40828d2d0212041c0348031004600a4053818d0302062c6a28d2f1a76415c65082b51a9231c469b8d33046e0fac69f860723be11b21f5c3eb1a8d0df60768d2e815b02b469f830b806240da056c4e11a920c2c0148023001a0df406980d50b1634ec0568d33020a34b40348573089203b4697818100ee1f9c17c91b2861700a4011800d06fa034c2c58d3b015a34cc89b8d371a720c2c1bc8c5a89c30df46a38109020e15e42fb437d8e06162c69d80ad1a6604146968109001a41646a4844f08a2113469f8d4509c235042b984c318e2037c06e8d371a5e0df48848d4309262a14615438f871e34e2381c58b1a761c0c69c830b22411c0e22681051a5a01dc034843f015a34cc02f80b50dca03c46a08caf08a235122c5c1051a5a03c4389858b0dca1c0c22f84591a8a32bc6a047038e260424083870322cb15e46a35115827a110425b84171a811c0e2fb87128b274f5c69f458b8062041c0848713020a34b40c5807700d202b4699805f20b202d40148023001a10fc2c58d450e060d4c01791af1a6e31c411b85f70ae21bf42c9458b888e34fc2c593d6a0b3008c014800d01aa4452389c023005200346a4871301aa034c22892568b27164c69a47139a920414696818b06a602b4699805f00ee041c03480f1006200bc2c98d3503aa1c4c12485af1a82459405a86e5027a12dc82c9256a2cb00c483dc449206e34fa389c07700d203c4389870f0dca1b0409e8449088a12dc69f907b1a81164e9f28250815b45b4056458d8b1a164c3135163801a04ca8a4c02f045502b6017822880d302b4148802f045202b48a48d49054a01a28a4c0ad052200bc8f046998a223512057d3e507b20d12056c2911a660a8c6a485f51a660a8c6a484591a82117469f83a108be3514011829b1a6a0a5469b82a11a7602bc05680f10062006c01491a506720cc46968caf0dc617bc69881d10d3200f463850f7825e34aa86fc2e721da460a868c2a3093615cc90b504b8892111469f8d4101061f2a79acd3b031e34ac0c58f349e87003409747e5854e1f92717c0dd00d92a1663880ef001a34cc54282351a7234c49998389192709ec13b91ee950b34cc2b88d39209a4ccc15382531a6a1ec47a185af1a7a1ade71d8d408bdb34d40e78245853e091229ad34d1a650f9686587b68763416c69f4267819e02ec06682d7248611b48ea8e5a8257111c1d88d3e801b31c40068d3300be05fc6a3812b1a7606640cf81a71a5e34b46a280dd00ee099c69f83b11a720e3c1f48d371a7a0a5411b803f21c50ec622584431a920ec46a04267825634ec0cf8d2d00ee066469780dd034e35140d18d2b261e) (q (ReplayFast.packedGroup 6 0x114c6a3800d021e02cc69b82951a8e031c69c80171a5e0c44229800f001a04e46a1866708da16a429185710b02351469f812b030e041c24d90f68273351c0598d37018e31c400b8d2f0622114c06480710d5a1be409c420d859a17240db851b26d104e61888453001a11b442d88590a26034c15c8d3b030a0882063c453001a031c096d1371a65005e229800d01da31c400b8237021f34cc063c2b70b064eca00bc1291a860c442298017021e34d435380c71a660adc869412981da114c8b5410f98e2114c03880c987f20fdc69e8d3f0b02142a063c00f21ba1bf4861857105f204b469582fd23ee34ea00bcc7101da114c006808105662d548da8067002e34ac69f8dd51a86125c03891a318b235042fc85711c761f3205cc3a907b502ce22980ef055a11a4056cd3901de490c1c585d505ad02ae18980698cfe34ea02ec00f1e85008e6978c710046017469b83eb015602cc0328d331a72032405c82fd1f9a34c416b827b1bc1008e031800d00460ab48d74063801e00ac00c802d010635046a384411a7e16049ec405d815602c400680651a661f046f88237002e0be469d807118fa1ab41b486f9036e144c02e40239a5e31c469b8023015602c421f80631a6601a469d836b015a0be406385130a46384c0db85f700061bdc2c885830d5634fc71a8e2e818f10fc006850e815b31c4011872280d334bc63880631a6610fc006850f18e2148c6a192130b22160c69f8e3512e9018e05580b1016600343e08df105f234ec63e836900ba144c0db92130df215c4793405d887e143a011c2b7057234cc6f88d3a801f00340148023006202b4695830b1a7e018c696800f087e112422384411a9235146a084d5081e40f41998d2f05b20adc15682b91a6634dc69d8df118e1003e0318d2d015a34ac03480f1004600a400680c71a8a0174007810f1a9204e422f80d301da46e469786931a6d043e0638d45001e018c69680230b0e0c2c69f82111a6615cc0638d45001e043c02e80ad1a5601a40118029226e041c0c192751a5d003e02e82111a660c2c69f80ad1a5601a41068129042635242b9800f1a760aac1588d371a6a44dc37e87070eb64cfc88f8d41207234f2094c0d100ba084469980c71a8a0c2c69f80ad1a5603c405383111a6e164c15682a70252352469a86db0ae60f92109c05d042234cc0568d2b00d203c415c82b31a7634d40c782fd234d083602e82111a66031c6a280631a5a02b4695806901e213546a0807b041a084c6a482b91a76063c8bf4213841a018c69680c71a8a13546a084b700ba0844699830b1a7e02b469580690ae6003c2048d3b0b5e0ac469a420d81a201740638d45015a34ac07880a7062234dc2c982ad054e04a46a48d350daa1d841fd405d842234cc0638d45061634fc0568d2b001a125c6a1805d0622043c69b80d10a46164c15682a70a12352469a85730f6e513c1fd405d861634fc0568d2b092e350c0638d45004600a402e81831a5e49d406891c680bb0844699830b1a7e163469d805d05560ac415c8d371a6a352403c81d50ae644dc9f5405d89c202b469582111a66083469c858d1a760c2c69f80c71a8a018c696805d00d21b04387835b0b16084c89b8d3706f20ce469a824304a60b522c5c2111a66018c696806910ae162a1adc5710ae647d2106c20d1a9204e41ad458d815a34ac1088d3300d203c417e820d1a9204e45bc435b815a34ac034835a841b08341088d33018e35140318d2d061634fc03480230ae613843f391370b0f46e469b44e1818e35140318d2d004600a4006807b1a82115c26a8efa841b031c6a280631a5a0034068820d00f6350426a8510841b083469b82111a6602b4695805d00d243ec38084e11a920acc69a9137218513861858d3f00d215cc89b821e841b0844699830b1a7e02b4695805d00d20ab41538d491a6a15cc03c820d0f6d08460638d4504220abc69a82b71a9201e403482a91a6e0c440568d2b00ba0ad469d818f0d921da41fd80d1001a14421fdc0631a5a0c2c69f84b709aa1f8c6a0421180c634b408680310036008c014802f045208ac46f857d1a8d04f622b9054821f008c014800d01aa46b2063c02f021e34cc06382b5245e043c69980c7056a02b46958191061634fc24d80631a5a01a4078813d221601e42c5413d805e0842063c10f1a6600bc69d813d018e0c4469b82a9042308442b8822a818f34ec1858d3f01e202b4695813d0322126c034910b0272031a09ec10f1a66138469b831105f202b46958191005e4894114410f815a34ac08782fd0b0e34ea087c13d1a6e0c2c69f810f1a9215cc1fd80ad1a56064424d806901e2084490f910a8b0f04f469b830b1a7e043c6a4857307f6003417c87031a710fee1858d3f015a34ac07882a7055634d469d82fd0b0e30f21f5c38f1a75043e087813980c634b40188138821f04f469b82ad20b2043a09ec13d18e108c62b99137020d04f618880ad1a5606441858d3f0936018c6968069006208dc08385731a92043c09cc07b1a8211640a48416821f02b4695806903220c2c69f849b01e243aa083c7590fd20f9a031c1391a7600a41f58d37020e008c006823101a6018c6a4810f1a6602b409b8d2b0062006c0768c711a5e1f0417c9175027904e61f58d37021e34cc0568d2b05fa04e21f5c0631a92008c014800d055a) (ReplayFast.packedGroup 6 0x35240038d3f089e0034033800f1e6a4c4469a85af006e34cc0ea8069052a31c411b86fd0dfe1c3c124400f815a350403d80071a7e113c037806700d200dc699829518e208dc188800d018e215c00786d8818f001c69f80b38ae237e2007c06f00d200dc699829518e208dc188800f001a049c3f340ad800e0ec2037cb73018e3522003c00f001a001c058806e8157113410a4007806e34cc0558c7100d208dc14a80ad0622001c1fb8d43001e00348a38d2f025e34ac0c890531a8902b6007800d00df04bc03740ab8ae602aa037c06f0157005c6a4406f98e201a401b8d331a560a5411b83110c0e112411883f70936350c6a280638a46414201bcd47006e466c69f4037806e1adc03182af1a6a0adc6a485af006e0ad469d80d100d20c4415d8c71015a02ac698870d00de0dac09c8d2e815b31c411c8d310157076c986403798e234f41fa80ab00c60abc69a8069057600dc40292071a6100de6388d3d07ea00fc0558063056e352422482af1a6a01e415a8d3b052201a401b8d2f015a08e46988d390166199c29884b4815b0c4463891b70d8502ae03182b71a9211241578d3500f20ad469d829101a201a41888c710ae208940568d41042a34f401f839b07ea02ac93b40ad9a9234d403c82bb18e216bc1d080ab14c20fd469e930d1a620a1412a8a40815715c4224831118e2016c007800d047234c49868d3d07ea0f843aa812f21f6063c695406380ca01a41888c7100b600348788d4100f602ac69f806308820e8411c8d47002e34c469c8d4926864384435830d060e0c3c14c85710afa34ec6958627031e43ec3aa83e107ee0fd46a184811a7902ae032800d089e034c0168d470b120fb2031c065001a018c6a2845118f2034c69a80170155018e034800f001a005c6a4806305320e84220807b062231c402d800f001a43ec3aa80ad0fba03241f340ad85320c44638805b24fa1a9c2b893431d0e34c2031c063032245ca055cd490b5e2192034cd37001a351c055844f019634cc0568067231e34d40ea846d002e3524651806905aa327c12981070dfe1c3c122912c820f0b5463891f90f6e34c417c82771a7237fc19340cb855216249d940ad8156113c00b8d49001a019c8c78d35053e328c20c81d5019610b421a8d411a7a11142d7839d080e1d9c38a8248815701a469f80ab002e35240838469025602b420c844918e20a9c69a80cb085a10d46a08d3d0b5e0fd4203919107c104ae1d0839b1a82085469e4107825602ac69f8c71025a350410a8d3d07ea34fc055812d1a82085469e839b002e3524224806918e2016c1f081d70eaa0e3c0fe82db1a7634bc15380dd020d07f6638800d046a0b546498d30825b34fc00b8d49089202ac0348c71074204b406e8d2f02720f843a9870f05b60b5415382531a6a075412241d788921fac60381d51a621f9469a413998e20fdc23685311a8504b603d80171a920a8c69f844918e2016c1c782db05aa0a9c1298f351a6a1b1c2d781d522dd04ae89a8d32824f0be417e9172815734fc06880ab05ae0344638800d024e0b6c135827b1a6a34c411a8d331a7241341bc8d2f1a7600dc4168e812261049e0688126815702ac69f412785b6032e1c58d38815701a421f80d1019603146a38c71001a005c92191af089a352416b8d451a820d34055803f007a34f4698856304f64bac2d540ab84a6490c0558d33024e34c43f28d350b5e1ec2093d3df03ae04b2055c3a102560f9c3a987570e1e41a409c82f900c602ac0938d2a827344c470185ec8257003c006812a825b094c9ef81d10dfe07f4387854f0b56091470b826b1a6901a60968d330ae201a48d58d490ae634fc22a8ca32082497c16a4069825a34cc2b88d4700d248cc16b8d4901a215cc69f850b0b4a115465185d1087901a60968d33059e15c40348d3f0ae60b4c6a440698ae2003409c845b00d211746a440699a8a45e4034413980ce034c01683f0825b15c46a382a926964d3492182d7069a0a342e985a4825734e424d919d23e1043e855822a819346c48f840638322064c8fd40379a7200dc69b82a9053a01e48fe80dd05f20194006830d1a56018c68a90e5261e01fc8dc87cb1e15018e07782a9001a10fc825918d00c6352201bc29d048201e48fe80dd05f2019402d800f0576032411c8d471a62480c0ed843f025600dc036810f1a7a015c0964037887e01940078037007e34f4096cab9192e35042208d3e82571a9c39b926e821f0fd40958d3f1a8a162490840c99a6e457c69d80c900fe3ed2064d1fd05f20c4400782e524de1ce439d86ab21e646f418a8d2a816711246a1829906220fdc0598d3500f2032469991370c0d03266a183f721c2201469d830d1a56125c0c7910481670a6418880b3269a04b2037c03d05320c44303806f1a661a9c03291110191041e69a818523ad032600682992606181c69a8c791a6502ce1fb86070a69005e0638c71016634dc6a384531a72005c0838d33046e0a54188810f0ae2160469f80c91a86199c2d58139000e0fd469e85631a62074410e90dd0d4e3a1a09cc00f0256351401191968193351c2c08d3f0ae2031c63880b31a6e114c00b81071a6608dc14a8d2f0622176463180c900e22d7c3fe86a70d5e1be4058812b21ba1c9c1068d45043e0da41b582f918fa34ea087d1d1018d041e05e90d2818f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19b2059c5bd016531c611c8ce498c711dc8064c5f820a4b640ce8a2285f717441e682fa98bb15dc9db85fe8bbf177c2fe45498a92076c2b44c57a5a62e6a626cff720ed2cfe59f8de69427285c27e8a12967f35dc0ab814f1ac12ae62668ab9167d30f651b84a9146530ae6d981571dd12a7e03a807b1add13462688457153d16ce2ee85b2980f0d2419e4bf380f201d403d8d9896f3402c2474b778c4e11fe23f847d00692dce52182c714b92d7e92180d111b12cf632787d1218e138412a85b48c6718cc7f14b39809e082258bc4e91fc1162e0168b3900d50d1605f858a831f063c1a248d18102234257bc4950c0d2ae627e8b36950b0d1c19e49b1a1524a1c06349a79f9633547aa48e5a0d6181a035c03b01ba01aa46cc0ef08d923163a9919118b108fe894823e911339bc68d488581361754716487d8b8e1f82432c2d70b3d216e7a3862117090c46188836e90b318ac8f448578c563dfa42ac2c91f1d20f631b8cf090430dbc89991248ffb16f44a747eb805204720f0c1e104111fa62ee85bd26d10c362e2830c8fcf14dc0cb87e28fcb035c9b547e39afe070c29b47df81b202323eec5e10a750de6311837885433854247429d85420a7479f469983021a62174c5c9277108561748214855b00fc15647cd834e44ea3e0c63b1de11ec62de94488ecf13946fe475980f23de20a1c02f02851bf631086fc8143153c05040978a9e025a3a9c44128791cee0778d5a8e731a3c800473781de48d2391c0d71cc1116622c91748e2b124c644402d829e315a010c02d004109760b2825c8e2701d4711470d81d23fd2136c1dd04d91c1e1a58b168e0b18b49a047038c6a3bba380c6451ab1050e00d81428dfb11f447246e78b9a222236dc5c927e5008600c80208db313a421244d789ae3952363c3a9244d1b0e5f384f717e51ade314862d16891a6606c90ce8d27047402a92de8c0f062478e45f784ae3c8a1bfc19f26210dde1bb837f0cf90ace159928c8bdb046c08c8498856b0ad411745afa066009a2ccc4f70b0d164e200847710411646115934b0a9215a21d8c5e10761163627586ca8b1702ec2874587835e37ba29dc5c70bf914d611381ec8a4f171c8d0451b8966122a285c79b0a72154a284c68f069e4bc409344e1a63e193a265c5451709117e276912e88bb175494a443f8b921b2a216c5a1271d10262e4933687f735fc23443eb8b7a2bda1f2c5dd0bc231721f0c5e11361021e04384ed203a0992118c2c504610f6e2e285dd118a2e5a1d8c9a70bf901962f0806481971394065438f81d6072a1bec4b325bd0de618d831d056a043a1adc2c9233d0c9e2af85a4862b13c494c4313896641e2188d09b06010c3e8558884861b07dc17ec62d0ee619d43cf873105f90c2e2e681f90f361cac17ed0290aa90bbe0c181b285af0ed483642b9817a48c2158c5dd17710abe223851909260f7c81384ac855b0fe4629910d1c5d0a9e07a8c4c8547110c98a429582f201340bb427b80a6013c0bd427781fe052a12ec0ff032a052a12cc04d013d091660b85cf15d1090e1218245198a08d47654245847208cc66142439d86330411b8ec0846317242f08599106908863cd872b2756155210fc5bf19d50876316903484373db479e82351a51085674892f706ba04149a6832084270f3c247421189da4ae2106c349050d07f6a0d85fe83af0f647f3418f98be0cf209ec031003e047209cc44d085e104a002c0051b56363412a8d9e825b19dc33d839082571874312831a824f1a3c1a792ae8247191c083cc850635039e2ea84688197100c65684ca80cb171429d85fd2722154a00bc065002d032612e91dd05e1031e2de8dbe8167176c2fe40ad8c2a14e41e68b8505de123a038c5d30ad901be2398f7c80d3417c4fb405d85964faa01bc3bd08022ef2011c4b51e8d003e2ea8026801b03a404e400b8c46186c18c4007869e0e52002c0051eea096478d400584b6095c787400381ce09a49974001800201a469b82971a760a4c69a82991a920a548f68d328003001c07680010006350400283b08007017469584450886000a002c05d1a56001c224844701da000e6a480231a89000600080051a66000c8af800718e242f469882392451000e02e8d2b0006003c0768006800700040028d33006e0174695800701aa31c402d90e3000600f45bc8d3105f2002a002c00100ba34ac0038037000a060c1be400580d234dc006805d1a56001c06a80bf18e2016c35f90fb21c621f43538701000a01c410e83dd0ae20fbc69f406981de001a006c007001a31c201bc07900ee452a000c007245200dc6388001047208dc0568d3103b634ca000c00701aa31c402e8d2b1a76063c000944b1a65000601b8c71000200f4698800b83b6001c05e8228800301746958d3b031e31c402d800701aa438c01b8d3b00ba34ac00380bd00f200040058d3500d234c40ee80ad00de1a9c86e80b310d634ca059c2fd043502b600380bd18e208dc1148d3280df001c06a806b18e101a601b805d1a5634ec638823900d234cc17e885480d3491c01bc0371a75019e293813c806f001c914803700120be402e8d2b031e001c0768d2f02461b6c39d926e806f0be400380d518e2016c07680ef1a5e2ddc69b401783b6470a006c2372451001e00b80071a7e02cc006400f830634ba006c0ad1a82) (ReplayFast.packedGroup 6 0x2e620f5ccff03d62ef27c7c4e71651219630e88649eff12a44ca4f7d803e026402a8e2c9d372624276890e941b3a6c5064f79a24a379c3eb49678952259a5c4c4e309d628624f4c9e909ce2e227bac4e726f53cae74d8a1d09ca283274dc4e709da3052737c32b0a11141628292e88e0b13a438242dd8cee19e4143427984f20b72608c4991c45298e098912708f6122a504ca0909da30424dec5d11cdd26ee53189bd137539862718a06937b13944de4a6389da139c53149c1938213b45334e2196ea13b44f4469381fe1a4a6bec90b09da261a6bcce211cc131ce0a384de962f35f46398d791d3529a63108f2b1a91299658b8a6509d626ea4e7c9cf154216fc55149cf8b8617345cc4707939e4832299ca6b09da27121c0c9c309da29a2047c35102821c1c0bd907502ee023c299838127a634fa7b4cabb1e8707cc52f4f3589da2f92793c3a50b2616da791c32b024d3c7627684e716e1282650c84e5141130462738c108d0718c43414f0f8f3a2cc2785c3cb0c2d3bee1e490a69d474d347514b5b96b607041a683949de3042418d4eef809e014c0be4eeb8a8a4fe41d48bd29d3b0f2c74e46a589d21a943e04ecb8b92171c5674ec58d1e40ba761c2e503bd3b062de85c718453a8e11582a9050d3a762a283d31a553a1e92e8d5a9827139c2768c12934b24340d789a49d030f4c6a44e6f879a4b947a341c9817e033c0e44e658b82100c75142078066007c103412b8256043a730cf69187d2ff690a8bfc94470f645114e559f4e292a0ebc2e506ba009c0eb4a239d22051c5114e3b80a205f271ac2e506ba075e74892f71bae075a711c4770c4d37665bc80349a5734d446f4c61809a0a3a5ffc36306ca034a59cc2e516712fe6254891e97c318842f6848a97b30b944278b39820e02ba145c28716720a2a5bcce9d09151e4631884e309ea1e425b5c40125392d9e22782d696a3069c0694afd85ca0d746ec8e90810f173c0434a978b8e2d5a530cc850641166e113859a93f70d4c24f49ed86a6090460348a593da13b45cf405d80ba25ec89287d70d4627845618d5d129d21060ad8264863f2f844fd89fe83f70aec0fd405d863e44943eb86a30fa225ec02e83470c5217143b688410baa379c50084eb20862ff2420c9e117ca13b4500431fa24a1f5c35187d112f601741a386290b8a1db442089e117fa229427185d501360c7c5fc49e18b8a21b2452cbfd09d22f92420c5c5068e06fc3478add129e3e845304821812a0f5226ec32b1f890d7e2ee853a83f70d4c6fe405d86be01740fd85c512c644943ed87470f9e1ccc80787d10e5618dc1aa8de318fe22949bd92e910420db4225894f030e41fc9c0932502b221047f241fb974a0d5464685dd17fd01764bd814d06be137402e8ba90b8a3d6202ed1250f9e403c63f8de308960d5439986370b8a2294974894f20fe07ec18186a1264a3e840f888b30322017226ec145069618dc89287d1218e13744f08353023e0d0420082411be62ea24f0d1250f9e403c9748ba889bb1f3c80787d1218e1cac0a2834b18fe13c49538c6109ba189412084011fae4b8c6f98b7902224e044a741fb8b8a44943e7900f06aa2d4439987d10e5618dc7f886a127020c0c41081fb05963dc21afcb6b0b8a0d7c4f08afd224a343c6ae87d709da2a5c5b183491c4617545ec8b6c86bf2dac5b3929b09e2388c1af4b678b8a2d9c57e91251a1e3fc46ae87d709ca07bc54b86a316c632246958e238bba2db2361c6c309ea13f45f44e1386a2026c0bc4dfd8d1e06fc0034def8b8a343a6f3c5dd17b114260df93790a121ce26f0cdd706410a86806814b04ee0a826eac4eb225d2ee63cc87a3177136fe1648a5e9b5b36b43494be189ce13b45f049fb89ca27ea6d5c0bd209d291e05f80cf038528ce5198a469b3f422c7474a3383f228ca6bbc2270b562f4a6b7c05107a933fe1a88cfe9ac346ec14340e5990a0392432c6210c4a21925bcc19f2579206640c8b7891a320644684b7790322dda2f6c8190bd90dfe40c837e8a1320642844499903212626acc81921e1354640c91c29a3f206468f44a19032128246fc81911bd0c7e40c831e9a93206494f4d47903235425aac81916a9351640c92a496b720645ad4ccd90323332383c8190e0d23ae40c88ea8653206419446179032185a16cc81905b1225640c88949a8720648d244279032109a6a0c8191dd5127640c849c9a7f20649d14d3d90324c42650c819194134ee40c92749a73206482b4d379032486a069c81901a500d640c80349a6b20648054d33a18e1e92698c1af285d1e3e365908f1d664e040f7811119124bcc15d878e9a5f11740504d2d9032026c9798bbd199a05ea695c2bb210d34562ea8e1699ff175404d828c97b31a8c2e28bd90bfd30c60748468823f0d2c618811e99d716a42b44cd58ab6189a4bcc1af12f12c761638a32876f1b349ff82e8875b093404d8b1d075a0edc92f4b1d90320d2c383803506722c7223fc81918c24a9c126847e998b06540b281c2998703ac67f4cc18c9a4c7429d4899913204ba657c11119e1328e347834f21f9086610b8218993f08d47324c97a11212cc1ba449f8696127a649c5d32061323e2e9904690631e6c3959029106120f6170883c99130d4404d85d5051d31f61a885d31bfd029e053806c986f30dc73c4c798c8a)) (q (ReplayFast.packedGroup 6 0x3e2c6848239256614cc0598380863f0c7c9bd89f509522d8a4fad37b16dd27564ea89f509da13944ff49f58c5217749b449d593aa4dec5b684a913e9275627689d493eb4dec5c1431f93ea12a418f49ff93fe12a45084a0d8c52194c31887d70e424d4c3518a9709da0d7c50e49ef8c9a1c849a9831f143628344f792d113e9286e31484ed152e330450d85db1439088e9a682231ac124f66f093e487c324f485683e1177d24f649d8d251279420e9a693c498ab0e040ef8532975f2ebc62a8bac8ad716a42b54a998b96173454c507b8b96173451a4b5d8c62449489787d116e62d742e58a3496e728f42e78a66941f283c5b950779a922dda83ac08100fa02dc06190aea0d72684201898a9f6309ac6fe4ec79f6224aa671c3bf19c608cc67b4a0f8592283a5dcc5c91d8d2ade5dc945a943f44f482b900c84f3013c13c44ff89fe0992507c2c5156d1c463888a1f09ca283a388c4ed09ce305a1e0c3c10e2140ae75f92b290334adc40c4fb19246129c48f4ec7858a13825c4c4f320551cce5c487329bd717249af4ce78b7a339a6b5cfbb1d8e3ec2000cd6b1bd600027a2cf45067d269630689a4a0cf24d427388fa9b0b36145e3505fa27a415c13b5059922213ac4d45057819a09448265055a1060ba2827c33d06ce413619e819f0685412e2ee89b49c9b393421e4e2781a2389a823d095050d39ae73583f7194d40d6345866c9cbf13ac607497992f2258a4d2c62b1cbd25b64d2896c876318e41d8502982da10f280ed3bd09b53e3e8c588d89f0711442344d2187ee203a59fcb3f19152d0e2618d209027204c5a1490d842e24327aecf5d12552cfe59f8235162d3dfe2768b5c9ebb355c4944f1d9e3a3f127a2cc85062d3c1e4cb84fd134131e624486ef1a692fe65fc892a98271a3463c43a38746304a670cce307e63382638cc712852336c11b8f1698e33d146388f068b0b37e42c2903699cb3d746724f619f0a3e0c1fa8cf29ebb3d741fa8f6099f702f406681c4876b0ed483382d68b0b16141da4c5798ae516a0dbc0dd036d204e4098cfa9e5b128c1fc83f724ca08e47964f7b88a214da78ed4451a11379607792589abf16dc6f2835e9997126c7de4c1398263eb2663c227115d304e68283f51f6d30168378dcc94d3333c6638cca904f209c254881c94071bbc1e68a6893eb30142738a02903320640ec49ef9826282a452c8a51e3a13b44f78d5f13e93dd627484e509da285a78ecbad173e357c5da48198dde0f342e88b0b1c5a013c40c9091001917a629f85e91ef6124c2ba4ac98952264234fc69f09da3e3a4e4c9c909da13944e549c99392139c56448418ce6450c16181f3108139ce23b82f385e60eac26f4a0789ce139450349bf937e139c53a48dfa60e126446f4df3847221224f1cf1d13c613944f24d418bba1c1a4f3c9e709ce2e1a510c5bf0b822dd24eac4e514392716040807d26c925ce74a89c492a707641e6909104022062482c69108b923d629c856c83d714f47d781eb28b51f1e274912e8e234afc5cd8df3053e1c42399cc3f09ce2882368c64b0b511a7e4ea84e513b11a6e2d48b2488eb14f42a98e730d3d0eee2de876c873f1744a2b856e85e711dc47a9298802b00544a980f99efe25fa00ac01512a6255c2548954802b005407c863712a6193c3e887210e56128c85985c31fee41fc9c081ef0222216c850862905e612a44c18b5713190bce4b98b5712ed00564a9801505e50c1618290a509ce2612182c90916ae2412179c63709461b44254890305e625ea00ac0f912a60054050895e802b18dc32787d10e561c8425186291d1a00544a5898727022d5c08890a11335005631b864f0e42128c31480151f5e250c1de8b5725be251a179c4a30b7e3ebc89783bd09ce4b7c4bb84a9131903e61dd8f7512a5005631b864f0fa21cac9c0907f008e1f3c39982e1060a431c31485bf0a7a4afc7d781f101f24dec3e382f31a82139c1cf869b002a11d43a784a907893dd67ba8ff7928212a44a24f758c6e193c3e8879b09460b84678811109220ef45cb895f079a275c6a08e51930612a44b949d7920e12a4481495f9ca22642368c6370c9e1f4439589910b7e3ebc1de849125be04449c089d71eea2cd21ddc3bb12bd03e6023864f0fa2431c314853d257e3ebc0f887c701f20e7c368931292bf18dc4a9864f0fae1a8c4af8e4506be25924afc96700b9254e4a9895f12a625bc49486370c9a1f3c39987d10e563fdc4a7500194d62d5c53c4ff786aa3fda74ac1f71d65254e74a89532002245a805c5d51bcd400616483ea9d2b18dc32687d70b7a3a527fbc6371d661a84119932495570b145554ff59c8a009a7f2c11b023235227f1c1d9170a046c08c86ef1a9128c65188b4b03ea2a1a7f0c5bd10d93b1e1fa8d0883d707bc1de81ea9cc313a49bd48fd9d8e23f2723cd35049a4fa2502ce6114092be61638af892d7242c723896a9df70ecc2444d418c5a429223fd38908fd17de06b85f68c6716f43194d258b7a34925e8cbd11a81348e2e2944c828700c40a14bd18a8e3bea54fc077153d0c8e23c8bd082470c8c091484980b6438a383c5bd1a4514060c685008b231c1c42442a9855216427ebc0e123b506d607081b49ce3069c73841758b9605d26aac5c51aa9128686284a09a8b49fc6a24fcd8c7e357a7e5c5c50b7a) (q (ReplayFast.packedGroup 6 0x172c6ae864c824303dc03880a31286245449691250fa21e6c31881f5106a132409085390c962c8c2d58649058a2efc7cc914481ef028c03891250fa21c64185845f0a6a3a344a580f708121dd207bd1250fa21cac39080710c9618a407b8a6716ae408c53b40f785f216ac07b45358c9218c4746912f14124bdc74881491445117e56691250fae1a8c1af8af48617028c038830b08be01c474691250fa21c6417c85350eea10245968b6f168d14d632580710b4e3a3489287d70d461f44395853b0a6a03de0df834f029a0da40f98c1b05ee3b2407b811102ee321466e913f1cc514ee89287d70d462d3c3ee8b2c88bf01c4051830b224a1f4438c86311d1a44bc4e089dd081307cc97b824108110c2e89287d70d462bcc3ee8acc81470c2c03886290a76117c05191250fa2229451d8a351cc228ba22fc071061614ec3218d5d128618c429d91250fa21cac22f8d5d0f8e2522321c071061614ec89287d10e56117c3218fa11515190e038830b0a7644943e8872b08be18c43e38c4d1fe22a3a29dc775224a1f4439586430a762b32321d1250fa21cac31886430b9e1f1c6268b471d662e42321caeb09d223d2185c64300e2192c19589f50615190e32589ff12ce01c4325864303ea0cac76d8f2892cf192c4ff91250fa21cac038893908be193247ace8d1a1d22966ae8a0d14991e265328b5c8eeb29f453384e916b91a6e6878fa11fb914ee59689f716e90c2e05191250fa214ec489830b14923dfc4dc464d9f42343c4e384ed1515190e29d85e98b7638e229dcd7d1a1d14d671f8a8288bf173454c85cb1d2a2a2a051d07b16e501c632580a3025a0bac22f854500e241d46a683cb112a19242a2832f198e3a72168c54500e20f2c6a68bc505a1117e175812d01463afc29a84a30c960cbc324854505ca4c144578827044e3a7469a86310922046c22f45358a76028c17586490c9604b4197854505ca22bc59c83530ca61f6c3a387210c52355c75f85350fa6400229dc2eb014619242a282e51c4514d65db8b5717990bce8a991590a6d0bae32582f3025a0bac2e98021252a2d8c1e983cb091b1a6c04742eb81460bcc09686310c9e1f5c3e787a90d46403c29a86311d7e0b941a582eb225e193c3e78775201e1f5c35187211d7e18a43268353067a090424685dd13623f442f48bf6891b1234321853b152e4702350c2e514c20cfa326d2e91a3632346d18af90d4117a63eb86a30bfe1f3c3ba900f0fa2431c29d8643175e077c7e882c715c914d631885e9216614d42f882e88447088c75145e992ce12a432645358a6a2e845d485e9174d0bce17987890c62117a3c4c5c70b7a302c2548be487d730743c88c1485e72f0c0518631025a194c3e890c70f9e403c3eb86a30f520bcc95989ef11ea22941f587890b264e6a1f5c7cf201e1f448638f271aae0fac1208353058e0b946038ace91eb38fc61142f39786194c3e787750fae1ea42de8ec11d7e16ec6058be5175a0f7465b82f311e92f0e32987d70d46171c95984ed26de17f42ee8a2885e711dc1a483d307960bcc823833909412f067078bfc975b190c5f249d7829239ca321cc23182a190c6054535895214d2326d009126514d65e085351c7d117e728845f13ad15ae2de85c7181514d62e38bac87c3089c19043798c423f9424743778c420de2143d2f71d224d3429a412d825a128c143837709560e5673d873886ef04b425590d506ed0e0e2de93ee850f15ac051864b06ee174c1a68287051e0e54a2c80810a8a30f488e4377825a42cc72885cf1a2e275a10ac48b16f23842096c21506ee04b2168c2e71d3904b66f2812c842b04b405182150a8a0e0c168807124f2174c1a6828d010215140388d4d183d0e0e0518bc3042b04b4051864b0706174c1a682d11c1a16a493c83d31f2a0a3430d8081042a35221c1c0a307060b941a3835d25ee0f647a243838c6219343e7900f0fa2431c051812d07060b948158ebf07c2315229acdd7062d04b6051812d0a8a14d42e9834d050e0a3c0389363187b014460fc3cb178b0934695453581462f0c09642e785ce14d25e1c64905ca0d7497b8e9107b2317c7f3412d825a15ae051846506ba37f2096c0a30c9604b41cac5d3069a2f0c147412d81460e54325812c872b11941a380a30c621a3c3258ebf05ca0d747489083072a3214190861b0ad60f4c4f78149023a14c48504bc39786186c2d48f94825b0d1c1ae8765025a186c6754bc3a5ee09342e98215068e2c241ae82e51d4624f483b80511c19283660f8a488147028c00a8a0d06ef174c1a78376941b028c5068026970713a49644b6f89d2343a1bbd03121ce2d8c1e583d3011e093414383771a89023e6a18617006a121c0474b6d9a9a3c2a5b1c0711fca2f0a50dc1451ce5283605180150c9627fe19589f59bca328a4eac94f0b7a0d3c34781bf15b90e06347864b0bba0cac5e2431f8b8e1812051c0a308c90c167928d0504723e1a051c0150d1e502c6f28305002a128c051864b06560e0418f92df0abe38e218fcebf13aa0c7a1c0cdb31e523e2c684825b047230f2182c01521aa379475f864b065600541c083051e5251647c58d09025a08e41a98f5c860b3afc00a868f0c960cac1a38e39072e157c182853125bd0c1632987d10e4218a450692b3060a26221c0c6530fae1a8c32585a91e52) (ReplayFast.packedGroup 6 0x19a42488677002e3812061c0c5018601fc312861d03961a2c259866d0bea219485880ae8397030405b81ca94c308040ff803494a70c94323832e9483018403d844121f528ce29d8b4b162a07cc55840078d1a001a409c5a11f2917b62f6848e83eb07d4519480187da204a326c64d1b611e0629e90170f021e1c4004a3d89ca39923bdc68f23c90a0e2bb877b2701013e0278c7b1ece0a0c8224a3b8b024cc2518cb8500e128be265807093ff1b4c3a8849b088e440c1eb43bf858a0b24497423393fe0efc517823319c6125c6534a2f99b2125c65243bf877e08e411b8e5693ff27fc24b8e59193e32a2513cdc3131d288e5118a37058e294a511c2c9155528364bf881f12f507b6019854d03da45d4380490d81a245ea47fc90d11fd2826701882d0509281e9e98dcc8297415c0a5913c940b291c3c649ff99c63c524fac647206927be01883ec85d70bac2b7c3cd0add27ae7f7893e8f1318743c446c39e9a111c7a945f18a0e0b4c2f886c31f91279e31a8e4e93bf168433549dd85920b1c51e49d392260b1c48c42e7849a0b9a22fc4f508bd2736592803504022f424e3c5d304020f4c70649c18c42353469a44a7894e11ba4dfcef10c4d0ece908845507da0ecc26c49b98c8e20d24dbcd330b6926c623b89b091d71034475439f879a0e7a4d8cfdb197125ce2e485e112e526962e48973a6aa4fda4b3c4f70a3b14749768db091eb3a041bc433f8ab60de2083c2e5020e0cfa1e4c3c907a22252475c47d0b1e1362452c4ed25910a1e1ae82870c922bf241ac68b271907d60fb81f5151100de1ed80370e0d207e2ee8ab68fb339547d381f515191f2e54d90bb26860c6c066812e8f8f393423243179aaa24a2095c64702560c5a363c1f715150eb61d6891303ee24b2018c13d0d8d006e017801b006234aa072c7ed01c9048e172835d02463a423c9c13d0645105675384148f23177460147898c42189445747759c3e23aa381caef0c2e0f3c08d84908d37013c0064697a0b60fa421e464da1fe348a1b0cf7506c1177e23b901c8b3b23e42738920875b07e4a1b4361875a0d8472f453b8a9e28c2012c24d0049120e1138a9a870f00540c9c0a3032614ec2ea8ec5090616741de80a3032614ec2ea8631070e32240f7902c8b3b028c24181930a7619345de44838326028c29d91250fa21e6c1a790ef25e6177c088811909060ef41e38b97006a253c2ce81ef049a33fa241c0a3032614ec32592f3177a394c24192a88c9b11346e64643886a3b122efc11b14dd064e00181ef202a000c0f785c50c62064a2d3c0331ad9154610280028147005489285510a760d343eb900b0145154689287d10e56153c4a785510b4e177c74a85c51a1e13ac54045df972a3f2c2758d0e8b4f14ec1a680a30baa410a2a8c9eb129e44943e8872b12e514ee2a792a1224a1f5c351886d0a7244943e8872b129e2a8c74a8a408a7344943e8879b1aba253c29e945b061718c42ee830a8a17279c275850a8a6726fc27590f48a5314a427184e7139914a657084eb1395142e27189e488bf13dc50840a3814607c607b81ef2029028e2e280a315fe18dc07b81ef0327409429e894e8147172c07b81ef014613b407b81ef0b9644943e8879b0ab20f0c7f889d281ef03dc038845e81ef01c46be850b000601c434b853312863fc40f891250fa2343c6ae87cf201e1f5c35190c70c623a6c40f902127de4ba415882cb01ee064c2944533a24a1f5c3518fe1176d142e29d82e50b96169c27685330a72142c74f8f2a8a1705ac74f8a29224a19243e8850b1c4514e62e58ff109da0f0c20d85511a822802299c4ed0b961a7c89287d10f36177c0b585530a6614e43248e228bbf0f0c4e945a78b96343a29dc003002914d62f087028a672cbc27689de87d7122c5bc8ebb09110eb67ba8a04872b0f3463c438186a234b2173c54d05cd0d862718a068617170c59e42cf8b8e3bfa13fc5bd15b9088605b8b5a824f02041d640f78b7a177a043cdad2141017616280868007017407b91250fa21e6c1858003069a01c434b812704fe14cc0fb945b0ab208841de811117824aec1f5427fa24a1f5c351886d224a1f643c9827f059e2f048bb879123290b3e747929b09e236d48bb84a325bd09fe89287d10f362a0484e81f70ab208841de8111091e4aec3128c3500de310a093d1250f9e403c4d683a509e24a6c6bc405d81ee000c03893790d1e192c9e584090b5601741c0832b059e09fc1ca81271662121c1b087cb1ad50e066fe8ca306ba0caa07bc0f707021714687869b14c90e063188071183244bc038869681ef0c2c00180710d2e0e0407b4533a24a1f5c351886d14d50e0689287d70d463e84687886d0a6503de34b91250f9e403c3e890c7069a14d461083811a1e4bdc07b8a088a6b0d3422f8697224a1f3c80787d1218e28242768a2707023c14793445f8c621a5c89744098d1e4f2c1ae8fb125ed0c2e03891250fae1a8c4a78cc910d904861af894e81ef090479340a3934a44ba001c0f701460484038830b0006009a185c0030f123a3434d40039aba44943e8830b1d1a102451a81f704420d7497b81111bfa000c5984409869e35744898d5d224a1f443cd909d03ee08842ac8111077a0f0c95d848f157a2aec312806e861735741858a351d1a1932185cd5d0b960c2c68b89b68617)))) (q (q (ReplayFast.packedGroup 6 0x38bc353825b1ea6112c0c386be84b7035407780e91b1e03b476687091e96337c01c83f91c5e096c35486b51e8202f40468eab02a217dc0448f3f04a64a32046c6a90d6a1a9c3848f4b01de3d0414c8cdf00b603a46c7803900ea03b476680d5059a3f5c35f8f490306399c046841d1e9e31440a685f70d5d023604682570d5f0ce479f42cd817602f405b8449088a3d347a793bf09aa0b64839425b8d5e1c9c35486b50d563d0414c8cdf00b6147c7818059008646fc12d8e09083a05340a882cd1e9e3aac0d580ff196a1aec2258f528e1303bc7a0829919be016c0748d8f007201d40768ecd01aa0fa47a684490e123d441fb8e2f0d4e1afc3c0c18103063aac6428e668e130fa47a6844901de3d0414c8cdf00b603a46c7803900ea03b476680d50f021b0435a87bf1092081e02b86510ac61c24103825316fe121c70447bf80ea337c01c851f10911e060768ecd030e3d4c29183448e130f5424384191196382237ec62b25cd00de29e8036879316841e446c78cce3e5a2a4c1a50b1d0f262e886471b7615141e883c90c4e2ddc2a486fc858707cc16186730f761f0c38c872b0e8e099460d82f722860b8c1c646238c8a19a210dc21b1b723c222fec5dd0acf16f49b045598c5a443c10e867503520aec39892f31a32322229dc32f0f11108634784208a4f18ec2ee8e408a2f10ac81c80ab08ca3e9470a93c125b9141606e90d6899f3f246658e7e856f160c15b9342846708cc63844bb94da2ccc0f98ad2894f13dc253447189ee38c43e042a3873a10741518b7d0115100e2288b5087c3007491f43a780f248aa1bec4b70a0d0ca677782028603046c69a42838c520a0a16bc6451cb90a162e493f6850719d47af912e84ab0b7c6034007837e1a2c39c8e7d08a2396c8c38007065205140748ee4847719144ef41f58a8a16843228bd310d6034415b906d1b79017602e8b1a83db07bc001412d858a085c7e789f680bb017412a823b004e07d45d081bf0d1a04b45f681ed17d618b45f78efd08422d945ef8a3d17ce501c088828314bd0956096825517d901764fe812d17da17843e281ed17d618b452f823b15762ee40f989a500ba2fc427584e717be2fa45f383cd06f908ee0968bed03ea2e8411d868d04ab2fc46928bee847707b45f585d303ea41c45d041f5825a2fb42f0812d17da07d41a98dd314bd07d60fa84c516ca0b945f785bd025a2fb43e2862d04761fdc3b9868109e209543dd90c71906100425d929d17cd095609680b317d908ee0968bed0f561a8c06382e90482301c55d420d85ca420c35041f59b7e07d40f68beb0c5a3d0c55d85d306922fbc0968bed0a7e1f1406386330b7a1ed43d58bf126c21d1c3fb83730d0237fc28b8be883eb04b43e281ed17d609040fa8bb106a60d545b282e5180e3da20fac24103de0aec12a8abb0ba60832096cb1b025a2fac0f6ca5f03ee35545f741cb85ca301a096c12d0b7a2fba096c1cb0b422fc464d812d0bb217f20e5c54503da2aec2e98b250ace072c4588e9c83db297c0e585c9163618b4324812d0bb20b140f98bbf17e210b45d082e51f3e2f7c02e89fd069607b474592ff203d07b6274908917d1072e09685d916ca072c55d85c914be0b1458d89f70f7e1cba0e5cb65039616845f88c750fa21cac0f681ef1d662c6a0f6c1cb0b4228bc5f841cb8ba62d942a2812d1f2a159c59281ef163641fc5f88645269e3baa096ca5f03962e845f78b1b03da0b1455d81f516ca04b48518bea825b2d9411d8bf116362da4265812c8477174c2a286451b7a16844098dbb0b2e21ac06891fe83eb2e842de8b1b0bba07d45f5842d099e2fc20fac1f71e0a2ada0f6c1cb17422fbc2de8b1b03da17741c185ff17e21eec216879b1b5e2faa0f6cbef0b7a2c6c0f685dd070617fc5f887bb0c8a1e6c6d78beb0a8a448a0f6cb6503962e8458d820f1c060b845f785bd0bba0e0c0f685ff17e20d4c3dd87bd0f361cac3848a851b5e27dc11d862317d62aec0f7881283db18f4282830083972fbc164838317e219142ee82c916360da42de85ff0f761ee43cd900f1b5e378c5f58b651b7a168417282d7121a3e8a0ccc9dd0ab1030e06184770c3a072c0e382b9148e1a2c259866d09221e3481e82d9079e1f9c0cc8d35064a189430e83e08397072c24884b3140d072e06186250396243416a8cc31942301a0e5c2850396030c23c862503ea34d41ea83a7140e06e416c8461044a07b21d3c1dd27320812142c6250c3a2d9a0fac1cb0902015c1e783bd08ee189423881f506a20a140bd8241026e149c20186c70a7607dc4b78969074e2592363c921123a1e044944403935a261c4cd84031abd14ee0fb8a0d05921b1a293c9431296251c3c0894e83eb06a40fa85270a7628cc363453b9d1a14ec2acca59058a2ac229dc62b0a7615643c388dd058a4fec54b8a5091bb2aa45ab8aac8d8f334c78a83f71e2d149e74685270d9a0dbc1b9942f146e28e41a989dd146a13f4604862b09ca2372293ce8d0e821e6c293862b0ab21f643b684e514921b1c51a4a4983f24e2c524452793ba149c4c341f59d1a07d455f8ba517c62fd459086cd09ca18b48f541f58c5607d42ac87a10f0e1d1c5328b9f152e2e8a532d42f163a0dca0e5c0c30c3a168484481cb0902071c6dd85d3004d072e23c861d0c4216845e9847b0c4a) (ReplayFast.packedGroup 6 0x148c2278ecd1ea6061c0588f4f08860e7420e81511d5601fc0f381b7033e1d8c3b486ab0d7a05b4364419f86d23d3c0228405096e09dc0cf8f4906d62b2c7a041e781ae00e40a88eab00fe10740c3805b00861bdc37a86f30d561ad499d816d8fca1f7c14882bd01a6099c7a0415182a20a8a058d05b009d022e0218131009e14bc22780e7252900f60218131008a337c91e82590baa022c781803d0a62148c217888b1d9a3d4c7a7827d04e603740c3844300f63d0479f82931be5022e0988043008a096491e85d50502222a027c08d026214c476685231ea6061c66f80dd0d863d34030851307ea00fc03686a70d5a1aac4ff86f91cce06dc907881b1e920d5c87d4045809e3d2c0228d8f02da3b340b48eab030205cc098814d0a26010c66f803f01ba06cc37b86ab00da0fe49ca8f51089e2b64234404f808a363c0b68ecd02d23aac0c08173009a053409883e919be3d3428980dd03661bdc37c86ab009e3c0c39281e707ee3d047a888531115013e3ce84370afe09bc0278f411e7e1b0c3ac404581163aac0588ecd19be01147a58131040e121c7a8420780fe035c0a6851300860fa47a683f70e461aa435686b50df206cc62981851ea63d24228837f1a6e03ee79f85f71e81022e0588ecd19be00e406b80451e960214098814d0a26010c09b869902f21bd433c86b5011610642438f830a6d02c60228f4b029a04c40b28eab040e062429585311ea63d4457b86d50dc23c3425b84c320723d3a022c04500b3035c66f4045826201647a880b11cce01141de814d0a26010c66f85311d9a0bbc37b86f50d561ad4391808b272a106499640b180b23d44098814d0a2603f48ac8f5319be14c4766818703661bdc355826d0e45016602c8e670162337c75581310a260fe439186ad0df21a648a98ecc816305340b28ecd01623d341f980fb083210747a78cdf055a3d4c26a8e0681f701142f18cde8163059476680591cce01140a681310a260f8c20c808b0d721be40d98185241e3d2202cc045029a04c428980b1092e12547a68f5300b2059476682ef0dea1ad40458419083a4efc7a740599d5603ec0c4845b026201140a6851300b2022c35986b90dbe1be409d82ef096e472c7664059883a0162058c13109461424022814d04ae1d5c35c80b101163d34224c41907c7113c1efc04308d1095e0a681310a2641a437c860705de3aac0b28ecc81630e6c1f980450a261c541f183df18b23d4c2b880b108923d3c2958f571d9a32f412987371e82095c2fc8f3e8bc71c8c06b9238824b0a4406940118ea21b4c1ef8011024915264bc89028963124c24b8f5322ba399a1d1c5070be5097681384b0826311942f181311e9a2bbc81b41318bc62bbc7a881311e964b7c1d1413182623b342f18f5108563d3c1d0825d19be0fdc15785491ea514361fb869c84bb10ac7a781311d9a178c7a884191cce09741fb8cde84bb125c1d082af18b223147a98757096e114428690690342181c75541318bc604c412e84350ca219f235fc3f7092e1a7680287228ca3010ca0b819503364a642f9425d9ea23d2c96f903d04ba454c7a98eab1cce125447287148bc710642438cdf1e9600fc2f186511e9a4e54a12874f0d621c8c0368d8f01be492c7a04651889e37322f1cf4b19be010c3288ecc874740dc7a683f300ba125c2498e671ea6069481d41318832010c2f18ecd0d3a3d44098842b19be3d3c1d1903f1e990e8e02183f707420abc8288f528263122430e862502061e240988e671ea22d9c7a683a312e91a76021848719be3d2c328c651207e4e52328c0dd007e01b4354874b284a0f147a68399206d17ce2968f528bc7178c243842b1ea23d3c829848509b23d4c12e8eab098626644bb84a51319178e33b8dcd089a40a483741c59e6e07122c0c3e91e99111608e810309110b362f18f5684db121c7a58039272a416c81b8c851e9e04f4755814d0545096e2b185a4840f454c733408d890e3d2a02cd05b1e9d010e06a80ef01d203b47a08d8f1d9a337c03a803900b602347ab804303ce01b43f28f0304b602e43288a9100b23d349ca82070ac609b435a85ab1e7e145c1498f4f08821b0202cc08d1eae03bc7a08cdf01d2363c02187e514761942021c08d1eae337c0768ecd01d2363c0778f41017e02f402180b91ea2016470482cd1eaa16042f942cd890e4e5205cc3f907ee3d2c7aa80b91e99096e0c3825b1ea63d441fc83f705663d2a021c0ed1d9a1e0402142b3a4163d32021c0ef1e8203a46c78cdf011a3d5c35486b500861ab437c80ed1d9a319c20c84650b8e144c658815b26d10a6635d8eaa80874464021825304ae0a6478140598d521ad40ab805916fe17dc781825305330acc79f425b830e06147a987cd1e91023666f80e91b1e00e406a870904b64e54036825b1e9a11241668f5301de3d0414c8cdf00b603a46c7807501da3b3406a86a7011a1afc0c08eaa84b7096c7a882cd1ea61c247a580ef1e820a6466f805b01d2363c01c80ed1d9a02fc05d906d230a416c1cc84b71e9e111420e869d080a3aac3b4808d0d7a1f94162926a859b03b4766818701d2363c66f844b01aa03bc7a082990e123d2c02d8cb50d560b349ca87bf206e416c7a7926904a642da166c72319bd096e3848f4b01de3d0414c8cdf00b603a46c7803900ea03b476680d507f2)) (q (ReplayFast.packedGroup 6 0x29c55240119cce10647a680110082363a024c52b111d010666f803d1e9e010435f8f50808300b49248ecc8023399c20c803d1e9e3d34220802d1d9a00e4704870d02ce3aac0c480411e82337c01d80df002249247a8401187ee125c03680110d4d0106386805110a605c201fc43901ce4b12016c0391c12013c7a58049008200f47a7803f1d5603d40a784c3005a045a01fc06300ce00fc733851300b200e4704804f1e96012401e8f4f0082110c0c384f100f6337c02d850521f605343558dd700da13649ca847d206d00fe01f80670a5e144c02c80391c12013c7a58049007a3d3c0208443030e01ec02180f31ee202ac875814d1b1e126c7a69037003e027c22e809c80cf016401e8f4f009e3d2c1ce80391c1201240208443030e01ec021846508da10642278f4d00c2018c87d874d272a0f1201fcf51009e3d2c01e8f4f008201ec221818700b200fc66f402d8eba00b202cccdf009e00e47a5804100b23d34913903680b302a4148803d1e9e110c933857124c20b32027c041030e00e4704804f00ce399c0448b610dae41a437b86ad01620a4405481b106d2337c02c806a816301040338e67011200e470480f3007a3d3c221818700f6018c875408989361602033c04f007a3d3c0208443030e01ec66f805b01ba019c755807f033a3d5405a8f5107d202c47a684b70742375c04485051482144c279875507ce15c42d48661017316bc23240b581ba016c01e8f4f0082110c0c3807b008614640b681250a0902c61f48f4d00ce3aac058803d1e9e337c06e805b009e0104221818700f6141436085130ec21d4c20c846481630674044c07f00860a4406984531eae0a9414f86af1e91019e66f80dd0072382402d804f007a3d3c0208443030e01ec261858b005a1b9436f80b50de60a440d8836900b30afc9218f40809f00e4704814d02ae1c346c74041807a3d3c7a9804108823d34044920b1e9501060208f5700b23d4402780b919bd013e0208f5700ce3d240c280591ea23d4c01e8f4f00f600e4704804319be00ec06e8e2f01f61aa43568297053a1ad437c8f4111a2013c0d08d8f1d5609a40a782a70f3a3d2a027c185007238240ab8b7f009e06c41298f4106d21cda020c0671e92061401e8f4f00f600e470482a50162363c02080d90206337c07dc05b01f5040e0448f4b00b23d447a98cdf07ee0aca07dd0c11c5d02c60448f4b1ea6010c228879d0e1a10dc1a880e7208a119a055c41d0719022602c80391d0900fe02d83f901ba430401f406780b23d447a9803d1e9e00e47048043034e114469e8f3f00ce3d2c024839d19be016c1fc80dd007e1aa4355874b078a10746c7807d1a723d5c1d3818103063aac733810517fe48da033ccdf00b23d4403383f70b01019e06e80391c1200ec7a981a70086114469e8f3f1c5e1aa435a80671b1e055c04485f704a63d04155925480cf1a9c88881a70086114469e8f3f007a01f43ce8d390806094c9c98291048d016602c8f5280c7037466f40598086018a01ed05b00b2363c01e8ecd007238240ab80ab1e960124081841919be4e542f14059885e040a01ec03d008601646c7844d085e04c202cc0ab00b2416c9ca4059807202ac70480591d56054c66f8f4b0092178c20c815080b301d401e80391c12011473380f300ce3d4c0c88ccd0522416c7a686c309360164875408b87ae126c36e875b243101160829154807b02c47a9808b1d5601146c78f510802010c66f818b01be3d04226842f027609e47a683f701f605347ff803c81f7124c38680f71e96097438a40b1807201146c7919909a200e4245408b811600e4850408b808a363c0458f53085e11347a88c3b27a2412420781671e963d341cc8ecd07e60aba045c4d50271011601c8e09010a010407d8ecd01b2055c0458f53008a3aac0588e671ee2144c19940b1a2563142022c0fb1d9a02c4367804481f73d4404180391c12337c06b905b1e9a0fdc391818d1d56054c15380fb011a3d2a0c6c401031a3d4c26a903c833f414c7a9408b807238247a880d9030e055c28c81b319221bdc7a587550115063666f80d7031504ee01c842f0275062e0c58f4e8157010c055418b99be010c0558f510072382401d8f4b07f201b4353875101171c54045416d8072382401d844d089e3d3c7a683f709264014036413ba142412207dc0391c12054c07a86a70d521b7c35a80fb0275054601c8e091d56054c66f80d700863d2c1538f51089a04c6298846a81f700e47048153008606340c58f531e92115c69f8ca101f5040e22683de808b00e4704814f01ea4c4c02240b18072382437191e2811b12dc81c408ba0b63d32027c0e1235101166488f4a807b00e470480f5088e124c28084b720723d2c38a90cd262500e60228f4d089e41b40228f4d007a00e477d403f807e38ba022c03d1e9600e47a880450262144c1f984890206013c73384971cd21ddc3a886d313fe31643038f5305323d3a027c03d007212240818f4b07363d441f991531d9a0abc8ac8f52807b00e47a8804507d23d343868d8f007a3d3c66f84b10a1900f61f48f4d00723d4466f83f719be01143868d8f07d23d3439186ad0df21de401c8f51008a04c42898e69095a399c24980fd22a63d4c35d8eab0d323b3201cc08d0116010c0988cdf007a363c01c80d700ea016c02785130a62) (q (ReplayFast.packedGroup 6 0x5a607a8d15125503d60308def1249018648f80f502d224ac48d89e70fae1a8c030868f12520d7c0ce891c80c305a448d832f123e24ac4f387d70f522fe44948f5d002a3f341a98061124d05a607a891f0c7605a448e85d109660f3496f8dbb1242249c13484fd1ff505a648f80f50b8e106431d868b096605a47fd89270c8a1684844416981ea13c427e83fb1242113494e40f5923e248c27b816901ea03643168103124e15142d08f9d04dd040e31d84f7020509be167891c84d316f449441699236248c252891e81eb3b1c49580d9124605a40f7826901ea2472134c92b01b2194c3e8872b04d109b60f7811103b201c2134c881079a4a8a098c13125bd099e4028a0884bb186c1bb422189da08820f3c68f03cd0126076804884b315342cd42578a8a204a127c6ef12a5091e2df847481fb03f4179423f8c4a287a11bcde905a108862e78428840f0c1c84141f58b924a5a0f3c0bb0441073e1ae92f7081237f40e5d097049e49520dbc5d11c7106c62d081f5216e174c59d419f869e4baa0cec5d1251d061e1708de318fe3a5c840844b030e1f220ccc2c9259106364a785dd033a2d1c29e818d03322caa0c6c18d0362067c68a8b4c833f06745a381b1031a0d34325819f0baa3de20cec19d0b7a06340db842d1eb22d320dbc1b10ba606340db8e17169906de5a4819d031a3c14319419d833a02445a6419d833a2d1c0d885d31c2e06320cec18d03262d340c6868d033a06348e981b0831b063423241b3995a1d9a0c6cb13031a2c1452682c910be253a0c6c94f0bba16f40d88b1303664fbc2ff81fd169a1eec3dc8353218e403c1a482e5067a09043d883fd031a2ae20d9c54b162506c60d98b13068e06c45a6868d17662a3c52682c5129e170c2ff87bb0f363efc5a391e508c906ce5d98a8f076e009c47e41b1929e2a3c8568a4c833f2d3459b86351656253c2ee819e833b2cac2ee819c833f171c439864e833b14f40ccc175163d0636448853d0a7e2d1c1e48b48831718b43c7415d831617340fc82c704ca18b40c682f702ae057432b418d8e621cac33a874102b61b320c5c1f90b9a18b438d871f0e3a423c3a282f70d9a056433a4189a7921a820c2c531140d060e1df89d2830324349164171858a07cc11f8c1a82db17140fb82f482d301c425a885a82a333cc3338cfc829f0b2430241478c9235da09dc3c30b9607dc7128e94827317845ea413188ee137c2188e7282534b742598692824b507c52e41219dee3bcc1fa8cce822f177423841098c5a26840698473171104162de89b481eb171c38240db89223c3c01340d980c62544048c0db00c62544318864f0f9e403c02d894b079a17447068ff701b2024407a8947128a1a144a740f588ee136c95d8fdb1c21024603189510c62193c3e7900f09e20e944a74063928a18ec082894b00c603d44a48e0b01222532082c94f0b8a251431d85dd0a7a0dc438384f116d6168a048c0910207259c3398ffa81b3036448a40fb869637fc01340f58c8a168484490631286252404884e9128a2ecc23840638d1612cc031894d01e716843114063928a18ec408806315de3d1c42d847b08ee29842d1892d0b923fea031c9450c76250c2e38ffb09e2168c1fd84771b51016e3258951129e14f42df838700c644943e887cf218e403c2ee805a80c7254431880631259039e1a48ec281b7036c4a040df80a6111206dc0df0fae1a8c06d40df93ce251206dc1211285036672286db1259035e30e862508f61f2a069d06b136902d6029924081632b5c2b440ab85ca24f2054c53f0b8226dc2ba40a78a8e15b204fc4ed0b9e1b2a04ec98b1c662442045cf9b1eca3a4c77b8fd51be23472044cbff1f6901161d6804480db2bbc6ec40378bba00da035cf9d079a1bbc1bc403f82f20a54074803e80d3036406d8ede803f174471c8e9106ba05240a3801f11d6128200fc01f173a27342a285a880cf013407f81690239018e4a78f63122901863248bd880b71a0c2da83530482072a02ccd0b046e3e32028cbdd1a15013e31680688087176c1648c5c80830d545d8403d85aa08140208043009e01446ae803d058e0b1452240518082010c2e2804f00a2081416a832f1e220b247f88a8680a33fc4516404f875a010a022c939129607cc492404383320b5419785ab1f15010616a8205141e27ac01ec32f1e2100ee784830f1f4634a411c8f3c80732d642bb8bcc805b244c7458918802300b476680390022067a01cc04100763d2c66f802d1d9a010c1fc916b1ea10046008804120da007c01c8e0919be00b47668043007a22e439180df1b1e3d0401f817124423c7a01ec05d007a3d3c221804500763d2c1ce86a70e9213f4202404588920042020c44f002100ee1f48011805a3b3400881970082455402281090a6200ea020c02d1d9a00440cb803902661e24245403ba03a0e8a008ce671e9a00f47a780391c12337c01d804f0022010462c4011809e00e47048cdf0076004473380f3007a3d3c7a683a1088201840168ecd00f60fdc7a881291eae01447a9819107ae481436a86dd039e1d843ad840707ce4e4c2f590eb01be035c7a08d8f04d2425a028c02d20a63b32027ce671e9a00b4766849b033d004601c8e091cce03cc01e8f4f1e9a11040168ecd008610640088f4b272a022c0248f5280831d5c3ad90690d62) (ReplayFast.packedGroup 6 0x401c09f8f6d23021ce455c8f6a810f019484f8571010e401c40582b51509021e84f8b01042e15c42d2805d033e157c6fc816a80cb0364346806501f2021c9c0872f0e521a8c8078d1b06a6178430182bb068e0e42032c171077a03e4032909f12ba427c346866d02e2304c08185090ce218742af856307a6146c7a393af023a00bc116819c820703e484f824712aa040c4ad4247a13e255a0f5c43508c906766f2827882e712e414241718d1a30020b5cce519c20fe41fb8f5a81f31a34336861d01f21222027c5c9009d051e170816c81f3051c07c80d90d1a19c4609909f208216942b1816b172629fc5fd817115d905ae346867118261694193868d182641040a380d90c5a021c336861d213e05cc56089551236172417082c521262e0c0b541738d1a19c42b1814701b218b4336861d1826427c0b98b8114e62b6c0b8c2e103e605c479083f71e4905ce25284f7059e05ac5878f471d9505ae275902f1e8e282a0a3c68d069a4b5c34686711826169207cc68d0cda187428480f9069a406c86a83ea81f31a34336861d091219c428d850900aa0474017820b1826427c116818b0a3e09cc6f240878d1a19b40888374806300c4836405b94a64222025c0f9009616f4687404b8096016c07c84a308ee4b7c7a383bd00363a7c564405b8096128c0ce80868097012c0b984a3010e2bbc0a383bd110a016c6ae90b2828f128c0438173003612a41c388270e062bbc2a786730c9605ac4c98be1028d05ce25184ab010e012c4af864b0dde0a0499c83cd02e63d1c6a381db0d1e14ec00a404b80961394728404b894612ac043864b009639bc00a404b810e012c15186310c9e1f44863879b0ce6267c0f5821b2165012e1518631133e3ebc32787d10f3618a425187cf048e1e6ca2d804b218e086c06c8829130a0b8c20d83c0854712ac04382a30c62193c3eb86a3104e128c14082a709122de41e585650ac6185c7628b25054a42ca153c82709460a0423c847b14c242cc0e782a5a01225a2151c97b095230a2043cb8b010e267c273890e810f128c04392df05460a942548c39142a0f342768c0a854b25ec50083cd1e690a8e251808725be0ef485081110ce618c489287d10f36154c30a8cf1129d021e25185dd0b62021a14fc91b058a2a9a14ecf090315090e1218233144d0a6647d892f035e24da14bc111049d0a5627584a6820712940814293a8b6253a148cc630915074e14981d3262d095631c8ffb0ce6147206fc3cd1032037c42d417395de17441e684911c5a05cc8f2421b9f7e062a0d8c2c9063d010e2de804282172634273890680770a5406c401b92fe00ec4aa85dd0316006c49882850f761cac4fb80d8807717740c5801b12620b142de8291050a1eec3cd87190e56431c7df897b007625f42d0842d12c60b546358deb01b207cc60d82c304ca185420f403b803624c40c582850f861d1c3dd90c70e320a44063824102460b944b192fd06a60cf406c834b0c5a240c4208dea8037006c01d85d31d420a42058c1b104ad00ee06c8291031625ec6d787a10e62048c74a89548037062c4b1801b12f6177414b401b8692006c14885a112fa258c2de818b0592176c2ff87bb218e320c20080d9007607bc3e18747285e14fc2da82410ba64b5c6ff828d0cc619842a4886f0be100ee2ed853f0b7a258c0c582c90bfe1eec86385b504821cac0fe82f106a6095200dc18b12c60b242de8291003625f429f85db0bfe1eec3de879b0e56431c3ca85b50aee09044aa864701b236bc0fe897b06a600ec0f7825505e100ee2e98f9504361884154803a8037062c4b180b10bb20a644b180b10bb20a442e98b2504ae15146dd80d903de0a44322881d098a2554172801b1aa102c6148864503160b2440e85dd053a165c6d2829f12f6174c59282571b7602c40f780d9075200d4262810b12aa0b949f383490bde43847c6429f8bba0a5c0c5429d8bba062c2a2829992f60a5e27781f701b10a560fb818a85232e2c4c0428190b601c213ec2c9070504c60a2813084f3147c0c5427390b61692137c22910d6446a134c055027a0474809855b098d067650d92de8317018449289290a7a17740c5891d02ea246a0c5c929030e00b40308925031612cc0ce859d08ee04a496f89f309bd06760c3818b0d1601846978924831724a40168061124a248c27588f9062e00dc0224187830e128c49586530fae1a8c030892513c224a20c3c92b005a19cc0308925030e249c776816b008a0ef401692df091224842ce847909ca221448e4187925600b433980d900c2249449483871fe207bc02286311f5e0ef4016880925be1224248859d05ce0c0207ac76d0fe61d04365873506aa3f4c1b782cb030d00b60308925005a247448d83c310ae24a2016c0f5005a24ac0308a71124903d60168bf9123500b601689230d16117406c8061124a244c02285cd05f900b607a891901b20184492802d11f2062c0ae8912831703d4289802d21f223e448c8061124a18ac2e28df51d120d4c48b82e5180e24a412081698a7a17f2016c061124a171407a891901b20184492862b0d961dcc3f0908f0e3a0d2c016818b0ab2245c1a9849f27ce248409b89290bba183a016c91901b20184492862b1226011401690031eee0bc207ac0f51256036403089250c5605a448985cd0cea1cc40918eb5122d))))) (q (q (q (ReplayFast.packedGroup 6 0x13c4070847d1f8205c4451816d115905c603d807902e2230444d863d06aa354a0b8cb7b02da1dac6b8889e82cf04c404a809b00f601e4454924d08fe0ee447684d10bba16dc7e087ab113a1fdc6f14131828a04c2065c077117e23b406588d48263026c03b8131117e23b446a85dd09ca1a2446441318136031e063811f80f601d436c816d0ed61df444940f380f601e445488ed0b6e1eac3fb93cf113a051432382e50829031e03d88c10f5a051445e40a980ee01ec03c868b01520d448198dff01e609d476a8eaf0966031a079c68b206603cc38981451c0e2fca079c4b301e62a7c03d80750d16047c6e4853703722d546e583390cfe36da08fc07500f603cc54f83511bfe09c46c4826b1b4e094c289814d067236dc08f81b50a56360a08fc07b00ea08e464040f386a203cc0bc81bd0372092c6ac40f38d1640cc0a28e068153032405440c78d16059c7bd8c30815302a4211834b1bfd02a6259834b1bfe21446ff868b00ea01e408f817123ca03cc09888330152228c46081f52562031a054c07909ca22cc46388e107ba18fc2ed80a882e305c445588cd00ee01ec03a807903ea04c438b88db0efa32720b8c68b00ee01ec03a80790a9e1b9c69787171b3e1df40b888bb193a22f20b8c07500f21b9c38d878709ca22cc2648860823f05c443b8d2f10e2367c08f4171a3ca21c4098811f89ca21d2064c11f0192055e25980068193047c71c88f70192213408f868f0cf6225c42884ed1186406c8f2887f02ae23ca064c8f701920d4c03d807906ba228431e8d5282af01d403c92bf25621b9a064c897023e01e406490d510d223cc0fb881f11ed032608f8dfd057601d403c887f10d207cc06482df03962a1208fc11f105e055c473807700f6326427a88f700f632b20abc82b09c62144750411f823e20bc1a3868d0cfa214421184eb09d2208c68a800f02ad05ae27584e91085047e47b816b109a0d3c47780272046228431e814500ee01ec03a80790bba05b46a988c306a6026c08f834108b235d20b6c07b00ea01e436c92ab0b6d05ae44b88ef09d618b403d80791a1a23da0abc5d10b21054e00c87ea828f0dc42ee860d0e0d04ee04d87c6825b03bc23285d50f8d04a68ab828e82170bdc3fe40e1806a350c7d440dd81ba038467e40f99fb20822036c025004d01966738b531c8a145201fc3f90035001e003803f08c901762698214800f001c07c812900ba01b4269827709150176003806501f204a401f818b00ba1a3484f8d7f0a6e371c1c483850376042c15040f9800e019402e909f007e062c34680f91afe14dc6e3837b07120e140858c2507d5042e53180f3191e37e423480d1045e04ea07cc00700ca017484f8a6303161a3407c837b07120e14975810b01e64b5c908812d027708cc56391690206325a096c80b015d042e84f803f00ca03e41c292eb00da001c34683eb0c3a188423c84770cd248242eb81c1071216948c085110b3e0344701826e81f3001c84f803f0d1a3dec73e8469017a03e407481e721aa359c1f5861d0cd216944328e0321b103e63468f7b007e11a405e805d213e298c00380311cfa062c07c80f3045e08cc5639169192e096c24840f98d1a3dec01f8469000e0fac23b86c480db00fc72d4007800e00fe06c8d1500da11840a3812d00da042c84f868d00ca017409d818b007e14dc6e38389086a08cc10784910222011417b872f0e1608f400d8f2d01f100fe0368147007e042c84f868d00ba04ec0c5815325be12441f08511019a45c4114823282a710d47504147807e01b42308030807f1a3403681bf0e720d3c3218f7b007e3b1209dd1d91c5214da096c85b021708142e88ea081f3336c798843507ea3cba036c12d01f20f84036839500a6216a036c12d01f21f541f0806d1a2a042a036d37108ee019402e909f224e062c346848900da040409d8435071608cc09fcc33045104ee82086450af619a2085c3e1068e417c11f8b7920f903e6248808783d63a8202ec18b01b203e402e808703ee428424883bd0216419207cc0f90d1a191433485a11321017684f80f90d1a191433485a101b2044402e83bd12ae051c4c8405d810e03e434686450cd216843ea813d0222036402e909f027e04ec4ab899105c205b41fa83f9206e3cc209fc0f90d1a191433480d90b4207dc4c8413b99b6335c1f9903719b1040e2b085a481f3036484f895701f24e0439787a9132615dc4ca40f99326427c4ab8217010e241c088810301f21244386813b1b26055c0a98ed31d5a0654148413ba00e2014416826715be24ca081c3ed20824f6a07cc065010e017448381112142264c84f8957042e192c07c813b02060dec8ec903d1c7a04fc7358aa50dba1cf42578513038904fe032909f045e33ec2488c97064e371a081c05d120e044409d81030e1a124209dc05d0222427c32592d905220334067817f045e39ac55286dd0e7a491425741038222348463b40f9a14202f405d822f02d61c340768b17201a122a043c0870d1a03e43348645132503e607c8103025b1a342d74103869e37fc07c81bf0c861a347bd8739069e00fe01f81a11a2503e602e8087213e264c2d080d912ae260c09d8990810f021c346903308ca001e9bc8006810f021c84f8957025a24ca043c0870d1a19a430f909f1602085c2b885e104320d4c5428c09181a) (ReplayFast.packedGroup 6 0xb44b883470ef626bc03980d9127e27ac17b872f0f3e086a039c9b5022220644d7853d0b7e265c01689710d1e11744f585550f32403c825863b0a4e315c3408593134100b606c8075135e01dc016893f02ba0284488402d80ea26bc4da802d134201cc2738037122101ce03a8073135d01d601689a101b201d403b8e451222139c4da85bd052e424c30882df0c2a18b43b987ab0eda1fcc3d889ed25d101de4da85bd005a036431685250eda1eec0a7818680eb24fc4da802d1342265c82590550a4d01ce06c830d125500b682589b5005a26bc4cb863b00e61ebc3fa8b9b0b261a02039c9af01b21e1c034cdaf125500b68ad802d132e18ec4da904b10be25844fd8bb0805b0da4034802d120a01a401685d3069219f423b83cd273d00b603483491222041406c83690c5a262c04984ed136a403c3d18675279e1d1c4b082e503be26cc324802d065e1f4c1a9810680d301cc3d2893f058e01a41b6835512c20b9423b9305132e006c4d98fcd136901ce49f82c701b22444082806906da0d544b082e506a61b3431687190eda13b40ad8477131607d49828997079a09044d983e505a627bc00d92bb1f6a0f740338dc480d31d14351904b05d100968468600803f265c4da898b1342034c78381b2801f03740348d86801302643e880a90012003c1b4801500e6026c47891250fa21c6439582e5003e009443c894f2122233c4e09305015a22dc29a8832803f007c41980090136230400786310bc2171c27082c910c5007e004809b11e201c4460800f06d2005489287d105ca1c64390862900e619242a280250b8e21e410081ff16ee2d5c470400f8012003c32786310011003e007801f0fa2031c004819311e201e43e880c70fa201d486a807a80eb1bac03b80750ce6171c064884b02c6044412788c080f71f443af8721001218a403d807511da1b64064858d1095032672288c0818f431c42e40798fa2431c03d80790b6e00240c987d10e561c6403a8079113e23c443c85c9129e4e041368262803f003c3e8801f0153171486392bf0012253c7d08862803f026c3e880a9068e031c4438879003e410c476401f8efe1d7c004864b00e601dc03d80750db23264460801f11c1031e3e8871900ea01e42e48261058a218a054c8f10137002403d807919de4492007c07b00f2026c3e890c7001d02964e09304813700243278635114d02668928009801202a2007c5b711590026004800f1019002600488070136026406c409b83e6036204cc62d058e01d403c81f50e3a1d141b9871b211e0bdc0ac809a80130024064883f001e20ec03d807500f207d438b87a30195003e04c882f106e1a2c063800f00ee01ec03c811f0f661e1409380f3025a139c052412d801e01ec03c88db19d213b422e88bc823f003c03d8079023e16dc093c07700f6238464e88ce823f01ec03c877d01e616dc00788e111e2139c37e40f3906e1a2c070c5d32529031e004807b00f2031c3c187ab019716dc42540c7801e0024423807700f6327442240998012031c4258009001e026442340c789d6003c03b807b0152058437486f10efa3264446862d0cea16f447040a98192205a04cc07b0f59024e276887c801f20dc00483490126026400780a91096230447684ed10a237fa054c00900f601e42de85b70bba1ecc86387710f76208c05487f9107102a603d807509da1092007c16b015216f40b6800f108502a642588c102c24a045bd400f80f601e40b086ed0de21eac00740998126032445688a30192002441f84ed00f601d403c85b70f661dc42124093869220dc00480c900f601e42ea8dff012622a441f88ad09d616f42db87ab259e220a049c4770132024c41b83490baa37fc176814915e24072049c099106e11741a485d51bfe0324039807b00f202a404980e10942135419c8d671ce23e0406385e1106502a62068c7311d5026641b8009069217546ff84d90152032c04c884b11da06bc27581610de21e5c29040cb869220dc2ea8dff1d0613642068073019502a61a488370baa37fc74184d9081a01cc05480cb8c5e18e441980c78126350c60840a989b220dc1a485d51bfe026447684f7119d02662068837069217546ff807b00f2354c1a984a1012702642ea8fdb079e024c72640a58b7a182a004c009106d026e03a80790135002606480a90011026e2e48866812b191c10640098012009a012c07500f207d4456400f8b72182433a40098136025406380cb001e5054004400f8196003c05d80cf082e0eac09d4009812a026c06383510196003c03b807500f200246b28d731c2605ec12584591efa35d4093802506ce19fc6b440259f824f4c6ee4009818e16bc04a814d014a002403a8079004a0ce49cc8d9d1b2e0e3c17f86651af6353c65d8d9a804b00940a080950136031c065800f01e602f46688cff1a3e04ea079c0950136031c06585af00ea10ac2268381025a32249cc8053067622146ee84d71d4e3f043228655200e321c0c540cb80f601d403c8d99153e092c19c91171b6e372c28380f2818f031c06540f38cfe3722065c095013601ec03a85070a5a3722063c09b012a0d4406581790136031c07940cba7a6104a04dc095028a0d440bc92990336177a04ac0950136047c46a80cb09fa232208fc07b023e22f43d688c0812b04c40b38095013601cc23f81430772)) (q (ReplayFast.packedGroup 6 0x48e4ec8a191aba07c422e89ca8147027c325869101c2028a058c3bb1885028e0518ae113960a5456a40a3a24a1f5c351809f014640244f840a3814644943e886290b924232051c54f224a1f5c3518bc70b92051c0b1409f8146048c05891250fa21f3c863900f02b2059c04f8ae10b920b941a381d7155e310a04fc16b013e1a3c0b380a3024602c489287cf201e1f4486382e5068e4bdc71a8e3923ca09042dd82b103be311a0b5c16b02ce028c09180b1224a1f4439580f703de0bc416f834725ee052e0ee8ac70295027e0b88167024602c489287210d6e2b9c50e809f182905c60db816b02ce048c058816d95ce3574624416b929e048c0588167151a42b4525416782ce1a3c22e80a302ce4bdc09180b101ee09c49d7416782b2285c09186b7014602c489287210422303c2ea834d0fae4bdc62182410c66379c0b1cc4100d230fa0b0c1f71061056e54685391681056609180b1224a1f4435b8159211a0a542de8c2c82b3048c05891250f9e403c508887b14390556186899a8247048c05140b182aa0564051835d189e16f41728c0704821adc2ee8567043e183462590d50161056638891d5144905565748b4502aa1c4453d81f302b226cc2d482310bc2312c0b9811105f5056671a80a282ab29ec57486b7014625cc71a89b2816328945499188814702c4016815902aa028c31881610dde093c1e690d521222704088848909464d4c2de815b107a2e320b0c0f703de44bc2e38b2920fe2dc20acc1550146056434f80a913c5056612790d50222276c41e850a82ab028c0aa81590152056e4ec818d052a2cd20acc63113ca2e1c54e85c91ba9055605180b10d6e055454e81b70b92278c3b687bb10da2e320aac0a301621adc05481b70d3e1fa44a740a38146266a058c0070966263406c899909ee24244ac84eb031605544ce804f061a24d4058899a82ab001c251825482a3069c1b340eb81d645820a6c5c5059220c49d041478bc24ee2004c62d0b5a0022035c5a900d5050e7fc8ffd09863af209dc4530f1904c632580690b5104b62e38282824f192c26e412588be284a056c19101590426807887a80b7016c1894107a69a4502047c48f1616023a079c2eb067e28c2054c2e10c6e41fc0f78071195e0762053c3cb014d024659f880f19161a541fb891a80d31924054825301e615143258069020e3e72034c5450c920b9451881ef1c4602a412980f30122012c892810900d2009a084c7d70d46172414189bb020b0b1430240a98a8a19241728627015237a407a89c08153151432482e5146207bc711804b012203cc084810500d23afc09240698a8a28c4325834b065e02a403482271f8a14c4194412593920a0a082c1090c9202442a28a3103de0b947118105023f009c1b041098a8a19247ce80f30c96041e1978068820b3afc14140698c9601a405440f381e63b4207ac1ff05cd03ce172835d068e062206ec4fd1445034e2e481ef0506073c065c9bb215a3caa004c00901e903260049204818f00243c540b38012436a056c00921d502a6324854505ca22ba034c6491da20b942c485ab05aa02b403480b3015101a62d580690afa28c2059c6491da2060a054d36d018d01a62d580a90c923b4450782d501921924768806906a6032c059941f1631032e1a986491da20492034c5ab05ca4c142c186490a8a26fc7c68589044e172417285ab18d20f64057876500fe406433d834b018e063c0348f1128ae41dc45283d10975032616a8a0f01920b9416a8a0f007a032c2b185851ec1032e16a851f148503267c585831f1a177457d40c7958e005c7b040b3941e0b5405981f3044e1624788820b1ec102ce50782d5018e02cc2b885a91f1502ce17289b30c9202cc18c40c78b92004450782d505ca0be452e81f31f1616a42b8864906320d8c063829b0f6e075437f870f0492177488b8f8c818f3c44634901f1ede45448a783310672368413d8eb102aa27e2059c353283902b605680a9964e2b142e486491da2246c16a829f03e63c4405485a117561e440fe8f8d06a60adc42740ad8c923b4405686491da2246c14f86491da244941c187d70fb61c2c3a380b306a61f4c5d440b38c92213c10788b5158502b65868a89058e0e0c4a740a985aa0a7c7c5409d879e34d204dc969035e266204cc6c71f35024e6228815179d01ee7d08a7880f34fec9ee8aac80ef054467c407380e24ce45018a30804b17240d7802480d31774515402d803e01a423b802d08024a7426f84b51d1e0172016c01f135200b44c580d90c5a01a43f883bd152901a64da801f135200b44c584e90b8203640848996805b007c4da80d90c5a412c2de802d20b24da2016c02d135e007c4da8037004d00b600f8ff5136a16f400f89a901b218b448890591032423433a81110f761cc417b80b303de132c4d9401f80e6007c039898b00ea244427680d9136a170401689710d1e18b4365878700ee0d3496b8069135d01de4da85dd00e6262c03a891109da03642e0862d00ee04dc4cb863b062a462203bc07500e6027449f898b122213b406c862d136a170433a86f1259e1dbc0b1811108ee123c1de822080eb26d4039898b0b8201d423b814509be136c20084f1028d01d600f807380ea00b44b8842100e501d6016897100e601d405089ae80eb1a3c8194073805a25c4347845d136a) (q (ReplayFast.packedGroup 6 0x1a944cc803918fa266a01cc99f0bba14f40ba801a803f007c49a8013133600e463e80088073007c01c89350012391401e8c0f0b8e235c009864714ea0b2430287c30e8e1f4c1a982e527ce01b40a089c111ea189a01ec0091c8a006c4c285c709d218b425e898c807330fc01c803d0b7a312201ec62d0fc2403c624887b185100e661f8673185231242ee908510f5007e00f82530081007e009899b003e16842e482c7001201844ce81f30bc2051c1db81730f7606a40888719069613fa00fc01306d2016a009c01f0026002489287d70d4600e40278e45007a2f3460a81b114f100f62de803c809f004c89287d70d463f844a78013224a1f443148163002619cc027807b1891013e339803d9eb2004a01cc01f007a00e40098063009e0e0a031c013003e005489287db0e8e1f4438c8009179a2b9c85f900306960b9497f404f803e01e201cc0130072002200fc013003e013c0318a391aba292a031c013003e00240318a78809f004c00f81930c62002400d804f00c6253c0fb8cb325ee40b4088824b077a0f0c1c08c1480c744943e8879b28b600dc0f6404fa24a1f443cd854f0fb2516c0b68292807307bc039401f803e00e4004804f004e004c4ea8008809f007c00991250fa21cac01c8009069e010434781bf1d8a09fc2e88a7915ce01c44fb80d31719010601380088073174c0048ec5002644943eb86a30012391401c8fe1182900e600991250fae1a8c01c835f188500e600991250fae1a8c274835f232a012c237401f802618c432787d70d463f846244013803e305c0098c4b00360f0c1ed8c4e802700e40048c4f0ba6004c7628c4500ca21b43dc900f10f630ba009cbcf189e17740278b8f0c7a004c020404f809e00e400485d311d24a544e3823716c6029c246404f8072002462785dd179e01945a2835111d207bc0ff84c514f62e3c16482e527da02944d9403995d2002462785dd009e00e402f8bcf058e2ec431d8c2e8073013c6278b8f0c7a4ba43f9872b00722ba2027c009004e0d4c0278f2300bf073c013404f86a6473c004834b05ca0cf41ec8ae9179e0b1c62785dd003e091402793ed1365013e324832f0631007e00f8c4b079a002400f8c4b11d20de4027801f189600247228461004d013e00f8c4b0ba215b40f78c4f0bba00247228ae90b920d2c0138ec508c62f3c16382e90f761ee438c900f04ca097c9e7808504822e3c21e8fed1cda12fa01cd35d1689007e00f87bb0b8a21b4627401f968a058453d4009801216f44cf4009813e03644b480090c5a06640c54009809e266c0048039003e242427684b301be2612027c09f12d200e4004801f0a9e1a2c48480d9031605540ae906709da11744c240398072010e89287d10c9603640b0818680730364484899b0072010c377909113823d1c25186530fae1a8c7f0899e808703dc0f7898509da04b201cc09f12d224d42e482c7015225640348139133900968ac87e680270b2453d400980c6024c04d800914ea063404f8bc7002630fc6c288548027027c5e3818d00263acc4fb81ef15c2095c62180431881004e04f8bc70e561d046c287d280132424275809b0126018c04f80a30c5a002452a830d009e2f245568013179600e45e683bb0f49004e04f825703de2eec7598bcd02121ca2004c2e10c5a18f4275809f035e0d546e080250b323f7c004858711120c44396811502261d0c3a2873f0b76171427c84fb00be07440f78735201e0c0c6f180c90bce17ec056801301aa08d4071808501560d24146828f04960b6a055cae31c0a2b92051c09f1622292c55c84c081372424031809f16062d642858b87149e18b4698874107762e32049c09f0d6e24240318015189e2e3c5e78c45144a16f40d78e8880c7242404f80a300c6048c3168093179e140c556809b06a62f34316809f0b7a177485a863b1775026e172809f180e02ac5e6824102d22f22049c0a300c60b9404f809315c202cc61f80b1180e310c12082b10f6a026c1ad8a748163024c0598c3f02460d4c62185c511a618b42ee81370162443c2d9821d216a1fcc0d681ab058218ec3438443018d04de2ee8c270c762ec416485328167028c031809315c2235c62281230c5a0b940558353188616f42ee80b31882043607a80a4816718e46e985332169024e091862d0146018c04f82e509d606bc0ac815b02ce0d4c1ac835727ca301c09b82410156238c62785bd0bba0eec9b0815f01261fcc30685410a86045408982cb0bca02ca055c2e5180e09349f28dd70ba637a41a4864701560c6c1038e05260a36ec0868d5082cf06bc1b78df50e7e16f48078cec82b706bc275815b06e61d041dd8ae682b7027c03c415989d60564571830d147105660d784eb0c5a0b940ac85c50dfa443c3d18353180e0904158899e82b313ac3168c4907761d046988a768247027c588818d035e276c4a785bd0bba048c3b68741285e292a091c18d013e141c2668c6518de36ac0e485f480c7048c0318b448247172404f862d02b2048c2818f7506c213ac0ae8c3f0ba20f346dd8c41028e0b0c2994159979e009462241238b9218b43b68741013e026c36689688147449439087d1013e192c31486910146048c0ac815b02ce140c294815d0e65059e42c843f15c5056604f864b224a1f4434880a30c5205640b1c859077631220acc45d06c1) (ReplayFast.packedGroup 6 0x263a06ec2d51e36037479d40f98006001c16a818b0006001c0e3824281e70d2407940f78006008c0358f470a2e1222079c0030d16055c25980f30912008c80d80f681e7000c34592d701e6000c844868b02ae12cc80d8269013e03de50280f580061a2c72d80b481e7000c34584b30c3a406c1f5408380fe020a073c625209a318c1a140e39a0a3eb400d8fb681c3033484c40db82ae001c2328d151f1e1a3433380d5068e0e5a06ac4650b5e301200bc3c7079e34542ea85a10c8a19f46ff89c50cc6198400b848b01aa00d408088250af22d7c13c40d5805e07a482e849d19fe4f0a00bc5d50cfa198c68a89c51bfe0f3c322862508f6027400b8e470baa271404e8c3303ba11ec31286450906413a00bc9c5002e078c1128d6081a70a2c0ed82dc80c7018c23240a981523862063c0c700d5032e80984888193065476e40c7a6e60022041c08300d502d629b8f7b249d02ce13a8f7281630d2c1a18341034e4be2056c0ff1db902ae6558e7900e639da054cc950036386a053cd27168632fa050cc5b1c4e11b204fc0230915016e0ab805a81371144929408f8046028a00dc3f5003501ce1fb801a80e30fcc00d406f87ba006a004c4db001101ae26f800880d305240044065828a002202fc0f5013d013e77186671de9010e090801a8073417407c402da5360022001c0030059008e23b8008802b0b141648ab28007010c01c80690086008c0398015069e00e4001864b25ee3a44584802703ba05044e088f5009d008e01c80150086192c01192f71d22052405693711fb607748a780350ba602a2011c0090072005400180430c96019427392f7068e2c24035824d1382008c02f406b8072005402182e525ee0d1c748835d050e4f246eb83210c36052c5184065a24a1f3c8078003024a376c1d28a2880bf0b9489287cf201e1f5c35187d1218e01bc2b5899301ce1f7460540158c96000c021869101c2017c00a8ebe80bf000c687801500d6047a00ac0150156010a025c8010035000e3188003009601c40328ebf00be44ba032c04300ca02ac00a40718006010c056804300ca00540988fdb0316012c032820303b60b544d88a530df501960328673224a1f5c351818b020a010c001804b00ca01c44e884ed036e2b42038c0430096349449d8069007101962f48d0e80bf032c4e4404b8086174c9d780430316000c058807103de00546f491250fa21cac318809b129e0bdc088804b225e3cac95d89d700c9012e2e389888007010c0c580a100be174c1a88003138a000c00a808f0136012c053409ba24a1f5c351827d1a4a0d7c04d8bb4814f005489287d70d461ffc5db87dd01362f6a047c071040207fc0f791250fa21cac047810a80bf028475f91250f9e403c3eb86a30c62062c053805f04fa0e0c974835f03f62aa202fcebf224a1f5c351818b029e2ad402f8038814f44943eb86a302090286053804280d7010c23b80a1256a00e4059806b016a02b2059c3cd0c962a54058c03921aa02aa050c0430c9602c42e980b300724354034832f076616a41a480a08167010c03880b10ba64dc4325803900d216a459d8a6113ae2a52058c04300e23f6c0c5864b007226c48a782030c924bdc0ed85a905aa0cbc37d404380862e2c4d640ad8c960e7c07b407380e601c4265937101e502ae32583cd003601a46fc85a9065e35aa054c5a91675029e01c806b8c9601aa047c111011d02962f68626814713640044075a5320022001d0d5039e000c0ab80748143006c78e888b0969027e2e9834905ca07fc126919325ee088a047c9c10ba6023c9e5409b9bd20b940864093875e404a042c15305b209a2035c06900d501ee19281cc80f31fb4097847b091d01961008a61023a2c2a030c01b1ad6010622780308073005401c80030c960cac03090b70082019403c85651c7101e600d90371ad5019600a85611c710106020846480c3005402080610005010602080390006192c00a881901be0f843d390d50969018e34b844f2201013e25a8b6d255101060208003002a013c030d0d508c9013e06c8041007200540f7864b1b02044406d84b5069e06fc77792c51661010600185d1002a3b147fa4039800601c426586d10add007e7ec91f2800700540c9801b1592007c2f480390326194c3e880090c52352c48580d9000600e400f81930ca61f443908041001218a45ab8987065a044459884391c71010634781930c52273c3b689e9069e06fc13f8b988073064c06c80391c560104196895c808311dc088848b0c9612d401cc19300362b2400180d90aa211dc20583470d1e18c432580390222122c95d9335253a13c48e387ef06a60e4a01cc193065a33c47218aa11732185418540038006007e0c9864b1c5616ac25a81268007007c8ea81bf0d1e0d3406c91250fa21cac001827f0222064c01c8b98800747540df868f069a05f49008002807307b46ef401f8d1e036422e819301ee07bc83f8b991c42288414140138c8e19aa004c01f12d2004c00380090082266427484a3007101060ab80128013004c00384b300261a3400485af130900f61f690411df500e64cc898d022e267a00fc01f01b100de0fb814c803f00dc0098009003e153c0508432803f267c01b8935003e18644ac4037933e00241298039130a391401b899a807324d4004899f131a170431680130bba)))) (q (q (ReplayFast.packedGroup 6 0x601f814700ae04240008109028e119401b82050072175431080631ab6059a01bc18b0012147c6ca812d022e1172000c009017e01dc0c58465020a045c00084810072147c22e812c800302fc0048465064641b406c80bb180a013c24780e90332318c000803680ef0024602813d090e1f54836804f033e147c0c3406d87c204fa02bc03f08ca015c0368009022e067c22e805880db00fc23280571c06051c09186770cf2067c0698059840a01140c18f1080af15140988f9c807f02c4004c03f0012015a01fc03f0259002603d8df900da00fc09680091c52062c05580770116016424b8086811700fc096807b1bf2060c7c24009807e04b403d800900b2021c0378015802a28fc1638126810f00fc0da405980b23e1a004c03f025a01ec6fc8009036a3e12004c07b1bf23ee47db8155023e1874036849509fa39dc96c800880db06740cf805680a301440dc403f80f6021c03685a502aa047c30e803f1e8e060201fc07b1bf200fc0368155010e1694649870d0ac60c9c1a4828e810f0574036407b828e047c0aa819f00f500fe01f80e280f7051c08f815500ad01660398cf280a3004402c80510ae64fc202bc05700db01b46fc8465007e0f342d28fbb00e6342202bc147023e19dc0318147023e19e40ad81a900da00fc02b806d1e6e163c01f86790cee119421b828f010e01cc683807b19e5021e7c2807b1f71015e2d3805707aa000c102406d80da051c0ad811f0cee19e40cf8f871e6e1194031858f01c63f0c001807a80ef2a44402830480db01dc7e1806d1f8e0d1407081452192163c2018d3b034a155c095822f186e05d203bc19f05a601dc4c9808709e2022c18290bb0821022e548808789ee29fa03bc2d300ed01ee0da84f701b901de2f08fc680e3055429b406d81c24b6a01fc06d1a0600fc7d5406d80e201cc680405f9e6e163c236844d014500ce0dd81c1010e01da00ec0330056007402f80db1a8603b405d807b01f601b46048677013101ee00e802b00f6017c01980db01da02ec0578155016a06f203dc07b0b4a022a02fc08b00f616940bc805f003a00ac0178d49017e02ec0b58023249e02bc06fc1551afd02be01380df08c9026605a8064811702f4019801d0056350c07680bb005e022c2328155032205ec6bf80b502920544086811c811726f403d8033009602fc05d8fa508c603bc074842b086a143c047808b0cf204a404c814902420814103829c813300cc00e802b1a8602ec017816d004e3b72045c07b0066012c7d2842b017602fc07684630a1e023c01580ef003a350c1f8802f02be02e40bc81351dba02bc053814300e6022a043c01b013101ee03d80870cf600ac017801d093202fc0198d43067a078c92e8168810f051c019801d005600bc24c80bf1a86189c8368179017e444c876407b80f6089c00e80330056225405d802f010e04bc7f3408780f6089c01980bf005600bc00e849902d202fc8894037806e04da03dc07b028e02fc05d80230222047c043924f0cf2040407780e90252060c7c441c180e200fc67b41bb99ea3e440398f9280f701ec0a380bd215607a482e81bb0222047a0ddc67902ae06ec096827880f702fc019807b20da09620dfc485018506f61f0809e821717442d24007800e042a0a8c00702a10416003810481bb001c52b40a1800e037200bc0070141000e00b80028377001c6b04015800e0052009c01300050096003802480b7016c00140fb81f6000a0dcc00712d901de03b8002812b025400141b7800e0a220dac0071445026604c8002830b001c0c24181800e06020c1c007030506ce00382988363145c00140c38006001c06141af800e281a0d6c007077d06ae4dc800283530b5c00141a1800e289a0cfc00716bd06764fa80028337001c3ba40e5800e0392095c12b00050666003896a832b001c5234193800e33120c8cc970005063e00387e2831b146c0014189800e0ae20c3c00721f105fe00390e882f742240014021800e00820bcc00718b505d600387fa82e7001c93941719ba2000a0b6c00725c505ae7e0800282d31c0400141679c96000a0b1cda5000505866dd800282bf4eb4001415da0f2000a0adc1cd00050566334800282af198c00141558d16000a0a7c65d0005053632d80028297196400141498c8e000a0a3c6450005051600382da8273001c0e14137800e2402098c5a1000504b600382d4824f001c52d41258cce000a091c66b000504863378002823f19b400141178cc2000a089c66500050446003832481d7001c07540cb8046032c04f4107800e041a03dc00700f6000a06dcd43049a301a068c0cf017e03442288110809f000c25180430cce013c534801b1dc102ce79c8cdd00e63cca058c4b3000500b6003802300ca00b403580e10162115c8e280b2810f20d400140018002203c00d8c8a800f000c0038157010d001e00180db000d04466ac808e800f000c00381110226197c0304113868e044a08ad10708c9044e001811102ae4e3c975811500621a3408b85d108ba11b446c8205017a17d4089829c822f000c0ab8464822b000c9c7815701a2113c229811308ca000c34685d108ba462c102829c8227000c11793cd0c423692088c0030d1a055c05c410d80ca3022085c34906960a62084c0030c8a168411d8eeb1b15040627e8100820b2d7c37d410189ea) (ReplayFast.packedGroup 6 0x5c30e817b01aa005c000861d02f6008c0b880150082006a00ac0010c3a05ec00b80b88003008400a80ed0076008400a8017004a012400c819f0002119422e81828033002c0108015004a012405d87ed0076007400c82e5009e121402a83af0c2e00aa012c03b0042005400e80bb0032005c04f8491091602d404e84648043002c1728584802b002c01d801700424f2c00a80250232046c01484890172008c01a80708053006400582e5009e12142af849d0216024a012c34b002e4f2c00582e50076013c248817d075e157c21d8d6e802b005c01093cb0076000c00a8327092100561a5800b0006016489c8353002e4f2c08180570b76006401d811b002612240008e4707620052010c00b05ca013c01083e1004a000c0db81390312065c6f64025804200ec00b802501fa3cdc3f64025804a00a401083e10032002c17280170056121469a8c63009a11943e3845d0cf644f2015c04f0076005c244826908ba00ec5bc800b091205ac2ad81e1002e057c02f80f88053002c01d8017031e02d402e8023006601aa012c02107c2002c172804f007603341b283210456017c0a28485000200dc79b40218042009401f8f36804b00ec2488021091611ec00b8029004a3cda014c0190016033c044836505ca013c19081e3013a396a010c03b0922027c00b8139016a04041be819f03d64a548be818318da011478c401980160b94027803b00fe00ac0408019005201f405b80c11bd200847da8203076a054c09c80530122200a024c03b009e005c05e80bb017e037c92780230912004c04280e9279601947b9403f8076122c23d809f002e0174064853680730bec232401b86fa010c0d084fd1fe63fa400d8d26806b11ec00b837d08a2493c0d3915901ea03041ff8703044e076c42d815e8067008c01d8b790912020c0a483ab0856225466a80ca802f002c0aa81af00c600cc0288017137a055401c8489004600d41be8205008a018201cc06302aa00cc97a801715de0f3c24288950072237c07f803f00920df407b4049890a0124025403f82aa00fa024c03300a2005c4de81b1002100e60248051002e00cc4de8063090a00e433b867902aa41040cf843701660a3c022406382aa00cc97a801715de01444de809f0922122c1be809d0c4211ec03190411e6e06c421b912b1dba0042031c05100923442030c0510141012e0198017091201444de81b1011d00261a28008806b0554019867725ea005c5778051137a19e4024862108f61214025806317a6165412c8eb70e76318401a403382aa1192000c0330001017e767800080b302540004057840e0002029c309000101460ab8000809f053c00040498296000201dc1250001005e08980008027015400b8013079a00ec0b783cb090a031c0278049011a0042027c00102ae510a01dc1950f19005e0b28e108027005c242800301da10ac8298193002601aa00bc485000641841f5816500d60124009c5a50023050c0538073002d000e00081110002004c092800315de40dc0ab8011007640cc9998183006500ee0008013035e0494008800315de40dc0758033006f03cc0c140118002004c0d7800301da055c0a38437086a0f3c00881bf0cfa454c767816f036e2f5c78940038002004c09280ed20a6055c99684650f1a04ec72d80c50222063c86f8be102ce3b3c18080c30922000c9a44013830a002c0a4815902aa06ba008c0c30319000e1a88131031a124423c80031042030a005c11100010026011805e800300040d584650022002c0988009022e1174028400b801630140008011029200240098ee900c20664240803b00723ca2009cf9f08c9002e01b80010022013c79b800b00a615f4009867901c9014e00081491131002e00081490015013e743803700220024027811702620144819846480a304b402c404f8002052418d80131d3200fe33b80628017002c44c4037802200040048465017219dc08b817f006e089c01f86211d0e018c0b1403f800239d40cd4037802202e433c80011db2068c0724011801200442a78001029237e40c284651866498401b8487086e12042d2819f0072043c0098e1d185637dc4d38b07138500de00480011e6e00442a78149094601e42d2825d002619dc33c82e502d60c7406b934d020e025c07340118012004401b8df9030a119479b8c3324c231b403c858f099e00fc02785e10371013e377800102920de47f18e45268642dc06b88af1c3e225201fcee31dce126c72440378022264c23285e11bf20f3461992611f7a3ecc00d8d0a802326ac4c889a300de13dc0c580111bf23ee2008c00102920df407092110046043c01c8d0327ea004200bcfeb1fe6130c75c4001800204cc00480b11e6d000600b8001007e062c0048465033e30cc01b8117026240cc02c40379a121bec7c5823910d63ca200bc03f08ca00fc0008009002e30cc1178037022e16ba01bc03f033e00240c2864080030004004803f180a00dc05e80bf045e0fbc028848700ee013c0cf81870a3e1bec029855d029a3c4a028c001006e02f41178011017e0fbc05d803f180a062c23288ff020a16940ec83cd049e4ad4054869b18c6358a01bc001007e00dc2328051200e0ad44168805045a07640f28c0700b1014601b84650316041440c85a4806f0024602813d090e01b41f6804f033e11b42298051030d)) (q (ReplayFast.packedGroup 4 0x41b4904808f019e02b2003c017000200240a38159001600440188487002619ec0b080150692007c0bd80030086066400385cd01b207e430987bd022a23646fd8f1b19ba3aa48048d8d035a4532009c017000200240a3817b002a004c176934720361192009c017000200240a3815900160f84243817b000645a408e804d002200c402184651866236422e81b304a20012008c00b002e0004004814702b2121c09e817b000640dc00d80d08017000c1a5801102ee046400540118282002e00882e50015004600b80090002051c0ac834b02f605cc0018015014a121c71d849c80130024000805a801337e423284191e6e005c05c80110012000c00080190026121c00d401380123cdc04d80170172000c00a80010072123c0d883bd002606840dc819909fa193200cc09b002e02e40018015000202b476e848f01e21c340808dcf1e020e3471b40118012005400b8b7909160df400880b91c21004e7808ef909863a92008c03d00120054000848925960042004c009011e115403a80690026000c000801701a20064965804322d2019c00ec46508ba0cdc0d9833511b2001200cc0150002123c01c81b08027005c9e5802d004d000e00b8019000602c405c40038006005400940198006005400c80138912122c8208012803302c460240158002) (q (ReplayFast.packedGroup 2 0xe40058017000600542328c33083211743c98213091e364492a800d001e4bd4213802f04a200140d98e011dbe3b246c38ed7008e40440e940078016005c0008009028e05640bd8003002a121c0038e1100ce3f64009804300220064056858f003a023a00cc0010012051c0bd8f368027001c005813d20b6) (ReplayFast.packedGroup 0 0x2001c004814702f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34684 : (runProg 6 (evenMask 217) (s34684,get4 s34684 0) p34684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h56 h63 h64 h68 h76 h84 h90 h93 h100 h104 h106 h107 h110 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34684 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3974 u12 12) u76 76),(R Z7852 u52 52),(R u1 Z4 1)⟩,⟨Z909,(R (R Z4998 u100 100) u117 117),Z909,Z909⟩,⟨Z1871,(R (R Z5698 u100 100) u117 117),Z1871,Z1871⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R Z7080 u52 52),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4255 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1119,(R (R Z5174 u84 84) u117 117),Z1119,Z1119⟩,⟨(R u106 Z2164 106),(R Z6725 u68 68),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7258,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4738 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R (R Z5318 u90 90) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2423,(R (R Z6840 u28 28) u68 68),Z2423,Z2423⟩,⟨Z3501,(R Z7486 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1642,(R Z5476 u107 107),Z1642,Z1642⟩,⟨Z2645,Z6939,Z2645,Z2645⟩,⟨Z3737,Z7677,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4006 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z943,Z5036,Z943,Z943⟩,⟨(R Z1945 u40 40),(R Z5739 u117 117),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u121 Z2961 121),(R Z7143 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z296,Z4363,Z296,Z296⟩,⟨(R u7 Z1146 7),Z5216,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2212,(R Z6748 u68 68),Z2212,Z2212⟩,⟨Z3333,Z7300,Z3333,Z3333⟩⟩,⟨⟨Z512,(R (R (R Z4760 u12 12) u76 76) u84 84),Z512,Z512⟩,⟨Z1393,(R (R Z5357 u90 90) u100 100),Z1393,Z1393⟩,⟨(R (R Z2478 u40 40) u64 64),(R (R Z6872 u52 52) u68 68),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3545,(R Z7524 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4881 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R (R Z5589 u100 100) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2694,(R Z6982 u28 28),Z2694,Z2694⟩,⟨Z3783,Z7731,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4075 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R (R Z5069 u84 84) u117 117),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z5818,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),Z7181,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4539 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 Z1191 56),(R Z5253 u100 100),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2306,(R Z6779 u68 68),Z2306,Z2306⟩,⟨Z3384,Z7398,Z3384,Z3384⟩⟩,⟨⟨(R u93 Z631 93),(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5391 u90 90),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u57 Z2524 57),Z6895,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3615,(R Z7578 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z804,(R Z4915 u84 84),Z804,Z804⟩,⟨Z1718,(R Z5620 u107 107),Z1718,Z1718⟩,⟨(R u62 Z2780 62),Z7019,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3830,(R (R Z7757 u28 28) u52 52),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4159 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1100 u30 30),(R (R (R Z5134 u84 84) u100 100) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u104 Z2058 104),(R (R Z6021 u52 52) u68 68),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3114,Z7211,Z3114,Z3114⟩⟩,⟨⟨(R u7 Z342 7),(R Z4635 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),Z5285,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2347 u125 125),(R Z6810 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3443,(R Z7445 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4811 u12 12) u76 76),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u93 Z1582 93),Z5441,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2599,Z6918,Z2599,Z2599⟩,⟨Z3663,Z7614,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z847 65),(R Z4954 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,(R Z5655 u100 100),Z1788,Z1788⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7049,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3873,Z7802,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z3980 u12 12) u76 76) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5006,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1897,(R Z5719 u107 107),Z1897,Z1897⟩,⟨(R u57 Z2935 57),(R Z7097 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z268,(R Z4271 u90 90),Z268,Z268⟩,⟨Z1125,(R (R Z5196 u90 90) u100 100),Z1125,Z1125⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6731 u68 68),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7269,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4743 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,(R (R Z5323 u90 90) u117 117),Z1372,Z1372⟩,⟨(R Z2449 u107 107),(R (R (R Z6846 u28 28) u52 52) u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3510,(R Z7499 u52 52),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,Z5482,Z1649,Z1649⟩,⟨Z2649,Z6953,Z2649,Z2649⟩,⟨Z3752,(R Z7694 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4017 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R Z5047 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1950 u40 40),(R Z5790 u107 107),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7154,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4443,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),Z5236,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2250,(R Z6753 u68 68),Z2250,Z2250⟩,⟨Z3352,(R Z7318 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z519,(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),Z519,Z519⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5365 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u104 Z2488 104),(R (R Z6883 u52 52) u68 68),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3563,(R (R Z7529 u28 28) u52 52),Z3563,Z3563⟩⟩,⟨⟨Z758,(R (R Z4887 u12 12) u76 76),Z758,Z758⟩,⟨(R u65 Z1689 65),(R (R Z5594 u100 100) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6988,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3789,(R (R Z7739 u28 28) u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4099,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1049 u29 29),(R (R Z5077 u84 84) u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1996 7),(R Z5824 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),(R Z7192 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4595 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1200 56),Z5260,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2318 u61 61),(R Z6786 u68 68),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3390,(R Z7409 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u93 Z644 93),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5398 u90 90),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u121 Z2542 121),Z6900,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,(R Z7588 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z808,Z4926,Z808,Z808⟩,⟨Z1744,Z5626,Z1744,Z1744⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7024,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3837,(R Z7767 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z160,(R Z4183 u84 84),Z160,Z160⟩,⟨Z1105,(R Z5143 u84 84),Z1105,Z1105⟩,⟨(R (R u104 (R Z2079 u100 100) 104) u120 120),(R Z6493 u28 28),(R (R u104 (R Z2079 u100 100) 104) u120 120),(R (R u104 (R Z2079 u100 100) 104) u120 120)⟩,⟨(R Z3118 u122 122),Z7219,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4644,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1277 121),Z5290,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2362 62),(R (R Z6816 u52 52) u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3451,(R (R Z7451 u28 28) u52 52),Z3451,Z3451⟩⟩,⟨⟨Z683,(R (R Z4830 u12 12) u76 76),Z683,Z683⟩,⟨Z1606,(R Z5447 u100 100),Z1606,Z1606⟩,⟨(R Z2608 u122 122),Z6923,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3670,(R Z7628 u52 52),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z854 65),Z4960,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5673 u100 100) u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u63 Z2836 63),Z7055,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3877,(R Z7815 u52 52),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3988 u12 12) u76 76) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z918,(R Z5021 u107 107),Z918,Z918⟩,⟨(R Z1920 u117 117),Z5726,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2941 57),(R Z7105 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z288,(R Z4288 u90 90),Z288,Z288⟩,⟨Z1129,(R Z5202 u90 90),Z1129,Z1129⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6735 u68 68),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7275,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z440,(R (R Z4749 u12 12) u76 76),Z440,Z440⟩,⟨Z1381,(R Z5344 u90 90),Z1381,Z1381⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6859 u68 68),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3521,(R Z7512 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1654,Z5488,Z1654,Z1654⟩,⟨Z2658,Z6964,Z2658,Z2658⟩,⟨Z3760,Z7705,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4030 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R Z5060 u84 84),Z969,Z969⟩,⟨Z1956,(R Z5796 u107 107),Z1956,Z1956⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7161 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4480 u100 100) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),Z5241,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6758 u68 68),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3359,(R Z7343 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4772 u12 12) u76 76) u100 100),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u93 Z1475 93),(R (R Z5369 u90 90) u117 117),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u104 Z2498 104),Z6887,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3570,Z7548,Z3570,Z3570⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4894 u12 12) u76 76) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1698 65),Z5601,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2738,(R Z6997 u28 28),Z2738,Z2738⟩,⟨Z3806,(R (R Z7746 u28 28) u52 52),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4123 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1072 u117 117),(R Z5116 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5839 u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7198,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4614 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,(R Z5264 u117 117),Z1222,Z1222⟩,⟨Z2332,(R Z6794 u68 68),Z2332,Z2332⟩,⟨Z3417,Z7416,Z3417,Z3417⟩⟩,⟨⟨Z654,(R (R (R Z4797 u12 12) u76 76) u90 90),Z654,Z654⟩,⟨(R u126 Z1546 126),(R (R Z5404 u90 90) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2570,Z6906,Z2570,Z2570⟩,⟨Z3642,(R Z7593 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z814 1),(R Z4933 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,Z5632,Z1757,Z1757⟩,⟨(R u126 Z2815 126),Z7035,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3859,Z7773,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4211,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1109,(R (R Z5158 u84 84) u107 107),Z1109,Z1109⟩,⟨Z2083,(R Z6713 u68 68),Z2083,Z2083⟩,⟨(R Z3123 u122 122),Z7241,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z387,(R Z4679 u117 117),Z387,Z387⟩,⟨(R (R Z1310 u28 28) u30 30),Z5296,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2401,(R Z6826 u68 68),Z2401,Z2401⟩,⟨Z3458,Z7465,Z3458,Z3458⟩⟩,⟨⟨Z692,(R (R Z4836 u12 12) u76 76),Z692,Z692⟩,⟨(R (R Z1630 u30 30) u64 64),Z5456,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2613,Z6928,Z2613,Z2613⟩,⟨Z3677,Z7636,Z3677,Z3677⟩⟩,⟨⟨Z873,Z4983,Z873,Z873⟩,⟨(R Z1817 u107 107),(R (R Z5678 u100 100) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7065,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3881,Z7829,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4002 u12 12) u76 76) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z928,Z5030,Z928,Z928⟩,⟨Z1924,Z5732,Z1924,Z1924⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7129 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z292,(R Z4322 u100 100),Z292,Z292⟩,⟨(R u7 Z1139 7),Z5211,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2204,(R Z6741 u68 68),Z2204,Z2204⟩,⟨Z3321,Z7293,Z3321,Z3321⟩⟩,⟨⟨(R u106 Z473 106),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1389,(R Z5350 u90 90),Z1389,Z1389⟩,⟨Z2461,(R Z6865 u68 68),Z2461,Z2461⟩,⟨Z3528,Z7519,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4876 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,(R Z5495 u117 117),Z1659,Z1659⟩,⟨Z2662,Z6976,Z2662,Z2662⟩,⟨Z3775,Z7715,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4051 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z982,(R Z5065 u84 84),Z982,Z982⟩,⟨(R u104 Z1966 104),(R (R Z5803 u107 107) u117 117),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7173,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4506 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R Z5247 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2296,(R Z6764 u68 68),Z2296,Z2296⟩,⟨Z3376,(R Z7381 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4778 u12 12) u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1487 93),(R (R Z5384 u90 90) u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2507,(R Z6891 u28 28),Z2507,Z2507⟩,⟨Z3609,(R Z7562 u52 52),Z3609,Z3609⟩⟩,⟨⟨Z788,(R (R Z4905 u84 84) u90 90),Z788,Z788⟩,⟨(R u65 Z1704 65),Z5606,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2744 u61 61),Z7009,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3826,(R Z7751 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4142 u84 84) u100 100),Z88,Z88⟩,⟨Z1082,(R Z5121 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2019 71),(R Z5848 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3104,Z7204,Z3104,Z3104⟩⟩,⟨⟨(R u7 Z336 7),Z4626,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1232 u120 120),(R Z5279 u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6799 u68 68),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3427,Z7436,Z3427,Z3427⟩⟩,⟨⟨Z665,(R (R Z4805 u12 12) u76 76),Z665,Z665⟩,⟨(R u63 Z1563 63),Z5435,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2586 u52 52),Z6911,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3649,Z7601,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z827 1),(R Z4944 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1770,(R Z5639 u117 117),Z1770,Z1770⟩,⟨Z2825,Z7042,Z2825,Z2825⟩,⟨Z3863,Z7797,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4239 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R Z5168 u84 84) u117 117),Z1114,Z1114⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6719 u68 68),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3203 126),(R Z7253 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1341,(R Z5303 u117 117),Z1341,Z1341⟩,⟨(R u63 Z2409 63),(R Z6835 u68 68),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3472,(R Z7477 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z4842 u12 12) u76 76) u100 100),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1637,Z5462,Z1637,Z1637⟩,⟨Z2640,Z6933,Z2640,Z2640⟩,⟨Z3729,(R Z7648 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z882,Z4989,Z882,Z882⟩,⟨Z1833,(R (R Z5683 u100 100) u117 117),Z1833,Z1833⟩,⟨(R (R Z2877 u117 117) u127 127),Z7074,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3885,(R Z7838 u52 52),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3976 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5003 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1879,(R (R Z5703 u100 100) u117 117),Z1879,Z1879⟩,⟨(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),Z7082,(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4263 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,(R Z5178 u84 84),Z1121,Z1121⟩,⟨(R u106 Z2166 106),(R Z6727 u68 68),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7262,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R Z5319 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2429,(R (R Z6841 u28 28) u68 68),Z2429,Z2429⟩,⟨Z3503,(R Z7491 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4850 u12 12) u76 76) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1643,(R (R Z5477 u107 107) u117 117),Z1643,Z1643⟩,⟨Z2646,Z6940,Z2646,Z2646⟩,⟨Z3738,(R Z7689 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4007 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z954,(R Z5038 u117 117),Z954,Z954⟩,⟨(R Z1947 u40 40),(R Z5743 u117 117),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u121 Z2962 121),Z7145,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z297,Z4427,Z297,Z297⟩,⟨(R u7 Z1148 7),(R Z5218 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,(R Z6749 u68 68),Z2242,Z2242⟩,⟨Z3335,Z7303,Z3335,Z3335⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4761 u12 12) u76 76) u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1427,(R (R Z5358 u90 90) u100 100),Z1427,Z1427⟩,⟨(R u104 Z2485 104),(R Z6878 u68 68),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3547,(R Z7525 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4883 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1674 1),(R Z5590 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6984,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3784,(R Z7732 u52 52),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4079,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1044 u29 29),(R Z5071 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1992 7),(R Z5819 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),Z7185,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4547,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1193,(R (R Z5254 u100 100) u117 117),Z1193,Z1193⟩,⟨Z2310,(R Z6780 u68 68),Z2310,Z2310⟩,⟨Z3385,Z7400,Z3385,Z3385⟩⟩,⟨⟨Z632,(R (R (R Z4788 u12 12) u76 76) u90 90),Z632,Z632⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5393 u90 90) u117 117),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u57 Z2525 57),Z6897,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3616,Z7581,Z3616,Z3616⟩⟩,⟨⟨(R Z805 u76 76),(R Z4916 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1724,(R (R Z5621 u107 107) u117 117),Z1724,Z1724⟩,⟨(R u62 Z2781 62),(R Z7020 u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3832,(R Z7763 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4175 u84 84) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5140 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u104 Z2071 104),Z6029,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3115,(R Z7213 u52 52),Z3115,Z3115⟩⟩,⟨⟨(R Z360 u40 40),Z4641,(R Z360 u40 40),(R Z360 u40 40)⟩,⟨(R u57 Z1245 57),Z5286,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2351 62),(R Z6811 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3445,(R Z7446 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4826 u12 12) u76 76) u100 100),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u93 Z1590 93),(R Z5443 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2602,Z6919,Z2602,Z2602⟩,⟨Z3665,Z7615,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z849 65),Z4955,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,(R Z5657 u100 100),Z1789,Z1789⟩,⟨(R u56 Z2832 56),Z7050,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3874,Z7804,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3982 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z915 u90 90),Z5007,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1899,(R (R Z5721 u107 107) u117 117),Z1899,Z1899⟩,⟨(R u57 Z2936 57),Z7100,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z269,(R (R Z4278 u90 90) u107 107),Z269,Z269⟩,⟨Z1126,(R Z5197 u90 90),Z1126,Z1126⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6732 u68 68),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u126 Z3302 126),(R Z7270 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4745 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,(R Z5325 u90 90),Z1373,Z1373⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z6847 u28 28) u68 68),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3512,Z7505,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4857 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1650,Z5483,Z1650,Z1650⟩,⟨Z2651,Z6955,Z2651,Z2651⟩,⟨Z3754,(R (R Z7695 u28 28) u52 52),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4019 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R Z5052 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1951 104),(R Z5791 u107 107),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7155,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4447,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),(R Z5238 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2259,(R (R Z6754 u28 28) u68 68),Z2259,Z2259⟩,⟨Z3353,(R Z7322 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z531,(R (R (R Z4766 u12 12) u76 76) u84 84),Z531,Z531⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5366 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u104 Z2489 104),Z6884,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3564,Z7532,Z3564,Z3564⟩⟩,⟨⟨Z761,(R (R Z4889 u12 12) u76 76),Z761,Z761⟩,⟨(R u65 Z1692 65),(R Z5596 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z6990 u52 52),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3801,(R Z7741 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4107 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1051 93),(R (R Z5080 u84 84) u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1997 7),Z5826,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z7193,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),(R Z4598 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1202 56),Z5261,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2319 u61 61),(R Z6789 u68 68),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3395,Z7412,Z3395,Z3395⟩⟩,⟨⟨Z647,(R (R (R Z4793 u12 12) u76 76) u90 90),Z647,Z647⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5399 u90 90) u117 117),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u121 Z2547 121),Z6902,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3633,(R Z7589 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R Z809 u76 76),Z4929,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u106 Z1746 106),Z5627,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u62 Z2789 62),Z7026,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3841,(R (R Z7768 u28 28) u52 52),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4191 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1106,(R (R Z5144 u84 84) u117 117),Z1106,Z1106⟩,⟨(R (R u104 Z2080 104) u120 120),(R Z6525 u52 52),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R Z3119 u122 122),Z7220,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4658 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5292,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u62 Z2364 62),(R (R Z6819 u28 28) u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3452,Z7454,Z3452,Z3452⟩⟩,⟨⟨Z686,(R (R Z4832 u12 12) u76 76),Z686,Z686⟩,⟨Z1614,(R Z5448 u100 100),Z1614,Z1614⟩,⟨(R Z2610 u122 122),Z6924,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3671,(R Z7630 u52 52),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z856 65),(R Z4962 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1814 u100 100),(R (R Z5674 u100 100) u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2838,Z7060,Z2838,Z2838⟩,⟨Z3878,(R Z7821 u52 52),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3990 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z919,(R Z5022 u107 107),Z919,Z919⟩,⟨(R Z1921 u117 117),Z5727,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2945 57),Z7121,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z289,(R Z4291 u90 90),Z289,Z289⟩,⟨(R u7 Z1132 7),(R (R Z5204 u90 90) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2194,(R Z6737 u68 68),Z2194,Z2194⟩,⟨Z3317,(R Z7276 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z446,(R (R (R Z4751 u12 12) u76 76) u84 84),Z446,Z446⟩,⟨Z1384,(R Z5345 u90 90),Z1384,Z1384⟩,⟨Z2454,(R Z6860 u68 68),Z2454,Z2454⟩,⟨Z3522,Z7514,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1655,Z5489,Z1655,Z1655⟩,⟨Z2659,Z6967,Z2659,Z2659⟩,⟨Z3762,Z7708,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4031 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z971,(R (R Z5061 u84 84) u100 100),Z971,Z971⟩,⟨Z1957,(R Z5797 u107 107),Z1957,Z1957⟩,⟨(R u57 Z3020 57),Z7167,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4483 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),Z5242,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u106 Z2280 106),(R Z6760 u68 68),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3372,Z7346,Z3372,Z3372⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4775 u12 12) u76 76) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u93 Z1476 93),(R Z5371 u90 90),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2499,Z6888,Z2499,Z2499⟩,⟨Z3572,(R Z7550 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4896 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1700 65),Z5602,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2740 u61 61),(R (R Z6999 u28 28) u52 52),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3808,(R Z7747 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4127 u84 84) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R (R Z5118 u84 84) u107 107),Z1076,Z1076⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5841,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7199,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4621,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1229 u84 84),Z5266,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2334,(R Z6795 u68 68),Z2334,Z2334⟩,⟨Z3422,Z7419,Z3422,Z3422⟩⟩,⟨⟨Z657,(R (R Z4800 u12 12) u76 76),Z657,Z657⟩,⟨Z1553,(R Z5406 u90 90),Z1553,Z1553⟩,⟨(R Z2581 u52 52),(R Z6907 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3644,(R Z7594 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4940 u90 90) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1758 106),Z5633,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u126 Z2816 126),Z7038,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3860,Z7778,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z194,(R Z4218 u107 107),Z194,Z194⟩,⟨Z1110,(R (R Z5160 u84 84) u107 107),Z1110,Z1110⟩,⟨(R u57 Z2095 57),(R Z6714 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3191 62),Z7244,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4687,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5298,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2402,(R (R Z6829 u28 28) u68 68),Z2402,Z2402⟩,⟨Z3469,(R Z7466 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z695,(R (R (R Z4838 u12 12) u76 76) u100 100),Z695,Z695⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5457,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z6929,Z2632,Z2632⟩,⟨Z3703,Z7639,Z3703,Z3703⟩⟩,⟨⟨Z875,Z4984,Z875,Z875⟩,⟨Z1820,(R Z5680 u100 100),Z1820,Z1820⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7066 u52 52),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3882,(R Z7830 u52 52),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4003 u12 12) u76 76) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,Z5031,Z938,Z938⟩,⟨Z1929,Z5733,Z1929,Z1929⟩,⟨(R u121 Z2955 121),(R Z7130 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z293,Z4327,Z293,Z293⟩,⟨(R u7 Z1141 7),(R Z5213 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,(R Z6744 u68 68),Z2207,Z2207⟩,⟨Z3323,Z7294,Z3323,Z3323⟩⟩,⟨⟨(R u106 Z484 106),(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1390,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1390,Z1390⟩,⟨Z2467,(R Z6866 u68 68),Z2467,Z2467⟩,⟨Z3530,(R Z7520 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4877 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),Z5497,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,Z6978,Z2663,Z2663⟩,⟨Z3776,(R Z7716 u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4055,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5066 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1969,(R Z5805 u107 107),Z1969,Z1969⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7178 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4519 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R (R Z5249 u100 100) u107 107),Z1182,Z1182⟩,⟨Z2297,(R (R Z6769 u28 28) u68 68),Z2297,Z2297⟩,⟨Z3378,Z7387,Z3378,Z3378⟩⟩,⟨⟨Z621,(R (R Z4779 u12 12) u76 76),Z621,Z621⟩,⟨(R u93 Z1490 93),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u57 Z2509 57),Z6892,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,(R Z7564 u52 52),Z3611,Z3611⟩⟩,⟨⟨Z794,(R Z4910 u84 84),Z794,Z794⟩,⟨Z1706,(R Z5617 u107 107),Z1706,Z1706⟩,⟨Z2772,Z7012,Z2772,Z2772⟩,⟨Z3827,(R (R Z7752 u28 28) u52 52),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4144 u84 84) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R Z5122 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2021 71),(R Z5858 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3105,(R Z7205 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z337 7),Z4627,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5280 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6802 u68 68),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3428,Z7437,Z3428,Z3428⟩⟩,⟨⟨Z667,(R (R Z4806 u12 12) u76 76),Z667,Z667⟩,⟨(R Z1574 u29 29),Z5436,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2589,Z6913,Z2589,Z2589⟩,⟨Z3651,Z7605,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z840 65),(R Z4945 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,(R Z5643 u117 117),Z1771,Z1771⟩,⟨(R u56 Z2826 56),(R Z7043 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3864,Z7799,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4240 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,(R Z5170 u84 84),Z1115,Z1115⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6721 u28 28) u68 68),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3208 126),(R Z7254 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4734 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1355,(R Z5308 u117 117),Z1355,Z1355⟩,⟨(R u63 Z2411 63),(R Z6836 u68 68),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3489,Z7483,Z3489,Z3489⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z4843 u12 12) u76 76) u100 100),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1638,(R Z5473 u107 107),Z1638,Z1638⟩,⟨Z2642,Z6934,Z2642,Z2642⟩,⟨Z3732,(R (R Z7650 u28 28) u52 52),Z3732,Z3732⟩⟩,⟨⟨Z884,(R Z4991 u100 100),Z884,Z884⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5688 u100 100),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u56 Z2882 56),Z7075,(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3886,Z7841,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3978 u12 12) u76 76) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5004,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1893,(R Z5717 u107 107),Z1893,Z1893⟩,⟨(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64),Z7084,(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨Z247,(R (R Z4266 u90 90) u100 100),Z247,Z247⟩,⟨Z1123,(R Z5193 u90 90),Z1123,Z1123⟩,⟨(R u106 Z2171 106),(R Z6728 u68 68),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7265,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4740 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R Z5320 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2431,(R (R Z6844 u28 28) u68 68),Z2431,Z2431⟩,⟨Z3505,Z7494,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4851 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1644,(R Z5479 u107 107),Z1644,Z1644⟩,⟨Z2647,Z6942,Z2647,Z2647⟩,⟨Z3739,(R Z7690 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4014 u12 12) u76 76) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z956,Z5040,Z956,Z956⟩,⟨(R Z1948 u40 40),(R Z5748 u117 117),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u121 Z2963 121),Z7149,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4434 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),Z5220,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2247,(R Z6750 u68 68),Z2247,Z2247⟩,⟨Z3341,(R Z7305 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5359 u90 90) u100 100) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2486,(R (R Z6879 u52 52) u68 68),Z2486,Z2486⟩,⟨Z3548,(R Z7527 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4884 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1675 1),(R Z5592 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6985,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3786,(R Z7737 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4087 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,(R (R Z5075 u84 84) u90 90),Z1046,Z1046⟩,⟨(R u7 Z1993 7),Z5821,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),Z7189,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4590 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u56 Z1195 56),(R Z5256 u100 100),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2313,(R Z6782 u68 68),Z2313,Z2313⟩,⟨Z3386,(R Z7401 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u93 Z635 93),(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5395 u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u121 Z2535 121),Z6898,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3617,Z7584,Z3617,Z3617⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4917 u84 84) u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1734 u42 42),(R Z5623 u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7021,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3833,(R (R Z7764 u28 28) u52 52),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4176 u84 84) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5141 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u120 120),Z6337,(R (R u104 (R Z2077 u100 100) 104) u120 120),(R (R u104 (R Z2077 u100 100) 104) u120 120)⟩,⟨Z3116,Z7216,Z3116,Z3116⟩⟩,⟨⟨(R u71 Z362 71),Z4642,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5287,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u62 Z2356 62),(R Z6814 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3446,(R Z7449 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z679,(R (R Z4827 u12 12) u76 76),Z679,Z679⟩,⟨(R u93 Z1591 93),(R (R Z5445 u100 100) u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2605,Z6920,Z2605,Z2605⟩,⟨Z3666,(R Z7616 u52 52),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z851 65),Z4958,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,(R (R Z5659 u100 100) u117 117),Z1790,Z1790⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7051 u52 52),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,⟨Z3875,Z7812,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3983 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5008 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1902,(R Z5723 u107 107),Z1902,Z1902⟩,⟨(R u57 Z2939 57),Z7103,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z270,(R Z4283 u90 90),Z270,Z270⟩,⟨Z1127,(R Z5200 u90 90),Z1127,Z1127⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6733 u68 68),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u126 Z3303 126),Z7272,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4746 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,(R (R Z5340 u90 90) u100 100),Z1375,Z1375⟩,⟨(R Z2451 u127 127),(R Z6852 u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3517,Z7508,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1651,(R Z5484 u117 117),Z1651,Z1651⟩,⟨Z2655,(R Z6957 u52 52),Z2655,Z2655⟩,⟨Z3756,(R Z7696 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4022 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R (R Z5057 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1953 104),(R (R Z5792 u107 107) u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7156 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4455 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),Z5239,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6756 u68 68),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3355,Z7328,Z3355,Z3355⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4768 u12 12) u76 76) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5367 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2490,Z6885,Z2490,Z2490⟩,⟨Z3566,Z7539,Z3566,Z3566⟩⟩,⟨⟨Z772,(R (R (R Z4890 u12 12) u76 76) u117 117),Z772,Z772⟩,⟨(R u65 Z1694 65),(R Z5599 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2731,Z6991,Z2731,Z2731⟩,⟨Z3803,(R Z7744 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4115,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1054 93),(R (R Z5081 u84 84) u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5828 u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7194,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4599 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1203,Z5262,Z1203,Z1203⟩,⟨(R Z2320 u61 61),(R Z6790 u68 68),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3413,(R Z7413 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z652,(R (R (R Z4794 u12 12) u76 76) u90 90),Z652,Z652⟩,⟨(R u126 Z1541 126),(R Z5401 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2548 121),Z6904,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3635,(R Z7590 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R Z810 u76 76),Z4930,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u106 Z1755 106),(R Z5628 u117 117),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u62 Z2790 62),Z7031,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3854,Z7769,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4202,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1107,(R Z5146 u84 84),Z1107,Z1107⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u120 120),Z6617,(R (R u104 (R Z2081 u100 100) 104) u120 120),(R (R u104 (R Z2081 u100 100) 104) u120 120)⟩,⟨(R Z3120 u122 122),Z7223,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4659 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5293,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u62 Z2368 62),(R Z6822 u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3455,Z7461,Z3455,Z3455⟩⟩,⟨⟨Z689,(R (R Z4833 u12 12) u76 76),Z689,Z689⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5450 u100 100) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u122 122),Z6925,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3672,(R Z7632 u52 52),Z3672,Z3672⟩⟩,⟨⟨Z859,(R Z4979 u100 100),Z859,Z859⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5675 u100 100) u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u63 Z2842 63),Z7061,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3879,Z7827,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3998 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,(R (R Z5025 u107 107) u117 117),Z922,Z922⟩,⟨(R Z1922 u117 117),(R Z5728 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2946 57),Z7122,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z290,(R (R Z4299 u90 90) u117 117),Z290,Z290⟩,⟨(R u7 Z1135 7),(R Z5206 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2196,(R (R Z6738 u28 28) u68 68),Z2196,Z2196⟩,⟨Z3318,Z7287,Z3318,Z3318⟩⟩,⟨⟨Z457,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),Z457,Z457⟩,⟨Z1387,(R Z5346 u90 90),Z1387,Z1387⟩,⟨Z2455,(R (R Z6861 u52 52) u68 68),Z2455,Z2455⟩,⟨Z3524,Z7515,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1656,(R Z5490 u117 117),Z1656,Z1656⟩,⟨Z2660,(R Z6969 u52 52),Z2660,Z2660⟩,⟨Z3763,Z7709,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4042 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z973,(R Z5062 u84 84),Z973,Z973⟩,⟨(R u104 Z1962 104),(R (R Z5798 u107 107) u117 117),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z3021 57),(R Z7168 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4498 u100 100) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R Z5243 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z6761 u68 68),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3373,Z7349,Z3373,Z3373⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4776 u12 12) u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u93 Z1481 93),(R (R Z5382 u90 90) u107 107),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u104 Z2500 104),Z6889,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3575,Z7551,Z3575,Z3575⟩⟩,⟨⟨Z782,(R (R (R Z4899 u12 12) u76 76) u117 117),Z782,Z782⟩,⟨(R u65 Z1701 65),Z5603,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2741 u61 61),Z7002,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3809,(R Z7748 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4131 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R Z5119 u84 84),Z1077,Z1077⟩,⟨(R u71 Z2016 71),(R Z5843 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3102,(R Z7200 u52 52),Z3102,Z3102⟩⟩,⟨⟨Z334,Z4623,Z334,Z334⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5277 u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2336,(R (R Z6796 u28 28) u68 68),Z2336,Z2336⟩,⟨Z3424,Z7427,Z3424,Z3424⟩⟩,⟨⟨Z661,(R (R (R Z4801 u12 12) u76 76) u100 100),Z661,Z661⟩,⟨(R u63 Z1560 63),(R (R Z5408 u90 90) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2582 u52 52),Z6909,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3645,(R (R Z7595 u28 28) u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z823 1),(R Z4941 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1761 u100 100),(R Z5634 u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2818 126),Z7039,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3861,(R Z7780 u52 52),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4223,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1112,(R Z5165 u84 84),Z1112,Z1112⟩,⟨(R Z2105 u42 42),(R Z6715 u68 68),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z7249 u28 28),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4714 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1312 u28 28),(R Z5299 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u63 Z2404 63),(R Z6831 u68 68),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3470,Z7470,Z3470,Z3470⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R (R Z4840 u12 12) u76 76) u100 100) u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1633,Z5458,Z1633,Z1633⟩,⟨(R Z2634 u52 52),Z6931,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3716,(R Z7641 u52 52),Z3716,Z3716⟩⟩,⟨⟨Z877,Z4986,Z877,Z877⟩,⟨Z1822,(R Z5681 u100 100),Z1822,Z1822⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7068,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z3883,Z7831,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4004 u12 12) u76 76) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R Z5032 u117 117),Z940,Z940⟩,⟨Z1931,(R Z5734 u117 117),Z1931,Z1931⟩,⟨(R u121 Z2956 121),(R (R Z7135 u28 28) u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z294,Z4343,Z294,Z294⟩,⟨(R u7 Z1143 7),Z5214,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2209,(R Z6745 u68 68),Z2209,Z2209⟩,⟨Z3326,(R Z7297 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4757 u12 12) u76 76) u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1391,(R (R Z5355 u90 90) u100 100),Z1391,Z1391⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R Z6867 u52 52) u68 68),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3531,(R Z7522 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4878 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),(R Z5504 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2664,Z6979,Z2664,Z2664⟩,⟨Z3778,Z7727,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4059 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5067 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1975 u110 110),(R (R Z5812 u107 107) u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7179,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4523,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1183,(R Z5250 u100 100),Z1183,Z1183⟩,⟨Z2299,(R Z6773 u68 68),Z2299,Z2299⟩,⟨Z3380,(R Z7393 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R Z4780 u12 12) u76 76) u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5388 u90 90) u107 107),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u57 Z2512 57),Z6893,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,(R Z7566 u52 52),Z3613,Z3613⟩⟩,⟨⟨Z799,(R Z4913 u84 84),Z799,Z799⟩,⟨Z1712,(R Z5618 u107 107),Z1712,Z1712⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7016,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3828,(R Z7753 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4147 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1097 u30 30),(R Z5125 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2022 71),(R Z5864 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3106,Z7207,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z339 7),Z4628,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5281 u107 107) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6804 u52 52) u68 68),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3430,Z7440,Z3430,Z3430⟩⟩,⟨⟨Z670,(R (R Z4807 u12 12) u76 76),Z670,Z670⟩,⟨(R u93 Z1580 93),Z5438,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2590,Z6914,Z2590,Z2590⟩,⟨Z3656,Z7608,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z843 65),(R Z4946 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,(R Z5648 u117 117),Z1773,Z1773⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7045,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3866,Z7800,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4246,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1116,(R Z5172 u84 84),Z1116,Z1116⟩,⟨(R u121 Z2126 121),(R Z6723 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z7255 u28 28) u52 52),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R (R Z5315 u90 90) u100 100),Z1358,Z1358⟩,⟨(R u63 Z2413 63),(R (R Z6837 u52 52) u68 68),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3498,(R Z7484 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R Z4844 u12 12) u76 76) u100 100),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1640,(R Z5474 u107 107),Z1640,Z1640⟩,⟨Z2643,(R Z6936 u28 28),Z2643,Z2643⟩,⟨Z3733,Z7660,Z3733,Z3733⟩⟩,⟨⟨Z887,(R (R Z4993 u100 100) u107 107),Z887,Z887⟩,⟨(R (R Z1843 u40 40) u52 52),(R (R Z5689 u100 100) u117 117),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),Z7078,(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64)⟩,⟨(R (R Z3895 u12 12) u76 76),(R Z7849 u52 52),(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3979 u12 12) u76 76) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z913 u84 84),Z5005,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1894,(R Z5718 u107 107),Z1894,Z1894⟩,⟨(R u57 Z2933 57),Z7096,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z267,(R (R Z4267 u90 90) u100 100),Z267,Z267⟩,⟨Z1124,(R Z5195 u90 90),Z1124,Z1124⟩,⟨(R u106 Z2177 106),(R (R Z6729 u52 52) u68 68),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7268,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1369,(R Z5321 u90 90),Z1369,Z1369⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z6845 u28 28) u68 68),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3506,Z7497,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4853 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1646,Z5481,Z1646,Z1646⟩,⟨Z2648,(R Z6944 u52 52),Z2648,Z2648⟩,⟨Z3746,(R Z7693 u28 28),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4016 u12 12) u76 76) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,(R Z5043 u117 117),Z958,Z958⟩,⟨Z1949,(R Z5789 u107 107),Z1949,Z1949⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7152,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4435 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R Z5235 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2248,(R Z6751 u68 68),Z2248,Z2248⟩,⟨Z3351,Z7313,Z3351,Z3351⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5361 u90 90) u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2487,(R (R Z6881 u52 52) u68 68),Z2487,Z2487⟩,⟨Z3550,(R Z7528 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1677 1),(R Z5593 u100 100),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6986,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3787,(R Z7738 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4091,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1047 u29 29),(R (R (R Z5076 u84 84) u90 90) u100 100),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1995 7),Z5823,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),Z7191,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4591 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u56 Z1197 56),(R Z5259 u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2316 u61 61),(R (R Z6783 u28 28) u68 68),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3388,Z7404,Z3388,Z3388⟩⟩,⟨⟨(R u93 Z641 93),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5397 u90 90),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u121 Z2541 121),(R Z6899 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,(R Z7586 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R Z807 u76 76),(R Z4921 u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u106 Z1743 106),Z5625,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7023,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3835,(R Z7765 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4182 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,(R Z5142 u84 84),Z1103,Z1103⟩,⟨(R u104 (R Z2078 u100 100) 104),(R Z6409 u28 28),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z3117,(R Z7217 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z363 71),Z4643,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R Z5288 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2358 62),(R Z6815 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3447,(R Z7450 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z680,(R (R (R Z4829 u12 12) u76 76) u107 107),Z680,Z680⟩,⟨(R Z1604 u127 127),(R Z5446 u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2607 u122 122),(R Z6922 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3668,Z7627,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z853 65),Z4959,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,(R (R Z5672 u100 100) u107 107),Z1791,Z1791⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7054,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨Z3876,(R Z7813 u52 52),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3986 u12 12) u76 76) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,Z5010,Z917,Z917⟩,⟨Z1919,Z5725,Z1919,Z1919⟩,⟨(R u57 Z2940 57),Z7104,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z287,(R Z4287 u90 90),Z287,Z287⟩,⟨Z1128,(R Z5201 u90 90),Z1128,Z1128⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6734 u68 68),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u126 Z3306 126),Z7274,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z436,(R (R (R Z4747 u12 12) u76 76) u117 117),Z436,Z436⟩,⟨Z1376,(R (R Z5343 u90 90) u107 107),Z1376,Z1376⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6856 u68 68),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3519,(R Z7510 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1652,Z5486,Z1652,Z1652⟩,⟨Z2656,(R Z6961 u28 28),Z2656,Z2656⟩,⟨Z3759,Z7698,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4023 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),(R Z5058 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z1954 104),(R Z5794 u107 107),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3018,Z7160,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z312 7),Z4462,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1167 71),Z5240,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z6757 u68 68),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3357,Z7337,Z3357,Z3357⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4771 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5368 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u104 Z2497 104),Z6886,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3568,Z7542,Z3568,Z3568⟩⟩,⟨⟨Z774,(R (R Z4892 u12 12) u76 76),Z774,Z774⟩,⟨(R u65 Z1695 65),Z5600,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2735,(R Z6994 u28 28),Z2735,Z2735⟩,⟨Z3805,(R Z7745 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4122 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1060 93),(R Z5094 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5833 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7195,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4607 u107 107) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,Z5263,Z1210,Z1210⟩,⟨(R Z2321 u61 61),(R (R Z6791 u52 52) u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3415,Z7415,Z3415,Z3415⟩⟩,⟨⟨Z653,(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),Z653,Z653⟩,⟨(R u126 Z1542 126),(R Z5403 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2560,Z6905,Z2560,Z2560⟩,⟨Z3641,(R Z7591 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z811,Z4931,Z811,Z811⟩,⟨(R u106 Z1756 106),Z5630,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u62 Z2792 62),(R Z7034 u52 52),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3858,Z7772,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z164,(R Z4206 u100 100),Z164,Z164⟩,⟨Z1108,(R (R Z5157 u84 84) u107 107),Z1108,Z1108⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u120 120),Z6705,(R (R u104 (R Z2082 u100 100) 104) u120 120),(R (R u104 (R Z2082 u100 100) 104) u120 120)⟩,⟨(R Z3121 u122 122),Z7240,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4667,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5294 u117 117),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R Z2370 u42 42),(R Z6825 u68 68),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3456,Z7464,Z3456,Z3456⟩⟩,⟨⟨Z690,(R (R (R Z4834 u12 12) u76 76) u117 117),Z690,Z690⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5455 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u122 122),Z6926,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3675,(R Z7633 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z864,(R Z4982 u107 107),Z864,Z864⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R (R Z5676 u100 100) u107 107) u117 117),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7064,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3880,(R Z7828 u52 52),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3999 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,Z5029,Z926,Z926⟩,⟨(R Z1923 u117 117),Z5730,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2947 57),Z7124,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z291,(R Z4307 u90 90),Z291,Z291⟩,⟨(R u7 Z1137 7),(R Z5210 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2198,(R Z6740 u68 68),Z2198,Z2198⟩,⟨Z3319,(R Z7288 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R (R Z4753 u12 12) u76 76) u84 84),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1388,(R (R Z5348 u90 90) u117 117),Z1388,Z1388⟩,⟨Z2458,(R Z6863 u68 68),Z2458,Z2458⟩,⟨Z3527,Z7518,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1658,Z5492,Z1658,Z1658⟩,⟨Z2661,(R Z6972 u28 28),Z2661,Z2661⟩,⟨Z3764,Z7714,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4043 u12 12) u76 76),Z35,Z35⟩,⟨Z976,(R (R Z5064 u84 84) u107 107),Z976,Z976⟩,⟨(R u104 Z1963 104),(R Z5800 u107 107),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3022 57),(R Z7170 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4499 u100 100) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),Z5245,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2295,(R (R Z6762 u52 52) u68 68),Z2295,Z2295⟩,⟨Z3375,Z7367,Z3375,Z3375⟩⟩,⟨⟨Z599,(R (R Z4777 u12 12) u76 76),Z599,Z599⟩,⟨(R u93 Z1485 93),(R (R Z5383 u90 90) u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2503 u110 110),Z6890,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3606,Z7561,Z3606,Z3606⟩⟩,⟨⟨(R Z783 u12 12),(R Z4904 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1703 65),(R Z5604 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2743 u61 61),Z7003,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3823,(R Z7750 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4138 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R Z5120 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z5845,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3103,Z7202,Z3103,Z3103⟩⟩,⟨⟨(R u7 Z335 7),Z4624,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5278 u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2339,(R Z6798 u68 68),Z2339,Z2339⟩,⟨Z3425,(R Z7432 u52 52),Z3425,Z3425⟩⟩,⟨⟨Z663,(R (R (R Z4804 u12 12) u76 76) u107 107),Z663,Z663⟩,⟨(R u63 Z1562 63),(R (R Z5413 u90 90) u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2585,Z6910,Z2585,Z2585⟩,⟨Z3647,(R Z7596 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4943 u90 90) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1767,Z5636,Z1767,Z1767⟩,⟨(R (R Z2821 u117 117) u120 120),Z7040,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3862,(R Z7792 u52 52),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4231,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1113,(R Z5166 u84 84),Z1113,Z1113⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6716 u68 68),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u126 Z3201 126),(R Z7250 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4715 u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5301,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u63 Z2407 63),(R Z6832 u68 68),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3471,(R Z7472 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R Z4841 u12 12) u76 76) u100 100),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1634,(R Z5460 u117 117),Z1634,Z1634⟩,⟨(R Z2635 u52 52),Z6932,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3725,(R Z7645 u28 28),Z3725,Z3725⟩⟩,⟨⟨Z879,(R Z4987 u117 117),Z879,Z879⟩,⟨Z1827,(R Z5682 u100 100),Z1827,Z1827⟩,⟨(R (R Z2876 u120 120) u127 127),Z7069,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3884,Z7837,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4005 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,Z5034,Z942,Z942⟩,⟨Z1933,Z5736,Z1933,Z1933⟩,⟨(R u121 Z2957 121),Z7138,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z295,(R Z4355 u117 117),Z295,Z295⟩,⟨(R u7 Z1145 7),Z5215,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2210,(R (R Z6746 u52 52) u68 68),Z2210,Z2210⟩,⟨Z3327,Z7299,Z3327,Z3327⟩⟩,⟨⟨Z493,(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),Z493,Z493⟩,⟨Z1392,(R (R Z5356 u90 90) u100 100),Z1392,Z1392⟩,⟨(R Z2477 u64 64),(R Z6871 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3534,(R Z7523 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1668 1),(R Z5587 u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2665,(R Z6980 u52 52),Z2665,Z2665⟩,⟨Z3780,(R Z7728 u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4071,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5068 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1977,Z5817,Z1977,Z1977⟩,⟨(R u57 Z3032 57),Z7180,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4527,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1187,(R Z5252 u100 100),Z1187,Z1187⟩,⟨Z2304,(R (R Z6777 u52 52) u68 68),Z2304,Z2304⟩,⟨Z3382,Z7396,Z3382,Z3382⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4782 u12 12) u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5390 u90 90),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u57 Z2518 57),Z6894,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,(R Z7568 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z800,(R Z4914 u84 84),Z800,Z800⟩,⟨Z1713,(R Z5619 u107 107),Z1713,Z1713⟩,⟨(R u62 Z2777 62),Z7018,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3829,(R Z7755 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4154 u84 84) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1098 u30 30),(R (R (R Z5129 u84 84) u100 100) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2023 71),(R Z6013 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3107,Z7208,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z340 7),(R Z4634 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R Z5283 u107 107),Z1235,Z1235⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6808 u28 28) u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3441,(R Z7442 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z4809 u12 12) u76 76) u117 117),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u93 Z1581 93),(R Z5439 u117 117),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2598,(R Z6915 u52 52),Z2598,Z2598⟩,⟨Z3661,Z7609,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z845 65),(R Z4947 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,(R (R Z5654 u100 100) u107 107),Z1787,Z1787⟩,⟨(R u56 Z2828 56),Z7046,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3868,(R Z7801 u52 52),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4247,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,(R Z5173 u84 84),Z1118,Z1118⟩,⟨(R u121 Z2128 121),(R Z6724 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 Z3231 63),(R Z7256 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4736 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1361,(R Z5316 u90 90),Z1361,Z1361⟩,⟨(R u63 Z2418 63),(R (R Z6839 u28 28) u68 68),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3500,Z7485,Z3500,Z3500⟩⟩,⟨⟨Z705,(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117),Z705,Z705⟩,⟨Z1641,(R Z5475 u107 107),Z1641,Z1641⟩,⟨Z2644,Z6938,Z2644,Z2644⟩,⟨Z3735,Z7663,Z3735,Z3735⟩⟩,⟨⟨Z897,(R Z4994 u100 100),Z897,Z897⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R Z5694 u100 100) u117 117),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z7079,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,⟨(R Z3939 u107 107),Z7850,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34684 ok34684)
